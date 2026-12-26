module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace GridWidthSix

/-- The two bitmasks mark multiplicity one and multiplicity at least two. -/
abbrev MultiplicityMasks := ℕ × ℕ

def capped (n : ℕ) : ℕ := min 2 n

def multiplicity (m : MultiplicityMasks) (k : ℕ) : ℕ :=
  (m.1.testBit k).toNat + 2 * (m.2.testBit k).toNat

def disjointAt (m : MultiplicityMasks) (k : ℕ) : Prop :=
  m.1.testBit k = true → m.2.testBit k = false

def addMasks (total row : MultiplicityMasks) : MultiplicityMasks :=
  let repeated := total.2 ||| row.2 ||| (total.1 &&& row.1)
  let union := total.1 ||| row.1
  (union ^^^ (union &&& repeated), repeated)

def addDoubleMasks (total row : MultiplicityMasks) : MultiplicityMasks :=
  let repeated := total.2 ||| row.1 ||| row.2
  (total.1 ^^^ (total.1 &&& repeated), repeated)

lemma capped_add (a b : ℕ) : capped (capped a + b) = capped (a + b) := by
  unfold capped
  omega

lemma capped_add_right (a b : ℕ) : capped (a + capped b) = capped (a + b) := by
  unfold capped
  omega

lemma capped_mul (a b : ℕ) : capped (capped a * capped b) = capped (a * b) := by
  cases a with
  | zero => simp [capped]
  | succ a =>
    cases a with
    | zero => simp [capped]
    | succ a =>
      cases b with
      | zero => simp [capped]
      | succ b =>
        cases b with
        | zero => simp [capped]
        | succ b =>
          have h : 2 ≤ (a + 2) * (b + 2) := by
            have hn : a + 2 ≤ (a + 2) * (b + 2) := Nat.le_mul_of_pos_right _ (by omega)
            omega
          change min 2 (min 2 (a + 2) * min 2 (b + 2)) = min 2 ((a + 2) * (b + 2))
          simp [min_eq_left h]

def bitsCount (once repeated : Bool) : ℕ := once.toNat + 2 * repeated.toNat

private theorem addBits (a b c d : Bool) (hab : a = true → b = false) (hcd : c = true → d = false) :
    let repeated := b || d || (a && c)
    let united := a || c
    let once := xor united (united && repeated)
    (once = true → repeated = false) ∧
      bitsCount once repeated = capped (bitsCount a b + bitsCount c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [bitsCount, capped]

private theorem addDoubleBits (a b c d : Bool) (hab : a = true → b = false) (hcd : c = true → d = false) :
    let repeated := b || c || d
    let once := xor a (a && repeated)
    (once = true → repeated = false) ∧
      bitsCount once repeated = capped (bitsCount a b + 2 * bitsCount c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [bitsCount, capped]

lemma addMasks_spec (a b : MultiplicityMasks) (k : ℕ) (ha : disjointAt a k) (hb : disjointAt b k) :
    disjointAt (addMasks a b) k ∧
      multiplicity (addMasks a b) k = capped (multiplicity a k + multiplicity b k) := by
  simpa only [addMasks, disjointAt, multiplicity, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_xor, bitsCount] using
    addBits (a.1.testBit k) (a.2.testBit k) (b.1.testBit k) (b.2.testBit k) ha hb

lemma addDoubleMasks_spec (a b : MultiplicityMasks) (k : ℕ) (ha : disjointAt a k) (hb : disjointAt b k) :
    disjointAt (addDoubleMasks a b) k ∧
      multiplicity (addDoubleMasks a b) k = capped (multiplicity a k + 2 * multiplicity b k) := by
  simpa only [addDoubleMasks, disjointAt, multiplicity, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_xor, bitsCount] using
    addDoubleBits (a.1.testBit k) (a.2.testBit k) (b.1.testBit k) (b.2.testBit k) ha hb

def accumulate (read : Fin w → MultiplicityMasks) (incoming : MultiplicityMasks)
    (total : MultiplicityMasks) (source : Fin w) : MultiplicityMasks :=
  if incoming.1.testBit source.val then addMasks total (read source)
  else if incoming.2.testBit source.val then addDoubleMasks total (read source)
  else total

private theorem accumulate_spec (read : Fin w → MultiplicityMasks) (incoming total : MultiplicityMasks)
    (source : Fin w) (k : ℕ) (hin : disjointAt incoming source.val)
    (htotal : disjointAt total k) (hread : disjointAt (read source) k) :
    disjointAt (accumulate read incoming total source) k ∧
      multiplicity (accumulate read incoming total source) k =
        capped (multiplicity total k + multiplicity incoming source.val * multiplicity (read source) k) := by
  by_cases hA : incoming.1.testBit source.val = true
  · have hB := hin hA
    simpa [accumulate, multiplicity, hA, hB] using
      addMasks_spec total (read source) k htotal hread
  · have hF : incoming.1.testBit source.val = false := Bool.eq_false_of_not_eq_true hA
    by_cases hB : incoming.2.testBit source.val = true
    · simpa [accumulate, multiplicity, hF, hB] using
        addDoubleMasks_spec total (read source) k htotal hread
    · have hG : incoming.2.testBit source.val = false := Bool.eq_false_of_not_eq_true hB
      simp [accumulate, multiplicity, hF, hG]
      refine ⟨htotal, ?_⟩
      unfold capped disjointAt at *
      cases h₁ : total.1.testBit k <;> cases h₂ : total.2.testBit k <;> simp_all

private theorem foldAccumulate_spec (read : Fin w → MultiplicityMasks) (incoming total : MultiplicityMasks)
    (sources : List (Fin w)) (k : ℕ) (hin : ∀ source : Fin w, disjointAt incoming source.val)
    (htotal : disjointAt total k) (hread : ∀ source, disjointAt (read source) k) :
    let result := sources.foldl (accumulate read incoming) total
    let additions := sources.map (fun source => multiplicity incoming source.val * multiplicity (read source) k)
    disjointAt result k ∧ multiplicity result k = capped (multiplicity total k + additions.sum) := by
  induction sources generalizing total with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
    refine ⟨htotal, ?_⟩
    unfold capped disjointAt multiplicity at *
    cases h₁ : total.1.testBit k <;> cases h₂ : total.2.testBit k <;> simp_all
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h := accumulate_spec read incoming total a k (hin a) htotal (hread a)
    obtain ⟨hv, hm⟩ := ih (accumulate read incoming total a) h.1
    exact ⟨hv, by rw [hm, h.2, capped_add, Nat.add_assoc]⟩

def applyMasks (read : Fin w → MultiplicityMasks) (incoming : MultiplicityMasks) : MultiplicityMasks :=
  (List.finRange w).foldl (accumulate read incoming) (0, 0)

/-- The mask update computes the capped weighted count for each target. -/
theorem applyMasks_spec (read : Fin w → MultiplicityMasks) (incoming : MultiplicityMasks)
    (k : ℕ) (hin : ∀ source : Fin w, disjointAt incoming source.val)
    (hread : ∀ source, disjointAt (read source) k) :
    disjointAt (applyMasks read incoming) k ∧
      multiplicity (applyMasks read incoming) k =
        capped ((List.finRange w).map
          (fun source => multiplicity incoming source.val * multiplicity (read source) k)).sum := by
  have result := foldAccumulate_spec read incoming (0, 0) (List.finRange w) k hin (by simp [disjointAt]) hread
  simpa only [applyMasks, multiplicity, Nat.zero_testBit, Bool.toNat_false, Nat.mul_zero,
    Nat.zero_add] using result

lemma capped_eq_one (n : ℕ) : capped n = 1 ↔ n = 1 := by
  unfold capped
  omega

lemma multiplicity_eq_one {m : MultiplicityMasks} {k : ℕ} (h : disjointAt m k) :
    multiplicity m k = 1 ↔ m.1.testBit k = true := by
  unfold multiplicity disjointAt at *
  cases h₁ : m.1.testBit k <;> cases h₂ : m.2.testBit k <;> simp_all

lemma sum_nonunit {xs : List ℕ} (h : ∀ n ∈ xs, n ≠ 1) : xs.sum ≠ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun n hn => h n (List.mem_cons_of_mem _ hn))
    simp only [List.sum_cons]
    omega

lemma capped_dot {α : Type} (indices : List α) (a b : α → ℕ) :
    capped ((indices.map (fun i => capped (a i) * capped (b i))).sum) =
      capped ((indices.map (fun i => a i * b i)).sum) := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← capped_add, capped_mul, capped_add, ← capped_add_right, ih, capped_add_right]

def countUpdate (input : Fin w → ℕ) (moves : Fin w → Fin w → ℕ) (target : Fin w) : ℕ :=
  ((List.finRange w).map (fun source => input source * moves source target)).sum

def Represents (counts : MultiplicityMasks) (values : Fin w → ℕ) : Prop :=
  ∀ target : Fin w, disjointAt counts target.val ∧ multiplicity counts target.val = capped (values target)

theorem applyMasks_represents {incoming : MultiplicityMasks} {values : Fin w → ℕ}
    {read : Fin w → MultiplicityMasks} {moves : Fin w → Fin w → ℕ}
    (hIncoming : Represents incoming values) (hRead : ∀ source, Represents (read source) (moves source)) :
    Represents (applyMasks read incoming) (countUpdate values moves) := by
  intro target
  have h := applyMasks_spec read incoming target.val
    (fun src => (hIncoming src).1) (fun src => (hRead src target).1)
  refine ⟨h.1, h.2.trans ?_⟩
  have hProd :
      (fun source : Fin w => multiplicity incoming source.val * multiplicity (read source) target.val) =
      (fun source => capped (values source) * capped (moves source target)) := by
    funext source
    rw [(hIncoming source).2, (hRead source target).2]
  rw [hProd]
  exact capped_dot (List.finRange w) values (fun source => moves source target)

theorem no_unit_survives {input : Fin w → ℕ} {moves : Fin w → Fin w → ℕ}
    (h : ∀ i, input i ≠ 1) (target : Fin w) : countUpdate input moves target ≠ 1 := by
  apply sum_nonunit
  intro n hn
  rcases List.mem_map.mp hn with ⟨i, _, rfl⟩
  intro eq
  have hPositive : 0 < moves i target := by
    by_contra hp
    have hz : moves i target = 0 := by omega
    simp [hz] at eq
  have hLe := Nat.le_mul_of_pos_right (input i) hPositive
  have hNonzero : input i ≠ 0 := by
    intro hz
    simp [hz] at eq
  exact h i (by omega)

def prunedStep (read : Fin w → MultiplicityMasks) (current : MultiplicityMasks) : Option MultiplicityMasks :=
  let result := applyMasks read current
  if result.1 == 0 then none else some result

def MaybeRepresents (state : Option MultiplicityMasks) (values : Fin w → ℕ) : Prop :=
  match state with
  | none => ∀ i, values i ≠ 1
  | some counts => Represents counts values

/-- Discarding a vector without a unit count preserves the answer to
every future uniqueness query. -/
theorem prunedStep_represents {state : Option MultiplicityMasks} {input : Fin w → ℕ}
    {read : Fin w → MultiplicityMasks} {moves : Fin w → Fin w → ℕ}
    (hs : MaybeRepresents state input) (hr : ∀ source, Represents (read source) (moves source)) :
    MaybeRepresents (state.bind (prunedStep read)) (countUpdate input moves) := by
  cases state with
  | none =>
    exact no_unit_survives hs
  | some current =>
    have hAll := applyMasks_represents hs hr
    simp only [Option.bind_some, prunedStep]
    split
    · rename_i hZero
      have hMask : (applyMasks read current).1 = 0 := beq_iff_eq.mp hZero
      intro target ht
      have hm := (hAll target).2.trans ((capped_eq_one _).mpr ht)
      have hb := (multiplicity_eq_one (hAll target).1).mp hm
      simp [hMask] at hb
    · exact hAll

private lemma masks_and_zero {bits : MultiplicityMasks} (h : ∀ k, disjointAt bits k) :
    bits.1 &&& bits.2 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hh : bits.1.testBit k
  · simp [hh]
  · have hNo := h k hh
    simp [hh, hNo]

private lemma accumulate_zero {read : Fin w → MultiplicityMasks}
    {incoming total : MultiplicityMasks} {source : Fin w}
    (hz : read source = (0, 0)) (h : ∀ k, disjointAt total k) :
    accumulate read incoming total source = total := by
  cases total with
  | mk once repeated =>
    have hZero : once &&& repeated = 0 := masks_and_zero h
    unfold accumulate
    rw [hz]
    split
    · simp [addMasks, hZero]
    · split
      · simp [addDoubleMasks, hZero]
      · rfl

private lemma accumulate_disjoint (read : Fin w → MultiplicityMasks)
    (incoming total : MultiplicityMasks) (source : Fin w)
    (htotal : ∀ k, disjointAt total k) (hread : ∀ k, disjointAt (read source) k) :
    ∀ k, disjointAt (accumulate read incoming total source) k := by
  intro k
  unfold accumulate
  split
  · exact (addMasks_spec total (read source) k (htotal k) (hread k)).1
  · split
    · exact (addDoubleMasks_spec total (read source) k (htotal k) (hread k)).1
    · exact htotal k

private lemma fold_filter_masks (read : Fin w → MultiplicityMasks) (incoming total : MultiplicityMasks)
    (sources : List (Fin w)) (htotal : ∀ k, disjointAt total k)
    (hread : ∀ source k, disjointAt (read source) k) :
    (sources.filter (fun source => read source != (0, 0))).foldl (accumulate read incoming) total =
      sources.foldl (accumulate read incoming) total := by
  induction sources generalizing total with
  | nil => rfl
  | cons source rest ih =>
    simp only [List.filter_cons, List.foldl_cons, bne_iff_ne]
    by_cases he : read source = (0, 0)
    · simpa only [if_neg (not_not_intro he), accumulate_zero he htotal] using ih total htotal
    · simp only [if_pos he, List.foldl_cons]
      exact ih _ (accumulate_disjoint read incoming total source htotal (hread source))

def filteredStep (read : Fin w → MultiplicityMasks) (current : MultiplicityMasks) : Option MultiplicityMasks :=
  let result := ((List.finRange w).filter (fun source => read source != (0, 0))).foldl
    (accumulate read current) (0, 0)
  if result.1 == 0 then none else some result

lemma filteredStep_eq_pruned (read : Fin w → MultiplicityMasks) (current : MultiplicityMasks)
    (hread : ∀ source k, disjointAt (read source) k) :
    filteredStep read current = prunedStep read current := by
  unfold filteredStep prunedStep applyMasks
  rw [fold_filter_masks read current (0, 0) (List.finRange w) (by simp [disjointAt]) hread]

end GridWidthSix
