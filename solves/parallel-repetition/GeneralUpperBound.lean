import GeneralLowerBound

/-! Sufficiency in Theorem 1 on finite public-coin trees. A state can store the
entire local transcript. At each joint prefix the prover may choose any tuple
of messages. Only the ensuing verifier draws are required to be independent. -/
namespace FlagRepetition.Parallel

open Classical
noncomputable section

/-- A finite law on the next transcript, after fixing the prover's message. -/
structure Law (S : Type) where
  support : Finset S
  weight : S → ℝ
  nonneg : ∀ x ∈ support, 0 ≤ weight x
  total : ∑ x ∈ support, weight x = 1

def Law.mean {S} (μ : Law S) (f : S → ℝ) := ∑ x ∈ μ.support, μ.weight x * f x

private theorem Law.mono {S} (μ : Law S) {f g : S → ℝ} (le : ∀ x ∈ μ.support, f x ≤ g x) :
    μ.mean f ≤ μ.mean g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (le x hx) (μ.nonneg x hx)

def outside (P : Prop) : ℝ := if P then 0 else 1

private theorem Law.split_mean {S} (μ : Law S) (D : S → Prop) (a b : ℝ) :
    μ.mean (fun x => if D x then a else b) =
      a + μ.mean (fun x => outside (D x)) * (b-a) := by
  unfold Law.mean
  have point (x : S) : μ.weight x * (if D x then a else b) =
      μ.weight x * a + μ.weight x * outside (D x) * (b-a) := by
    by_cases h : D x <;> simp [outside,h]
    ring
  simp_rw [point]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, μ.total, one_mul]

private theorem Law.const_mean {S} (μ : Law S) (c : ℝ) : μ.mean (fun _ => c) = c := by
  simp only [Law.mean, ← Finset.sum_mul, μ.total, one_mul]

structure Stage (S M : Type) where
  bound : Round
  step : S → M → Law S

variable {S M : Type}

def countD (D : S → Prop) : List S → ℕ
  | [] => 0
  | x :: xs => if D x then countD D xs + 1 else countD D xs

/-- Ordered product of the local laws for an arbitrary *fixed* message tuple. -/
def jointMean (t : Stage S M) : List (S × M) → (List S → ℝ) → ℝ
  | [], f => f []
  | (s,m) :: move, f => (t.step s m).mean fun x => jointMean t move (fun xs => f (x :: xs))

private theorem binomial_shift_le (r : Round) (n : ℕ) (f : ℕ → ℝ) (hf : Antitone f) :
    binomialMean r.escape n (fun k => f (k+1)) ≤ binomialMean r.escape n f := by
  induction n generalizing f with
  | zero => exact hf (by decide : 0 ≤ 1)
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun k => f (k+1))
      (fun _ _ h => hf (Nat.succ_le_succ h))) (sub_nonneg.mpr r.lt_one.le))
      (mul_le_mul_of_nonneg_left (ih f hf) r.nonneg)

private theorem below_antitone (a : ℕ) : Antitone (below a) := by
  intro x y h
  by_cases hy : y < a
  · simp [below, hy, lt_of_le_of_lt h hy]
  · by_cases hx : x < a <;> simp [below, hy, hx]

private theorem tail_antitone (r : Round) (a : ℕ) : Antitone (fun n => tail r.escape n a) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := binomial_shift_le r n _ (below_antitone a)
  unfold tail
  rw [binomialMean]
  nlinarith [mul_nonneg (sub_nonneg.mpr r.lt_one.le) (sub_nonneg.mpr h)]

/-- An antitone test of the next doomed count is bounded by its binomial
expectation. This includes outcomes on which a previously safe copy becomes doomed. -/
theorem one_round_domination (t : Stage S M) (D : S → Prop) (move : List (S × M))
    (bound : ∀ sm ∈ move, D sm.1 → (t.step sm.1 sm.2).mean (fun x => outside (D x)) ≤ t.bound.escape)
    (f : ℕ → ℝ) (hf : Antitone f) :
    jointMean t move (fun xs => f (countD D xs)) ≤
      binomialMean t.bound.escape (countD D (move.map Prod.fst)) f := by
  induction move generalizing f with
  | nil => exact le_rfl
  | cons sm move ih =>
    rcases sm with ⟨s,m⟩
    have rest := fun z hz => bound z (List.mem_cons_of_mem (s,m) hz)
    let d := countD D (move.map Prod.fst)
    let a := binomialMean t.bound.escape d (fun k => f (k+1))
    let b := binomialMean t.bound.escape d f
    have hab : a ≤ b := binomial_shift_le _ _ _ hf
    have compare : jointMean t ((s,m)::move) (fun xs => f (countD D xs)) ≤
        (t.step s m).mean (fun x => if D x then a else b) := by
      apply Law.mono
      intro x _
      by_cases hx : D x
      · simpa [countD, hx, a, d] using
          ih rest (fun k => f (k+1)) (fun _ _ h => hf (Nat.succ_le_succ h))
      · simpa [countD, hx, b, d] using ih rest f hf
    apply compare.trans
    by_cases hs : D s
    · rw [Law.split_mean]
      have hprob := bound (s,m) (by simp) hs
      change _ ≤ binomialMean t.bound.escape (if D s then d+1 else d) f
      rw [if_pos hs, binomialMean]
      change _ ≤ (1-t.bound.escape)*a + t.bound.escape*b
      nlinarith [mul_nonneg (sub_nonneg.mpr hprob) (sub_nonneg.mpr hab)]
    · change _ ≤ binomialMean t.bound.escape (if D s then d+1 else d) f
      rw [if_neg hs]
      apply le_trans _ ((t.step s m).const_mean b).le
      apply Law.mono
      intro x _; split <;> simp_all

/-- The base transition and terminal clauses, at every reachable local prefix. -/
def BaseValid (D reject : S → Prop) : List (Stage S M) → S → Prop
  | [], s => D s → reject s
  | t :: ts, s => ∀ m,
    (D s → (t.step s m).mean (fun x => outside (D x)) ≤ t.bound.escape) ∧
    ∀ x ∈ (t.step s m).support, BaseValid D reject ts x

/-- Componentwise membership in the support of the independent round draws. -/
def Possible (t : Stage S M) : List (S × M) → List S → Prop
  | [], [] => True
  | (s,m) :: move, x :: xs => x ∈ (t.step s m).support ∧ Possible t move xs
  | _, _ => False

/-- A repeated-protocol certificate; a terminal tuple rejects if some copy rejects. -/
def ParallelValid (δ : ℝ) (reject : S → Prop) (mark : List (Stage S M) → List S → Prop) :
    List (Stage S M) → List S → Prop
  | [], xs => mark [] xs → ∃ s ∈ xs, reject s
  | t :: ts, xs => ∀ move, move.map Prod.fst = xs →
    (mark (t :: ts) xs → jointMean t move (fun ys => outside (mark ts ys)) ≤ δ) ∧
    ∀ ys, Possible t move ys → ParallelValid δ reject mark ts ys

def marked {δ : ℝ} (hδ : 0 < δ) (D : S → Prop) (rs : List (Stage S M)) (xs : List S) :=
  threshold hδ (rs.map Stage.bound) ≤ countD D xs

private theorem count_pos_iff (D : S → Prop) (xs : List S) :
    0 < countD D xs ↔ ∃ s ∈ xs, D s := by
  induction xs with
  | nil => simp [countD]
  | cons x xs ih =>
    by_cases hx : D x <;> simp [countD, hx, ih]

private theorem possible_preserves_base (D reject : S → Prop) (t : Stage S M)
    (ts : List (Stage S M)) (move : List (S × M)) (ys : List S)
    (base : ∀ sm ∈ move, BaseValid D reject (t :: ts) sm.1)
    (possible : Possible t move ys) : ∀ y ∈ ys, BaseValid D reject ts y := by
  induction move generalizing ys with
  | nil => cases ys <;> simp_all [Possible]
  | cons sm mv ih =>
    cases ys with
    | nil => simp [Possible] at possible
    | cons y ys =>
      rcases possible with ⟨hy, hys⟩
      simpa using And.intro ((base sm (by simp) sm.2).2 y hy)
        (ih ys (fun z hz => base z (List.mem_cons_of_mem sm hz)) hys)

theorem threshold_certificate {δ : ℝ} (hδ : 0 < δ) (D reject : S → Prop)
    (rs : List (Stage S M)) (xs : List S) (base : ∀ s ∈ xs, BaseValid D reject rs s) :
    ParallelValid δ reject (marked hδ D) rs xs := by
  induction rs generalizing xs with
  | nil =>
    intro h
    obtain ⟨s, hs, hd⟩ := (count_pos_iff D xs).1 h
    exact ⟨s, hs, base s hs hd⟩
  | cons t ts ih =>
    intro move current
    subst xs
    have baseMove : ∀ sm ∈ move, BaseValid D reject (t :: ts) sm.1 :=
      fun sm h => base _ (List.mem_map_of_mem h)
    constructor
    · intro h
      let a := threshold hδ (ts.map Stage.bound)
      have hdom := one_round_domination t D move (fun sm h => (baseMove sm h sm.2).1)
        (below a) (below_antitone a)
      have eqTest (ys : List S) : outside (marked hδ D ts ys) = below a (countD D ys) := by
        by_cases h : a ≤ countD D ys <;> simp [marked, outside, below, a, *] at *
      simp_rw [eqTest]
      apply hdom.trans
      exact (tail_antitone t.bound a h).trans (Nat.find_spec (threshold_exists t.bound a hδ))
    · intro ys poss
      exact ih ys (possible_preserves_base D reject t ts move ys baseMove poss)

/-- Sufficiency from a false input: the constructed set contains the initial
tuple, covers every joint message, and is valid for independent AND repetition. -/
theorem certificate_at_or_above_threshold {δ : ℝ} (hδ : 0 < δ) (D reject : S → Prop)
    (rs : List (Stage S M)) (root : S) (falseRoot : D root) (base : BaseValid D reject rs root)
    (m : ℕ) (enough : threshold hδ (rs.map Stage.bound) ≤ m) :
    ∃ mark, mark rs (List.replicate m root) ∧
      ParallelValid δ reject mark rs (List.replicate m root) := by
  refine ⟨marked hδ D, ?_, threshold_certificate hδ D reject rs _ ?_⟩
  · have hcount : ∀ n, countD D (List.replicate n root) = n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, countD, falseRoot, ih]
    simpa [marked, hcount] using enough
  · intro s hs
    have heq := List.eq_of_mem_replicate hs
    simpa [heq] using base

/-! The sharpness witness in the same finite protocol interface. Its state is a
full local transcript, so a putative joint certificate can use every past flag,
the labels of the copies and the number of rounds remaining. -/

private def waiting (h : List Bool) := false ∉ h

private def flagStage (r : Round) : Stage (List Bool) Unit where
  bound := r
  step h _ := {
    support := {true :: h, false :: h}
    weight := fun y => if y = true :: h then 1-r.escape else r.escape
    nonneg := by intro y _; split <;> linarith [r.nonneg, r.lt_one]
    total := by simp }

private theorem flag_mean (r : Round) (h : List Bool) (f : List Bool → ℝ) :
    ((flagStage r).step h ()).mean f =
      (1-r.escape)*f (true::h) + r.escape*f (false::h) := by simp [Law.mean,flagStage]

private theorem flag_base (rs : List Round) (h : List Bool) :
    BaseValid waiting waiting (rs.map flagStage) h := by
  induction rs generalizing h with
  | nil => exact id
  | cons r rs ih =>
    intro m
    constructor
    · intro hd
      cases m
      rw [flag_mean]
      simp_all [waiting,outside,flagStage]
    · exact fun x _ => ih x

private def silentMove (xs : List (List Bool)) := xs.map fun h => (h, ())

private theorem flag_count_law (r : Round) (xs : List (List Bool)) (f : ℕ → ℝ) :
    jointMean (flagStage r) (silentMove xs) (fun ys => f (countD waiting ys)) =
      binomialMean r.escape (countD waiting xs) f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    change ((flagStage r).step x ()).mean _ = _
    rw [flag_mean]
    unfold silentMove at ih
    by_cases hx : waiting x
    · have ht : waiting (true::x) := by simpa [waiting] using hx
      have hf : ¬ waiting (false::x) := by simp [waiting]
      simp only [countD, ht, hx, hf, if_true, if_false, binomialMean]
      rw [ih (fun k => f (k+1)), ih f]
    · have ht : ¬ waiting (true::x) := by simpa [waiting] using hx
      have hf : ¬ waiting (false::x) := by simp [waiting]
      simp only [countD, hx, ht, hf, if_false, ih]; ring

private theorem jointMean_mono (t : Stage S M) (move : List (S × M)) (f g : List S → ℝ)
    (le : ∀ ys, Possible t move ys → f ys ≤ g ys) : jointMean t move f ≤ jointMean t move g := by
  induction move generalizing f g with
  | nil => exact le [] trivial
  | cons sm mv ih =>
    exact Law.mono _ fun x hx => ih _ _ fun ys hys => le (x::ys) ⟨hx,hys⟩

private theorem flag_prefix_necessary {δ : ℝ} (hδ : 0 < δ) (rs : List Round)
    (xs : List (List Bool)) (mark)
    (cert : ParallelValid δ waiting mark (rs.map flagStage) xs) (doomed : mark (rs.map flagStage) xs) :
    threshold hδ rs ≤ countD waiting xs := by
  induction rs generalizing xs with
  | nil => exact (count_pos_iff waiting xs).2 (cert doomed)
  | cons r rs ih =>
    have step := cert (silentMove xs) (by simp [silentMove,List.map_map,Function.comp_def])
    apply Nat.find_min'
    unfold tail
    rw [← flag_count_law]
    apply le_trans _ (step.1 doomed)
    apply jointMean_mono
    intro ys possible
    by_cases child : mark (rs.map flagStage) ys
    · have enough := ih ys (step.2 ys possible) child
      simp [below,outside,child,Nat.not_lt.mpr enough]
    · simp [below,outside,child]; split <;> norm_num

/-- The witness admits a certificate in the same protocol model exactly at and
above the universal threshold. The base certificate and the public transition
law of the witness are proved here. -/
private theorem flag_certificate_iff {δ : ℝ} (hδ : 0 < δ) (rs : List Round) (m : ℕ) :
    (∃ mark, mark (rs.map flagStage) (List.replicate m []) ∧
      ParallelValid δ waiting mark (rs.map flagStage) (List.replicate m [])) ↔
      threshold hδ rs ≤ m := by
  constructor
  · rintro ⟨mark,root,cert⟩
    have hcount : ∀ n, countD waiting (List.replicate n []) = n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,countD,waiting,ih]
    simpa [hcount] using flag_prefix_necessary hδ rs _ mark cert root
  · intro enough
    apply certificate_at_or_above_threshold hδ waiting waiting _ [] (by simp [waiting]) (flag_base rs [])
    simpa [List.map_map,Function.comp_def,flagStage] using enough

/-- Every finite protocol with these bounds and a valid base certificate admits
a repeated certificate from its false root with this many copies. -/
def UniversalBudget (δ : ℝ) (bounds : List Round) (m : ℕ) : Prop :=
  ∀ (S M : Type) (rs : List (Stage S M)), rs.map Stage.bound = bounds →
  ∀ (D reject : S → Prop) (root : S), D root → BaseValid D reject rs root →
  ∃ mark, mark rs (List.replicate m root) ∧ ParallelValid δ reject mark rs (List.replicate m root)

/-- Theorem 1: the universal finite-law budget is exactly the backward threshold. -/
theorem universal_budget_iff {δ : ℝ} (hδ : 0 < δ) (bounds : List Round) (m : ℕ) :
    UniversalBudget δ bounds m ↔ threshold hδ bounds ≤ m := by
  constructor
  · intro all
    exact (flag_certificate_iff hδ bounds m).mp
      (all (List Bool) Unit (bounds.map flagStage) (by simp [List.map_map, Function.comp_def, flagStage])
        waiting waiting [] (by simp [waiting]) (flag_base bounds []))
  · intro enough S M rs hr D reject root hd hb
    exact certificate_at_or_above_threshold hδ D reject rs root hd hb m (hr ▸ enough)

/-- End-to-end specialization, including both protocol quantifiers. -/
theorem eight_symbol_budget (m : ℕ) :
    let r := (uniformObservation 7 1 (by decide)).round
    UniversalBudget (1/512) [r,r] m ↔ 7 ≤ m := by
  exact (universal_budget_iff (by norm_num) _ m).trans (by rw [eight_symbol_threshold])

#print axioms eight_symbol_budget
#print axioms universal_budget_iff
#print axioms certificate_at_or_above_threshold
#print axioms FlagRepetition.no_certificate_below_threshold
end
end FlagRepetition.Parallel
