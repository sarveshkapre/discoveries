/- Apache-2.0. Circuit evaluation adapted from the Sheep12358 engine
identified in Engine.lean. The argument below carries a sampled bound to
every circuit that is correct on a specified restriction. See CREDITS.md. -/
import AllCases
import GraphFaces
import NineBound

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace TenInput

def agrees (z : ℕ) (y : Fin 10 → Bool) : Prop :=
  ∀ i : Fin 10, (z.testBit i.val = true → y i = false) ∧
    (z.testBit (i.val + 10) = true → y i = true)

def checked (columns : List ℕ) (z mask : ℕ) : Bool :=
  (List.range 10).all fun i =>
    (!z.testBit i || (columns.getD i 0 &&& mask == 0)) &&
    (!z.testBit (i + 10) || (columns.getD i 0 &&& mask == mask))

lemma rowsAgree (columns : List ℕ) (z mask : ℕ) (h : checked columns z mask = true)
    (k : ℕ) (hk : mask.testBit k = true) :
    agrees z (fun i => (columns.getD i.val 0).testBit k) := by
  intro i
  have v := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  rw [Bool.and_eq_true] at v
  constructor
  · intro h0
    have e : columns.getD i.val 0 &&& mask = 0 := by simpa [h0] using v.1
    simpa [Nat.testBit_and, hk] using congrArg (fun w => w.testBit k) e
  · intro h1
    have e : columns.getD i.val 0 &&& mask = mask := by simpa [h1] using v.2
    simpa [Nat.testBit_and, hk] using congrArg (fun w => w.testBit k) e

end TenInput
open TenInput

namespace PEqualNP.Outside.L_meta_136220

section
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
end
section circuit
variable (m : ℕ)
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
lemma rawP_len : rawP.length = 10 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 10 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
def f (x : Fin 10 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 9) || (x 1 && x 8) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 6) || (x 4 && x 8) || (x 4 && x 9) || (x 5 && x 6) || (x 5 && x 7) || (x 6 && x 9) || (x 7 && x 8)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 1 0) ||| (rawP.getD 0 0 &&& rawP.getD 9 0) ||| (rawP.getD 1 0 &&& rawP.getD 8 0) ||| (rawP.getD 2 0 &&& rawP.getD 3 0) ||| (rawP.getD 2 0 &&& rawP.getD 7 0) ||| (rawP.getD 3 0 &&& rawP.getD 6 0) ||| (rawP.getD 4 0 &&& rawP.getD 8 0) ||| (rawP.getD 4 0 &&& rawP.getD 9 0) ||| (rawP.getD 5 0 &&& rawP.getD 6 0) ||| (rawP.getD 5 0 &&& rawP.getD 7 0) ||| (rawP.getD 6 0 &&& rawP.getD 9 0) ||| (rawP.getD 7 0 &&& rawP.getD 8 0)
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 10 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl

def maskValid (z : ℕ) : Bool :=
  checked rawP z (mz z) && (EF &&& mz z == tz z)

theorem faceLower {z L : ℕ} (valid : maskValid z = true) (bound : Imp [] z L)
    (D : Circuit) (hD : FanInTwo D) (hf : ∀ y : Fin 10 → Bool,
      agrees z y → D.eval (List.ofFn y) = f y) : L ≤ D.size := by
  by_contra! small
  apply bound D.size small
  simp only [maskValid, Bool.and_eq_true, beq_iff_eq] at valid
  have row_ok := valid.1
  have masked : EF &&& mz z = tz z := valid.2
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 10 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz z)
  have hinit_sub : ∀ x ∈ init, x &&& mz z = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz z) (WZ [] z) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz z).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz z) gates init).getD out 0 = tz z := by
    rw [← masked]
    have hsub : ∀ x ∈ ex (mz z) gates init, x &&& mz z = x := ex_sub (mz z) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz z = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz z).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz z) hk gates init hD, hinit_bits k hk]
      have h := hf (row k) (rowsAgree rawP z (mz z) row_ok k hk)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz z) gates init (C (mz z) (WZ [] z))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩

def family : List (ℕ × ℕ) := rt ++ rt4

theorem sampleImp : ∀ e ∈ family, Imp [] e.1 e.2 := apI ir i4

theorem checkedRows : family.all (fun e => maskValid e.1) = true := by decide +kernel

theorem onRestrictions (e : ℕ × ℕ) (he : e ∈ family)
    (D : Circuit) (hD : FanInTwo D) (hf : ∀ y : Fin 10 → Bool,
      agrees e.1 y → D.eval (List.ofFn y) = f y) : e.2 ≤ D.size :=
  faceLower (List.all_eq_true.mp checkedRows e he) (sampleImp e he) D hD hf

#print axioms onRestrictions

theorem count256 : family.length = 256 ∧ (family.map Prod.fst).Nodup := by decide +kernel

#print axioms count256

end PEqualNP.Outside.L_meta_136220

namespace PEqualNP.Outside.L_meta_136358


def maskValid (z : ℕ) : Bool :=
  checked rawP z (mz z) && (EF &&& mz z == tz z)

theorem faceLower {z L : ℕ} (valid : maskValid z = true) (bound : Imp [] z L)
    (D : Circuit) (hD : FanInTwo D) (hf : ∀ y : Fin 10 → Bool,
      agrees z y → D.eval (List.ofFn y) = f y) : L ≤ D.size := by
  by_contra! small
  apply bound D.size small
  simp only [maskValid, Bool.and_eq_true, beq_iff_eq] at valid
  have row_ok := valid.1
  have masked : EF &&& mz z = tz z := valid.2
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 10 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz z)
  have hinit_sub : ∀ x ∈ init, x &&& mz z = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz z) (WZ [] z) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz z).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz z) gates init).getD out 0 = tz z := by
    rw [← masked]
    have hsub : ∀ x ∈ ex (mz z) gates init, x &&& mz z = x := ex_sub (mz z) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz z = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz z).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz z) hk gates init hD, hinit_bits k hk]
      have h := hf (row k) (rowsAgree rawP z (mz z) row_ok k hk)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz z) gates init (C (mz z) (WZ [] z))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩

def family : List (ℕ × ℕ) := verifiedFaces

theorem sampleImp : ∀ e ∈ family, Imp [] e.1 e.2 := all190

theorem checkedRows : family.all (fun e => maskValid e.1) = true := by decide +kernel

theorem onRestrictions (e : ℕ × ℕ) (he : e ∈ family)
    (D : Circuit) (hD : FanInTwo D) (hf : ∀ y : Fin 10 → Bool,
      agrees e.1 y → D.eval (List.ofFn y) = f y) : e.2 ≤ D.size :=
  faceLower (List.all_eq_true.mp checkedRows e he) (sampleImp e he) D hD hf

#print axioms onRestrictions

end PEqualNP.Outside.L_meta_136358

namespace PEqualNP.Outside.NineVertex


def maskValid (z : ℕ) : Bool :=
  checked rawP z (mz z) && (EF &&& mz z == tz z)

theorem faceLower {z L : ℕ} (valid : maskValid z = true) (bound : Imp [] z L)
    (D : Circuit) (hD : FanInTwo D) (hf : ∀ y : Fin 10 → Bool,
      agrees z y → D.eval (List.ofFn y) = f y) : L ≤ D.size := by
  by_contra! small
  apply bound D.size small
  simp only [maskValid, Bool.and_eq_true, beq_iff_eq] at valid
  have row_ok := valid.1
  have masked : EF &&& mz z = tz z := valid.2
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 10 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz z)
  have hinit_sub : ∀ x ∈ init, x &&& mz z = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz z) (WZ [] z) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz z).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz z) gates init).getD out 0 = tz z := by
    rw [← masked]
    have hsub : ∀ x ∈ ex (mz z) gates init, x &&& mz z = x := ex_sub (mz z) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz z = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz z).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz z) hk gates init hD, hinit_bits k hk]
      have h := hf (row k) (rowsAgree rawP z (mz z) row_ok k hk)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz z) gates init (C (mz z) (WZ [] z))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩

theorem faceFive (D : Circuit) (hD : FanInTwo D) (hf : ∀ y : Fin 10 → Bool,
    agrees 5 y → D.eval (List.ofFn y) = f y) : 11 ≤ D.size :=
  faceLower (by decide +kernel) bound5 D hD hf

#print axioms faceFive

end PEqualNP.Outside.NineVertex
