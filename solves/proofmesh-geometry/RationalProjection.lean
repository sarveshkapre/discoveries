import Mathlib

/- Adapted from the ProofMesh geometry engine.
Copyright (c) 2026 ProofMesh contributors. See ProofMesh-license.txt. -/

namespace ProofMesh.Linear

/-- Closed rational affine half-space with exact real semantics. -/
structure Row (n : Nat) where
  coef : Fin n → Rat
  bias : Rat

noncomputable def Row.value {n : Nat} (r : Row n) (x : Fin n → ℝ) : ℝ :=
  (r.bias : ℝ) + ∑ i, (r.coef i : ℝ) * x i

def Feasible {n : Nat} (rows : List (Row n)) : Prop :=
  ∃ x : Fin n → ℝ, ∀ r ∈ rows, 0 ≤ r.value x

end ProofMesh.Linear

namespace ProofMesh.Linear

def Row.tail {n : Nat} (r : Row (n+1)) : Row n :=
  ⟨fun i => r.coef i.succ, r.bias⟩

/-- Cancel the first coordinate of a lower and an upper supporting half-space. -/
def combine {n : Nat} (a b : Row (n+1)) : Row n :=
  ⟨fun i => -(b.coef 0)*a.coef i.succ + a.coef 0*b.coef i.succ,
   -(b.coef 0)*a.bias + a.coef 0*b.bias⟩

def eliminate {n : Nat} (rs : List (Row (n+1))) : List (Row n) :=
  ((rs.filter fun r => r.coef 0 == 0).map Row.tail) ++
  ((rs.filter fun r => 0 < r.coef 0).flatMap fun a =>
    (rs.filter fun r => r.coef 0 < 0).map fun b => combine a b)

def feasible : {n : Nat} → List (Row n) → Bool
  | 0, rs => rs.all fun r => 0 ≤ r.bias
  | _+1, rs => feasible (eliminate rs)

end ProofMesh.Linear

namespace ProofMesh.Linear

def weighted {n : Nat} (s : Rat) (r : Row n) : Row n :=
  ⟨fun i => s*r.coef i,s*r.bias⟩
def plus {n : Nat} (a b : Row n) : Row n :=
  ⟨fun i => a.coef i + b.coef i,a.bias + b.bias⟩
def foldWeights {n : Nat} : List (Row n × Rat) → Row n
  | [] => ⟨fun _ => 0,0⟩
  | (r,s)::rest => plus (weighted s r) (foldWeights rest)

def combinationInvalidates {n : Nat} (rs : List (Row n)) (w : List Rat) : Bool :=
  let r := foldWeights (rs.zip w)
  decide ((∀ s ∈ w, 0 ≤ s) ∧ (∀ i, r.coef i = 0) ∧ r.bias < 0)

def assignmentWorks {n : Nat} (rs : List (Row n)) (x : Fin n → Rat) : Bool :=
  rs.all fun r => decide (0 ≤ r.bias + ∑ i, r.coef i * x i)

end ProofMesh.Linear

namespace ProofMesh.Linear

private theorem split_value {n : Nat} (r : Row (n+1)) (t : ℝ) (x : Fin n → ℝ) :
    r.value (Fin.cons t x) = r.coef 0*t + r.tail.value x := by
  simp [Row.value,Row.tail,Fin.sum_univ_succ]
  ring

private theorem combine_value {n : Nat} (a b : Row (n+1)) (x : Fin n → ℝ) :
    (combine a b).value x = -(b.coef 0 : ℝ)*a.tail.value x + (a.coef 0 : ℝ)*b.tail.value x := by
  simp only [Row.value,combine,Row.tail,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,
    mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
  ring

private theorem exists_between_lists (lo hi : List ℝ)
    (h : ∀ a ∈ lo, ∀ b ∈ hi, a ≤ b) :
    ∃ t : ℝ, (∀ a ∈ lo, a ≤ t) ∧ (∀ b ∈ hi, t ≤ b) := by
  induction lo with
  | nil =>
    refine ⟨hi.foldr min 0, by simp, ?_⟩
    intro b hb
    induction hi with
    | nil => simp at hb
    | cons x xs ih =>
      simp only [List.foldr_cons, List.mem_cons] at *
      rcases hb with rfl | hb
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih (by simp) hb)
  | cons x xs ih =>
    obtain ⟨t,hl,hu⟩ := ih (fun a ha => h a (by simp [ha]))
    refine ⟨max x t, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hs
      · exact le_max_left _ _
      · exact (hl a hs).trans (le_max_right _ _)
    · intro b hb
      exact max_le (h x (by simp) b hb) (hu b hb)

private noncomputable def cut {n : Nat} (r : Row (n+1)) (x : Fin n → ℝ) :=
  -r.tail.value x / (r.coef 0 : ℝ)

/-- Any constraint on the untouched coordinates survives projection. -/
theorem eliminate_over {n : Nat} (rs : List (Row (n+1))) (P : (Fin n → ℝ) → Prop) :
    (∃ x : Fin n → ℝ, P x ∧ ∀ r ∈ eliminate rs, 0 ≤ r.value x) ↔
    (∃ y : Fin (n+1) → ℝ, P (fun i => y i.succ) ∧ ∀ r ∈ rs, 0 ≤ r.value y) := by
  constructor
  · rintro ⟨x,hP,h⟩
    let lower := rs.filter fun r => 0 < r.coef 0
    let upper := rs.filter fun r => r.coef 0 < 0
    have compareCuts : ∀ a ∈ lower, ∀ b ∈ upper, cut a x ≤ cut b x := by
      intro a ha b hb
      have hm : combine a b ∈ eliminate rs := List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)
      have hp : (0:ℝ) < a.coef 0 := by exact_mod_cast of_decide_eq_true (List.mem_filter.mp ha).2
      have hn : (b.coef 0 : ℝ) < 0 := by exact_mod_cast of_decide_eq_true (List.mem_filter.mp hb).2
      have hz := h _ hm
      rw [combine_value] at hz
      unfold cut
      rw [div_le_iff₀ hp, div_mul_eq_mul_div, le_div_iff_of_neg hn]
      linarith
    obtain ⟨t,hl,hu⟩ := exists_between_lists (lower.map (fun r => cut r x)) (upper.map (fun r => cut r x)) (by
      intro a ha b hb
      obtain ⟨ra,hra,rfl⟩ := List.mem_map.mp ha
      obtain ⟨rb,hrb,rfl⟩ := List.mem_map.mp hb
      exact compareCuts _ hra _ hrb)
    refine ⟨Fin.cons t x, ?_, ?_⟩
    · simpa only [Fin.cons_succ] using hP
    intro r hr
    rw [split_value]
    rcases lt_trichotomy (r.coef 0) 0 with hneg | hz | hpos
    · have bound := hu _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hneg⟩,rfl⟩)
      have hn : (r.coef 0 : ℝ) < 0 := by exact_mod_cast hneg
      have := (le_div_iff_of_neg hn).mp bound
      linarith
    · have hm : r.tail ∈ eliminate rs := List.mem_append_left _ (List.mem_map.mpr
        ⟨r,List.mem_filter.mpr ⟨hr,by simp [hz]⟩,rfl⟩)
      simpa [hz] using h _ hm
    · have bound := hl _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hpos⟩,rfl⟩)
      have hp : (0:ℝ) < r.coef 0 := by exact_mod_cast hpos
      have := (div_le_iff₀ hp).mp bound
      linarith
  · rintro ⟨y,hP,h⟩
    let x := fun i : Fin n => y i.succ
    have hy : Fin.cons (y 0) x = y := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    have orig (r) (hr : r ∈ rs) : 0 ≤ (r.coef 0 : ℝ) * y 0 + r.tail.value x := by
      rw [← split_value,hy]
      exact h r hr
    refine ⟨x,hP,?_⟩
    intro row hm
    rcases List.mem_append.mp hm with hz | hp
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      obtain ⟨hr,hc⟩ := List.mem_filter.mp hr
      have hc' : r.coef 0 = 0 := by simpa using hc
      simpa [hc'] using orig _ hr
    · obtain ⟨a,ha,hrow⟩ := List.mem_flatMap.mp hp
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hrow
      subst row
      obtain ⟨ha,hpa⟩ := List.mem_filter.mp ha
      obtain ⟨hb,hnb⟩ := List.mem_filter.mp hb
      have h₁ : (0:ℝ) < a.coef 0 := by exact_mod_cast of_decide_eq_true hpa
      have h₂ : (b.coef 0 : ℝ) < 0 := by exact_mod_cast of_decide_eq_true hnb
      rw [combine_value]
      nlinarith only [mul_nonneg (le_of_lt h₁) (orig _ hb),
        mul_nonneg (neg_nonneg.mpr (le_of_lt h₂)) (orig _ ha)]

theorem eliminate_correct {n : Nat} (rs : List (Row (n+1))) :
    Feasible (eliminate rs) ↔ Feasible rs := by
  simpa only [Feasible, true_and] using eliminate_over rs (fun _ => True)

theorem feasible_correct {n : Nat} (rs : List (Row n)) : feasible rs = true ↔ Feasible rs := by
  induction n with
  | zero =>
    simp only [feasible,List.all_eq_true,decide_eq_true_eq,Feasible,Row.value,Finset.univ_eq_empty,
      Finset.sum_empty,add_zero,Rat.cast_nonneg]
    constructor
    · intro h
      exact ⟨Fin.elim0,h⟩
    · rintro ⟨_,h⟩
      exact h
  | succ n ih => exact (ih _).trans (eliminate_correct rs)

end ProofMesh.Linear

namespace ProofMesh.Linear

private theorem plus_value {n : Nat} (a b : Row n) (x : Fin n → ℝ) :
    (plus a b).value x = a.value x + b.value x := by
  simp only [Row.value,plus,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  ring

private theorem weighted_value {n : Nat} (s : Rat) (a : Row n) (x : Fin n → ℝ) :
    (weighted s a).value x = s * a.value x := by
  simp [Row.value,weighted,mul_add,Finset.mul_sum,mul_assoc]

theorem nonnegative_combination {n : Nat} (rs : List (Row n)) (w : List Rat) (x : Fin n → ℝ)
    (h : ∀ r ∈ rs, 0 ≤ r.value x) (hw : ∀ s ∈ w, 0 ≤ s) : 0 ≤ (foldWeights (rs.zip w)).value x := by
  induction rs generalizing w with
  | nil => simp [foldWeights,Row.value]
  | cons r rs ih =>
    cases w with
    | nil => simp [foldWeights,Row.value]
    | cons c w =>
      simp only [List.zip_cons_cons,foldWeights,plus_value,weighted_value]
      exact add_nonneg (mul_nonneg (by exact_mod_cast (hw c (by simp))) (h r (by simp)))
        (ih w (fun r hr => h r (by simp [hr])) (fun s hs => hw s (by simp [hs])))

theorem contradiction_sound {n : Nat} (rs : List (Row n)) (w : List Rat)
    (h : combinationInvalidates rs w = true) : ¬Feasible rs := by
  obtain ⟨hw,hc,hb⟩ := of_decide_eq_true h
  rintro ⟨x,hx⟩
  have hn := nonnegative_combination rs w x hx hw
  simp only [Row.value,hc,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero] at hn
  exact (not_lt_of_ge hn) (by exact_mod_cast hb)

theorem assignment_satisfies {n : Nat} (rs : List (Row n)) (x : Fin n → Rat)
    (h : assignmentWorks rs x = true) : ∀ r ∈ rs, 0 ≤ r.value (fun i => (x i : ℝ)) := by
  intro r hr
  have hx := of_decide_eq_true (List.all_eq_true.mp h r hr)
  unfold Row.value
  have hc : (0 : ℝ) ≤ ((r.bias + ∑ i, r.coef i * x i : Rat) : ℝ) := by exact_mod_cast hx
  push_cast at hc
  exact hc

theorem assignment_sound {n : Nat} (rs : List (Row n)) (x : Fin n → Rat)
    (h : assignmentWorks rs x = true) : Feasible rs :=
  ⟨_, assignment_satisfies rs x h⟩

end ProofMesh.Linear
#print axioms ProofMesh.Linear.eliminate_over
#print axioms ProofMesh.Linear.eliminate_correct
#print axioms ProofMesh.Linear.feasible_correct
#print axioms ProofMesh.Linear.nonnegative_combination
#print axioms ProofMesh.Linear.contradiction_sound
#print axioms ProofMesh.Linear.assignment_satisfies
#print axioms ProofMesh.Linear.assignment_sound
