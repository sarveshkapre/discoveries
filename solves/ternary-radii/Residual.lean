import Prefix
/-! Removing the frozen columns, with the exact offset they contribute. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p q : Point J} {r d : ℕ}

def loose (p : Point J) (j : J) := width p j ≠ 1

lemma loose_bound (hp : Valid p) (hb : Budget p d) :
    Fintype.card {j // loose p j} ≤ d := by
  have hw (j : J) : (if loose p j then 1 else 0) + 1 ≤ width p j := by
    have := width_pos hp j
    unfold loose
    split <;> omega
  have h := sum_le_sum (s := univ) (fun j _ => hw j)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ,total_width] at h
  rw [Fintype.card_subtype,card_filter]
  unfold Budget at hb
  omega

omit [Fintype J] in
lemma test_valid (w : J → Color) : Valid (test w) := by
  constructor
  · intro j c
    unfold test
    split <;> norm_num
  · intro j
    simp [test]

def countAt (u : Rows J) (w : J → Color) (i : ℕ) (c : Color) :=
  (univ.filter fun j => w j + c = u i j).card

lemma count_id (u : Rows J) (w : J → Color) (i : ℕ) (c : Color) :
    massAt u (test w) i c = (countAt u w i c : ℚ) := by
  unfold massAt countAt
  rw [stat_test,← sum_boole]
  apply sum_congr rfl
  intro j _
  simp only [test,query,sub_eq_iff_eq_add]
  simp only [eq_comm]

def part (u : Rows J) (P : J → Prop) : Rows {j // P j} := fun i j => u i j.val

def restrictTo (p : Point J) (P : J → Prop) : Point {j // P j} := fun j => p j.val

lemma parts (u : Rows J) (p : Point J) (P : J → Prop) (i : ℕ) (c : Color) :
    massAt u p i c =
      massAt (part u P) (restrictTo p P) i c +
      massAt (part u (fun j => ¬P j)) (restrictTo p (fun j => ¬P j)) i c := by
  simp only [massAt,stat_test]
  exact (Fintype.sum_subtype_add_sum_subtype P (fun j => p j (query u i c j))).symm

omit [Fintype J] in
lemma fixed_word (hp : Valid p) :
    ∃ w, restrictTo p (fun j => ¬ loose p j) = test w := by
  let P := fun j => ¬ loose p j
  have h (j : {j // P j}) : width p j.val = 1 := not_not.mp j.property
  choose w hw using fun j => fixed hp (fun _ _ => id) hp j.val (h j)
  refine ⟨w, ?_⟩
  funext j c
  change p j.val c = if c = w j then 1 else 0
  split
  · next e => rw [e,(hw j).1]
  · next e => exact (hw j).2.2 c e

def attachWords (P : J → Prop) (v : {j // P j} → Color) (z : {j // ¬P j} → Color) :
    J → Color := fun j => if h : P j then v ⟨j,h⟩ else z ⟨j,h⟩

omit [Fintype J] in
lemma attachLeft (P : J → Prop) (v : {j // P j} → Color) (z : {j // ¬P j} → Color) :
    restrictTo (test (attachWords P v z)) P = test v := by
  funext j c
  simp [restrictTo,test,attachWords,j.property]

omit [Fintype J] in
lemma attachRight (P : J → Prop) (v : {j // P j} → Color) (z : {j // ¬P j} → Color) :
    restrictTo (test (attachWords P v z)) (fun j => ¬P j) = test z := by
  funext j c
  simp [restrictTo,test,attachWords,j.property]

omit [Fintype J] in
lemma attachRefines (P : J → Prop) (v : {j // P j} → Color) (z : {j // ¬P j} → Color)
    (hv : Refines (test v) (restrictTo p P)) (hz : restrictTo p (fun j => ¬P j) = test z) :
    Refines (test (attachWords P v z)) p := by
  intro j c e
  by_cases h : P j
  · have g := hv ⟨j,h⟩ c e
    simpa [test,attachWords,h] using g
  · have g : test z ⟨j,h⟩ c = 0 := by rw [← hz]; exact e
    simpa [test,attachWords,h] using g

def center (a : ℤ) : ℚ := a + (1/3 : ℚ)

def Residual (r : ℕ) : Prop :=
  ∀ (M : Type) [Fintype M], Fintype.card M ≤ 6*r →
  ∀ (v : Rows M) (x : Point M) (a : ℕ → Color → ℤ), Valid x →
  (∀ j, width x j ≠ 1) →
  (∀ i, 0 < i → i ≤ r → ∀ c, massAt v x i c = center (a i c)) →
  (∀ i, r < i → i ≤ 17*r → ∀ c,
    3 * |massAt v x i c - center (a i c)| ≤ 2*(i : ℚ)-r) →
  ∃ w, Refines (test w) x ∧ ∀ i, 0 < i → i ≤ 17*r → ∀ c,
    |massAt v (test w) i c - center (a i c)| < (i : ℚ)

theorem reduce_at {k : ℕ} (hJ : Fintype.card J = 3*k+1) (u : Rows J)
    (h : Stage u r p) (core : Residual r) :
    ∃ w, ∀ i : ℕ, 0 < i → ∀ c, |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨z,hz⟩ := fixed_word h.valid
  let P := loose p
  let v := part u P
  let x := restrictTo p P
  let a : ℕ → Color → ℤ := fun i c =>
    (k : ℤ) - (countAt (part u (fun j => ¬P j)) z i c : ℤ)
  have e (y : Point J) (hy : restrictTo y (fun j => ¬P j) = test z) (i : ℕ) (c : Color) :
      massAt u y i c - avg J = massAt v (restrictTo y P) i c - center (a i c) := by
    rw [parts u y P,hy,count_id]
    unfold avg
    rw [hJ]
    unfold center a v
    push_cast
    ring
  have hx : Valid x := ⟨fun j => h.valid.nonneg j.val,fun j => h.valid.mass j.val⟩
  have h1 (i : ℕ) (l : 0 < i) (g : i ≤ r) (c : Color) :
      massAt v x i c = center (a i c) := by
    apply sub_eq_zero.mp
    rw [show x = restrictTo p P from rfl,← e p hz,h.exactRows i l g c,sub_self]
  have h2 (i : ℕ) (l : r < i) (g : i ≤ 17*r) (c : Color) :
      3 * |massAt v x i c - center (a i c)| ≤ 2*(i : ℚ)-r := by
    rw [show x = restrictTo p P from rfl,← e p hz]
    exact h.nearRows i l g c
  obtain ⟨w,hw,g⟩ := core _ (loose_bound h.valid h.size) v x a hx
    (fun j => j.property) h1 h2
  refine ⟨attachWords P w z,?_⟩
  intro i hi c
  rw [← count_id]
  by_cases hl : i ≤ 17*r
  · rw [e _ (attachRight P w z),attachLeft]
    exact g i hi hl c
  · exact h.farRows _ (test_valid _) (attachRefines P w z hw hz) i (not_le.mp hl) c

theorem reduce {k : ℕ} (hJ : Fintype.card J = 3*k+1) (u : Rows J)
    (hr : 4010 ≤ r) (core : Residual r) :
    ∃ w, ∀ i : ℕ, 0 < i → ∀ c, |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨p,h⟩ := shrink u hr
  exact reduce_at hJ u h core

#print axioms reduce
end
end Ternary
