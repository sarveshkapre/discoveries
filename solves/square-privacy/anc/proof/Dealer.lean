import Optimum

/-! The concrete row mass and its marginals. Rows are ordered. Any observer
may reorder the seats and apply any event to the last k coordinates. -/

noncomputable section
namespace WeakPrivacy.Square
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] {k : ℕ}

def normalizer (F : G → G) (b : G → Bool) (k : ℕ) (s : Bool) :=
  ∑ w : Fin (k+1) → G, weight (sign s) (sign (b (moment F 0 w)))

/-- Probability assigned to a full row under secret s. -/
def mass (F : G → G) (b : G → Bool) (s : Bool) (x : Fin (k+2) → G) :=
  if (∑ i, x i) = 0 ∧ b (∑ i, F (x i)) = s then 2 / normalizer F b k s else 0

lemma normalizer_pos {F : G → G} {b : G → Bool} {p : ℝ}
    (h : PrivateAt F (sign ∘ b) k p) (s : Bool) : 0 < normalizer F b k s := by
  rw [normalizer, sum_av]
  have hn : (0:ℝ) < Fintype.card (Fin (k+1) → G) := by exact_mod_cast Fintype.card_pos
  refine mul_pos hn ?_
  have hh := abs_lt.mp h.1
  simp only [table, Function.comp_apply, zero_add] at hh
  simp only [weight,av_add,av_mul,av_const]
  cases s <;> simp [sign] at * <;> linarith

lemma mass_perm (F : G → G) (b : G → Bool) (s : Bool) (x : Fin (k+2) → G)
    (π : Equiv.Perm (Fin (k+2))) : mass F b s (x ∘ π) = mass F b s x := by
  unfold mass
  simp only [Function.comp_apply, Equiv.sum_comp π x, Equiv.sum_comp π (fun i => F (x i))]

lemma mass_drop (F : G → G) (b : G → Bool) (s : Bool) (z : Fin (k+1) → G) :
    ∑ a : G, mass F b s (Fin.cons a z : Fin (k+2) → G) =
      weight (sign s) (sign (b (moment F 0 z))) / normalizer F b k s := by
  rw [sum_eq_single (-(∑ i, z i))]
  · rw [mass, Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => F ((Fin.cons (-(∑ i, z i)) z : Fin (k+2) → G) i))]
    simp only [Fin.cons_zero, Fin.cons_succ, neg_add_cancel,
      true_and, moment, zero_sub, add_comm (F _)]
    cases s <;> cases he : b ((∑ i, F (z i)) + F (-(∑ i, z i))) <;>
      norm_num [weight,sign]
  · intro a _ ha
    rw [mass, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, add_eq_zero_iff_eq_neg, ha, false_and, ↓reduceIte]
  · simp

omit [AddCommGroup G] in
lemma sum_cons {n : ℕ} (g : (Fin (n+1) → G) → ℝ) :
    ∑ x, g x = ∑ z : Fin n → G, ∑ a : G, g (Fin.cons a z) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => G)) g, Fintype.sum_prod_type_right]
  rfl

/-- The mass of each class is one. -/
lemma normalized {F : G → G} {b : G → Bool} {p : ℝ}
    (h : PrivateAt F (sign ∘ b) k p) (s : Bool) :
    ∑ x : Fin (k+2) → G, mass F b s x = 1 := by
  rw [sum_cons]
  simp_rw [mass_drop]
  rw [← sum_div]
  exact div_self (normalizer_pos h s).ne'

/-- The missing coordinate is fixed by the others. -/
lemma reconstruct {F : G → G} {b : G → Bool} {s t : Bool} {x y : Fin (k+2) → G}
    (hx : 0 < mass F b s x) (hy : 0 < mass F b t y)
    (i : Fin (k+2)) (he : ∀ j, j ≠ i → x j = y j) : s = t := by
  unfold mass at hx hy
  split at hx <;> [rename_i ax; exact False.elim (lt_irrefl _ hx)]
  split at hy <;> [rename_i ay; exact False.elim (lt_irrefl _ hy)]
  have hxy : x = y := by
    funext j
    by_cases hj : j = i
    · subst j
      have eq : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j :=
        sum_congr rfl fun j hj => he j (mem_erase.mp hj).1
      apply add_left_cancel (a := ∑ j ∈ univ.erase i, x j)
      rw [sum_erase_add _ _ (mem_univ _), ax.1, eq, sum_erase_add _ _ (mem_univ _), ay.1]
    exact he j hj
  subst y
  exact ax.2.symm.trans ay.2

/-- Any event after choosing and ordering the observed k seats. Ignoring
extra coordinates covers smaller coalitions. -/
def event (F : G → G) (b : G → Bool) (π : Equiv.Perm (Fin (k+2)))
    (A : Finset (Fin k → G)) (s : Bool) : ℝ :=
  ∑ z ∈ A, ∑ x : G, ∑ y : G, mass F b s
    ((Fin.cons y (Fin.cons x z) : Fin (k+2) → G) ∘ π)

lemma event_prob (F : G → G) (b : G → Bool) (π : Equiv.Perm (Fin (k+2)))
    (A : Finset (Fin k → G)) (s : Bool) :
    event F b π A s = ∑ z ∈ A, prob F (sign ∘ b) z (sign s) := by
  unfold event
  refine sum_congr rfl fun z _ => ?_
  simp_rw [mass_perm, mass_drop]
  rw [← sum_div]
  rfl

/-- A normalized dealer with exact support, anonymity, recovery and event privacy. -/
structure Secure (F : G → G) (b : G → Bool) (k : ℕ) (p : ℝ) : Prop where
  positive : ∀ s, 0 < normalizer F b k s
  nonneg : ∀ s (x : Fin (k+2) → G), 0 ≤ mass F b s x
  total : ∀ s, ∑ x : Fin (k+2) → G, mass F b s x = 1
  anon : ∀ s (x : Fin (k+2) → G) (π : Equiv.Perm (Fin (k+2))), mass F b s (x ∘ π) = mass F b s x
  recover : ∀ s t (x y : Fin (k+2) → G), 0 < mass F b s x → 0 < mass F b t y →
    ∀ i, (∀ j, j ≠ i → x j = y j) → s = t
  privateEvent : ∀ (π : Equiv.Perm (Fin (k+2))) A,
    p * event F b π A true ≤ event F b π A false ∧
    p * event F b π A false ≤ event F b π A true

theorem secure_iff (F : G → G) (b : G → Bool) (k : ℕ) (p : ℝ) :
    Secure F b k p ↔ PrivateAt F (sign ∘ b) k p := by
  constructor
  · intro h
    constructor
    · have hx (s : Bool) : 0 < 1 + sign s * table F (sign ∘ b) (k+1) 0 0 := by
        have hh := h.positive s
        rw [normalizer, sum_av] at hh
        simp only [weight, av_add, av_mul, av_const] at hh
        simp only [table, zero_add, Function.comp_apply]
        exact pos_of_mul_pos_right hh (by positivity)
      apply abs_lt.mpr
      have h₁ := hx true
      have h₂ := hx false
      simp only [sign, ↓reduceIte, Bool.false_eq_true] at h₁ h₂
      constructor <;> linarith
    · intro z
      simpa [event_prob,sign] using h.privateEvent (Equiv.refl _) {z}
  · intro h
    refine ⟨normalizer_pos h, ?_, normalized h, mass_perm F b, fun _ _ _ _ => reconstruct, ?_⟩
    · intro s x
      unfold mass
      split
      · exact div_nonneg (by norm_num) (normalizer_pos h s).le
      · exact le_rfl
    · intro π A
      rw [event_prob, event_prob, mul_sum, mul_sum]
      exact ⟨sum_le_sum fun z _ => (h.2 z).1, sum_le_sum fun z _ => (h.2 z).2⟩

end WeakPrivacy.Square
