import Warm
import Hamming

/-! A smaller sufficient finite rounding problem. Its premise is still open.
Every completion at the end of Warm.reduced is safe from row 3,380. -/
namespace Ternary.Quad
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p : Point J}

theorem safe (u : Rows J) (h : Stage u 400 p) (hb : Budget p 1260) (w : J → Color)
    (hw : Refines (test w) p) {k : ℕ} (hJ : Fintype.card J = 3*k+1)
    (i : ℕ) (hi : 3380 ≤ i) (c : Color) :
    |(countAt u w i c : ℚ) - avg J| < (i:ℚ) := by
  by_cases hl : 6800 < i
  · rw [← count_id]
    exact h.farRows _ (test_valid _) hw i hl c
  apply lt_of_le_of_ne
  · rw [← count_id]
    have hd := shift_limit h.valid (test_valid w) hw hb (query u i c)
    change |massAt u (test w) i c - massAt u p i c| ≤ ((1260:ℕ):ℚ) at hd
    have he := h.nearRows i (by omega) (by omega) c
    have hi' : (3380:ℚ) ≤ i := by exact_mod_cast hi
    norm_num at hd he
    linarith [abs_sub_le (massAt u (test w) i c) (massAt u p i c) (avg J)]
  · have hc : avg J = center k := by
      unfold avg center
      rw [hJ]
      push_cast
      ring
    rw [hc]
    exact no_tie _ _ _

def Bounded : Prop :=
  ∀ (M : Type) [Fintype M], Fintype.card M ≤ 1260 →
  ∀ (v : Rows M) (x : Point M) (a : ℕ → Color → ℤ), Valid x →
  (∀ j, width x j ≠ 1) →
  (∀ i, 0 < i → i ≤ 400 → ∀ c, massAt v x i c = center (a i c)) →
  (∀ i, 400 < i → i ≤ 3379 → ∀ c,
    3 * |massAt v x i c - center (a i c)| ≤ 2*(i : ℚ)-400) →
  ∃ w, Refines (test w) x ∧ ∀ i, 0 < i → i ≤ 3379 → ∀ c,
    |massAt v (test w) i c - center (a i c)| < (i : ℚ)

theorem bounded_suffices {k : ℕ} (hJ : Fintype.card J = 3*k+1) (u : Rows J)
    (core : Bounded) :
    ∃ w, ∀ i : ℕ, 0 < i → ∀ c, |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨p,h,hb⟩ := Warm.reduced u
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
  have h1 (i : ℕ) (l : 0 < i) (g : i ≤ 400) (c : Color) :
      massAt v x i c = center (a i c) := by
    apply sub_eq_zero.mp
    rw [show x = restrictTo p P from rfl,← e p hz,h.exactRows i l g c,sub_self]
  have h2 (i : ℕ) (l : 400 < i) (g : i ≤ 3379) (c : Color) :
      3 * |massAt v x i c - center (a i c)| ≤ 2*(i : ℚ)-400 := by
    rw [show x = restrictTo p P from rfl,← e p hz]
    exact h.nearRows i l (by omega) c
  obtain ⟨w,hw,g⟩ := core _ (loose_bound h.valid hb) v x a hx
    (fun j => j.property) h1 h2
  refine ⟨attachWords P w z,?_⟩
  intro i hi c
  by_cases hl : i ≤ 3379
  · rw [← count_id,e _ (attachRight P w z),attachLeft]
    exact g i hi hl c
  · exact safe u h hb _ (attachRefines P w z hw hz) hJ i (by omega) c

theorem full_if (k : ℕ) (u : Fin (3*k+1) → Fin (3*k+1) → Color) (core : Bounded) :
    ∃ w, ∀ j : Fin (3*k+1), g (u j) w < (j.val:ℚ) + 1 := by
  let a : Rows (Fin (3*k+1)) := fun i =>
    if h : i-1 < 3*k+1 then u ⟨i-1,h⟩ else fun _ => 0
  obtain ⟨w,hw⟩ := bounded_suffices (k := k) (Fintype.card_fin _) a core
  refine ⟨w,fun j => ?_⟩
  have e := (all_shifts a w (j.val+1) _).mpr (hw (j.val+1) (by omega))
  have h : a (j.val+1) = u j := by simp [a]; intro; omega
  rw [h] at e
  push_cast at e
  exact e

#print axioms safe
#print axioms full_if
end
end Ternary.Quad
