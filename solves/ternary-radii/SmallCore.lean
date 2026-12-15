import RadiiBounds
import CoreSteps
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {P : Plan} {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

lemma degree_loose (hb : Budget q d) : Budget (restrictTo q (loose q)) d := by
  let R := loose q
  have he : ∑ j : {j // ¬ R j}, width q j.val = Fintype.card {j // ¬ R j} := by
    have e (j : {j // ¬ R j}) : width q j.val = 1 := not_not.mp j.property
    simp [e]
  have eq := Fintype.sum_subtype_add_sum_subtype R (width q)
  have ec := Fintype.card_subtype_compl R
  have ea := Fintype.card_subtype_le R
  rw [he,total_width] at eq
  unfold Budget at *
  rw [← total_width]
  change ∑ j : {j // R j}, width q j.val ≤ Fintype.card {j // R j} + d
  omega

/-- Sufficient local assertion. A supported solution with bounded cost is required.
The centers include the integer contribution of all deleted columns. -/
def Core : Prop :=
  ∀ (M : Type) [Fintype M], Fintype.card M ≤ 120 →
  ∀ (v : Rows M) (x : Point M) (a : ℕ → Color → ℤ), Valid x → Budget x 120 →
  (∀ j, width x j ≠ 1) →
  (∀ i, 0 < i → i ≤ 18 → ∀ c, massAt v x i c = center (a i c)) →
  (∀ i, 18 < i → i ≤ 110 → ∀ c,
    |massAt v x i c - center (a i c)| ≤ (i : ℚ)-4) →
  ∃ w, Refines (test w) x ∧ stat (loss x) (test w) < 60 + 1/3 ∧
    ∀ i, 0 < i → i ≤ 110 → ∀ c,
      |massAt v (test w) i c - center (a i c)| < (i : ℚ)

theorem small_suffices (hJ : Fintype.card J = 3*k+1) (u : Rows J)
    (core : Core) :
    ∃ w, ∀ i : ℕ, 0 < i → ∀ c, |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨p,h,hb⟩ := Warm.reduced u
  obtain ⟨q,hf⟩ := runCore u h.valid hb
  have hd : Budget q 120 := by
    rcases hf.size with sz|sz
    · exact sz
    · have e : stat (loss q) q ≤ 0 := by simpa [corePlan] using sz
      have hz := Warm.budget_zero hf.valid e
      unfold Budget at *
      omega
  obtain ⟨z,hz⟩ := fixed_word hf.valid
  let R := loose q
  let v := part u R
  let x := restrictTo q R
  let a : ℕ → Color → ℤ := fun i c =>
    (k : ℤ) - (countAt (part u (fun j => ¬R j)) z i c : ℤ)
  have e (y : Point J) (hy : restrictTo y (fun j => ¬R j) = test z) (i : ℕ) (c : Color) :
      massAt u y i c - avg J = massAt v (restrictTo y R) i c - center (a i c) := by
    rw [parts u y R,hy,count_id]
    unfold avg
    rw [hJ]
    unfold center a v
    push_cast
    ring
  have hx : Valid x := ⟨fun j => hf.valid.nonneg j.val,fun j => hf.valid.mass j.val⟩
  have h1 (i : ℕ) (l : 0 < i) (g : i ≤ 18) (c : Color) :
      massAt v x i c = center (a i c) := by
    apply sub_eq_zero.mp
    rw [show x = restrictTo q R from rfl,← e q hz,hf.first i l g c,h.exactRows i l (by omega) c,sub_self]
  have h2 (i : ℕ) (l : 18 < i) (g : i ≤ 110) (c : Color) :
      |massAt v x i c - center (a i c)| ≤ (i:ℚ)-4 := by
    rw [show x = restrictTo q R from rfl,← e q hz]
    simpa [corePlan] using near_bound h hf i l g c
  obtain ⟨w,hw,hcost,g⟩ := core _ (loose_bound hf.valid hd) v x a hx (degree_loose hd)
    (fun j => j.property) h1 h2
  refine ⟨attachWords R w z,?_⟩
  intro i hi c
  by_cases hl : i ≤ 110
  · rw [← count_id,e _ (attachRight R w z),attachLeft]
    exact g i hi hl c
  by_cases ht : i ≤ 3379
  · have hg : |massAt u q i c - avg J| ≤ (i:ℚ)-60 := by
      simpa [corePlan] using far_bound h hf i (not_le.mp hl) ht c
    apply shift_word hJ hf.valid _ i c 60 hg
    rw [attached_cost R w z hz]
    exact hcost
  exact safe u h hb _ ((attachRefines R w z hw hz).trans hf.refines) hJ i (by omega) c

theorem tokushige_if_core (k : ℕ) (u : Fin (3*k+1) → Fin (3*k+1) → Color) (core : Core) :
    ∃ w, ∀ j : Fin (3*k+1), g (u j) w < (j.val:ℚ) + 1 := by
  let a : Rows (Fin (3*k+1)) := fun i =>
    if h : i-1 < 3*k+1 then u ⟨i-1,h⟩ else fun _ => 0
  obtain ⟨w,hw⟩ := small_suffices (k := k) (Fintype.card_fin _) a core
  refine ⟨w,fun j => ?_⟩
  have e := (all_shifts a w (j.val+1) _).mpr (hw (j.val+1) (by omega))
  have h : a (j.val+1) = u j := by simp [a]; intro; omega
  rw [h] at e
  push_cast at e
  exact e

#print axioms degree_loose
#print axioms tokushige_if_core

end
end Ternary.Quad.Radii
