import Strip
import FreeSteps
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {P : Plan} {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

set_option maxRecDepth 4096

/-- Pure feasibility on corners. No bound on the cost of the output word. -/
def FreeCore : Prop :=
  ∀ (M : Type) [Fintype M], Fintype.card M ≤ 120 →
  ∀ (v : Rows M) (x : Point M) (a : Targets), Valid x → Budget x 120 →
  (∀ j, width x j ≠ 1) → 10/3 ≤ stat (loss x) x →
  (∀ i, 0 < i → i ≤ 220 → ∑ c, center (a i c) = Fintype.card M) →
  (∀ i, 0 < i → i ≤ 18 → ∀ c, massAt v x i c = center (a i c)) →
  BandsOK v x a → Corner v x a →
  ∃ w, Refines (test w) x ∧ ∀ i, 0 < i → i ≤ 220 → ∀ c,
    |massAt v (test w) i c - center (a i c)| < (i : ℚ)

lemma small_variance (hJ : Fintype.card J = 3*k+1) (hq : Valid q)
    (h1 : ∀ i, 0 < i → i ≤ 18 → ∀ c, massAt u q i c = center k)
    (h2 : BandsOK u q (fun _ _ => k)) (hl : stat (loss q) q < 10/3) :
    ∃ w, Refines (test w) q ∧ ∀ i, 0 < i → i ≤ 220 → ∀ c,
      |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  have hc : avg J = center k := by
    unfold avg center
    rw [hJ]
    push_cast
    ring
  obtain ⟨w,hw,ha,hg⟩ := prefix_two J k u q hq
    (fun i hi ht => h1 i hi (by omega)) (loss q)
  refine ⟨w,hw,?_⟩
  intro i hi ht c
  by_cases h : i ≤ 2
  · rw [←count_id,hc]
    exact hg i hi h c
  apply shift_word hJ hq _ i c 3 _ (by linarith)
  rw [hc]
  by_cases e : i ≤ 18
  · have H : (3:ℚ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
    rw [h1 i hi e c,sub_self,abs_zero]
    linarith
  · have g : |massAt u q i c - center k| ≤ (i:ℚ)-4 := h2 i (by omega) ht c
    linarith

theorem corner_solution (hJ : Fintype.card J = 3*k+1) (hq : Valid q) (hd : Budget q 120)
    (h1 : ∀ i, 0 < i → i ≤ 18 → ∀ c, massAt u q i c = center k)
    (h2 : BandsOK u q (fun _ _ => k)) (hv : Corner u q (fun _ _ => k)) (core : FreeCore) :
    ∃ w, Refines (test w) q ∧ ∀ i, 0 < i → i ≤ 220 → ∀ c,
      |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  by_cases hl : stat (loss q) q < 10/3
  · exact small_variance hJ hq h1 h2 hl
  obtain ⟨z,hz⟩ := fixed_word hq
  let R := loose q
  let v := part u R
  let x := restrictTo q R
  let a : Targets := fun i c =>
    (k : ℤ) - (countAt (part u (fun j => ¬R j)) z i c : ℤ)
  have hc : avg J = center k := by
    unfold avg center
    rw [hJ]
    push_cast
    ring
  have e (y : Point J) (hy : restrictTo y (fun j => ¬R j) = test z) (i : ℕ) (c : Color) :
      massAt u y i c - center k = massAt v (restrictTo y R) i c - center (a i c) := by
    rw [parts u y R,hy,count_id]
    unfold center a v
    push_cast
    ring
  have hx : Valid x := ⟨fun j => hq.nonneg j.val,fun j => hq.mass j.val⟩
  have g1 (i : ℕ) (l : 0 < i) (g : i ≤ 18) (c : Color) :
      massAt v x i c = center (a i c) := by
    apply sub_eq_zero.mp
    rw [show x = restrictTo q R from rfl,← e q hz,h1 i l g c,sub_self]
  have g2 : BandsOK v x a := by
    intro i l g c
    rw [show x = restrictTo q R from rfl,← e q hz]
    exact h2 i l g c
  have sum_a (i : ℕ) (_ : 0 < i) (_ : i ≤ 220) :
      ∑ c, center (a i c) = Fintype.card {j // R j} := by
    have hh := sum_congr (s₁ := univ) rfl (fun c _ => e q hz i c)
    rw [sum_sub_distrib,sum_sub_distrib,total u hq,show restrictTo q R = x from rfl,
      total v hx,←hc,sum_const,card_univ] at hh
    norm_num [Color,avg] at hh
    linarith
  have ge : 10/3 ≤ stat (loss x) x := by
    rw [show x = restrictTo q R from rfl,←remaining_variance R z hz]
    exact not_lt.mp hl
  obtain ⟨w,hw,g⟩ := core _ (loose_bound hq hd) v x a hx (degree_loose hd)
    (fun j => j.property) ge sum_a g1 g2 (strip_corner R hv a (e q hz))
  refine ⟨attachWords R w z,attachRefines R w z hw hz,?_⟩
  intro i hi ht c
  rw [← count_id,hc,e _ (attachRight R w z),attachLeft]
  exact g i hi ht c

theorem free_suffices (hJ : Fintype.card J = 3*k+1) (u : Rows J)
    (core : FreeCore) :
    ∃ w, ∀ i : ℕ, 0 < i → ∀ c, |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨p,h,hb⟩ := Warm.reduced u
  obtain ⟨q,hf⟩ := runFree u h.valid hb
  have hd : Budget q 120 := by
    rcases hf.size with sz|sz
    · exact sz
    · have e : stat (loss q) q ≤ 0 := by simpa [freePlan] using sz
      have hz := Warm.budget_zero hf.valid e
      unfold Budget at *
      omega
  have hc : avg J = center k := by
    unfold avg center
    rw [hJ]
    push_cast
    ring
  have hg : BandsOK u q (fun _ _ => k) := by
    intro i l g c
    rw [←hc]
    simpa [freePlan] using near_bound h hf i l g c
  obtain ⟨y,hy,hr,hy1,hy2,hv⟩ := corner_exists hf.valid hg
  have h1 (i : ℕ) (l : 0 < i) (g : i ≤ 18) (c : Color) : massAt u y i c = center k := by
    rw [hy1 i l g c,hf.first i l g c,h.exactRows i l (by omega) c,hc]
  obtain ⟨w,hw,hw1⟩ := corner_solution hJ hy (keep_budget hr hd) h1 hy2 hv core
  refine ⟨w,?_⟩
  intro i hi c
  by_cases hl : i ≤ 220
  · exact hw1 i hi hl c
  by_cases ht : i ≤ 3379
  · have hg' : |massAt u q i c - avg J| ≤ (i:ℚ)-120 := by
      simpa [freePlan] using far_bound h hf i (not_le.mp hl) ht c
    rw [hc]
    apply Threshold.strict_gap
    rw [←hc,←count_id]
    have e := shift_limit hf.valid (test_valid w) (hw.trans hr) hd (query u i c)
    change |massAt u (test w) i c - massAt u q i c| ≤ ((120:ℕ):ℚ) at e
    norm_num at e
    linarith [abs_sub_le (massAt u (test w) i c) (massAt u q i c) (avg J)]
  exact safe u h hb _ ((hw.trans hr).trans hf.refines) hJ i (by omega) c

theorem tokushige_if_free (k : ℕ) (u : Fin (3*k+1) → Fin (3*k+1) → Color) (core : FreeCore) :
    ∃ w, ∀ j : Fin (3*k+1), g (u j) w < (j.val:ℚ) + 1 := by
  let a : Rows (Fin (3*k+1)) := fun i =>
    if h : i-1 < 3*k+1 then u ⟨i-1,h⟩ else fun _ => 0
  obtain ⟨w,hw⟩ := free_suffices (k := k) (Fintype.card_fin _) a core
  refine ⟨w,fun j => ?_⟩
  have e := (all_shifts a w (j.val+1) _).mpr (hw (j.val+1) (by omega))
  have h : a (j.val+1) = u j := by simp [a]; intro; omega
  rw [h] at e
  push_cast at e
  exact e

#print axioms small_variance
#print axioms corner_solution
#print axioms tokushige_if_free

end
end Ternary.Quad.Radii
