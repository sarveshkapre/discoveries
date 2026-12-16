import Recovery
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {P : Plan} {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

theorem finish (hJ : Fintype.card J = 3*k+1) (hs : Stage u 400 p) (h0 : Budget p 1260)
    (hf : Frame P u p q 120 b h) (hr : P.r = 18) (ht : P.s = 18)
    (ha : P.a = 4) (ec : 4 ≤ P.c) (hl : P.L = 0) (hb : 37/100 ≤ b) (hh : h ≤ 57)
    (core : Recovery P) :
    ∃ w, ∀ i : ℕ, 0 < i → ∀ c, |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  have hd : Budget q 120 := by
    rcases hf.size with sz|sz
    · exact sz
    · rw [hl] at sz
      have hz := Warm.budget_zero hf.valid sz
      unfold Budget at *
      omega
  obtain ⟨w,hw,hwc,g⟩ := recover hJ hs hf hr ht ha ec hl hb hh hd core
  refine ⟨w,?_⟩
  intro i hi c
  by_cases l : i ≤ P.B
  · exact g i hi l c
  by_cases t : i ≤ 3379
  · exact shift_word hJ hf.valid w i c P.c (far_bound hs hf i (not_le.mp l) t c) hwc
  exact safe u hs h0 _ (hw.trans hf.refines) hJ i (by omega) c

theorem sufficient (hJ : Fintype.card J = 3*k+1) (u : Rows J)
    (core : Recovery corePlan ∨ Recovery freePlan) :
    ∃ w, ∀ i : ℕ, 0 < i → ∀ c, |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨p,hs,hb⟩ := Warm.reduced u
  rcases core with hc|hc
  · obtain ⟨q,hf⟩ := runCore u hs.valid hb
    exact finish hJ hs hb hf rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc
  · obtain ⟨q,hf⟩ := runFree u hs.valid hb
    exact finish hJ hs hb hf rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hc

theorem tokushige_if_either (k : ℕ) (u : Fin (3*k+1) → Fin (3*k+1) → Color) (core : Recovery corePlan ∨ Recovery freePlan) :
    ∃ w, ∀ j : Fin (3*k+1), g (u j) w < (j.val:ℚ) + 1 := by
  let a : Rows (Fin (3*k+1)) := fun i =>
    if h : i-1 < 3*k+1 then u ⟨i-1,h⟩ else fun _ => 0
  obtain ⟨w,hw⟩ := sufficient (k := k) (Fintype.card_fin _) a core
  refine ⟨w,fun j => ?_⟩
  have e := (all_shifts a w (j.val+1) _).mpr (hw (j.val+1) (by omega))
  have h : a (j.val+1) = u j := by simp [a]; intro; omega
  rw [h] at e
  push_cast at e
  exact e

#print axioms sufficient
#print axioms tokushige_if_either

end
end Ternary.Quad.Radii
