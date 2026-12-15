import Schedule

/-! The same integral word now satisfies rows 1–3 and every row from 40. -/
namespace Ternary.Quad
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

lemma drift (hf : Frame u p q d b h) (x : Index) (c : Color) :
    |massAt u q (row x) c - massAt u p (row x) c| ≤ price x := by
  have g := hf.bounds (x,c)
  simp only [err,base,meters,scale_stat,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (price_pos x))] at g
  simpa only [massAt,mul_one] using (inv_mul_le_iff₀ (price_pos x)).mp g

lemma drift_to_center (hs : Stage u 400 p) (hf : Frame u p q d b h)
    (i : ℕ) (lo : 40 ≤ i) (hi : i ≤ 6800) (c : Color) :
    |massAt u q i c - avg J| ≤ (i:ℚ)-30 := by
  by_cases first : i ≤ 400
  · have g := drift hf (.inl ⟨i-40,by omega⟩) c
    simp only [row,price,Sum.elim_inl,show 40+(i-40)=i by omega,
      show 9+(i-40)+1=i-30 by omega] at g
    rw [hs.exactRows i (by omega) first c,Nat.cast_sub (by omega : 30 ≤ i)] at g
    norm_num at g
    exact g
  · have g := drift hf (.inr ⟨i-401,by omega⟩) c
    simp only [row,price,Sum.elim_inr,show 401+(i-401)=i by omega,
      show 710+(i-401)+1=i+310 by omega] at g
    have e := hs.nearRows i (not_le.mp first) hi c
    push_cast at g e
    linarith [abs_sub_le (massAt u q i c) (massAt u p i c) (avg J)]

theorem rows_40 (hJ : Fintype.card J = 3*k+1) (u : Rows J) :
    ∃ w, ∀ i : ℕ, 0 < i → (i ≤ 3 ∨ 40 ≤ i) → ∀ c,
      |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨p,hs⟩ := Small.shrink400 u
  obtain ⟨q,hf⟩ := schedule u hs.valid hs.size
  have hv : stat (loss q) q ≤ 27 := by
    rcases hf.size with sz|sz
    · have h := total_expense hf.valid sz
      norm_num at h
      linarith
    · exact sz
  have hc : avg J = center k := by
    unfold avg center
    rw [hJ]
    push_cast
    ring
  have hex : ∀ i : ℕ, 0 < i → i ≤ 3 → ∀ c, massAt u q i c = center k := by
    intro i hi ht c
    rw [hf.first i hi ht c,hs.exactRows i hi (by omega) c,hc]
  obtain ⟨w,hw,ha,h1⟩ := lift_row prefix_two hf.valid u hex
  refine ⟨w,?_⟩
  intro i hi h' c
  rcases h' with hl|hl
  · rw [←count_id,hc]
    exact h1 i hi hl c
  by_cases far : 6800 < i
  · rw [←count_id]
    exact hs.farRows _ (test_valid w) (hw.trans hf.refines) i far c
  apply lt_of_le_of_ne
  · rw [←count_id]
    have hd := distance hf.valid (test_valid w) (query u i c)
    change |massAt u (test w) i c - massAt u q i c| ≤ _ at hd
    norm_num at ha
    linarith [drift_to_center hs hf i hl (not_lt.mp far) c,
      abs_sub_le (massAt u (test w) i c) (massAt u q i c) (avg J)]
  · rw [hc]
    exact no_tie _ _ _

theorem square_bound_40 (k : ℕ) (A : Fin (3*k+1) → Fin (3*k+1) → Color) :
    ∃ w : Fin (3*k+1) → Color, ∀ j : Fin (3*k+1), j.val < 3 ∨ 39 ≤ j.val →
      ∀ c : Color, |(((univ.filter (fun x => w x + c = A j x)).card : ℕ) : ℚ) -
        (3*(k : ℚ)+1)/3| < (j.val : ℚ)+1 := by
  let u : Rows (Fin (3*k+1)) := fun i =>
    if h : i-1 < 3*k+1 then A ⟨i-1,h⟩ else fun _ => 0
  obtain ⟨w,hw⟩ := rows_40 (k := k) (Fintype.card_fin _) u
  refine ⟨w,?_⟩
  intro j h c
  have e := hw (j.val+1) (by omega) (by omega) c
  have hj : u (j.val+1) = A j := by simp [u]; intro; omega
  unfold countAt avg at e
  rw [hj,Fintype.card_fin] at e
  push_cast at e
  exact e

#print axioms rows_40
#print axioms square_bound_40
end
end Ternary.Quad
