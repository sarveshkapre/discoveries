import Hierarchy

/-! Two rows with an arbitrary linear objective. A third row by the loss bound. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p : Point J} {k : ℕ}

lemma parent_error (u : Rows J) (hp : Valid p) (he : ExactPair u p k)
    {x : Point (Aug J)} (hx : Valid x)
    (hb : ∀ b, binsum u x b = binsum u (augPoint u p) b) (c : Color) :
    |massAt u (old x) 1 c - center k| < 1 := by
  have h := combine_bins u hx c
  simp only [hb] at h
  rw [combine_bins u (aug_valid u hp)] at h
  change massAt u p 1 c - 1/3 + 3 = _ at h
  rw [he.1,center] at h
  rw [abs_lt,center]
  constructor <;> linarith [hx.nonneg (.inl none) c,hx.le (.inl none) c]

lemma second_error (u : Rows J) (hp : Valid p) (he : ExactPair u p k)
    (hg : Grid u p) (w : J → Color) {x : Point (Aug J)} (hx : Valid x)
    (hr : Refines x (augPoint u p)) (hb : ∀ b, binsum u x b = binsum u (augPoint u p) b)
    (hw : test w = old x) (c : Color) :
    |massAt u (test w) 2 c - center k| < 2 := by
  apply lt_of_le_of_ne
  · rw [hw,← he.2 c,tab_second,tab_second,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have each (t : Color) : |tab u (old x) t (c+t) - tab u p t (c+t)| ≤ 2/3 := by
      have e := rounded_leaf u hp hg hx hr hb t (c+t+t)
      simpa only [entry,add_sub_cancel_right] using e
    have ht := sum_le_sum (s := univ) (fun t _ => each t)
    norm_num [sum_const,Color] at ht
    exact ht
  · rw [count_id]
    simpa using no_tie (countAt u w 2 c) k 2

theorem grid_round (u : Rows J) (hp : Valid p) (he : ExactPair u p k)
    (hg : Grid u p) (a : Point J) :
    ∃ w, Refines (test w) p ∧ stat a (test w) ≤ stat a p ∧
      ∀ i : ℕ, 0 < i → i ≤ 2 → ∀ c, |massAt u (test w) i c - center k| < (i : ℚ) := by
  obtain ⟨v,hv,ha,hb⟩ := Bins.signed_round (aug_valid u hp) (mapping u)
    (integral_bins u hp he) (augCost a)
  rw [aug_cost,aug_cost] at ha
  let w : J → Color := fun j => v (.inl (some j))
  refine ⟨w,fun j => hv (.inl (some j)),ha,?_⟩
  intro i hi ht c
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
  · rw [Nat.cast_one]
    exact parent_error u hp he (test_valid v) hb c
  · rw [Nat.cast_ofNat]
    exact second_error u hp he hg w (test_valid v) hv hb rfl c

theorem prefix_two : PrefixObjective 2 := by
  intro J _ k u p hp he a
  have h : ExactPair u p k := ⟨he 1 (by decide) (by decide),he 2 (by decide) le_rfl⟩
  obtain ⟨q,hq,hr,hf,ho,hg⟩ := make_grid u a hp h
  obtain ⟨w,hw,h1,h2⟩ := grid_round u hq hf hg a
  exact ⟨w,hw.trans hr,h1.trans ho,h2⟩

theorem three_and_tail (hJ : Fintype.card J = 3*k+1) (u : Rows J) :
    ∃ w, ∀ i : ℕ, 0 < i → (i ≤ 3 ∨ 32089 ≤ i) → ∀ c,
      |(countAt u w i c : ℚ) - avg J| < (i : ℚ) :=
  prefix_and_tail prefix_two (by decide) hJ u

#print axioms prefix_two
#print axioms three_and_tail
end
end Ternary
