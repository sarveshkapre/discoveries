import Weighted

/-! Keep 400 rows exactly balanced while reducing the size of the residual instance. -/
namespace Ternary.Small
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p q : Point J} {k d : ℕ}

abbrev Slot := Fin 3610 ⊕ Fin 2790 ⊕ Fin 61370

def index : Slot → ℕ :=
  Sum.elim (fun j => 401 + j.val)
    (Sum.elim (fun j => 4011 + j.val) (fun j => 6801 + j.val))

def price : Slot → ℚ :=
  Sum.elim (fun j => ((200+j.val+1 : ℕ) : ℚ)/(9/2))
    (Sum.elim (fun _ => 3610/9) (fun j => ((3609+j.val+1 : ℕ) : ℚ)/9))

lemma positive_price (i : Slot) : 0 < price i := by
  rcases i with i|i|i <;> simp only [price,Sum.elim_inl,Sum.elim_inr] <;> positivity

lemma charge : (∑ i, (price i)⁻¹ ^ 2) ≤ 1345/10000 := by
  have h1 := series_bound 200 3610 (by decide)
  have h2 := series_bound 3609 61370 (by decide)
  have e (x b : ℚ) : ((x/b)⁻¹)^2 = b^2 * (x⁻¹)^2 := by
    rw [inv_div, div_eq_mul_inv,mul_pow]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [price,Sum.elim_inl,Sum.elim_inr,e,← mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin]
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at h1 h2 ⊢
  linarith

structure Pass (u : Rows J) (p q : Point J) (d n : ℕ) : Prop where
  valid : Valid q
  refines : Refines q p
  budget : Budget q d
  first : ∀ i, 0 < i → i ≤ 400 → ∀ c, massAt u q i c = massAt u p i c
  drift : ∀ x c, |massAt u q (index x) c - massAt u p (index x) c| ≤
    (n : ℚ) * price x

lemma advance {u : Rows J} {n : ℕ} (h : Pass u p q d n) (t : ℕ) (hd : 0 < d)
    (hl : d^2 * 1345 ≤ t*(t+1)*10000) : ∃ z, Pass u p z (801+t) (n+1) := by
  have lim : (d : ℚ)^2 * (∑ i, (price i)⁻¹ ^ 2) ≤ (t : ℚ)*(t+1) := by
    have hq : (d : ℚ)^2 * 1345 ≤ (t : ℚ) * (t+1) * 10000 := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_left charge (sq_nonneg (d : ℚ))]
  obtain ⟨z,hz,hr,he,hg,hb⟩ := rows_round h.valid hd h.budget u index price
    positive_price (front u 400) t lim
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hb
  refine ⟨z,hz,hr.trans h.refines,hb,?_,?_⟩
  · intro i hi hu c
    exact (first_two u h.valid hz he i hi hu c).trans (h.first i hi hu c)
  · intro x c
    rw [Nat.cast_succ]
    linarith [abs_sub_le (massAt u z (index x) c) (massAt u q (index x) c)
      (massAt u p (index x) c),h.drift x c,hg x c]

lemma three_steps {u : Rows J} (h : Stage u 4010 p) : ∃ q, Pass u p q 2400 3 := by
  have h0 : Pass u p p 24060 0 :=
    ⟨h.valid,fun _ _ => id,h.size,fun _ _ _ _ => rfl,by intros; simp⟩
  obtain ⟨p1,h1⟩ := advance h0 8829 (by decide) (by decide +kernel)
  obtain ⟨p2,h2⟩ := advance h1 3534 (by decide) (by decide +kernel)
  exact advance h2 1599 (by decide) (by decide +kernel)

lemma early {u : Rows J} (h : Pass u p q 2400 3) (i : ℕ) (hl : 400 < i)
    (hu : i ≤ 4010) (c : Color) :
    3 * |massAt u q i c - massAt u p i c| ≤ 2*(i : ℚ)-400 := by
  have e := h.drift (.inl ⟨i-401,by omega⟩) c
  simp only [index,price,Sum.elim_inl,show 401+(i-401)=i by omega,
    show 200+(i-401)+1 = i-200 by omega] at e
  rw [Nat.cast_sub (by omega : 200 ≤ i)] at e
  push_cast at e
  linarith

lemma middle {u : Rows J} (h : Pass u p q 2400 3) (i : ℕ) (hl : 4010 < i)
    (hu : i ≤ 6800) (c : Color) :
    3 * |massAt u q i c - massAt u p i c| ≤ 3610 := by
  have e := h.drift (.inr (.inl ⟨i-4011,by omega⟩)) c
  simp only [index,price,Sum.elim_inl,Sum.elim_inr,show 4011+(i-4011)=i by omega] at e
  push_cast at e
  linarith

lemma late {u : Rows J} (h : Pass u p q 2400 3) (i : ℕ) (hl : 6800 < i)
    (hu : i ≤ 68170) (c : Color) :
    3 * |massAt u q i c - massAt u p i c| ≤ (i : ℚ)-3191 := by
  have hj : ∃ j : Fin 61370, 6801+j.val=i := ⟨⟨i-6801,by omega⟩, by simp; omega⟩
  obtain ⟨j,rfl⟩ := hj
  have e := h.drift (.inr (.inr j)) c
  simp only [index,price,Sum.elim_inr] at e
  push_cast at *
  linarith

theorem shrink400 (u : Rows J) : ∃ q, Stage u 400 q := by
  obtain ⟨p,h⟩ := shrink u (le_refl 4010)
  obtain ⟨q,hq⟩ := three_steps h
  refine ⟨q,hq.valid,hq.budget,?_,?_,?_⟩
  · intro i l v c
    rw [hq.first i l v c,h.exactRows i l (by omega) c]
  · intro i l v c
    by_cases g : i ≤ 4010
    · have he := early hq i l g c
      rw [h.exactRows i (by omega) g c] at he
      exact he
    · have hm := middle hq i (not_le.mp g) v c
      have hx := h.nearRows i (not_le.mp g) (by omega) c
      norm_num at hx ⊢
      linarith [abs_sub_le (massAt u q i c) (massAt u p i c) (avg J)]
  · intro w hw hr i l c
    by_cases v : 68170 < i
    · exact h.farRows _ hw (hr.trans hq.refines) i v c
    have hx := h.nearRows i (by omega) (by omega) c
    have ht := late hq i l (not_lt.mp v) c
    have hd := shift_limit hq.valid hw hr hq.budget (query u i c)
    change |massAt u w i c - massAt u q i c| ≤ (↑(2400 : ℕ) : ℚ) at hd
    norm_num at hx hd
    linarith [abs_sub_le (massAt u q i c) (massAt u p i c) (avg J),
      abs_sub_le (massAt u w i c) (massAt u q i c) (avg J)]

theorem reduce400 (hJ : Fintype.card J = 3*k+1) (u : Rows J) (core : Residual 400) :
    ∃ w, ∀ i : ℕ, 0 < i → ∀ c, |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨p,hp⟩ := shrink400 u
  exact reduce_at hJ u hp core

#print axioms shrink400
#print axioms reduce400
end
end Ternary.Small
