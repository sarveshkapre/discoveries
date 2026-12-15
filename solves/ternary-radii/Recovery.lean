import Reserve
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {P : Plan} {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

/-- Two still-open local conditions, with the joint bound retained.
At c = 120 every supported word meets the cost bound automatically. -/
def Recovery (P : Plan) : Prop :=
  ∀ (M : Type) [Fintype M], Fintype.card M ≤ 120 →
  ∀ (v : Rows M) (x : Point M) (a : Targets), Valid x → Budget x 120 →
  (∀ j, width x j ≠ 1) → 10/3 ≤ stat (loss x) x →
  (∀ i, 0 < i → i ≤ P.B → ∑ c, center (a i c) = Fintype.card M) →
  (∀ i, 0 < i → i ≤ 18 → ∀ c, massAt v x i c = center (a i c)) →
  (∀ i, 18 < i → i ≤ P.B → ∀ c,
    |massAt v x i c - center (a i c)| ≤ (i:ℚ)-4) →
  spent P v x a + (37/100)*stat (loss x) x ≤ 57 →
  ∃ w, Refines (test w) x ∧ (P.c = 120 ∨ stat (loss x) (test w) < (P.c:ℚ) + 1/3) ∧
    ∀ i, 0 < i → i ≤ P.B → ∀ c,
      |massAt v (test w) i c - center (a i c)| < (i : ℚ)

lemma easy_cost (hq : Valid q) (hd : Budget q 120) (w : J → Color) (hw : Refines (test w) q) :
    stat (loss q) (test w) ≤ 120 := by
  obtain ⟨z,hz⟩ := fixed_word hq
  let R := loose q
  let v : {j // R j} → Color := fun j => w j.val
  have e : w = attachWords R v z := by
    funext j
    by_cases h : R j
    · simp [attachWords,h,v]
    · rw [attachWords,dif_neg h]
      by_contra ne
      have h0 : q j (w j) = 0 := by
        change restrictTo q (fun j => ¬R j) ⟨j,h⟩ (w j) = 0
        rw [hz]
        simp [test,ne]
      have := hw j (w j) h0
      simp [test] at this
  rw [e,attached_cost R v z hz,stat_comm,stat_test]
  calc
    _ ≤ ∑ _j : {j // R j}, (1:ℚ) := sum_le_sum (fun j _ => sub_le_self _ (hq.nonneg j.val _))
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact_mod_cast loose_bound hq hd

theorem recover (hJ : Fintype.card J = 3*k+1) (hs : Stage u 400 p)
    (hf : Frame P u p q 120 b h) (hr : P.r = 18) (ht : P.s = 18)
    (ha : P.a = 4) (ec : 4 ≤ P.c) (hl : P.L = 0) (hb : 37/100 ≤ b) (hh : h ≤ 57)
    (hd : Budget q 120) (core : Recovery P) :
    ∃ w, Refines (test w) q ∧ stat (loss q) (test w) < (P.c:ℚ)+1/3 ∧
      ∀ i, 0 < i → i ≤ P.B → ∀ c, |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  have hc : avg J = center k := by
    unfold avg center
    rw [hJ]
    push_cast
    ring
  have he (i : ℕ) (l : 0 < i) (g : i ≤ 18) (c : Color) : massAt u q i c = center k := by
    rw [hf.first i l (by omega) c,hs.exactRows i l (by omega) c,hc]
  have hm (i : ℕ) (l : 18 < i) (g : i ≤ P.B) (c : Color) :
      |massAt u q i c - avg J| ≤ (i:ℚ)-4 := by
    simpa [ha] using near_bound hs hf i (by omega) g c
  by_cases small : stat (loss q) q < 10/3
  · obtain ⟨w,hw,hwc,hg⟩ := prefix_two J k u q hf.valid
      (fun i hi hu => he i hi (by omega)) (loss q)
    refine ⟨w,hw,by linarith [show (4:ℚ) ≤ P.c by exact_mod_cast ec],?_⟩
    intro i lo hi c
    by_cases g : i ≤ 2
    · rw [←count_id,hc]
      exact hg i lo g c
    apply shift_word hJ hf.valid _ i c 3 _ (by linarith)
    by_cases l : i ≤ 18
    · rw [hc,he i lo l c,sub_self,abs_zero]
      exact sub_nonneg.mpr (by exact_mod_cast (show 3 ≤ i by omega))
    · linarith [hm i (by omega) hi c]
  obtain ⟨z,hz⟩ := fixed_word hf.valid
  let R := loose q
  let v := part u R
  let x := restrictTo q R
  let a : Targets := fun i c =>
    (k : ℤ) - (countAt (part u (fun j => ¬R j)) z i c : ℤ)
  have e (y : Point J) (hy : restrictTo y (fun j => ¬R j) = test z) (i : ℕ) (c : Color) :
      massAt u y i c - avg J = massAt v (restrictTo y R) i c - center (a i c) := by
    rw [parts u y R,hy,count_id,hc]
    unfold center a v
    push_cast
    ring
  have hx : Valid x := ⟨fun j => hf.valid.nonneg j.val,fun j => hf.valid.mass j.val⟩
  have g1 (i : ℕ) (l : 0 < i) (g : i ≤ 18) (c : Color) :
      massAt v x i c = center (a i c) := by
    apply sub_eq_zero.mp
    rw [show x = restrictTo q R from rfl,← e q hz,he i l g c,hc,sub_self]
  have g2 (i : ℕ) (l : 18 < i) (g : i ≤ P.B) (c : Color) :
      |massAt v x i c - center (a i c)| ≤ (i:ℚ)-4 := by
    rw [show x = restrictTo q R from rfl,← e q hz]
    exact hm i l g c
  have sum_a (i : ℕ) (_ : 0 < i) (_ : i ≤ P.B) :
      ∑ c, center (a i c) = Fintype.card {j // R j} := by
    have h0 := sum_congr (s₁ := univ) rfl (fun c _ => e q hz i c)
    rw [sum_sub_distrib,sum_sub_distrib,total u hf.valid,show restrictTo q R = x from rfl,
      total v hx,sum_const,card_univ] at h0
    norm_num [Color,avg] at h0
    linarith
  have ge : 10/3 ≤ stat (loss x) x := by
    rw [show x = restrictTo q R from rfl,←remaining_variance R z hz]
    exact not_lt.mp small
  have gb := keep_score hs hf hl hb hh R z hz a (e q hz)
  obtain ⟨w,hw,hwc,g⟩ := core _ (loose_bound hf.valid hd) v x a hx (degree_loose hd)
    (fun j => j.property) ge sum_a g1 g2 gb
  have hwr := attachRefines R w z hw hz
  refine ⟨attachWords R w z,hwr,?_,?_⟩
  · rcases hwc with hc'|hc'
    · rw [hc']
      norm_num
      linarith [easy_cost hf.valid hd _ hwr]
    · rw [attached_cost R w z hz]
      exact hc'
  · intro i lo hi c
    rw [←count_id,e _ (attachRight R w z),attachLeft]
    exact g i lo hi c

#print axioms easy_cost
#print axioms recover

end
end Ternary.Quad.Radii
