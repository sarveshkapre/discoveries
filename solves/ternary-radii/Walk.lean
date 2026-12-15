import Bank

/-! A phase moves in inexpensive directions until the number of remaining
degrees of freedom is small. A tight test remains fixed for the phase. -/
namespace Ternary.Quad
open Finset
open scoped Classical
noncomputable section
variable {J K I : Type} [Fintype J] [Fintype K] [Fintype I]
variable {p q : Point J} {T : I → Point J} {a : I → ℚ}

lemma variance_nonneg (hp : Valid p) : 0 ≤ stat (loss p) p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sub_nonneg.mpr (hp.le _ _)) (hp.nonneg _ _)

def TraceBound (A : K → Point J) (T : I → Point J) (s : ℚ) :=
  ∀ (p : Point J) (d : ℕ), Valid p → Budget p d →
    ∃ U : I → Point J, energy U ≤ d*s ∧
    ∀ v, Refines v p → (∀ j, ∑ c, v j c = 0) → (∀ k, stat (A k) v = 0) →
       load T v = load U v

lemma phase {p : Point J} (hp : Valid p) (hg : ∀ i, |err T a p i| ≤ 1)
    (A : K → Point J) {b s : ℚ} (hb : 0 < b) (hs : s ≤ b)
    (he : TraceBound A T s) (D : ℕ) (M L : ℚ)
    (h0 : bank T a p b ≤ M + b*L)
    (h1 : (D+1 : ℚ) * s ≤ (D+1 - (Fintype.card K : ℚ) - M) * b)
    (h2 : (Fintype.card K : ℚ) + M < D+1) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (A k) q = stat (A k) p) ∧
      (∀ i, |err T a q i| ≤ 1) ∧ bank T a q b ≤ M + b*L ∧ (Budget q D ∨ stat (loss q) q ≤ L) := by
  by_cases small : Budget p D
  · exact ⟨p,hp,fun _ _ => id,fun _ => rfl,hg,h0,.inl small⟩
  by_cases light : stat (loss p) p ≤ L
  · exact ⟨p,hp,fun _ _ => id,fun _ => rfl,hg,h0,.inr light⟩
  let d := (live p).card - Fintype.card J
  have sz : Fintype.card J + d = (live p).card := by unfold Budget at small; unfold d; omega
  have big : (D : ℚ)+1 ≤ d := by
    exact_mod_cast (show D+1 ≤ d by unfold Budget at small; omega)
  have hlock : ((active T a p).card : ℚ) ≤ M := by
    unfold bank at h0
    linarith [active_le T a p,mul_le_mul_of_nonneg_left (not_le.mp light).le hb.le]
  let t := d - (Fintype.card K + (active T a p).card)
  have ht : Fintype.card K + (active T a p).card < d := by
    exact_mod_cast (show (Fintype.card K : ℚ) + (active T a p).card < d by linarith)
  let B : K ⊕ ↥(active T a p) → Point J := Sum.elim A (fun i => T i.val)
  obtain ⟨U,hu,heq⟩ := he p d hp (by unfold Budget; omega)
  have hlim : energy U ≤ t * b := by
    unfold t
    rw [Nat.cast_sub ht.le,Nat.cast_add]
    linarith only [hu,h1,mul_le_mul_of_nonneg_right hlock hb.le,
      mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr hs)]
  obtain ⟨v,hr,hm,ha,⟨j,c,hc⟩,hv,hg'⟩ :=
    cheap_sign p B U t b (by unfold t; omega)
      (by rw [Fintype.card_sum,Fintype.card_coe]; unfold t; omega)
      hlim (tilt T a p b) (tilt_neg T a p b)
  have hz : ∀ k, stat (A k) v = 0 := fun k => ha (.inl k)
  have hr' : Refines (vel T v) (pad T a p) :=
    vel_refines hr (fun i hi => ha (.inr ⟨i,hi⟩))
  obtain ⟨r,hr0,hok,hinc⟩ := move_line (pad_valid.mpr ⟨hp,hg⟩) hr' (vel_mass T hm)
    ⟨.inl j,c,hc⟩
  rw [←pad_vel] at hok hinc
  obtain ⟨hq,hqg⟩ := pad_valid.mp hok
  have hq0 := (spends hp hq hr0 hg' ((heq v hr hm hz).le.trans hv)).trans h0
  obtain ⟨w,hw,hwf,hws,hgw,hw0,hw1⟩ := phase hq hqg A hb hs he D M L hq0 h1 h2
  refine ⟨w,hw,hwf.trans ?_,?_,hgw,hw0,hw1⟩
  · intro i z h
    simp [h,hr i z h]
  · intro k
    rw [hws,stat_comm,stat_proj,stat_comm v,hz,mul_zero,sub_zero,stat_comm]

termination_by (live (pad T a p)).card
decreasing_by rw [pad_vel]; exact hinc

#print axioms phase
end
end Ternary.Quad
