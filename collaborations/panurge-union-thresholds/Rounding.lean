import Round
open Finset
namespace Panurge

lemma ext_charge {F I : Family} {R : Pt} {r b : ℕ}
    (hc : ∀ B ∈ I, B.card = r)
    (hl : ∀ B ∈ I, b ≤ (extBad F R B).card) :
    b * I.card ≤ F.card * 2^(r+1) := by
  have h := (sum_le_sum hl).trans (total_ext F R I r hc)
  simpa [Nat.mul_comm b I.card] using h

namespace Scene
variable {r u v : ℕ} (S : Scene r u v) {R : Pt}

def D0 (r v : ℕ) := 2^v*(r+1)
def D1 (r : ℕ) := 2^r*K r + (r+1)^r
def D2 (r v : ℕ) := (2*r+2)*2*D0 r v*C r + 1
def D3 (r v : ℕ) := D0 r v * D1 r * 2^(r+1) + r+v+2

lemma few (hr : R.card = S.k+(r+1)) (ru : R ⊆ S.U) :
    (S.holes R (r+1)).card ≤ D0 r v * ((S.link R).card+1)^r := by
  have h := (S.extra_le R)
  rw [card_sdiff_of_subset ru,show S.U.card - R.card = v by
    have := S.room; unfold U; omega] at h
  have he := S.defect hr
  have g := (H_mono (Nat.le_succ (S.link R).card) r).trans (H_le (Nat.succ_pos _) r)
  unfold D0
  rw [mul_assoc]
  exact (show (S.holes R (r+1)).card ≤ (S.extra R).card by omega).trans
    (h.trans (Nat.mul_le_mul_left _ g))

lemma endpoints (hr : R.card = S.k+(r+1)) (ru : R ⊆ S.U) (r2 : 2 ≤ r)
    (small : D2 r v * ((S.link R).card+1) ≤ R.card) :
    (2*r+2)*(S.ends R).card < (S.link R).card+1 := by
  let s := (S.link R).card+1
  have sp : 0 < s := Nat.succ_pos _
  have p : D2 r v * s^(r-1) ≤ R.card^(r-1) := by
    have eq : r-1 = (r-2)+1 := by omega
    have h : s ≤ R.card := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) small
    rw [eq,pow_succ',pow_succ',← mul_assoc]
    exact Nat.mul_le_mul small (Nat.pow_le_pow_left h _)
  have e := S.edges (by omega) (R := R) (by omega)
  have he : (S.ends R).card * (D2 r v * s^(r-1)) ≤ 2 * (D0 r v*s^r) * C r := by
    calc
      _ ≤ ((S.holes R 2).card*2)*R.card^(r-1) := Nat.mul_le_mul (S.ends_le R) p
      _ = 2*((S.holes R 2).card*R.card^(r-1)) := by ring
      _ ≤ 2*((D0 r v*s^r)*C r) := Nat.mul_le_mul_left _
        (e.trans (Nat.mul_le_mul_right _ (S.few hr ru)))
      _ = _ := by ring
  by_contra! hn
  have hf : s * (D2 r v*s^(r-1)) ≤ (2*r+2)*(2*(D0 r v*s^r)*C r) :=
    (Nat.mul_le_mul_right _ hn).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ he)
  rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r)] at hf
  have pp := pow_pos sp r
  unfold D2 at hf
  nlinarith only [hf,pp]

lemma bases (hr : R.card = S.k+(r+1))
    (he : (2*r+2)*(S.ends R).card < (S.link R).card+1) :
    ∃ I : Family, ((S.link R).card+1)^r ≤ D1 r * I.card ∧
    ∀ B ∈ I, B.card = r ∧ B ⊆ R ∧ Disjoint B (S.ends R) ∧
       (B ⊆ S.link R ∨ S.link R ⊆ B) := by
  let L := S.link R
  let P := L \ S.ends R
  have lr : L ⊆ R := filter_subset _ _
  have h : L.card ≤ P.card + (S.ends R).card :=
    (card_le_card (show L ⊆ P ∪ S.ends R by unfold P; grind)).trans (card_union_le _ _)
  change (2*r+2)*(S.ends R).card < L.card+1 at he
  by_cases hrp : r ≤ P.card
  · have le : L.card + 1 ≤ 2*(P.card+2) := by nlinarith
    refine ⟨P.powersetCard r,?_,?_⟩
    · rw [card_powersetCard]
      apply (Nat.pow_le_pow_left le r).trans
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ (bin_lower hrp le_rfl)).trans (by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · intro B hb
      obtain ⟨bp,hb⟩ := mem_powersetCard.mp hb
      exact ⟨hb,(bp.trans sdiff_subset).trans lr,disjoint_left.mpr
        (fun _ hi => (mem_sdiff.mp (bp hi)).2),.inl (bp.trans sdiff_subset)⟩
  · have hz : (S.ends R).card = 0 := by
      by_contra! hn
      nlinarith [Nat.mul_le_mul_left r (show 1 ≤ (S.ends R).card by omega)]
    obtain ⟨B,lb,br,hb⟩ := exists_subsuperset_card_eq lr (show L.card ≤ r by omega) (by omega)
    refine ⟨{B},?_,?_⟩
    · rw [card_singleton,mul_one]
      exact (Nat.pow_le_pow_left (show L.card+1 ≤ r+1 by omega) r).trans (Nat.le_add_left _ _)
    · intro A ha
      rw [mem_singleton.mp ha]
      exact ⟨hb,br,by simp [card_eq_zero.mp hz],.inr lb⟩

theorem rounding (hr : R.card = S.k+(r+1)) (ru : R ⊆ S.U) (r2 : 2 ≤ r)
    (small : D2 r v * ((S.link R).card+1) ≤ R.card) (big : D3 r v ≤ R.card) : False := by
  obtain ⟨I,hi,g⟩ := S.bases hr (S.endpoints hr ru r2 small)
  have h := ext_charge (R := R) (F := S.holes R (r+1)) (I := I) (r := r)
    (b := R.card - (r+(v+1))) (fun B hb => (g B hb).1)
    (fun B hb => by
      obtain ⟨hc,br,clean,hh⟩ := g B hb
      have := S.scarce hr ru hc br clean hh
      omega)
  have ip : 0 < I.card := by
    have := pow_pos (Nat.succ_pos (S.link R).card) r
    by_contra! hz
    rw [show I.card = 0 by omega,mul_zero] at hi
    exact this.not_ge hi
  have up := h.trans (Nat.mul_le_mul_right _ ((S.few hr ru).trans (Nat.mul_le_mul_left _ hi)))
  rw [← mul_assoc, mul_right_comm (D0 r v * D1 r)] at up
  have := Nat.le_of_mul_le_mul_right up ip
  unfold D3 at big
  omega

end Scene
end Panurge
