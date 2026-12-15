import Bins
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


open Finset
variable {n : ℕ}

lemma distinct_count (hn : 4 ≤ n) :
    SDP.count (Fin n) = (n:ℝ) * (n-1) * (n-2) * (n-3) := by
  rw [SDP.factor,Fintype.card_fin]
  have h (i j : Fin n) : (∑ k, if SDP.Good (i,j,k) then (1:ℝ) else 0) =
      if i = j then 0 else (n:ℝ) - 2 := by
    by_cases he : i = j
    · simp [SDP.Good, he]
    have hs : (univ.filter fun k => SDP.Good (i,j,k)) = (Finset.univ \ {i,j} : Finset (Fin n)) := by
      ext k
      simp [SDP.Good,he,ne_comm]
    rw [if_neg he, sum_boole, hs, card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,card_pair he, Nat.cast_sub (show 2 ≤ n by omega)]
    norm_num
  have hj (i : Fin n) : (∑ j : Fin n, if i = j then 0 else (n:ℝ)-2) =
      ((n:ℝ) - 1) * (n-2) := by
    have e (j : Fin n) : (if i = j then 0 else (n:ℝ)-2) =
        (n:ℝ)-2 - (if i=j then (n:ℝ)-2 else 0) := by split <;> ring
    simp [e,sum_sub_distrib]
    ring
  simp only [SDP.triples,h,hj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def cut (f : Coloring n) (p : SDP.Quad (Fin n)) : ℝ :=
  if f (SDP.A p) ≠ f (SDP.D p) then 1 else 0

def binaryScore (f : Coloring n) : ℝ := SDP.tot (cut f) / SDP.count (Fin n)

lemma undirected (f : Coloring n) : ∑ p, cut f p = 2 * ∑ p, event f p := by
  have h (p : SDP.Quad (Fin n)) :
      cut f p = 2 * event f p - v (f (SDP.A p)) + v (f (SDP.D p)) := by
    unfold cut event
    cases f (SDP.A p) <;> cases f (SDP.D p) <;> norm_num [oneZero,v]
  have he : (∑ p : SDP.Quad (Fin n), v (f (SDP.A p))) =
      ∑ p : SDP.Quad (Fin n), v (f (SDP.D p)) := by
    let e : SDP.Quad (Fin n) ≃ SDP.Quad (Fin n) :=
      ⟨fun p => (p.2.2.2,p.1,p.2.1,p.2.2.1),fun p => (p.2.1,p.2.2.1,p.2.2.2,p.1),
        fun _ => rfl,fun _ => rfl⟩
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,he,sub_add_cancel]

lemma score_le (hn : 4 ≤ n) (f : Coloring n) : binaryScore f ≤ 1 := by
  have hc := SDP.count_pos (α:=Fin n) (by simpa using hn)
  rw [binaryScore,div_le_iff₀ hc,one_mul]
  apply SDP.tot_le
  intro p _
  unfold cut
  split <;> norm_num

lemma extension (hn : 4 ≤ n) (f : Coloring n) :
    binaryScore f * SDP.count (Fin n) ≤ 2 * prob (lift (show 0 < n by omega) f) * (n:ℝ)^4 := by
  have hc := SDP.count_pos (α:=Fin n) (by simpa using hn)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [binaryScore,div_mul_cancel₀ _ hc.ne',transfer, mul_assoc,
    div_mul_cancel₀ _ (pow_pos hn' 4).ne',← undirected]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · unfold cut; split <;> norm_num

end
end NestedCut.Four.Rect
