import Variance

/-! No eigenvectors or real limits are needed for the restart bound. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J K I : Type} [Fintype J] [Fintype K] [Fintype I]
  {p : Point J} {d : ℕ} {b : ℚ}

lemma restart (hp : Valid p) (hd : 0 < d) (hbd : Budget p d)
    (hb : 0 < b) (T : I → Point J) (t : ℕ) {L : Type} [Fintype L] (A : L → Point J) (U : I → Point J)
    (same : ∀ q, Valid q → Refines q p → (∀ k, stat (A k) q = stat (A k) p) →
      ∀ i, stat (U i) (q-p) = stat (T i) (q-p))
    (iso : ∀ q, (∀ k, stat (A k) q = stat (A k) p) → stat (loss p) q = stat (loss p) p)
    (limit : (d : ℚ) * energy U ≤ (t : ℚ) * (t+1) * b^2) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (A k) q = stat (A k) p) ∧
      (∀ i, |stat (T i) q - stat (T i) p| ≤ b) ∧
      Budget q (Fintype.card L + t) := by
  obtain ⟨q,hq,hr,ha,hg,hw⟩ := bands hp A T b hb
  by_cases hl : (tight p q T b).card ≤ t
  · refine ⟨q,hq,hr,ha,hg,?_⟩
    unfold Budget at *
    omega
  let v := q-p
  have he : (d : ℚ) * energy (orthog U v d) + 2*((t : ℚ)*b^2) < (t : ℚ) * (t+1) * b^2 := by
    have ht : (t : ℚ)*b^2 < ∑ i, (stat (U i) v)^2 := by
      refine lt_of_lt_of_le ?_ (tight_lower p q T U b (same q hq hr ha))
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact_mod_cast not_le.mp hl
    exact lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_left ht (by norm_num : (0 : ℚ) < 2)) _) ((decrease U v hd
      (move_variance hp hq hbd (iso q ha))).trans limit)
  cases t with
  | zero =>
    have hn : 0 ≤ energy (orthog U v d) := sum_nonneg fun i _ => normSq_nonneg _
    simp only [Nat.cast_zero,zero_mul] at he
    exact False.elim ((not_lt_of_ge (by positivity)) he)
  | succ t =>
    let A' : Option L → Point J := fun k => Option.elim k v A
    have hs : ∀ r, Valid r → Refines r p → (∀ k, stat (A' k) r = stat (A' k) p) →
        ∀ i, stat (orthog U v d i) (r-p) = stat (T i) (r-p) := by
      intro r h1 h2 h3 i
      have hv : stat v (r-p) = 0 := by
        rw [stat_sub,show stat v r = stat v p from h3 none,sub_self]
      unfold orthog
      rw [stat_proj,hv,mul_zero,sub_zero]
      exact same r h1 h2 (fun k => h3 (some k)) i
    have hl' : (d : ℚ) * energy (orthog U v d) ≤ (t : ℚ) * (t+1) * b^2 := by
      rw [Nat.cast_succ] at he
      linarith
    obtain ⟨r,h1,h2,h3,h4,h5⟩ := restart hp hd hbd hb T t A' (orthog U v d) hs
      (fun w hw => iso w (fun k => hw (some k))) hl'
    refine ⟨r,h1,h2,fun k => h3 (some k),h4,?_⟩
    rw [Fintype.card_option] at h5
    rwa [show Fintype.card L + t.succ = Fintype.card L + 1 + t by omega]
termination_by t

theorem partialRound (hp : Valid p) (hd : 0 < d) (hbd : Budget p d)
    (hb : 0 < b) (T : I → J → Color) (t : ℕ) (A : K → Point J)
    (limit : (d : ℚ)^2 * Fintype.card I ≤ 2*(t : ℚ) * (t+1) * b^2) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (A k) q = stat (A k) p) ∧
      (∀ i, |stat (test (T i)) q - stat (test (T i)) p| ≤ b) ∧
      Budget q (Fintype.card K + 1 + t) := by
  let A' : Option K → Point J := fun k => Option.elim k (loss p) A
  have hl : (d : ℚ) * energy (fun i => centered p (T i)) ≤ (t : ℚ)*(t+1)*b^2 := by
    have hs := sum_le_sum (s := univ) (fun i _ => center_bound hp hbd (T i))
    rw [sum_const,card_univ,nsmul_eq_mul] at hs
    unfold energy
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℚ) d)]
  obtain ⟨q,hq,g,hf,hw,hs⟩ := restart hp hd hbd hb (fun i => test (T i)) t A'
    (fun i => centered p (T i)) (fun q hq hr _ i => center_stat hp hq hr _)
    (fun w h => h none) hl
  rw [Fintype.card_option] at hs
  exact ⟨q,hq,g,fun k => hf (some k), hw,hs⟩

#print axioms partialRound
end
end Ternary
