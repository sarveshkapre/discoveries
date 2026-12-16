import SharpTransfer

namespace CoverPowers

/-- A zero leaf pads the arity and contributes zero to every quantity.
Each actual leaf has all three values equal to one. -/
inductive Tree (k : ℕ) : ℝ → ℝ → ℝ → Prop
  | zero : Tree k 0 0 0
  | unit : Tree k 1 1 1
  | join {I T : ℝ} (a b N : Fin k → ℝ) (hI : 0 < I) (hT : 0 < T)
      (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
      (crossing : Cross Finset.univ a b I T)
      (children : ∀ i, Tree k (a i) (b i) (N i)) : Tree k I T (∑ i, N i)

theorem tree_bounds {k : ℕ} (hk : 2 ≤ k) {I T n : ℝ} (h : Tree k I T n) :
    I^(exponent k)*T ≤ n ∧ T^(exponent k)*I ≤ n := by
  induction h with
  | zero => simp
  | unit => simp
  | join a b N hI hT ha hb hcross _ ih =>
    have hsize : 2 ≤ (Finset.univ : Finset (Fin k)).card := by simpa using hk
    have h₁ := cross_bound hsize hI hT (fun i _ => ha i) (fun i _ => hb i) hcross
    have h₂ := cross_bound hsize hT hI (fun i _ => hb i) (fun i _ => ha i) hcross.flip
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    exact ⟨h₁.trans (Finset.sum_le_sum fun i _ => (ih i).1),
           h₂.trans (Finset.sum_le_sum fun i _ => (ih i).2)⟩

variable {ι : Type} [DecidableEq ι] {V : Finset ι}

/-- Weights one half force every admissible set to have size at most one. -/
theorem packing_optimal (hn : 2 ≤ V.card) {q : ℝ} {E : (Finset ι → ℝ) → ℝ}
    (e : Mix (fun s => s ⊆ V ∧ load (fun _ => (1:ℝ)/2) s < 1) E)
    (hm : ∀ i ∈ V, 1-(1/2:ℝ)^q ≤ E (ind i)) :
    q ≤ exponent V.card := by
  have he : E (fun s => ∑ i ∈ V, ind i s) ≤ E (fun _ => 1) := by
    apply e.mono
    rintro s ⟨hs,hlt⟩
    have hh : load (fun _ => 1) s = ∑ i ∈ V, ind i s := by
      simpa only [one_mul] using weighted (fun _ => 1) hs
    rw [← hh]
    simp only [load,Finset.sum_const,nsmul_eq_mul,mul_one] at hlt ⊢
    have ht : s.card < 2 := by exact_mod_cast (show (s.card:ℝ)<2 by linarith)
    exact_mod_cast (show s.card ≤ 1 by omega)
  rw [e.sum V ind, e.const] at he
  have hu := (Finset.sum_le_sum hm).trans he
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  have hh : (2:ℝ) ≤ V.card := by exact_mod_cast hn
  by_contra! hq
  have hw := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ)<1/2) (by norm_num) hq
  linarith only [mul_lt_mul_of_pos_left hw (show (0:ℝ)<V.card by linarith),half_power hh,hu]

end CoverPowers
#print axioms CoverPowers.tree_bounds
#print axioms CoverPowers.packing_optimal
