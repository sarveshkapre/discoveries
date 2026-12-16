import QuotientPower
import PowerSplit
import PowerTail
import PowerTable

namespace CoverPowers

theorem parameters (n : ℕ) (h : 2 ≤ n) : ∃ a : ℝ, Parameters n (exponent n) a := by
  obtain ht|ht := lt_or_ge n 10
  · exact low_cases n h ht
  · exact ⟨_,tail n (by exact_mod_cast ht)⟩

variable {ι : Type} [DecidableEq ι] {V : Finset ι}

theorem pack_at_exponent (hn : 2 ≤ V.card) {w : ι → ℝ}
    (hw : ∀ i ∈ V, 0 ≤ w i ∧ w i < 1) :
    ∃ E, Mix (fun s => s ⊆ V ∧ load w s < 1) E ∧
      ∀ i ∈ V, 1 - (w i)^(exponent V.card) ≤ E (ind i) := by
  generalize he : exponent V.card = p
  have hp : 0 < p := he ▸ exponent_pos (by exact_mod_cast hn)
  obtain ⟨a,h⟩ := parameters V.card hn
  rw [he] at h
  obtain ⟨B,U,R,heq,hd,hr,hr',hb,hu,hs,ht⟩ := h.split hw
  let L := fun i => 1 - (w i)^p
  have lh (i) (hi : i ∈ B ∪ U) : L i ≤ 1 :=
    sub_le_self _ (Real.rpow_nonneg (hw i (heq ▸ hi)).1 _)
  have ll (i) (hi : i ∈ B) : 0 ≤ L i := by
    obtain ⟨hw₀,hw₁⟩ := hw i (heq ▸ Finset.mem_union_left U hi)
    exact sub_nonneg.mpr (Real.rpow_le_one hw₀ hw₁.le hp.le)
  rw [← heq]
  exact pack hd hr hr' (fun i hi => (hw i (heq ▸ Finset.mem_union_right B hi)).1) hb
    (fun i hi => (hw i (heq ▸ Finset.mem_union_left U hi)).2) ll lh hu
    (by simpa only [L, sub_sub_cancel] using hs)
    (by simpa only [L, sub_sub_cancel] using ht)

theorem cross_bound (hn : 2 ≤ V.card) {a b : ι → ℝ} {I T : ℝ}
    (hI : 0 < I) (hT : 0 < T)
    (ha : ∀ i ∈ V, 0 ≤ a i) (hb : ∀ i ∈ V, 0 ≤ b i)
    (h : Cross V a b I T) :
    I^(exponent V.card) * T ≤ ∑ i ∈ V, (a i)^(exponent V.card) * b i := by
  obtain ⟨c,hc⟩ := parameters V.card hn
  apply transfer hI hT hc.pos ha hb h
  apply hc.split
  intro i hi
  unfold short
  split
  · exact ⟨div_nonneg (ha i hi) hI.le,by assumption⟩
  · norm_num

/-- The supports are all two-element sets. -/
theorem pair_example : Cross V (fun _ => 1) (fun _ => 1) 2 ((V.card:ℝ)-1) := by
  intro s hs
  simp only [load,Finset.sum_const,nsmul_eq_mul,mul_one, Finset.card_sdiff_of_subset hs]
  rcases le_or_gt 2 s.card with hh|hh
  · left
    exact_mod_cast hh
  right
  rw [sub_le_iff_le_add]
  exact_mod_cast (show V.card ≤ V.card - s.card + 1 by omega)

theorem optimal (V : Finset ι) (hn : 2 ≤ V.card) {q : ℝ}
    (h : ∀ (a b : ι → ℝ) (I T : ℝ), 0 < I → 0 < T →
      (∀ i ∈ V, 0 ≤ a i) → (∀ i ∈ V, 0 ≤ b i) → Cross V a b I T →
      I^q*T ≤ ∑ i ∈ V, (a i)^q * b i) : q ≤ exponent V.card := by
  have hn' : 2 ≤ (V.card:ℝ) := by exact_mod_cast hn
  have ht : 0 < (V.card:ℝ)-1 := by linarith
  have he := h _ _ _ _ (by norm_num : (0:ℝ)<2) ht
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) pair_example
  simp only [Real.one_rpow, Finset.sum_const,nsmul_eq_mul,mul_one] at he
  rw [← le_div_iff₀ ht, ← two_power hn'] at he
  by_contra! ho
  exact not_lt.mpr he (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ho)

end CoverPowers
#print axioms CoverPowers.pack_at_exponent
#print axioms CoverPowers.cross_bound
#print axioms CoverPowers.optimal
