import TwoCuts

/-! Without extra edges one can use exactly ceil(k/(c-2)) positive
jumps. The geometric realization is the trivalent tree construction. -/
namespace DirectLift

lemma capped (k h : ℤ) (hk : 0 < k) (hh : 0 < h) :
    ∃ u : List ℤ, (u.length:ℤ) = ceilRatio k h ∧ u.sum = k ∧
      ∀ x ∈ u, 0 < x ∧ x ≤ h := by
  let a := ceilRatio k h
  have lower : 0 < a := by
    by_contra! he
    have := (ceilRatio_le k h 0 hh).mp he
    omega
  have upper := (ceilRatio_le k h a hh).mp (le_refl a)
  have short : h*(a-1) < k := by
    by_contra! he
    have hg : a ≤ a-1 := (ceilRatio_le k h (a-1) hh).mpr he
    omega
  let n := (a-1).toNat
  have en : (n:ℤ) = a-1 := Int.toNat_of_nonneg (by omega)
  let r := k - h*(a-1)
  have hr : 0 < r ∧ r ≤ h := by
    unfold r
    rw [mul_sub,mul_one] at short ⊢
    omega
  refine ⟨List.replicate n h ++ [r], ?_, ?_, ?_⟩
  · rw [List.length_append,List.length_replicate,List.length_singleton]
    change _ = a
    omega
  · rw [List.sum_append,List.sum_replicate,List.sum_singleton,nsmul_eq_mul,en,mul_comm]
    unfold r
    omega
  · intro x hx
    rcases List.mem_append.mp hx with p|p
    · rw [(List.mem_replicate.mp p).2]
      exact ⟨hh,le_refl h⟩
    · rwa [List.mem_singleton.mp p]

theorem no_extra (k c : ℤ) (hc : 3 ≤ c) (hr : 3 ≤ k-c) :
    ∃ p : Block k c, (p.jumps.length:ℤ) = ceilRatio k (c-2) ∧ p.extra = 0 := by
  obtain ⟨u,a,b,d⟩ := capped k (c-2) (by omega) (by omega)
  exact ⟨⟨u,0,d,by simpa using b⟩,a,rfl⟩

#print axioms no_extra
end DirectLift
