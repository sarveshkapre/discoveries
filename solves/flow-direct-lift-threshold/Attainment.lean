import TwoCuts

/-! Sharpness at the level of the two obstructing cuts. Turning this
certificate into a graph, and deriving cuts from a circulation theorem,
are separate arguments in the paper. -/
namespace DirectLift

def CutData (k c t s len : ℤ) : Prop :=
  ∃ h l : ℤ, h + l = len ∧ Nonempty (Failure k c t s h) ∧
    Nonempty (Failure k (k-c) t s l)

theorem fill (k c t s : ℤ) (hs : 0 ≤ s) (hc : 3 ≤ c) (hr : 3 ≤ k-c) :
    Nonempty (Failure k c t s (2 * count k c t s)) := by
  obtain ⟨a,b,v,w⟩ := size_conditions k c t s hs hc hr
  let n := (count k c t s).toNat
  let m := (exits k c t s).toNat
  have en : (n:ℤ) = count k c t s := Int.toNat_of_nonneg (by omega)
  have em : (m:ℤ) = exits k c t s := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨List.replicate n (k-c+1), List.replicate n (k-1), [], [], [],
    List.replicate m (k-1), ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro r h
    have := (List.mem_replicate.mp h).2
    omega
  · intro r h
    have := (List.mem_replicate.mp h).2
    omega
  · simp
  · simp
  · simp
  · intro r h
    have := (List.mem_replicate.mp h).2
    omega
  · simp
  · simp only [List.length_replicate, List.length_nil]
    omega
  · simp only [List.length_replicate, List.length_nil]
    omega
  · simp only [fee, List.map_replicate, List.map_nil, List.sum_nil,
      List.sum_replicate, nsmul_eq_mul, en, em]
    linarith only [w]
  · simp only [List.length_replicate, en]
    omega

theorem least_cut_length (k c t s : ℤ) (hs : 0 ≤ s) (hc : 3 ≤ c) (hr : 3 ≤ k-c) :
    CutData k c t s (threshold k c t s) ∧
      ∀ n, CutData k c t s n → threshold k c t s ≤ n := by
  refine ⟨⟨_,_,rfl,fill k c t s hs hc hr,fill k (k-c) t s hs hr (by omega)⟩, ?_⟩
  rintro n ⟨h,l,rfl,⟨p⟩,⟨q⟩⟩
  exact threshold_le k c t s h l hc hr p q

theorem paired_blocks (k c t s : ℤ) (hs : 0 ≤ s) (hc : 3 ≤ c) (hr : 3 ≤ k-c) :
    ∃ p : Block k c, ∃ q : Block k (k-c),
      2*(p.jumps.length:ℤ) + 2*q.jumps.length = threshold k c t s ∧
      s ≤ p.extra ∧ s ≤ q.extra ∧
      t ≤ 2*(p.jumps.length:ℤ) + p.extra ∧ t ≤ 2*(q.jumps.length:ℤ) + q.extra ∧
      ∀ d : ℤ, (∃ j : ℤ, d = c + j*k) → ¬ (Balances p d (k-c+1) ∧ Balances q d 1) := by
  obtain ⟨p,h,u,v⟩ := saturated k c t s hs hc hr
  obtain ⟨q,l,u',v'⟩ := saturated k (k-c) t s hs hr (by omega)
  exact ⟨p,q,by rw [h,l,threshold],u,u',v,v',fun d => no_direct k c d hc hr p q⟩

#print axioms least_cut_length
#print axioms paired_blocks
end DirectLift
