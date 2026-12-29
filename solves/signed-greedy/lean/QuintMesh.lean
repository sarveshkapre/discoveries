import QuintRatios

/-! Approximate each cutoff in a rising part by a complete pair.
Index and value differ by exactly 2 and 3 per pair. -/
namespace SignedGreedy.Quint
variable {r j x : ℕ} {a : ℕ → ℤ}

private theorem pair_numbers {k t : ℕ}
    (h : right r j+resetEnd r+3*t = carry (coef r) (right r j) (width r j)-1)
    (num : (k:ℤ)=idx r j+500416+1041984*r)
    (idxr : (idx r j:ℤ)+4=rank r j) :
    right r (j+1)-width r (j+1)+1=right r j+resetEnd r+3*t+4 ∧
    rank r (j+1)=k+2*(t:ℤ)+6 := by
  have := width_growth r j
  have b := carry_facts (r:=r) (G:=width r j) (by omega) (right r j)
  obtain ⟨_,_,_,_,eq,xx⟩ := b
  rw [right,width,rank,width]
  unfold more
  unfold resetEnd at *
  unfold coef resetHole at eq
  unfold coef at h xx
  omega

private theorem compare {k m i : ℕ}
    (s : (k:ℤ)=idx r j+500416+1041984*r)
    (idxr : (idx r j:ℤ)+4=rank r j)
    (pr : right r (j+1)-width r (j+1)+1=right r j+resetEnd r+3*m+4)
    (pc : rank r (j+1)=k+2*(m:ℤ)+6)
    (le : i≤m) :
    let y : ℤ := right r j+resetEnd r+3*i+1
    let c : ℤ := k+2*(i:ℤ)+4
    low r j-4*resetEnd r ≤ 7*c-4*y ∧
    high r (j+1)-denom r ≤ numer r*y-denom r*c := by
  dsimp only
  have lower := (errors r j).1
  have top := (errors r (j+1)).2
  rw [pc,pr] at top
  constructor
  · omega
  · rw [← top]
    have l : (i:ℤ) ≤ m := by omega
    unfold numer denom
    linarith only [l]

theorem mesh (g : Greedy (rule (coef r)) a) (lo : bottom r j ≤ x) (hi : x ≤ crest r j) :
    ∃ t : ℕ, (x:ℤ) ≤ t+resetEnd r ∧ (t:ℤ) ≤ x+resetEnd r ∧
      low r j-4*resetEnd r ≤ 7*(countTo a t:ℤ)-4*t ∧
      high r (j+1)-denom r ≤ numer r*t-denom r*(countTo a t:ℤ) := by
  obtain ⟨l,idxr⟩ := indexed g j
  obtain ⟨k,s,p,_⟩ := l.reset g
  obtain ⟨b,e,_,phase,_,_⟩ := carry_facts l.big (right r j)
  obtain ⟨m,h,_,_⟩ := p.toEnd g l.good (by omega) phase
  obtain ⟨pr,pc⟩ := pair_numbers h s idxr
  unfold bottom at lo
  unfold crest at hi
  rw [pr] at hi
  let i := min m (((x:ℤ)-right r j-resetEnd r-1)/3).toNat
  have le : i ≤ m := min_le_left _ _
  have w := (p.many g l.good i (by omega) phase).1
  unfold Pair at w
  have eq := w.h3
  have t := compare s idxr pr pc le
  have size := sizes r
  have nonneg := (large r j).2
  have := sizeG r
  have := width_growth r j
  have actual : ((a (k+2*i+3)).toNat:ℤ)=right r j+resetEnd r+3*i+1 := by omega
  refine ⟨(a (k+2*i+3)).toNat,?_,?_,?_⟩
  · unfold i at *;omega
  · unfold i at *;omega
  · rw [atTerm g,actual]
    rw [show ((k+2*i+3+1:ℕ):ℤ)=k+2*(i:ℤ)+4 by omega]
    exact t

end SignedGreedy.Quint
