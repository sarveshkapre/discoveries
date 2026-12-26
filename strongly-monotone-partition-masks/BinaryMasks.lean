module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/strongly-monotone-partition-masks/BinaryMasks.lean

public import PartitionSplit

@[expose] public section

namespace KurkovA092920

open scoped BigOperators

def Mask (N k : ℕ) (i : Fin N) : Prop :=
  i.val = 0 ∨ k.testBit (N-1-i.val) = true

noncomputable def binCount (N k : ℕ) : ℕ := Fintype.card (Partition (Mask N k))

theorem testBit_oddshift (t u i : ℕ) :
    (2^t*(2*u+1)).testBit i =
      if i<t then false else if i=t then true else u.testBit (i-t-1) := by
  rw [Nat.testBit_two_pow_mul]
  by_cases hi : i<t
  · have hti : Not (t ≤ i) := not_le.mpr hi
    simp [hi, hti]
  by_cases he : i=t
  · subst i
    simp [Nat.testBit_zero]
  · have hti : t ≤ i := by omega
    simp only [hi, he, ite_false, hti, decide_true, Bool.true_and]
    rw [show i-t=(i-t-1)+1 by omega, Nat.testBit_add_one, show (2*u+1)/2=u by omega]
    simp

theorem padded_mask {p : ℕ} (hp : 0<p) (u j : ℕ) :
    Padded (Mask p u) j = Mask (p+j) (2^j*u) := by
  funext i
  apply propext
  by_cases hi : i.val<p
  · simp only [Mask,Padded]
    have h : j ≤ p+j-1-i.val := by omega
    simp only [Nat.testBit_two_pow_mul, h, decide_true, Bool.true_and]
    have he : p+j-1-i.val-j=p-1-i.val := by omega
    simp [hi, he]
  · have hj : p+j-1-i.val<j := by omega
    have hn : i.val≠0 := by omega
    simp [Mask,Padded,hi,hn,Nat.testBit_two_pow_mul,show ¬j≤p+j-1-i.val by omega]

theorem extended_mask {p : ℕ} (hp : 0<p) (u t : ℕ) :
    Extended (Mask p u) t = Mask (p+1+t) (2^t*(2*u+1)) := by
  funext i
  apply propext
  change ((∃ _ : i.val < p, i.val = 0 ∨ u.testBit (p-1-i.val) = true) ∨ i.val = p) ↔
    i.val = 0 ∨ (2^t*(2*u+1)).testBit (p+1+t-1-i.val)=true
  rw [testBit_oddshift, show p+1+t-1=p+t by omega]
  by_cases hi : i.val<p
  · have hnt : ¬(p+t-i.val<t) := by omega
    have hne : p+t-i.val≠t := by omega
    have he : p+t-i.val-t-1 = p-1-i.val := by omega
    simp [hi, hnt, hne, he, show i.val≠p by omega]
  by_cases he : i.val=p
  · simp [he]
  · have hl : p+t-i.val<t := by omega
    have hn : i.val≠0 := by omega
    simp [hi,he,hl,hn]

theorem binCount_zero {N : ℕ} (hN : 0<N) : binCount N 0 = 1 := by
  let z : Fin N := ⟨0,hN⟩
  let f : Fin N → Fin N := fun _ => z
  have hf : RootForm f := ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  have hs : Strong f := by
    intro i r hi hr
    change z = r at hr
    exact (ne_of_lt hi hr).elim
  have hm (i : Fin N) : f i = i ↔ Mask N 0 i := by
    simp only [Mask,Nat.zero_testBit,Bool.false_eq_true,or_false]
    exact ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
  have hu : Unique (Partition (Mask N 0)) := by
    refine { default := ⟨f,hf,hs,hm⟩, uniq := ?_ }
    intro g
    apply Subtype.ext
    funext i
    have hroot := (g.2.2.2 (g.1 i)).1 (g.2.1.2 i)
    apply Fin.ext
    simpa [Mask,f,z] using hroot
  exact Fintype.card_unique

theorem split_bounds {N t u : ℕ} (hb : 2^t*(2*u+1)<2^(N-1)) :
    0 < N-t-1 ∧ u < 2^((N-t-1)-1) := by
  have hst : t < N-1 := by
    by_contra! hn
    have hpow : 2^(N-1) ≤ 2^t := Nat.pow_le_pow_right (by decide) hn
    have hsuch : 2^t ≤ 2^t*(2*u+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  let p := N-t-1
  have hp : 0 < p := by dsimp [p]; omega
  have hNt : N-1=t+p := by dsimp [p]; omega
  rw [hNt,Nat.pow_add] at hb
  have h' : 2*u+1<2^p := Nat.lt_of_mul_lt_mul_left hb
  rw [show p=(p-1)+1 by omega, pow_succ] at h'
  refine ⟨hp, ?_⟩
  change u < 2^(p-1)
  omega

theorem binCount_reduce (N t u : ℕ) (hb : 2^t*(2*u+1)<2^(N-1)) :
    binCount N (2^t*(2*u+1)) =
      ∑ j ∈ Finset.range ((t-1)+1), (t-1).choose j * binCount (N-t-1+j) (2^j*u) := by
  have h := (split_bounds hb).1
  let p := N-t-1
  have hN : N=p+1+t := by dsimp [p]; omega
  calc
    _ = binCount (p+1+t) (2^t*(2*u+1)) := congrArg (fun n => binCount n (2^t*(2*u+1))) hN
    _ = _ := by
      unfold binCount
      rw [← extended_mask h, card_partition_split]
      simp [padded_mask h]

theorem small_term_lt (t u j : ℕ) (hj : j ∈ Finset.range ((t-1)+1)) :
    2^j*u < 2^t*(2*u+1) := by
  have hle : j≤t := by have := Finset.mem_range.mp hj; omega
  have hpow : 2^j ≤ 2^t := Nat.pow_le_pow_right (by decide) hle
  exact lt_of_le_of_lt (Nat.mul_le_mul_right u hpow)
    (Nat.mul_lt_mul_of_pos_left (show u<2*u+1 by omega) (Nat.two_pow_pos t))

theorem small_term_bound {N t u j : ℕ} (hb : 2^t*(2*u+1)<2^(N-1)) :
    2^j*u < 2^(N-t-1+j-1) := by
  obtain ⟨hp,hu⟩ := split_bounds hb
  rw [show N-t-1+j-1 = j+(N-t-1-1) by omega,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left hu (Nat.two_pow_pos j)

theorem binCount_independent (k : ℕ) :
    ∀ N N', 0<N → 0<N' → k<2^(N-1) → k<2^(N'-1) →
      binCount N k = binCount N' k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro N N' hN hN' hB hB'
    by_cases hk : k=0
    · subst k
      rw [binCount_zero hN,binCount_zero hN']
    obtain ⟨t,m,⟨u,hu⟩,hk'⟩ := Nat.exists_eq_two_pow_mul_odd hk
    rw [hu] at hk'
    subst k
    rw [binCount_reduce N t u hB,binCount_reduce N' t u hB']
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih _ (small_term_lt t u j hj) _ _
      (by have := (split_bounds hB).1; omega)
      (by have := (split_bounds hB').1; omega)
      (small_term_bound hB) (small_term_bound hB')]

noncomputable def aux (k : ℕ) : ℕ := binCount (k+1) k

theorem binCount_eq_aux {N k : ℕ} (hN : 0<N) (hk : k<2^(N-1)) :
    binCount N k = aux k := by
  exact binCount_independent k N (k+1) hN (Nat.succ_pos _) hk (by simpa using (Nat.lt_two_pow_self (n:=k)))

theorem aux_zero : aux 0=1 := binCount_zero (by decide)

theorem aux_recurrence (t u : ℕ) :
    aux (2^t*(2*u+1)) =
      ∑ j ∈ Finset.range ((t-1)+1), (t-1).choose j * aux (2^j*u) := by
  let k := 2^t*(2*u+1)
  have hb : 2^t*(2*u+1) < 2^(k+1-1) := by simpa using (Nat.lt_two_pow_self (n:=k))
  change binCount (k+1) (2^t*(2*u+1)) = _
  rw [binCount_reduce _ _ _ hb]
  apply Finset.sum_congr rfl
  intro j _
  rw [binCount_eq_aux (by have := (split_bounds hb).1; omega) (small_term_bound hb)]

end KurkovA092920

#print axioms KurkovA092920.binCount_eq_aux
#print axioms KurkovA092920.aux_recurrence
