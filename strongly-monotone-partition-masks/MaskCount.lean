module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/strongly-monotone-partition-masks/MaskCount.lean

public import BinaryMasks

@[expose] public section

namespace KurkovA092920

open scoped BigOperators

def StrongPartitions (N : ℕ) := {f : Fin N → Fin N // RootForm f ∧ Strong f}

noncomputable instance (N : ℕ) : Fintype (StrongPartitions N) := by
  classical
  unfold StrongPartitions
  infer_instance

noncomputable def count (N : ℕ) : ℕ := Fintype.card (StrongPartitions N)

def encode : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0,_ => 0
  | n+1,f => 2*encode (fun j : Fin n => f j.succ) + (f 0).toNat

theorem encode_bound {n : ℕ} (bits : Fin n → Bool) : encode bits < 2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have hb := ih (fun j : Fin n => bits j.succ)
    have hu : (bits 0).toNat ≤ 1 := by cases bits 0 <;> decide
    rw [encode,pow_succ]
    omega

theorem encode_bits {n : ℕ} (bits : Fin n → Bool) (i : Fin n) :
    (encode bits).testBit i.val = bits i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (2*encode (fun j : Fin n => bits j.succ) + (bits 0).toNat).testBit 0 = bits 0
      cases bits 0 <;> simp [Nat.testBit_zero]
    · change (2*encode (fun j : Fin n => bits j.succ) + (bits 0).toNat).testBit (j.val+1) =
        bits j.succ
      rw [Nat.testBit_add_one]
      have h : (2*encode (fun j : Fin n => bits j.succ) + (bits 0).toNat)/2 =
          encode (fun j : Fin n => bits j.succ) := by
        cases bits 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
      rw [h,ih (fun j : Fin n => bits j.succ) j]

def bitPosition (n : ℕ) (i : Fin n) : Fin (n+1) := ⟨n-i.val, by omega⟩

def encodeRoots (n : ℕ) (f : Fin (n+1) → Fin (n+1)) : Fin (2^n) :=
  ⟨encode (fun i : Fin n => decide (f (bitPosition n i) = bitPosition n i)), encode_bound _⟩

theorem position_bit_eq {n : ℕ} (i : Fin n) :
    n+1-1-(bitPosition n i).val = i.val := by simp [bitPosition]; omega

theorem encodeRoots_correct {n : ℕ} (f : Fin (n+1) → Fin (n+1)) (hf : RootForm f) (i : Fin (n+1)) :
    f i = i ↔ Mask (n+1) (encodeRoots n f).val i := by
  by_cases h0 : i.val=0
  · have hle : (f i).val ≤ i.val := hf.1 i
    have hroot : f i=i := Fin.ext (by omega)
    simp [Mask,h0,hroot]
  have hi : n-i.val<n := by omega
  let k : Fin n := ⟨n-i.val,hi⟩
  have hk : bitPosition n k = i := by
    apply Fin.ext
    change n-(n-i.val) = i.val
    omega
  have hbin : (encodeRoots n f).val.testBit k.val =
      decide (f (bitPosition n k) = bitPosition n k) := encode_bits _ _
  rw [hk] at hbin
  change f i=i ↔ i.val=0 ∨ (encodeRoots n f).val.testBit (n-i.val)=true
  have hk' : k.val=n-i.val := rfl
  rw [← hk',hbin,decide_eq_true_eq,or_iff_right h0]

theorem encodeRoots_unique {n : ℕ} (f : Fin (n+1) → Fin (n+1)) (k : Fin (2^n))
    (hm : ∀ i, f i = i ↔ Mask (n+1) k.val i) : encodeRoots n f = k := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b<n
  · let i : Fin n := ⟨b,hb⟩
    have hB : (encodeRoots n f).val.testBit b =
        decide (f (bitPosition n i) = bitPosition n i) := encode_bits _ i
    rw [hB]
    have hp : (bitPosition n i).val≠0 := by change n-b≠0; omega
    have hm' : (f (bitPosition n i) = bitPosition n i) ↔ k.val.testBit b = true := by
      have hbit := hm (bitPosition n i)
      unfold Mask at hbit
      rw [or_iff_right hp,position_bit_eq] at hbit
      exact hbit
    cases h : k.val.testBit b <;> simp_all
  · have hb' : n≤b := by omega
    have hpow : 2^n≤2^b := Nat.pow_le_pow_right (by decide) hb'
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeRoots n f).isLt hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le k.isLt hpow)]

abbrev MaskIndex (n : ℕ) :=
  Σ k : Fin (2^n), Partition (Mask (n+1) k.val)

def forgetMask {n : ℕ} (data : MaskIndex n) : StrongPartitions (n+1) :=
  ⟨data.2.1, data.2.2.1, data.2.2.2.1⟩

theorem forgetMask_bijective (n : ℕ) : Function.Bijective (forgetMask (n:=n)) := by
  constructor
  · rintro ⟨k,f⟩ ⟨l,g⟩ he
    have hfg : f.1=g.1 := congrArg Subtype.val he
    have hk := encodeRoots_unique f.1 k f.2.2.2
    have hl := encodeRoots_unique g.1 l g.2.2.2
    rw [hfg] at hk
    have hkl := hk.symm.trans hl
    subst l
    have h : f=g := Subtype.ext hfg
    subst g
    rfl
  · intro f
    exact ⟨⟨encodeRoots n f.1,f.1,f.2.1,f.2.2,encodeRoots_correct f.1 f.2.1⟩,rfl⟩

noncomputable def forgetEquiv (n : ℕ) : MaskIndex n ≃ StrongPartitions (n+1) :=
  Equiv.ofBijective forgetMask (forgetMask_bijective n)

theorem count_sum_aux (n : ℕ) : count (n+1) = ∑ k ∈ Finset.range (2^n), aux k := by
  unfold count
  rw [← Fintype.card_congr (forgetEquiv n),Fintype.card_sigma]
  calc
    _ = ∑ k : Fin (2^n), aux k.val := by
      apply Finset.sum_congr rfl
      intro k _
      exact binCount_eq_aux (Nat.succ_pos _) k.isLt
    _ = _ := Fin.sum_univ_eq_sum_range _ _

theorem count_zero : count 0=1 := by
  have hu : Unique (StrongPartitions 0) := by
    refine { default := ⟨Fin.elim0,⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i⟩, uniq := ?_ }
    intro f
    exact Subtype.ext (funext (fun i => Fin.elim0 i))
  exact Fintype.card_unique

def KurkovAuxiliary (b : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧ ∀ t u : ℕ, b (2^t*(2*u+1)) =
    ∑ j ∈ Finset.range ((t-1)+1), (t-1).choose j * b (2^j*u)

theorem aux_unique (b : ℕ → ℕ) (hb : KurkovAuxiliary b) : b=aux := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k=0
    · subst k
      exact hb.1.trans aux_zero.symm
    obtain ⟨t,m,⟨u,hu⟩,hk⟩ := Nat.exists_eq_two_pow_mul_odd h
    rw [hu] at hk
    subst k
    rw [hb.2,aux_recurrence]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih _ (small_term_lt t u j hj)]

/-- The unique source auxiliary recurrence exists and sums to the exact
cardinality of strongly monotone partitions. -/
theorem a092920 : count 0=1 ∧
    (∃! b : ℕ → ℕ, KurkovAuxiliary b) ∧
    ∀ b : ℕ → ℕ, KurkovAuxiliary b → ∀ n : ℕ,
      count (n+1) = ∑ k ∈ Finset.range (2^n), b k := by
  refine ⟨count_zero,⟨aux,⟨aux_zero,aux_recurrence⟩,aux_unique⟩,?_⟩
  intro b hb n
  rw [aux_unique b hb, count_sum_aux]

end KurkovA092920

#print axioms KurkovA092920.a092920
