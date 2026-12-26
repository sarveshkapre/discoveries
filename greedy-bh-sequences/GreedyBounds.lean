module

public import GreedyPrefix

@[expose] public section

open scoped BigOperators
open A369818

namespace GreedyQuasipolynomial

def Admissible (h : ℕ) (T : Finset ℕ) (x : ℕ) : Prop :=
  0 < x ∧ (∀ y ∈ T, y < x) ∧ IsBn h (insert 0 (insert x T))

noncomputable def next (h : ℕ) (T : Finset ℕ) : ℕ :=
  sInf {x : ℕ | Admissible h T x}

noncomputable def positivePrefix (h : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => insert (next h (positivePrefix h k)) (positivePrefix h k)

/-- The kth greedy term, with g(h,0)=0. -/
noncomputable def g (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => next h (positivePrefix h k)

private theorem next_spec {h : ℕ} (hh : 1 ≤ h) {T : Finset ℕ}
    (h0 : 0 ∉ T) (hBn : IsBn h (insert 0 T)) :
    Admissible h T (next h T) ∧ next h T ≤ h*(T.sup id)+1 := by
  let M := T.sup id
  let x := h*M+1
  have hM (y : ℕ) (hy : y ∈ T) : y ≤ M := Finset.le_sup (f := id) hy
  have hm : M ≤ h*M := by simpa using Nat.mul_le_mul_right M hh
  have hxT : ∀ y ∈ T, y < x := fun y hy => (hM y hy).trans_lt (by dsimp [x]; omega)
  have hx0 : 0 < x := by dsimp [x]; omega
  have hbad : x ∉ T := fun hx => (lt_irrefl x) (hxT _ hx)
  have hvalid := (extension_iff_no_collision h0 hbad hx0.ne' hBn).mpr (by
    intro s z hs hp _ heq
    have hval : ∑ y ∈ T, z y*(y:ℤ) ≤ (h:ℤ)*(M:ℤ) := by
      calc
        _ ≤ ∑ y ∈ T, max (z y) 0*(M:ℤ) := by
          apply Finset.sum_le_sum
          intro y hy
          exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hM y hy) (le_max_right _ _))
        _ = (∑ y ∈ T, max (z y) 0)*(M:ℤ) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
    have hmin : (x:ℤ) ≤ s*(x:ℤ) := by
      simpa using mul_le_mul_of_nonneg_right hs (by positivity : (0:ℤ) ≤ (x:ℤ))
    have he : (x:ℤ) = (h:ℤ)*(M:ℤ)+1 := rfl
    omega)
  have hx : x ∈ {y : ℕ | Admissible h T y} := ⟨hx0,hxT,hvalid⟩
  exact ⟨Nat.sInf_mem ⟨x,hx⟩,Nat.sInf_le hx⟩

theorem prefix_wellformed {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    0 ∉ positivePrefix h k ∧ IsBn h (insert 0 (positivePrefix h k)) := by
  induction k with
  | zero =>
    refine ⟨by simp [positivePrefix], ?_⟩
    exact (multiset_iff_signed h ∅ (by simp)).mpr (by simp)
  | succ k ih =>
    have hn := (next_spec hh ih.1 ih.2).1
    exact ⟨by simp [positivePrefix,Ne.symm hn.1.ne',ih.1],hn.2.2⟩

theorem g_succ_admissible {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    Admissible h (positivePrefix h k) (g h (k+1)) :=
  (next_spec hh (prefix_wellformed hh k).1 (prefix_wellformed hh k).2).1

theorem prefix_as_image (h k : ℕ) :
    positivePrefix h k = (Finset.range k).image (fun i => g h (i+1)) := by
  classical
  induction k with
  | zero => simp [positivePrefix]
  | succ k ih => rw [positivePrefix, Finset.range_add_one, Finset.image_insert, ← ih]; rfl

theorem g_strictMono {h : ℕ} (hh : 1 ≤ h) : StrictMono (g h) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => exact (g_succ_admissible hh 0).1
  | succ k =>
    apply (g_succ_admissible hh (k+1)).2.1
    rw [prefix_as_image]
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩

theorem prefix_sup {h : ℕ} (hh : 1 ≤ h) (k : ℕ) : (positivePrefix h k).sup id = g h k := by
  cases k with
  | zero => simp [positivePrefix,g]
  | succ k =>
    apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      rw [prefix_as_image] at hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (g_strictMono hh).monotone (by have := Finset.mem_range.mp hi; omega)
    · apply Finset.le_sup (f := id)
      rw [prefix_as_image]
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩

theorem g_succ_le {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    g h (k+1) ≤ h*g h k+1 := by
  have ht := prefix_wellformed hh k
  simpa only [g, prefix_sup hh] using (next_spec hh ht.1 ht.2).2

theorem g_one {h : ℕ} (hh : 1 ≤ h) : g h 1 = 1 := by
  apply le_antisymm
  · simpa [g] using g_succ_le hh 0
  · exact (g_succ_admissible hh 0).1

theorem g_upper {h : ℕ} (hh : 1 ≤ h) (k : ℕ) : g h (k+1) ≤ (h+1)^k := by
  induction k with
  | zero => simp [g_one hh]
  | succ k ih =>
    calc
      _ ≤ h*g h (k+1)+1 := g_succ_le hh (k+1)
      _ ≤ h*(h+1)^k+(h+1)^k := by
        exact Nat.add_le_add (Nat.mul_le_mul_left h ih) (Nat.one_le_pow _ _ (by omega))
      _ = _ := by ring


private theorem admissibleSet_from_list {h : ℕ} {L : List ℕ} {T : Finset ℕ}
    (hL : L.toFinset = insert 0 T) :
    {x : ℕ | (∀ y ∈ L, y < x) ∧ IsBn h (insert x L.toFinset)} =
      {x : ℕ | Admissible h T x} := by
  ext x
  have hs : (∀ y ∈ L, y < x) ↔ (∀ y ∈ L.toFinset, y < x) := by simp
  simp only [Set.mem_ofPred_eq,hs,hL,Finset.mem_insert,forall_eq_or_imp,Admissible]
  rw [Finset.insert_comm x 0]
  tauto

private theorem greedy_one_zero (h : ℕ) : A369818.greedy h 1 = [0] := by
  apply A369818.greedy_step (k := 0) (L := []) rfl (by simp)
  · simpa using (multiset_iff_signed h ∅ (by simp)).mpr (by simp)
  · omega

theorem greedy_prefix_eq {h : ℕ} (k : ℕ) :
    (A369818.greedy h (k+1)).toFinset = insert 0 (positivePrefix h k) := by
  classical
  induction k with
  | zero => simp [greedy_one_zero, positivePrefix]
  | succ k ih =>
    rw [A369818.greedy]
    let L := A369818.greedy h (k+1)
    have hL : L.toFinset = insert 0 (positivePrefix h k) := ih
    have hset := admissibleSet_from_list (h := h) hL
    change (L ++ [sInf {x : ℕ | (∀ y ∈ L, y < x) ∧ IsBn h (insert x L.toFinset)}]).toFinset =
      insert 0 (positivePrefix h (k+1))
    rw [hset,List.toFinset_append,hL]
    simp [next,positivePrefix]

/-- The general recursion agrees with the sixth-term file's exact greedy list at every index. -/
theorem greedy_getLastD_eq (h k : ℕ) :
    (A369818.greedy h (k+1)).getLastD 0 = g h k := by
  cases k with
  | zero => simp [greedy_one_zero,g]
  | succ k =>
    let L := A369818.greedy h (k+1)
    have hL : L.toFinset = insert 0 (positivePrefix h k) := greedy_prefix_eq k
    rw [A369818.greedy]
    change (L ++ [sInf {x : ℕ | (∀ y ∈ L, y < x) ∧ IsBn h (insert x L.toFinset)}]).getLastD 0 =
      next h (positivePrefix h k)
    rw [admissibleSet_from_list hL]
    simp [next]

theorem positivePrefix_fin_image (h k : ℕ) :
    positivePrefix h k = Finset.univ.image (fun i : Fin k => g h (i.val+1)) := by
  classical
  ext x
  rw [prefix_as_image]
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,rfl⟩

/-- Bounded choices of multiplicities give an injective packing into the sum interval. -/
theorem packing_bound {h k : ℕ} (hh : 1 ≤ h) (hk : 0 < k) :
    (h/k+1)^k ≤ h*g h k+1 := by
  classical
  let W (i : Fin k) := g h (i.val+1)
  have hW : Function.Injective W := by
    intro i j heq
    have h := (g_strictMono hh).injective heq
    exact Fin.ext (Nat.succ.inj h)
  have hWle (i : Fin k) : W i ≤ g h k := (g_strictMono hh).monotone (by have := i.isLt; omega)
  have hcount (f : Fin k → Fin (h/k+1)) : (∑ i, (f i).val) ≤ h := by
    calc
      _ ≤ ∑ _ : Fin k, h/k := Finset.sum_le_sum (by
        intro i _
        exact Nat.le_of_lt_succ (f i).isLt)
      _ = k*(h/k) := by simp
      _ ≤ h := Nat.mul_div_le h k
  let value (f : Fin k → Fin (h/k+1)) : ℕ := ∑ i, (f i).val*W i
  have hval (f : Fin k → Fin (h/k+1)) : value f ≤ h*g h k := by
    calc
      _ ≤ ∑ i, (f i).val*g h k := Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hWle i))
      _ = (∑ i, (f i).val)*g h k := by rw [Finset.sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (hcount f)
  let encode (f : Fin k → Fin (h/k+1)) : Fin (h*g h k+1) :=
    ⟨value f, Nat.lt_succ_of_le (hval f)⟩
  have hinj : Function.Injective encode := by
    intro f j heq
    have hsame : value f = value j := congrArg Fin.val heq
    let z (y : ℕ) : ℤ := ∑ i : Fin k, if W i = y then (f i).val-(j i).val else 0
    have hz (i : Fin k) : z (W i) = (f i).val-(j i).val := by
      simp [z,hW.eq_iff]
    have hp (f : Fin k → Fin (h/k+1)) : (∑ i, ((f i).val:ℤ)) ≤ (h:ℤ) := by
      exact_mod_cast hcount f
    obtain ⟨h0,hb⟩ := prefix_wellformed hh k
    have hsum : ∑ i, z (W i)*(W i:ℤ) = 0 := by
      simp_rw [hz, sub_mul, Finset.sum_sub_distrib, ← Nat.cast_mul, ← Nat.cast_sum]
      change (value f:ℤ)-(value j:ℤ)=0
      rw [hsame, sub_self]
    have ht : positivePrefix h k = Finset.univ.image W := positivePrefix_fin_image h k
    have htest := (multiset_iff_signed h (positivePrefix h k) h0).mp hb z
      (by
        rw [ht, Finset.sum_image hW.injOn]
        exact (Finset.sum_le_sum (g := fun i => ((f i).val:ℤ)) (by intro i _; rw [hz]; omega)).trans
          (hp f))
      (by
        rw [ht, Finset.sum_image hW.injOn]
        exact (Finset.sum_le_sum (g := fun i => ((j i).val:ℤ)) (by intro i _; rw [hz]; omega)).trans
          (hp j))
      (by rwa [ht, Finset.sum_image hW.injOn])
    funext i
    apply Fin.ext
    have hi := htest (W i) (by rw [ht]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [hz] at hi
    omega
  have hcard := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_fun, Fintype.card_fin] using hcard

theorem g_lower {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    h^k ≤ (2*(k+1)^(k+1))*g h (k+1) := by
  let m := k+1
  let x := g h (k+1)
  have hm : 0 < m := by dsimp [m]; omega
  have hx : 1 ≤ x := by
    exact (g_succ_admissible hh k).1
  have hpack : (h/m+1)^m ≤ h*x+1 := packing_bound hh hm
  have hdiv : h ≤ m*(h/m+1) := by
    have hrem := Nat.mod_lt h hm
    have hsplit := Nat.mod_add_div h m
    rw [Nat.mul_add,mul_one]
    omega
  have h1 : 1 ≤ h*x := Nat.mul_pos hh hx
  have hmul : h*h^k ≤ h*((2*m^m)*x) := calc
    _ = h^m := by simp [m,pow_succ']
    _ ≤ (m*(h/m+1))^m := Nat.pow_le_pow_left hdiv m
    _ = m^m*(h/m+1)^m := by rw [mul_pow]
    _ ≤ m^m*(h*x+1) := Nat.mul_le_mul_left _ hpack
    _ ≤ m^m*(h*x+h*x) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hmul hh

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.greedy_getLastD_eq
#print axioms GreedyQuasipolynomial.g_upper
#print axioms GreedyQuasipolynomial.g_lower
