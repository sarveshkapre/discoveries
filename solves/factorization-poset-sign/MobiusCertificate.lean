import FactorPoset

namespace FactorPoset

open Finset

structure Row where
  state : State
  immediate : List ℕ
  reachable : ℕ
  value : ℤ
  deriving Inhabited

abbrev Table := ℕ → Row

def upperMask (c : Table) (i : ℕ) : ℕ :=
  (c i).immediate.foldr (fun j acc => (c j).reachable ||| acc) 0

def strictIndexes (c : Table) (i : ℕ) : Finset ℕ :=
  (range i).filter (fun j => (upperMask c i).testBit j)

def GoodRow (c : Table) (i : ℕ) : Prop :=
  0 < (c i).state.length ∧
  (c i).immediate.all (fun j => j < i) = true ∧
  (c i).immediate.map (fun j => (c j).state) = covers (c i).state ∧
  (c i).reachable = 2^i ||| upperMask c i ∧
  (c i).value = (if (c i).state.length=1 then 1 else -∑ j ∈ strictIndexes c i, (c j).value)

instance (c : Table) (i : ℕ) : Decidable (GoodRow c i) := by unfold GoodRow; infer_instance

def stateCode (base : ℕ) (xs : State) : ℕ := xs.foldr (fun x r => x+base*r) 0

private theorem bit_fold_or (f : ℕ → ℕ) (l : List ℕ) (j : ℕ) :
    ((l.foldr (fun i acc => f i ||| acc) 0).testBit j : Prop) ↔
      ∃ i ∈ l, (f i).testBit j := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.foldr,Nat.testBit_or,ih]

theorem bit_upperMask (c : Table) (i j : ℕ) :
    ((upperMask c i).testBit j : Prop) ↔ ∃ k ∈ (c i).immediate, (c k).reachable.testBit j :=
  bit_fold_or (fun k => (c k).reachable) (c i).immediate j

private theorem bit_goodRow {c : Table} {i j : ℕ} (h : GoodRow c i) :
    ((c i).reachable.testBit j : Prop) ↔ j=i ∨ (upperMask c i).testBit j := by
  rw [h.2.2.2.1,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  exact or_congr eq_comm Iff.rfl

private theorem goodRow_next_lt {c : Table} {i j : ℕ} (h : GoodRow c i) (hm : j∈(c i).immediate) :
    j < i := by
  have hs := (List.all_eq_true.mp h.2.1) j hm
  exact of_decide_eq_true hs

private theorem reachableBit_le {c : Table} {size i j : ℕ} (hv : ∀ i < size, GoodRow c i)
    (hi : i < size) (hb : (c i).reachable.testBit j) : j ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hrow := hv i hi
    rcases (bit_goodRow hrow).mp hb with rfl | hu
    · exact le_rfl
    · obtain ⟨p,hp,hpb⟩ := (bit_upperMask c i j).mp hu
      have hp' := goodRow_next_lt hrow hp
      exact (ih p hp' (hp'.trans hi) hpb).trans hp'.le

theorem reachable_certificate {c : Table} {size : ℕ} (hv : ∀ i < size, GoodRow c i) {i : ℕ} (hi : i < size)
    (x : State) :
    Coarsens (c i).state x ↔ ∃ j ≤ i, (c j).state=x ∧ (c i).reachable.testBit j := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    have hrow := hv i hi
    constructor
    · intro hr
      rcases hr.cases_head with he | ⟨y,hm,hy⟩
      · exact ⟨i,le_rfl,he,(bit_goodRow hrow).mpr (Or.inl rfl)⟩
      · have hm' : y ∈ (c i).immediate.map (fun j => (c j).state) := by
          rw [hrow.2.2.1]
          exact hm
        obtain ⟨p,hp,hpy⟩ := List.mem_map.mp hm'
        have hp' := goodRow_next_lt hrow hp
        rw [← hpy] at hy
        obtain ⟨j,hj,hx,hbit⟩ := (ih p hp' (hp'.trans hi) x).mp hy
        exact ⟨j,hj.trans hp'.le,hx,(bit_goodRow hrow).mpr (Or.inr ((bit_upperMask c i j).mpr ⟨p,hp,hbit⟩))⟩
    · rintro ⟨j,hj,rfl,hbit⟩
      rcases (bit_goodRow hrow).mp hbit with rfl | hup
      · exact .refl
      · obtain ⟨p,hp,hpb⟩ := (bit_upperMask c i j).mp hup
        have hp' := goodRow_next_lt hrow hp
        have hstep : OneMerge (c i).state (c p).state := by
          unfold OneMerge
          rw [← hrow.2.2.1]
          exact List.mem_map.mpr ⟨p,hp,rfl⟩
        have hbound := reachableBit_le hv (hp'.trans hi) hpb
        exact ((ih p hp' (hp'.trans hi) _).mpr ⟨j,hbound,rfl,hpb⟩).head hstep

theorem code_strict_on {c : Table} {size base : ℕ}
    (hinc : ∀ i, i+1 < size → stateCode base (c i).state < stateCode base (c (i+1)).state)
    {i j : ℕ} (hij : i < j) (hj : j < size) :
    stateCode base (c i).state < stateCode base (c j).state := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (show i≤j by omega) with he | hij'
    · rw [he]
      exact hinc j hj
    · exact (ih hij' (by omega)).trans (hinc j hj)

theorem certified_strictCoarsenings {c : Table} {size : ℕ} (hv : ∀ i < size, GoodRow c i)
    (hinj : Set.InjOn (fun j => (c j).state) (Set.Iio size)) {i : ℕ} (hi : i < size) :
    (strictIndexes c i).image (fun j => (c j).state) = strictCoarsenings (c i).state := by
  ext x
  rw [mem_image,mem_strictCoarsenings]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have hj' : j < i := mem_range.mp (mem_filter.mp hj).1
    have hjb : (upperMask c i).testBit j := (mem_filter.mp hj).2
    refine ⟨?_,(reachable_certificate hv hi _).mpr
      ⟨j,hj'.le,rfl,(bit_goodRow (hv i hi)).mpr (Or.inr hjb)⟩⟩
    intro he
    have h := hinj (x₁:=j) (x₂:=i) (hj'.trans hi) hi he
    omega
  · rintro ⟨hne,hr⟩
    obtain ⟨j,hj,hjx,hbit⟩ := (reachable_certificate hv hi x).mp hr
    have hj' : j < i := lt_of_le_of_ne hj (fun h => hne (hjx.symm.trans (congrArg (fun j => (c j).state) h)))
    have hupper := (bit_goodRow (hv i hi)).mp hbit
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj',hupper.resolve_left hj'.ne⟩,hjx⟩

theorem certificate_correct {c : Table} {size : ℕ} (hv : ∀ i < size, GoodRow c i)
    (hinj : Set.InjOn (fun j => (c j).state) (Set.Iio size)) {i : ℕ} (hi : i < size) :
    ∀ fuel ≥ (c i).state.length, mobiusFuel fuel (c i).state=(c i).value := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro fuel hf
    have hrow := hv i hi
    cases fuel with
    | zero => have h := hrow.1; omega
    | succ fuel =>
      rw [mobiusFuel,hrow.2.2.2.2]
      split
      · rfl
      · rw [← certified_strictCoarsenings hv hinj hi,Finset.sum_image]
        · congr 1
          apply sum_congr rfl
          intro j hj
          have hj' : j < i := mem_range.mp (mem_filter.mp hj).1
          have hco : (c j).state ∈ strictCoarsenings (c i).state := by
            rw [← certified_strictCoarsenings hv hinj hi]
            exact mem_image_of_mem _ hj
          obtain ⟨hne,hr⟩ := mem_strictCoarsenings.mp hco
          have hlen := coarsens_length_lt hr hne
          exact ih j hj' (hj'.trans hi) fuel (by omega)
        · intro a ha b hb he
          exact hinj ((mem_range.mp (mem_filter.mp ha).1).trans hi)
            ((mem_range.mp (mem_filter.mp hb).1).trans hi) he

end FactorPoset
