import GridOrbit
import Mathlib.Data.List.Nodup

namespace DecimalGrid

def Listed (a q : Nat) := (a,q) ∈ entries

theorem distinct : entries.Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro p _
    have h : (numerators p.1 p.2).Nodup :=
      List.Nodup.filter _ List.nodup_range
    exact h.map (fun _ _ e => congrArg Prod.fst e)
  · have h := List.pairwise_map.mp row_keys
    refine h.imp ?_
    intro p t neq x g j
    obtain ⟨a,_,ea⟩ := List.mem_map.mp g
    obtain ⟨b,_,eb⟩ := List.mem_map.mp j
    exact neq (congrArg Prod.snd (ea.trans eb.symm))

theorem listed_iff {a q : Nat} :
    Listed a q ↔ ∃ bits, (q,bits) ∈ rows ∧ a < q ∧ bits.testBit a = true := by
  constructor
  · intro h
    obtain ⟨⟨d,bits⟩,hr,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,e⟩ := List.mem_map.mp ha
    change (i,d) = (a,q) at e
    cases e
    exact ⟨bits,hr,List.mem_range.mp (List.mem_filter.mp hi).1,(List.mem_filter.mp hi).2⟩
  · rintro ⟨bits,hr,ha,hb⟩
    apply List.mem_flatMap.mpr
    exact ⟨(q,bits),hr,List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr ha,hb⟩,rfl⟩⟩

theorem data_of {a q bits : Nat} (hr : (q,bits) ∈ rows) (ha : a < q)
    (hb : bits.testBit a = true) :
    (100*a/q)%11 ≠ 0 ∧ a.gcd q = 1 ∧
      ∀ m, m = 2 ∨ m = 5 → branchOK q bits a m = true := by
  have ok := List.all_eq_true.mp rows_ok _ hr
  have g : a ∈ numerators q bits := List.mem_filter.mpr ⟨List.mem_range.mpr ha,hb⟩
  have h := List.all_eq_true.mp ok _ g
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1,h.1.1.2,?_⟩
  rintro _ (rfl|rfl)
  · exact h.1.2
  · exact h.2

theorem listed_reduced {a q : Nat} (h : Listed a q) : a.gcd q = 1 := by
  obtain ⟨_,hr,ha,hb⟩ := listed_iff.mp h
  exact (data_of hr ha hb).2.1

theorem listed_closed : Closed Listed where
  bound := by
    intro a q h
    obtain ⟨_,_,ha,_⟩ := listed_iff.mp h
    exact ha
  digits := by
    intro a q h
    obtain ⟨_,hr,ha,hb⟩ := listed_iff.mp h
    exact (data_of hr ha hb).1
  fwd := by
    intro a q m h hm
    obtain ⟨bits,hr,ha,hb⟩ := listed_iff.mp h
    have ok := (data_of hr ha hb).2.2 m hm
    exact listed_iff.mpr ⟨bits,hr,Nat.mod_lt _ (by omega),(Bool.and_eq_true _ _ |>.mp ok).1⟩
  back := by
    intro a q m h hm
    obtain ⟨bits,hr,ha,hb⟩ := listed_iff.mp h
    have ok := (data_of hr ha hb).2.2 m hm
    simp only [branchOK,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨k,_,⟨lt,bit⟩,e⟩ := ok.2
    exact ⟨_,listed_iff.mpr ⟨bits,hr,lt,bit⟩,e⟩

theorem bit_entry (xs : List (Nat × Nat)) {i : Nat} (b : Has (encode xs) i) :
    ∃ a q, (a,q) ∈ xs ∧ atGrid a q = i := by
  induction xs with
  | nil => simp [encode,Has] at b
  | cons p xs ih =>
    obtain ⟨a,q⟩ := p
    rw [encode] at b
    simp only [Has,Nat.testBit_or,Bool.or_eq_true] at b
    rcases b with one|rest
    · have hi := (Nat.testBit_shiftLeft (i:=atGrid a q) (j:=i) 1)
      rw [hi] at one
      have eq : atGrid a q = i := by
        by_cases h : i = atGrid a q
        · exact h.symm
        · have : 1 < 2^(i-atGrid a q) ∨ i < atGrid a q := by
            rcases Nat.lt_or_gt_of_ne h with l|l
            · exact Or.inr l
            · exact Or.inl (Nat.one_lt_two_pow (by omega))
          rcases this with u|u
          · simp [Nat.testBit_lt_two_pow u] at one
          · simp [show ¬ i ≥ atGrid a q by omega] at one
      exact ⟨a,q,List.mem_cons_self,eq⟩
    · obtain ⟨u,v,g,e⟩ := ih rest
      exact ⟨u,v,List.mem_cons_of_mem _ g,e⟩

theorem located {A : Nat → Nat → Prop} (C : Closed A) {a q : Nat} (h : A a q) :
    ∃ b r, Listed b r ∧ atGrid b r = atGrid a q := by
  have g := survives C 33 a q h
  rw [exact_bits] at g
  exact bit_entry entries g

end DecimalGrid
#print axioms DecimalGrid.distinct
#print axioms DecimalGrid.listed_reduced
#print axioms DecimalGrid.listed_closed
#print axioms DecimalGrid.located
