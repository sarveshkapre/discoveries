import CensusTransfer

/-! Each class contributes 13! divided by the order of its own
permutation group. Relate this to the labeled closure used in the
finite transfer. -/
namespace Thirteen
abbrev Perm13 := Equiv.Perm Point
def moveEmb (p : Perm13) : Block ↪ Block :=
  ⟨moves p, Finset.map_injective p.toEmbedding⟩
def change (p : Perm13) (a : ListOfBlocks) := a.map (moveEmb p)

theorem mem_change {p : Perm13} {a : ListOfBlocks} {e : Block} :
    e ∈ change p a ↔ ∃ f ∈ a, moves p f = e :=
  Finset.mem_map

theorem by_change {p : Perm13} {a b : ListOfBlocks} :
    renames p a b ↔ change p a = b := by
  constructor
  · exact fun h => Finset.ext fun e => mem_change.trans (h e).symm
  · rintro rfl e
    exact mem_change

theorem change_id (a : ListOfBlocks) : change (Equiv.refl _) a = a := by
  ext e
  rw [mem_change]
  simp [moves]

theorem change_twice (p q : Perm13) (a : ListOfBlocks) :
    change q (change p a) = change (p.trans q) a := by
  have twice (b : Block) : moves q (moves p b) = moves (p.trans q) b := by
    unfold moves
    rw [Finset.map_map]
    rfl
  ext e
  simp only [mem_change]
  constructor
  · rintro ⟨b,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨f,hf,(twice f).symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,⟨f,hf,rfl⟩,twice f⟩

theorem change_back (p : Perm13) (a : ListOfBlocks) :
    change p.symm (change p a) = a := by
  rw [change_twice,Equiv.self_trans_symm,change_id]

noncomputable def copies (a : ListOfBlocks) : Finset ListOfBlocks :=
  Finset.univ.image fun p : Perm13 => change p a

noncomputable def permutations (a b : ListOfBlocks) : Finset Perm13 :=
  Finset.univ.filter fun p => change p a = b

theorem in_copies {a b : ListOfBlocks} :
    b ∈ copies a ↔ ∃ p : Perm13, change p a = b := by
  simp only [copies,Finset.mem_image,Finset.mem_univ,true_and]

theorem closure_iff (R : Finset ListOfBlocks) (a : ListOfBlocks) :
    a ∈ included R ↔ a ∈ R.biUnion copies := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨b,hb,p,hp⟩
    exact ⟨b,hb,in_copies.mpr ⟨p.symm, by rw [← by_change.mp hp,change_back]⟩⟩
  · rintro ⟨b,hb,h⟩
    obtain ⟨p,rfl⟩ := in_copies.mp h
    exact ⟨b,hb,p.symm,by_change.mpr (change_back p b)⟩

theorem fiber_card {a b : ListOfBlocks} (h : b ∈ copies a) :
    (permutations a b).card = (permutations a a).card := by
  obtain ⟨p,rfl⟩ := in_copies.mp h
  symm
  refine Finset.card_bij' (fun u _ => u.trans p) (fun v _ => v.trans p.symm) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [permutations,Finset.mem_filter,Finset.mem_univ,true_and] at hu ⊢
    rw [← change_twice,hu]
  · intro v hv
    simp only [permutations,Finset.mem_filter,Finset.mem_univ,true_and] at hv ⊢
    rw [← change_twice,hv,change_back]
  · intro u _
    apply Equiv.ext
    intro x
    exact p.symm_apply_apply _
  · intro v _
    apply Equiv.ext
    intro x
    exact p.apply_symm_apply _

theorem class_size (a : ListOfBlocks) :
    (copies a).card = Nat.factorial 13 / (permutations a a).card := by
  have h : Set.MapsTo (fun p : Perm13 => change p a) ↑(Finset.univ : Finset Perm13)
      ↑(copies a) := fun p _ => in_copies.mpr ⟨p,rfl⟩
  have total : Nat.factorial 13 = (copies a).card * (permutations a a).card := by
    calc
      _ = (Finset.univ : Finset Perm13).card := by
        rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
      _ = ∑ x ∈ copies a, (permutations a x).card := Finset.card_eq_sum_card_fiberwise h
      _ = _ := Finset.sum_const_nat fun _ hx => fiber_card hx
  have pos : 0 < (permutations a a).card :=
    Finset.card_pos.mpr ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,change_id a⟩⟩
  rw [total,Nat.mul_div_cancel _ pos]

end Thirteen
#print axioms Thirteen.closure_iff
#print axioms Thirteen.class_size
