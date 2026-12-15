import PackingBound

namespace SixPointPacking

/-- A pair from different groups lies in a block. A block meets each group
    at most once. The last condition excludes a vacuous one-group partition. -/
structure GroupDesign (v b t : ℕ) extends Packing v b where
  label : Fin v → Fin t
  transversal : ∀ i, ∀ x ∈ block i, ∀ y ∈ block i, label x = label y → x = y
  cover : ∀ x y, label x ≠ label y → ∃ i, x ∈ block i ∧ y ∈ block i
  outside : ∀ a, ∃ y, label y ≠ a

namespace GroupDesign

variable {v b t : ℕ} (D : GroupDesign v b t)

private def group (a : Fin t) := Finset.univ.filter (fun x => D.label x = a)
private def star (x : Fin v) := Finset.univ.filter (fun i => x ∈ D.block i)

private theorem through (x : Fin v) :
    5*(D.star x).card+(D.group (D.label x)).card = v := by
  classical
  have covers : (D.star x).biUnion (fun i => (D.block i).erase x) = (D.group (D.label x))ᶜ := by
    ext y
    simp only [Finset.mem_biUnion,star,group,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_erase,Finset.mem_compl]
    constructor
    · rintro ⟨i,hx,ne,hy⟩ e
      exact ne (D.transversal i y hy x hx e)
    · intro hn
      obtain ⟨i,hx,hy⟩ := D.cover x y (Ne.symm hn)
      exact ⟨i,hx,fun e => hn (congrArg D.label e),hy⟩
  have disj : (D.star x : Set (Fin b)).PairwiseDisjoint (fun i => (D.block i).erase x) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro y yi yj
    exact (Finset.mem_erase.mp yi).1 (Finset.card_le_one.mp (D.overlaps i j ne) y
      (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp yi).2,(Finset.mem_erase.mp yj).2⟩) x
      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩))
  have eq := congrArg Finset.card covers
  rw [Finset.card_biUnion disj,Finset.card_compl,Fintype.card_fin] at eq
  have term (i) (hi : i ∈ D.star x) : ((D.block i).erase x).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hi).2,D.card_block]
  rw [Finset.sum_congr rfl term] at eq
  have le := Finset.card_le_univ (D.group (D.label x))
  simp only [Fintype.card_fin] at le
  simp only [Finset.sum_const,smul_eq_mul] at eq
  omega

private theorem group_bound (a : Fin t) : (D.group a).card ≤ (v-1)/5 := by
  classical
  obtain ⟨y,hy⟩ := D.outside a
  have chosen (x : D.group a) : ∃ i, x.val ∈ D.block i ∧ y ∈ D.block i := by
    apply D.cover
    rw [(Finset.mem_filter.mp x.property).2]
    exact Ne.symm hy
  let f (x : D.group a) : D.star y :=
    ⟨(chosen x).choose,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(chosen x).choose_spec.2⟩⟩
  have inj : Function.Injective f := by
    intro x z eq
    have e : (chosen x).choose = (chosen z).choose := congrArg Subtype.val eq
    apply Subtype.ext
    apply D.transversal _ _ (e ▸ (chosen x).choose_spec.1) _ (chosen z).choose_spec.1
    exact (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp z.property).2.symm
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at bound
  exact bound.trans (point_degree D.toPacking y)

private theorem incidence_sum :
    ∑ a, (D.group a).card*((v-(D.group a).card)/5) = 6*b := by
  classical
  let rel (i : Fin b) (x : Fin v) := x ∈ D.block i
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=Finset.univ) (t:=Finset.univ) rel
  have row (i : Fin b) : Finset.univ.bipartiteAbove rel i = D.block i := by
    ext x; simp [rel]
  have stars : (∑ x, (D.star x).card) = 6*b := by
    simpa [row,Finset.bipartiteBelow,rel,star,D.card_block,Nat.mul_comm] using h.symm
  have same (a : Fin t) : ∑ x ∈ D.group a, (D.star x).card =
      (D.group a).card*((v-(D.group a).card)/5) := by
    have term (x) (hx : x ∈ D.group a) : (D.star x).card = (v-(D.group a).card)/5 := by
      have eq := D.through x
      rw [(Finset.mem_filter.mp hx).2] at eq
      omega
    simp [Finset.sum_congr rfl term]
  rw [← stars,← Finset.sum_congr rfl (fun a _ => same a)]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- A nontrivial group-divisible design of block size six cannot have 58 points. -/
theorem no_58 {b t : ℕ} (D : GroupDesign 58 b t) : False := by
  classical
  let size (a : Fin t) := (D.group a).card
  have sizes (a) : size a = 0 ∨ size a = 3 ∨ size a = 8 := by
    by_cases empty : (D.group a) = ∅
    · simp [size,empty]
    · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have count := D.through x
      rw [(Finset.mem_filter.mp hx).2] at count
      have cap := D.group_bound a
      dsimp [size]
      omega
  let correction (a : Fin t) := if size a = 3 then 10 else if size a = 8 then 24 else 0
  have split (a) : size a*((58-size a)/5) = size a+3*correction a := by
    rcases sizes a with e|e|e <;> simp [correction,e]
  have total : (∑ a, size a) = 58 := by
    have h := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
      (f:=D.label) (fun _ _ => Finset.mem_univ _)
    simpa [size,group] using h.symm
  have d : ∑ a, size a*((58-size a)/5) = 6*b := D.incidence_sum
  rw [Finset.sum_congr rfl (fun a _ => split a),Finset.sum_add_distrib,←Finset.mul_sum,total] at d
  omega

/-- Every nontrivial example on 57 points must have 18 doubletons, three
    seven-point groups, and exactly 101 cross-group blocks. Empty labels are allowed. -/
theorem type_57 {b t : ℕ} (D : GroupDesign 57 b t) :
    (Finset.univ.filter (fun a => (D.group a).card = 2)).card = 18 ∧
    (Finset.univ.filter (fun a => (D.group a).card = 7)).card = 3 ∧ b = 101 := by
  classical
  let size (a : Fin t) := (D.group a).card
  have sizes (a) : size a = 0 ∨ size a = 2 ∨ size a = 7 := by
    by_cases empty : (D.group a) = ∅
    · simp [size,empty]
    · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have count := D.through x
      rw [(Finset.mem_filter.mp hx).2] at count
      have cap := D.group_bound a
      dsimp [size]
      omega
  let ind (k : ℕ) (a : Fin t) : ℕ := if size a = k then 1 else 0
  have row (a) : size a = 2*ind 2 a + 7*ind 7 a := by
    rcases sizes a with e|e|e <;> simp [ind,e]
  have weight (a) : size a*((57-size a)/5) = 22*ind 2 a + 70*ind 7 a := by
    rcases sizes a with e|e|e <;> simp [ind,e]
  have total : (∑ a, size a) = 57 := by
    have h := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
      (f:=D.label) (fun _ _ => Finset.mem_univ _)
    simpa [size,group] using h.symm
  have d : ∑ a, size a*((57-size a)/5) = 6*b := D.incidence_sum
  rw [Finset.sum_congr rfl (fun a _ => row a),Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum] at total
  rw [Finset.sum_congr rfl (fun a _ => weight a),Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum] at d
  have cnt (k : ℕ) : (∑ a, ind k a) = (Finset.univ.filter (fun a => (D.group a).card = k)).card := by
    simp [ind,size,Finset.sum_boole]
  rw [←cnt,←cnt]
  omega

/-- The three seven-point groups of any such design can each supply an extra
    block. Thus this construction, if it exists, attains the Johnson bound. -/
theorem fill_57 {b t : ℕ} (D : GroupDesign 57 b t) : Nonempty (Packing 57 104) := by
  classical
  obtain ⟨_,hgroups,hb⟩ := D.type_57
  let labels := Finset.univ.filter (fun a => (D.group a).card = 7)
  have lab : labels.card = 3 := hgroups
  have seven (a : labels) : (D.group a.val).card = 7 := (Finset.mem_filter.mp a.property).2
  have inhabited (a : labels) : (D.group a.val).Nonempty :=
    Finset.card_pos.mp (by rw [seven]; decide)
  let extra (a : labels) := (D.group a.val).erase (inhabited a).choose
  have card_extra (a) : (extra a).card = 6 := by
    dsimp [extra]
    rw [Finset.card_erase_of_mem (inhabited a).choose_spec,seven]
  have member (a : labels) (x : Fin 57) (h : x ∈ extra a) : D.label x = a.val :=
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
  have cross (i : Fin b) (a : labels) : ((D.block i) ∩ (extra a)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xb,xe⟩ := Finset.mem_inter.mp hx
    obtain ⟨yb,ye⟩ := Finset.mem_inter.mp hy
    exact D.transversal i x xb y yb ((member a x xe).trans (member a y ye).symm)
  have disj (a c : labels) (hne : a ≠ c) : ((extra a) ∩ (extra c)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y _
    obtain ⟨xa,xc⟩ := Finset.mem_inter.mp hx
    exact False.elim (hne (Subtype.ext ((member a x xa).symm.trans (member c x xc))))
  let family : Fin b ⊕ labels → Finset (Fin 57) := Sum.elim D.block extra
  have cardI : Fintype.card (Fin b ⊕ labels) = 104 := by simp [lab,hb]
  let e : Fin 104 ≃ (Fin b ⊕ labels) := (Fintype.equivFinOfCardEq cardI).symm
  have cardF (u) : (family u).card = 6 := by
    cases u with
    | inl i => exact D.card_block i
    | inr a => exact card_extra a
  have distinct (u v) (h : u ≠ v) : ((family u) ∩ (family v)).card ≤ 1 := by
    cases u with
    | inl i =>
      cases v with
      | inl j => exact D.overlaps i j (fun eq => h (congrArg Sum.inl eq))
      | inr a => exact cross i a
    | inr a =>
      cases v with
      | inl i => simpa [family,Finset.inter_comm] using cross i a
      | inr c => exact disj a c (fun eq => h (congrArg Sum.inr eq))
  exact ⟨{ block := fun i => family (e i)
           card_block := fun i => cardF (e i)
           overlaps := fun i j h => distinct (e i) (e j) (fun eq => h (e.injective eq)) }⟩

theorem upper_57 {b : ℕ} (P : Packing 57 b) : b ≤ 104 := by
  have h := johnson P
  omega

/-- The group partition at length 56 is forced before filling. Every point
    off the unique eleven-set is a singleton and there are 99 blocks. -/
theorem type_56 {b t : ℕ} (D : GroupDesign 56 b t) :
    b = 99 ∧ ∃ a, (D.group a).card = 11 ∧
      ∀ c, c ≠ a → (D.group c).card ≤ 1 := by
  classical
  let size (a : Fin t) := (D.group a).card
  have sizes (a) : size a = 0 ∨ size a = 1 ∨ size a = 6 ∨ size a = 11 := by
    by_cases empty : (D.group a) = ∅
    · simp [size,empty]
    · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have count := D.through x
      rw [(Finset.mem_filter.mp hx).2] at count
      have cap := D.group_bound a
      dsimp [size]
      omega
  have total : (∑ a, size a) = 56 := by
    have h := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
      (f:=D.label) (fun _ _ => Finset.mem_univ _)
    simpa [size,group] using h.symm
  have d : ∑ a, size a*((56-size a)/5) = 6*b := D.incidence_sum
  have big : ∃ a, size a = 11 := by
    by_contra! h
    let ind (a : Fin t) : ℕ := if size a = 6 then 1 else 0
    have split (a) : size a*((56-size a)/5) + 6*ind a = 11*size a := by
      rcases sizes a with e|e|e|e
      · simp [ind,e]
      · simp [ind,e]
      · simp [ind,e]
      · exact (h a e).elim
    have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => split a)
    rw [Finset.sum_add_distrib,d,←Finset.mul_sum,←Finset.mul_sum,total] at sum
    omega
  obtain ⟨a,ha⟩ := big
  have small (c) (ne : c ≠ a) : size c ≤ 1 := by
    by_cases empty : (D.group c) = ∅
    · simp [size,empty]
    obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have lab := (Finset.mem_filter.mp hy).2
    have chosen (x : D.group a) : ∃ i, x.val ∈ D.block i ∧ y ∈ D.block i := by
      apply D.cover
      rw [(Finset.mem_filter.mp x.property).2,lab]
      exact Ne.symm ne
    let f (x : D.group a) : D.star y :=
      ⟨(chosen x).choose,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(chosen x).choose_spec.2⟩⟩
    have inj : Function.Injective f := by
      intro x z eq
      have e : (chosen x).choose = (chosen z).choose := congrArg Subtype.val eq
      apply Subtype.ext
      apply D.transversal _ _ (e ▸ (chosen x).choose_spec.1) _ (chosen z).choose_spec.1
      exact (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp z.property).2.symm
    have bound := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_coe] at bound
    have eq := D.through y
    rw [lab] at eq
    dsimp [size] at *
    omega
  refine ⟨?_, a, ha, small⟩
  have row (c) : size c*((56-size c)/5) + (if c = a then 22 else 0) = 11*size c := by
    by_cases eq : c = a
    · simp [eq,ha]
    · have h := small c eq
      rcases Nat.eq_zero_or_pos (size c) with z|z
      · simp [eq,z]
      · have h1 : size c = 1 := by omega
        simp [eq,h1]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => row c)
  rw [Finset.sum_add_distrib,d,←Finset.mul_sum,total] at sum
  simp at sum
  omega


/-- Deleting the unique point in the eleven-set from each block gives pentads.
    Every pair outside is covered once, and each parallel class, indexed by
    a point of the eleven-set, covers each outside point once. -/
theorem resolve_56 {b t : ℕ} (D : GroupDesign 56 b t) :
    ∃ S : Finset (Fin 56), S.card = 11 ∧
     (∀ i, (D.block i ∩ S).card = 1 ∧ (D.block i \ S).card = 5) ∧
     (∀ x ∈ S, ∀ y ∉ S, ∃! i, x ∈ D.block i ∧ y ∈ D.block i) ∧
     (∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃! i, x ∈ D.block i ∧ y ∈ D.block i) := by
  classical
  obtain ⟨hb,a,ha,small⟩ := D.type_56
  let S := D.group a
  have lab (x) : x ∈ S ↔ D.label x = a := by simp [S,group]
  have unq (x y) (h : D.label x ≠ D.label y) :
      ∃! i, x ∈ D.block i ∧ y ∈ D.block i := by
    obtain ⟨i,hi,hj⟩ := D.cover x y h
    refine ⟨i,⟨hi,hj⟩,?_⟩
    rintro j ⟨hx,hy⟩
    by_contra ne
    exact h (congrArg D.label (Finset.card_le_one.mp (D.overlaps j i ne) x
      (Finset.mem_inter.mpr ⟨hx,hi⟩) y (Finset.mem_inter.mpr ⟨hy,hj⟩)))
  have cap (i) : (D.block i ∩ S).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xi,xs⟩ := Finset.mem_inter.mp hx
    obtain ⟨yi,ys⟩ := Finset.mem_inter.mp hy
    exact D.transversal i x xi y yi (((lab x).mp xs).trans ((lab y).mp ys).symm)
  have rows : (∑ i, (D.block i ∩ S).card) = 99 := by
    let rel (i : Fin b) (x : Fin 56) := x ∈ D.block i
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s:=Finset.univ) (t:=S) rel
    have row (i : Fin b) : S.bipartiteAbove rel i = D.block i ∩ S := by
      ext x; simp [rel,and_comm]
    have col (x) (hx : x ∈ S) : (Finset.univ.bipartiteBelow rel x).card = 9 := by
      change (D.star x).card = _
      have hx' := D.through x
      rw [(lab x).mp hx] at hx'
      omega
    simp only [row] at h
    rw [h,Finset.sum_congr rfl col]
    simp [S,ha]
  refine ⟨S,ha,?_,?_,?_⟩
  · intro i
    have one : (D.block i ∩ S).card = 1 := by
      have le : (∑ j ∈ Finset.univ.erase i, (D.block j ∩ S).card) ≤
          ∑ _j ∈ Finset.univ.erase i, (1:ℕ) :=
        Finset.sum_le_sum (fun j _ => cap j)
      simp [Finset.card_erase_of_mem, hb] at le
      have eq := Finset.sum_erase_add (s:=Finset.univ) (fun j => (D.block j ∩ S).card)
        (Finset.mem_univ i)
      rw [rows] at eq
      have := cap i
      omega
    exact ⟨one,by rw [Finset.card_sdiff,Finset.inter_comm S,one,D.card_block]⟩
  · intro x hx y hy
    exact unq x y (fun e => hy ((lab y).mpr (e.symm.trans ((lab x).mp hx))))
  · intro x hx y _ ne
    apply unq
    intro e
    have h := small (D.label x) (fun eq => hx ((lab x).mpr eq))
    exact ne (Finset.card_le_one.mp h x (by simp [group]) y (by simp [group,e]))

/-- Fill the eleven-set with two six-sets, retaining every original block. -/
theorem fill_56 {b t : ℕ} (D : GroupDesign 56 b t) :
    ∃ P : Packing 56 101, ∃ f : Fin b ↪ Fin 101, ∀ i, P.block (f i) = D.block i := by
  classical
  obtain ⟨S,hs,hrows,_,_⟩ := D.resolve_56
  have hb := D.type_56.1
  obtain ⟨A, sub, hA⟩ := Finset.exists_subset_card_eq (show 6 ≤ S.card by omega)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  let B := insert x (S \ A)
  have hB : B.card = 6 := by
    have no : x ∉ S \ A := by simp [hx]
    rw [show B = _ from rfl,Finset.card_insert_of_notMem no,Finset.card_sdiff_of_subset sub,hs,hA]
  have ab : (A ∩ B).card ≤ 1 := by
    have one : A ∩ B ⊆ {x} := by
      intro y hy
      obtain ⟨yA,yB⟩ := Finset.mem_inter.mp hy
      simpa [B,yA] using yB
    simpa using Finset.card_le_card one
  let extra : Bool → Finset (Fin 56) := fun t => if t then A else B
  have card_extra (i) : (extra i).card = 6 := by cases i <;> simp [extra,hA,hB]
  have sub_extra (i) : extra i ⊆ S := by
    cases i
    · exact Finset.insert_subset (sub hx) Finset.sdiff_subset
    · exact sub
  have cross (i : Fin b) (c : Bool) : (D.block i ∩ extra c).card ≤ 1 :=
    (Finset.card_le_card (Finset.inter_subset_inter_left (sub_extra c))).trans (hrows i).1.le
  have disj (i j : Bool) (ne : i ≠ j) : (extra i ∩ extra j).card ≤ 1 := by
    cases i <;> cases j <;> simp [extra] at *
    · rwa [Finset.inter_comm]
    · exact ab
  let family : Fin b ⊕ Bool → Finset (Fin 56) := Sum.elim D.block extra
  have cardI : Fintype.card (Fin b ⊕ Bool) = 101 := by simp [hb]
  let e : Fin 101 ≃ (Fin b ⊕ Bool) := (Fintype.equivFinOfCardEq cardI).symm
  have cardF (u) : (family u).card = 6 := by
    cases u with
    | inl i => exact D.card_block i
    | inr a => exact card_extra a
  have distinct (u v) (h : u ≠ v) : ((family u) ∩ (family v)).card ≤ 1 := by
    cases u with
    | inl i =>
      cases v with
      | inl j => exact D.overlaps i j (fun eq => h (congrArg Sum.inl eq))
      | inr a => exact cross i a
    | inr a =>
      cases v with
      | inl i => simpa [family,Finset.inter_comm] using cross i a
      | inr c => exact disj a c (fun eq => h (congrArg Sum.inr eq))
  refine ⟨{block := fun i => family (e i), card_block := fun i => cardF (e i),
           overlaps := fun i j h => distinct (e i) (e j) (fun eq => h (e.injective eq))},
    ⟨fun i => e.symm (.inl i), fun _ _ h => Sum.inl.inj (e.symm.injective h)⟩,?_⟩
  intro i
  change family (e (e.symm (.inl i))) = _
  rw [e.apply_symm_apply]
  rfl

end GroupDesign
end SixPointPacking

#print axioms SixPointPacking.GroupDesign.no_58
#print axioms SixPointPacking.GroupDesign.type_57
#print axioms SixPointPacking.GroupDesign.fill_57
#print axioms SixPointPacking.GroupDesign.upper_57
#print axioms SixPointPacking.GroupDesign.type_56
#print axioms SixPointPacking.GroupDesign.resolve_56
#print axioms SixPointPacking.GroupDesign.fill_56
