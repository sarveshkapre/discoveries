import RectangleCut

namespace Rectangle
open scoped Classical
noncomputable section
variable {I J : Type}

def proper (s : I → Prop) := (∃ i, s i) ∧ ∃ i, ¬ s i
def inv (s : I → Prop) := fun i => ¬ s i
def block (s : I → Prop) (t : J → Prop) : Table I J := fun i j => s i ∧ t j

theorem inv_proper {s : I → Prop} (hs : proper s) : proper (inv s) :=
  ⟨hs.2,by obtain ⟨i,hi⟩ := hs.1; exact ⟨i,not_not.mpr hi⟩⟩

theorem trans_block (s : I → Prop) (t : J → Prop) :
    tr (block s t) = block t s := by
  funext i j
  exact propext and_comm

theorem disjoint_blocks (s : I → Prop) (t : J → Prop) :
    disjoint (block s t) (block (inv s) (inv t)) := fun _ _ x y => y.1 x.1

theorem hit_block (s : I → Prop) {t : J → Prop} (ht : proper t) :
    hit (block s t) = s := by
  obtain ⟨j,hj⟩ := ht.1
  funext i
  exact propext ⟨fun ⟨_,h⟩ => h.1,fun h => ⟨j,h,hj⟩⟩

theorem pure_blocks (s : I → Prop) {t : J → Prop} (ht : proper t) :
    purePin (block s t) (block (inv s) (inv t)) = s ∧
    purePin (block (inv s) (inv t)) (block s t) = inv s ∧
    loose (block s t) (block (inv s) (inv t)) = (fun _ => True) := by
  have h := hit_block s ht
  have k := hit_block (inv s) (inv_proper ht)
  unfold purePin loose
  rw [h,k]
  refine ⟨?_,?_,?_⟩ <;> funext i <;> simp [inv]

theorem choose_side [Nontrivial I] (r b : Table I J) (hr : ∃ i j, r i j) (hb : ∃ i j, b i j) :
    ∃ s, proper s ∧ (∀ i, purePin r b i → s i) ∧ (∀ i, purePin b r i → ¬ s i) := by
  by_cases a : ∀ i, hit r i
  · by_cases d : ∀ i, hit b i
    · obtain ⟨i,j,h⟩ := exists_pair_ne I
      exact ⟨fun k => i = k,⟨⟨i,rfl⟩,⟨j,h⟩⟩,fun k e => (e.2 (d k)).elim,
        fun k e => (e.2 (a k)).elim⟩
    · obtain ⟨i,hi⟩ := not_forall.mp d
      obtain ⟨j,k,hjk⟩ := hb
      exact ⟨inv (hit b),⟨⟨i,hi⟩,⟨j,fun x => x ⟨k,hjk⟩⟩⟩,
        fun _ x => x.2,fun _ x h => h x.1⟩
  · obtain ⟨i,hi⟩ := not_forall.mp a
    obtain ⟨j,k,hjk⟩ := hr
    exact ⟨hit r,⟨⟨j,k,hjk⟩,⟨i,hi⟩⟩,fun _ x => x.1,fun _ x => x.2⟩

variable [Fintype I] [Fintype J] (u : I → ℕ) (v : J → ℕ)
def balance (s : I → Prop) (t : J → Prop) :=
  min (min (wt u s + wt v t) (wt u (inv s) + wt v (inv t)))
    (min (wt u (fun _ => True)) (wt v (fun _ => True)))

theorem blocks {s : I → Prop} {t : J → Prop} (hs : proper s) (ht : proper t) :
    formula u v (block s t) (block (inv s) (inv t)) = balance u v s t := by
  obtain ⟨a,b,c⟩ := pure_blocks s ht
  obtain ⟨d,e,f⟩ := pure_blocks t hs
  unfold formula single
  rw [trans_block,trans_block,a,b,c,d,e,f]
  rfl

theorem no_pin (r b : Table I J) (h : ¬ ∃ i j, r i j) : single u v r b = 0 := by
  have a : purePin r b = (fun _ => False) := by
    funext i
    exact propext (iff_false_intro (fun e => h ⟨i,e.1⟩))
  have d : purePin (tr r) (tr b) = (fun _ => False) := by
    funext j
    apply propext
    apply iff_false_intro
    rintro ⟨⟨i,e⟩,_⟩
    exact h ⟨i,j,e⟩
  simp [single,a,d,wt]

omit [Fintype I] in
theorem singleton_side [Nontrivial I] : ∃ s : I → Prop, proper s := by
  obtain ⟨i,j,h⟩ := exists_pair_ne I
  exact ⟨fun k => i = k,⟨i,rfl⟩,⟨j,h⟩⟩

/-- For every pattern there is a two-block pattern at least as costly. -/
theorem dominated [Nontrivial I] [Nontrivial J] (r b : Table I J) :
    ∃ s t, proper s ∧ proper t ∧ formula u v r b ≤ balance u v s t := by
  have trivial_case (h : formula u v r b ≤ 0) :
      ∃ s t, proper s ∧ proper t ∧ formula u v r b ≤ balance u v s t := by
    obtain ⟨s,hs⟩ := singleton_side (I := I)
    obtain ⟨t,ht⟩ := singleton_side (I := J)
    exact ⟨s,t,hs,ht,h.trans (Nat.zero_le _)⟩
  by_cases hr : ∃ i j, r i j
  · by_cases hb : ∃ i j, b i j
    · obtain ⟨s,hs,a,c⟩ := choose_side r b hr hb
      obtain ⟨t,ht,d,e⟩ := choose_side (tr r) (tr b) (exists_comm.mp hr) (exists_comm.mp hb)
      refine ⟨s,t,hs,ht,?_⟩
      have h1 : single u v r b ≤ wt u s + wt v t := Nat.add_le_add (mono u a) (mono v d)
      have h2 : single u v b r ≤ wt u (inv s) + wt v (inv t) :=
        Nat.add_le_add (mono u c) (mono v e)
      have h3 : wt u (loose r b) ≤ wt u (fun _ => True) := mono u (fun _ _ => trivial)
      have h4 : wt v (loose (tr r) (tr b)) ≤ wt v (fun _ => True) := mono v (fun _ _ => trivial)
      unfold formula balance
      omega
    · apply trivial_case
      unfold formula
      rw [no_pin _ _ _ _ hb]
      omega
  · apply trivial_case
    unfold formula
    rw [no_pin _ _ _ _ hr]
    omega

end
end Rectangle

#print axioms Rectangle.blocks
#print axioms Rectangle.dominated
