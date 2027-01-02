import Sharing.Vector.Simple

/-! # The opposite date

Each address of a simple row of nonzero weight must occur a second
time. Its other row has exactly the opposite weight. All the edges
come back at one date, since the hidden graph is connected.
-/

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}
    {c l : Channel}
    {x y : Cell n} {F : Type} [Field F] {a : Law T I d F}

theorem partner (nz : a.w (e,c) ≠ 0) (h : Simple T I e c)
    (m : x ∈ entries T I d (e,c)) :
    ∃ f l, e ≠ f ∧ a.w (f,l) ≠ 0 ∧ x ∈ entries T I d (f,l) := by
  by_contra! only
  apply nz
  have eq := a.cancel x
  rw [sum_eq_single_of_mem (e,c) (mem_filter.mpr ⟨mem_univ _,m⟩)] at eq
  · exact eq
  rintro ⟨f,l⟩ u ne
  have w := (mem_filter.mp u).2
  by_cases ef : e = f
  · subst f
    exact (ne (by rw [unique_channel h m w])).elim
  exact by_contra fun k ↦ only f l ef k w

theorem common_calendar (g : Valid T d) (hd : 2 ≤ d) (nz : a.w (e,c) ≠ 0)
    (h : Simple T I e c) (m : x ∈ entries T I d (e,c)) (z : i ∈ x.1) :
    common T x.1 = dates T i := by
  obtain ⟨_,_,ne,_,u⟩ := partner nz h m
  exact (repeat_dates g hd m u ne z).1

theorem synchronized (g : Valid T d) (hd : 2 ≤ d) (nz : a.w (e,c) ≠ 0)
    (h : Simple T I e c) (m : x ∈ entries T I d (e,c)) (u : y ∈ entries T I d (e,c)) :
    common T x.1 = common T y.1 := by
  obtain ⟨i,hi,_,_,_,b⟩ := pair_exists m
  obtain ⟨_,_,j,hj,_,q⟩ := pair_exists u
  rw [common_calendar g hd nz h m (show i ∈ x.1 by rw [b]; simp),
      common_calendar g hd nz h u (show j ∈ y.1 by rw [q]; simp)]
  by_cases ne : i = j
  · rw [ne]
  have p : cell T d e {i,j} ∈ entries T I d (e,c) :=
    entry.mpr ⟨(entry.mp m).1,by rw [h.full]; exact Extra.member hi hj ne,rfl⟩
  exact (common_calendar g hd nz h p (i:=i) (by simp [cell])).symm.trans
    (common_calendar g hd nz h p (i:=j) (by simp [cell]))

theorem same_next (g : Valid T d) (hd : 2 ≤ d) {r : Day n} {k : Channel}
    (m : x ∈ entries T I d (e,c)) (u : y ∈ entries T I d (e,c))
    (p : x ∈ entries T I d (f,l)) (q : y ∈ entries T I d (r,k))
    (ef : e ≠ f) (er : e ≠ r) (eq : common T x.1 = common T y.1) :
    f = r := by
  obtain ⟨i,hi⟩ := holds m
  obtain ⟨j,hj⟩ := holds u
  have a := (repeat_dates g hd m p ef hi).2.2
  have z := (repeat_dates g hd u q er hj).2.2
  have same (v) : index T x.1 v = index T y.1 v := by simp only [index,eq]
  have w := present p
  rw [eq] at w
  rw [same e,same f] at a
  exact position_inj orderKey _ orderKey_inj w (present q)
    (show index T y.1 f = index T y.1 r by omega)

/-- Only the two specified nonzero terms can remain at this column. -/
theorem cancel_pair (g : Valid T d) (hd : 2 ≤ d)
    (nz : a.w (e,c) ≠ 0) (nz' : a.w (f,l) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (p : x ∈ entries T I d (f,l)) (ne : e ≠ f) :
    a.w (e,c) + a.w (f,l) = 0 := by
  have s := simple_at_both g hd nz m p ne
  have t := simple_at_both g hd nz' p m ne.symm
  have eq := a.cancel x
  have sub : {(e,c),(f,l)} ⊆ univ.filter (fun z ↦ x ∈ entries T I d z) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,m⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,p⟩))
  rw [←sum_subset sub, sum_pair (by simp [ne])] at eq
  · exact eq
  rintro ⟨r,k⟩ hr out
  have q := (mem_filter.mp hr).2
  by_cases er : e = r
  · subst r
    exact (out (by simp [unique_channel s m q])).elim
  have fr := same_next g hd m m p q ne er rfl
  subst r
  exact (out (by simp [unique_channel t p q])).elim

theorem together (g : Valid T d) (hd : 2 ≤ d)
    (nz : a.w (e,c) ≠ 0) (nz' : a.w (f,l) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (p : x ∈ entries T I d (f,l)) (ne : e ≠ f)
    (u : y ∈ entries T I d (e,c)) : y ∈ entries T I d (f,l) := by
  have h := simple_at_both g hd nz m p ne
  obtain ⟨r,k,er,z,q⟩ := partner nz h u
  obtain rfl := same_next g hd m u p q ne er (synchronized g hd nz h m u)
  have w := cancel_pair g hd nz nz' m p ne
  have w' := cancel_pair g hd nz z u q ne
  have eq := add_left_cancel (w.trans w'.symm)
  by_cases kl : l = k
  · rwa [kl]
  have left := (entry.mp p).1.2.1
  have right := (entry.mp q).1.2.1
  by_cases tr : f.Triple
  · have l1 : l ≠ .both := by simpa [Block.uses,tr] using left
    have k1 : k ≠ .both := by simpa [Block.uses,tr] using right
    have bad := Channel.independent l1 k1 kl (a.w (f,l)) (-a.w (f,k))
      (a.through (f,l)) (fun v t ↦ by simp [a.through (f,k) v t]) (by rw [eq,add_neg_cancel])
    exact (nz' bad).elim
  simp [Block.uses,tr] at left right
  exact (kl (left.trans right.symm)).elim

end
end VectorSharing
