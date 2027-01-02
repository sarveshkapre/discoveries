import Sharing.Vector.Rows

/-! # What one column can support

At a short calendar no other date can touch the column. Nonzero
weights there require all three projections. Conversely, at two
different dates both holders must have full, identical calendars.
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

open Extra (crossing)

theorem pair_exists (m : x ∈ entries T I d (e,c)) :
    ∃ i ∈ L T e c \ I, ∃ j ∈ R T e c \ I, i ≠ j ∧ x.1 = {i,j} :=
  crossing.mp (in_hole.mp (entry.mp m).2.1).1

theorem holds (m : x ∈ entries T I d (e,c)) : x.1.Nonempty := by
  obtain ⟨i,_,_,_,_,b⟩ := pair_exists m
  exact ⟨i, by rw [b]; simp⟩

theorem other_weight (nz : a.w (e,c) ≠ 0) (m : x ∈ entries T I d (e,c)) :
    ∃ z ≠ (e,c), x ∈ entries T I d z := by
  by_contra! h
  apply nz
  have q : univ.filter (fun z ↦ x ∈ entries T I d z) = {(e,c)} :=
    eq_singleton_iff_unique_mem.mpr ⟨by simp [m],
      fun z hz ↦ by by_contra ne; exact h z ne (mem_filter.mp hz).2⟩
  simpa only [q,sum_singleton] using a.cancel x

theorem different (m : x ∈ entries T I d (e,c)) (u : x ∈ entries T I d (e,l))
    (ne : c ≠ l) : e.Triple ∧ c ≠ .both ∧ l ≠ .both := by
  have h := (entry.mp m).1.2.1
  have k := (entry.mp u).1.2.1
  by_cases t : e.Triple
  · exact ⟨t,by simpa [Block.uses,t] using h,by simpa [Block.uses,t] using k⟩
  simp [Block.uses,t] at h k
  exact (ne (h.trans k.symm)).elim

theorem local_pair (nz : a.w (e,c) ≠ 0) (m : x ∈ entries T I d (e,c))
    (localOnly : ∀ f l, x ∈ entries T I d (f,l) → e = f) :
    e.Triple ∧ ∀ i ∈ x.1, AllThree T e i := by
  obtain ⟨⟨f,l⟩,ne,u⟩ := other_weight nz m
  obtain rfl := localOnly f l u
  have cl : c ≠ l := fun t ↦ ne (by rw [t])
  obtain ⟨t,nc,nl⟩ := different m u cl
  have third : ∃ k, k ≠ c ∧ k ≠ l ∧ x ∈ entries T I d (e,k) := by
    by_contra! h
    have eq : univ.filter (fun z ↦ x ∈ entries T I d z) = {(e,c),(e,l)} := by
      ext ⟨g,k⟩
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro hk
        obtain rfl := localOnly g k hk
        by_cases kc : k = c
        · exact .inl (by rw [kc])
        exact .inr (by rw [show k = l from by by_contra r; exact h k kc r hk])
      rintro (s|s) <;> cases s <;> assumption
    have w := a.cancel x
    rw [eq,sum_pair (by simp [cl])] at w
    exact nz (Channel.independent nc nl cl _ _ (a.through (e,c)) (a.through (e,l)) w)
  obtain ⟨k,kc,kl,r⟩ := third
  have nk := (different r m kc).2.1
  refine ⟨t,on_all_sides (entry.mp m).1.1 t ?_⟩
  intro z z0
  have zc : z = c ∨ z = l ∨ z = k := by
    have exhaustive : ∀ z c l k : Channel, z ≠ .both → c ≠ .both → l ≠ .both →
        k ≠ .both → c ≠ l → k ≠ c → k ≠ l → z = c ∨ z = l ∨ z = k := by decide
    exact exhaustive z c l k z0 nc nl nk cl kc kl
  rcases zc with rfl|rfl|rfl
  · exact (mem_filter.mp (entry.mp m).2.1).1
  · exact (mem_filter.mp (entry.mp u).2.1).1
  exact (mem_filter.mp (entry.mp r).2.1).1

theorem repeat_dates (g : Valid T d) (hd : 2 ≤ d) (m : x ∈ entries T I d (e,c))
    (u : x ∈ entries T I d (f,l)) (ne : e ≠ f) (p : i ∈ x.1) :
    common T x.1 = dates T i ∧ #(dates T i) = d ∧
    (index T x.1 e = d-2 ∧ index T x.1 f = d-1 ∨
     index T x.1 e = d-1 ∧ index T x.1 f = d-2) :=
  collision g hd (present m) (present u) ne ((entry.mp m).2.2.symm.trans (entry.mp u).2.2) p

theorem joint_of_multiple (a : Occurs T e) (m : Multiple T e i) : e.Joint := by
  by_contra h
  obtain ⟨_,x,_,y,ne,_⟩ := m
  rw [Block.one a.proper h,mem_singleton] at x y
  exact ne (x.trans y.symm)

theorem heavy (g : Valid T d) (hd : 2 ≤ d) (nz : a.w (e,c) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (p : i ∈ x.1) (u : Multiple T e i) :
    e.Triple ∧ ∀ j ∈ x.1, AllThree T e j := by
  have z := (entry.mp m).1.1
  apply local_pair nz m
  intro f l r
  by_contra ne
  have long := (repeat_dates g hd m r ne p).2.1
  exact (short g z (joint_of_multiple z u) u).ne long

end
end VectorSharing
