import Sharing.Model.Arrival

/-! # Ordered neighbor slots

The graph in this module is written in arrival coordinates. The position of v
on u's neighbor list is the number of neighbors of u born strictly before v.
If u precedes v, that position becomes known at v's arrival.
-/
namespace Network
open Arrival Finset
noncomputable section
open scoped Classical

def before (E : Graph) (u t : ℕ) := (range t).filter (E u)
def rank (E : Graph) (u t : ℕ) := #(before E u t)
def back (E : Graph) (u : ℕ) := rank E u u

@[simp] theorem mem_before {u t i : ℕ} {E : Graph} :
    i ∈ before E u t ↔ i < t ∧ E u i := by simp [before]

/-- A simple graph with maximum degree at most d and independence number at most a.
Global symmetry and irreflexivity are convenient for the formulas for paths and cycles. -/
structure Frame (E : Graph) (n d a : ℕ) : Prop where
  symm : ∀ i j, E i j → E j i
  loop : ∀ i, ¬ E i i
  degree : ∀ i, i < n → rank E i n ≤ d
  independent : ∀ S ⊆ range n, ¬ wins E S → #S ≤ a

variable {E G : Graph} {u v t n d a j : ℕ}

theorem Frame.pullback (g : Frame G n d a) (f : ℕ → ℕ)
    (b : ∀ i, i < n → f i < n)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    Frame (pull G f) n d a where
  symm i j e := g.symm _ _ e
  loop i := g.loop _
  degree i hi := by
    apply le_trans _ (g.degree _ (b i hi))
    refine card_le_card_of_injOn f ?_ ?_
    · intro j hj
      obtain ⟨lt,e⟩ := mem_before.mp hj
      exact mem_before.mpr ⟨b _ lt,e⟩
    · intro j hj k hk
      exact inj j k (mem_before.mp hj).1 (mem_before.mp hk).1
  independent S sub no := by
    have h : Set.InjOn f S :=
      fun i hi j hj ↦ inj _ _ (mem_range.mp (sub hi)) (mem_range.mp (sub hj))
    rw [← card_image_of_injOn h]
    apply g.independent
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (b _ (mem_range.mp (sub hi)))
    · rintro ⟨x,hx,y,hy,e⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact no ⟨i,hi,j,hj,e⟩

theorem rank_mono (E : Graph) (u : ℕ) {i j : ℕ} (h : i ≤ j) :
    rank E u i ≤ rank E u j :=
  card_le_card (fun _ e ↦ mem_before.mpr
    ⟨lt_of_lt_of_le (mem_before.mp e).1 h, (mem_before.mp e).2⟩)

theorem rank_lt (e : E u v) (h : v < t) : rank E u v < rank E u t := by
  apply card_lt_card
  refine ⟨fun _ r ↦ mem_before.mpr
    ⟨lt_trans (mem_before.mp r).1 h,(mem_before.mp r).2⟩,?_⟩
  intro sub
  exact lt_irrefl v (mem_before.mp (sub (mem_before.mpr ⟨h,e⟩))).1

theorem rank_inj {w : ℕ} (e : E u v) (e' : E u w)
    (eq : rank E u v = rank E u w) : v = w := by
  rcases lt_trichotomy v w with l|r|l
  · exact False.elim ((rank_lt e l).ne eq)
  · exact r
  · exact False.elim ((rank_lt e' l).ne eq.symm)

theorem rank_exists (h : j < back E v) : ∃ u, u < v ∧ E v u ∧ rank E v u = j := by
  let s := before E v v
  have sub : s.image (rank E v) ⊆ range (back E v) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (rank_lt (mem_before.mp hu).2 (mem_before.mp hu).1)
  have same : s.image (rank E v) = range (back E v) := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn (show Set.InjOn (rank E v) s from
      fun i hi l hl ↦ rank_inj (mem_before.mp hi).2 (mem_before.mp hl).2),card_range]
    exact le_rfl
  obtain ⟨i,hi,eq⟩ := mem_image.mp (show j ∈ s.image (rank E v) by rw [same]; exact mem_range.mpr h)
  exact ⟨i,(mem_before.mp hi).1,(mem_before.mp hi).2,eq⟩

def pick (E : Graph) (v j : ℕ) :=
  if h : j < back E v then Classical.choose (rank_exists h) else 0

theorem chosen (h : j < back E v) :
    pick E v j < v ∧ E v (pick E v j) ∧ rank E v (pick E v j) = j := by
  rw [pick,dif_pos h]
  exact Classical.choose_spec (rank_exists h)

theorem pick_rank (e : E v u) (h : u < v) : pick E v (rank E v u) = u := by
  obtain ⟨_,a,b⟩ := chosen (show rank E v u < back E v from rank_lt e h)
  exact rank_inj a e b

theorem Frame.earlier (g : Frame E n d a) (e : E u v) (l : u < v) (h : v < n) :
    back E u ≤ rank E u v ∧ rank E u v < d :=
  ⟨rank_mono E u l.le,lt_of_lt_of_le (rank_lt e h) (g.degree u (l.trans h))⟩

theorem Frame.back_le (g : Frame E n d a) (h : v < n) : back E v ≤ d :=
  (rank_mono E v h.le).trans (g.degree v h)

end
end Network
