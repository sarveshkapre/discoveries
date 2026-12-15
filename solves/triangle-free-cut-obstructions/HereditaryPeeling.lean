import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Basic

/-!
A hereditary cost of at most |D|/t is encoded by the existence of cuts
and an oriented list covering every internal edge at that cost. Orientations
may be arbitrary. The color count holds for every induced subgraph.
-/

namespace HereditaryPeeling
open Finset
variable {A : Type} [DecidableEq A]
variable (E : A → A → Prop)

def Proper (D : Finset A) (f : A → ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, E x y → f x ≠ f y

def Paint (D : Finset A) (k : ℕ) : Prop :=
  ∃ f : A → ℕ, (∀ x ∈ D, f x < k) ∧ Proper E D f

def Cheap (V : Finset A) (t : ℕ) : Prop :=
  ∀ D ⊆ V, ∃ (f : A → ℕ) (F : Finset (A × A)),
    (∀ x ∈ D, f x < 2) ∧ F.card * t ≤ D.card ∧
    (∀ e ∈ F, e.1 ∈ D ∧ e.2 ∈ D ∧ E e.1 e.2) ∧
    (∀ x ∈ D, ∀ y ∈ D, E x y → f x = f y → (x,y) ∈ F ∨ (y,x) ∈ F)

variable {E} {V : Finset A} {t : ℕ}

omit [DecidableEq A] in
theorem small (h : Cheap E V t) (D : Finset A) (sub : D ⊆ V)
    (bound : D.card < t) : Paint E D 2 := by
  obtain ⟨f,F,two,cost,_,cover⟩ := h D sub
  refine ⟨f,two,?_⟩
  intro x hx y hy e eq
  have pos : 1 ≤ F.card := card_pos.mpr (by
    rcases cover x hx y hy e eq with a | a
    · exact ⟨_,a⟩
    · exact ⟨_,a⟩)
  have := Nat.mul_le_mul_right t pos
  rw [Nat.one_mul] at this
  omega

theorem no_triangle (h : Cheap E V t) (ht : 3 < t)
    {v x y : A} (hv : v ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (vx : E v x) (vy : E v y) (xy : E x y) : False := by
  let D : Finset A := {v,x,y}
  have sub : D ⊆ V := by
    intro z hz
    simp only [D,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have vd : v ∈ D := by simp [D]
  have xd : x ∈ D := by simp [D]
  have yd : y ∈ D := by simp [D]
  have len : D.card < t := by
    have q := card_insert_le v ({x,y} : Finset A)
    have p := card_insert_le x ({y} : Finset A)
    rw [card_singleton] at p
    unfold D
    omega
  obtain ⟨f,b,c⟩ := small h D sub len
  have := b v vd
  have := b x xd
  have := b y yd
  have := c v vd x xd vx
  have := c v vd y yd vy
  have := c x xd y yd xy
  omega

theorem split (h : Cheap E V t) (ht : 3 < t) (D : Finset A) (sub : D ⊆ V)
    (sym : ∀ x y, E x y → E y x) :
    ∃ U ⊆ D, U.card * t ≤ D.card ∧ Paint E (D \ U) 2 ∧
      (U.card ≤ t → Paint E U 2) := by
  classical
  obtain ⟨f,F,two,cost,inside,cover⟩ := h D sub
  by_cases empty : F = ∅
  · refine ⟨∅,empty_subset _,by simp,?_,fun _ => small h _ (empty_subset _) (by simp; omega)⟩
    rw [sdiff_empty]
    refine ⟨f,two,?_⟩
    intro x hx y hy e eq
    simpa [empty] using cover x hx y hy e eq
  obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr empty
  let v := b.1
  have hv : v ∈ V := sub (inside b hb).1
  let pick : A × A → A := fun e => if E v e.1 then e.2 else e.1
  let U := F.image pick
  have hu : U ⊆ D := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨left,right,_⟩ := inside e he
    unfold pick
    split <;> assumption
  have free : ∀ x ∈ U, ¬ E v x := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨left,right,adj⟩ := inside e he
    unfold pick
    split
    · rename_i h1
      intro h2
      exact no_triangle h ht hv (sub left) (sub right) h1 h2 adj
    · assumption
  have used : v ∈ U := by
    have loop : ¬ E v v := fun e => no_triangle h ht hv hv hv e e e
    exact mem_image.mpr ⟨b,hb,by simp [pick,v] at loop ⊢; simp [loop]⟩
  have hits : ∀ x y, (x,y) ∈ F → x ∈ U ∨ y ∈ U := by
    intro x y edge
    have hit : pick (x,y) ∈ U := mem_image_of_mem pick edge
    by_cases eq : E v x
    · exact Or.inr (by simpa [pick,eq] using hit)
    · exact Or.inl (by simpa [pick,eq] using hit)
  refine ⟨U,hu,le_trans (Nat.mul_le_mul_right _ card_image_le) cost,?_,?_⟩
  · refine ⟨f,fun x hx => two x (mem_sdiff.mp hx).1,?_⟩
    intro x hx y hy e eq
    obtain ⟨xd,xu⟩ := mem_sdiff.mp hx
    obtain ⟨yd,yu⟩ := mem_sdiff.mp hy
    rcases cover x xd y yd e eq with m | m
    · exact (hits x y m).elim xu yu
    · exact (hits y x m).elim yu xu
  · intro size
    obtain ⟨g,bg,cg⟩ := small h (U.erase v) (Subset.trans (erase_subset v U)
      (Subset.trans hu sub)) (lt_of_lt_of_le (card_erase_lt_of_mem used) size)
    refine ⟨fun x => if x = v then 0 else g x,?_,?_⟩
    · intro x hx
      by_cases p : x = v
      · simp [p]
      · simpa [p] using bg x (mem_erase.mpr ⟨p,hx⟩)
    · intro x hx y hy e
      have p : x ≠ v := by rintro rfl; exact free y hy e
      have q : y ≠ v := by rintro rfl; exact free x hx (sym _ _ e)
      simpa [p,q] using cg x (mem_erase.mpr ⟨p,hx⟩) y (mem_erase.mpr ⟨q,hy⟩) e

theorem combine {D U : Finset A} {k : ℕ}
    (p : Paint E (D \ U) 2) (q : Paint E U k) : Paint E D (k + 2) := by
  obtain ⟨f,bf,cf⟩ := p
  obtain ⟨g,bg,cg⟩ := q
  refine ⟨fun x => if x ∈ U then g x else k + f x,?_,?_⟩
  · intro x hx
    by_cases u : x ∈ U
    · simpa [u] using lt_trans (bg x u) (show k < k+2 by omega)
    · have := bf x (mem_sdiff.mpr ⟨hx,u⟩)
      simp only [u,ite_false]
      omega
  · intro x hx y hy e
    by_cases u : x ∈ U <;> by_cases v : y ∈ U <;> simp only [u,v,ite_true,ite_false]
    · exact cg x u y v e
    · have := bg x u
      omega
    · have := bg y v
      omega
    · have := cf x (mem_sdiff.mpr ⟨hx,u⟩) y (mem_sdiff.mpr ⟨hy,v⟩) e
      omega

theorem polynomial (h : Cheap E V t) (ht : 3 < t)
    (sym : ∀ x y, E x y → E y x) (r : ℕ) (D : Finset A)
    (sub : D ⊆ V) (bound : D.card ≤ t ^ (r+2)) : Paint E D (2*r+4) := by
  induction r generalizing D with
  | zero =>
    obtain ⟨U,_,cost,p,q⟩ := split h ht D sub sym
    have le : U.card ≤ t := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
      exact le_trans cost (by simpa [Nat.pow_succ] using bound)
    exact combine p (q le)
  | succ r ih =>
    obtain ⟨U,u,cost,p,_⟩ := split h ht D sub sym
    have le : U.card ≤ t ^ (r+2) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
      rw [← Nat.pow_succ]
      exact le_trans cost bound
    have combined := combine p (ih U (Subset.trans u sub) le)
    convert combined using 1

theorem square (h : Cheap E V t) (ht : 3 < t)
    (sym : ∀ x y, E x y → E y x)
    (bound : V.card ≤ t ^ 2) : Paint E V 4 :=
  polynomial h ht sym 0 V (Subset.refl _) bound

theorem below_half (h : Cheap E V t)
    (bound : 2 * V.card < t * t) : Paint E V 3 := by
  obtain ⟨f,F,two,cost,inside,cover⟩ := h V (Subset.refl _)
  let D := F.image Prod.fst ∪ F.image Prod.snd
  have sub : D ⊆ V := by
    intro x hx
    rcases mem_union.mp hx with a | a
    · obtain ⟨e,he,rfl⟩ := mem_image.mp a
      exact (inside e he).1
    · obtain ⟨e,he,rfl⟩ := mem_image.mp a
      exact (inside e he).2.1
  have lim : D.card < t := by
    have upper : D.card ≤ 2 * F.card := by
      rw [Nat.two_mul]
      exact le_trans (card_union_le _ _) (Nat.add_le_add card_image_le card_image_le)
    have le := Nat.mul_le_mul_right t upper
    rw [Nat.mul_assoc] at le
    by_contra! bad
    have := Nat.mul_le_mul_right t bad
    omega
  obtain ⟨g,b,c⟩ := small h D sub lim
  let U := D.filter fun x => g x = 0
  have hit : ∀ x y, (x,y) ∈ F → x ∈ U ∨ y ∈ U := by
    intro x y xy
    have xd : x ∈ D := mem_union_left _ (mem_image_of_mem Prod.fst xy)
    have yd : y ∈ D := mem_union_right _ (mem_image_of_mem Prod.snd xy)
    have ne := c x xd y yd (inside _ xy).2.2
    have := b x xd
    have := b y yd
    by_cases eq : g x = 0
    · exact Or.inl (mem_filter.mpr ⟨xd,eq⟩)
    · exact Or.inr (mem_filter.mpr ⟨yd,by omega⟩)
  have mono : Paint E U 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro x hx y hy e _
    obtain ⟨xd,x0⟩ := mem_filter.mp hx
    obtain ⟨yd,y0⟩ := mem_filter.mp hy
    exact c x xd y yd e (x0.trans y0.symm)
  apply combine _ mono
  refine ⟨f,fun x hx => two x (mem_sdiff.mp hx).1,?_⟩
  intro x hx y hy e eq
  obtain ⟨xd,xu⟩ := mem_sdiff.mp hx
  obtain ⟨yd,yu⟩ := mem_sdiff.mp hy
  rcases cover x xd y yd e eq with m | m
  · exact (hit x y m).elim xu yu
  · exact (hit y x m).elim yu xu

#print axioms below_half
#print axioms small
#print axioms no_triangle
#print axioms split
#print axioms combine
#print axioms polynomial
#print axioms square
end HereditaryPeeling
