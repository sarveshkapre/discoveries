import Sharing.Three.Match

/-! # A private observer sees zero change in every selected coordinate
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable {z : Fin n → F} {s : ExtraKey F} {r : Tape F n}
variable {u : Fin n → Plane F} {l a b : Fin n → F} {q : Edge n → F}
variable (x : PlanePlan T I z s.2 u l) (y : ScalarPlan T I s.1 a b q)

include x y

theorem rest_want (h : Shape T) (m : e ∈ back T v) (d : Sink T v) (o : v ∈ I) :
    rest z T s (realize T u l a b q) e = 0 := by
  have a' : last e ∈ I := by rwa [advancing m]
  have w : ¬Ordinary T e := by rw [Ordinary,advancing m]; exact not_not.mpr d
  have c := x.2 e ⟨(in_back.mp m).1,Or.inr a'⟩
  rw [area,if_neg w] at c
  simp only [rest,give,core_want x y h,entry,read_tilt u l a b q h,c,sub_self]

theorem dues_want (h : Shape T) (o : v ∈ I) (d : Sink T v) :
    dues z T s (realize T u l a b q) v = s.1 := by
  simp only [dues,core_want x y h]
  exact Eq.trans (sum_congr rfl (fun _ m ↦ read_fee u l a b q h d m)) (y.joint v o d)

theorem packet_want (h : Shape T) (o : v ∈ I) : packet z T s (realize T u l a b q) v = 0 := by
  by_cases d : Sink T v
  · obtain ⟨f,g,_⟩ := two le_rfl d
    rw [packet,if_pos d,dues_want x y h o d,sub_self,rest_want x y h f d o,
      rest_want x y h g d o]
    rfl
  rw [packet,if_neg d,core_want x y h]
  change ((a v,u v),b v,l v) = _
  rw [(y.fixed _ o).1,(x.1 _ o).1,(y.fixed _ o).2,(x.1 _ o).2]
  rfl

theorem fixed_book (h : Shape T) (o : i ∈ I) (m : Initial T i) (j : Fin n) :
    book T (realize T u l a b q) i j = 0 := by
  unfold book
  split
  · next t =>
    have ne : ¬ FirstPair T {j,i} := by rw [Finset.pair_comm]; exact t.2
    simp only [realize,if_neg ne,if_neg (later_clock m (noninitial h)).ne]
    exact y.hidden _ i (by simp) o
  have z' := y.hidden ({i,j} : Edge n) i (by simp) o
  simp [realize,(x.1 _ o).2,(y.fixed _ o).2,z']

theorem silent_want (h : Shape T) : Silent z T s (realize T u l a b q) I := by
  intro i o p m
  rcases p with _|c|d|j
  · simp [send,packet_want x y h o]
  · cases c <;> simp [send,packet_want x y h o]
  · cases d <;> simp [send,packet_want x y h o]
  have k : Initial T i := by by_contra w; simp [places,w] at m
  exact fixed_book x y h o k _

omit x y in
theorem private_shift (h : Shape T) (inj : Function.Injective z) (odd : (2:F) ≠ 0)
    (no : ¬wins T I) (s : ExtraKey F) : ∃ r, Silent z T s r I := by
  obtain ⟨u,l,p⟩ := plane_solution h inj odd no s.2
  obtain ⟨a,b,q,r⟩ := scalar_solution h no s.1
  exact ⟨_,silent_want p r h⟩

end
end Three
