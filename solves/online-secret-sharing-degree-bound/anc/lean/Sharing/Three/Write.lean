import Sharing.Three.Storage

/-! # Independent changes fit in the physical slots
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem initial_early (h : Shape T) (a : Initial T i) : Early i := by
  by_contra l
  rw [Initial, terminal l, h.2.1] at a
  contradiction

theorem noninitial (h : Shape T) : ¬ Initial T (clock T) := by
  let v : Fin n := (univ : Edge n).max' univ_nonempty
  have m : ¬ Initial T v := by
    have eq : past T v = T := by
      ext e
      rw [in_past]
      exact and_iff_left (le_max' _ _ (mem_univ _))
    rw [Initial,eq,h.2.1]
    decide
  exact (clock_data m).2

theorem no_opening (t : FirstTriple T e) (p : Edge n) : ¬FirstPair T p := by
  intro a
  have b := t.2
  rw [t.1.unique a.1,a.2] at b
  contradiction

variable (u : Fin n → Plane F) (l a b : Fin n → F) (q : Edge n → F)

omit [Field F] in
theorem at_clock (h : Shape T) (m : Initial T i) :
    book T (realize T u l a b q) i (clock T) = if Mated T i then b i else l i := by
  have ne : ¬ FirstPair T {i,clock T} :=
    fun p ↦ noninitial h ((show Mated T (clock T) from ⟨_,p,by simp⟩).first)
  have y := later_clock m (noninitial h)
  rw [book,if_neg (fun z ↦ y.not_gt z.1)]
  simp only [realize,if_neg ne,if_true]

omit [Field F] in
theorem read_tilt (h : Shape T) (i : Fin n) :
    tilt T (realize T u l a b q) i = l i := by
  by_cases m : Initial T i
  case neg => rw [tilt, if_neg m]; rfl
  rw [tilt,if_pos m]
  by_cases d : Mated T i
  · have p := (partner_data d).2
    rw [if_pos d,book,if_neg (fun z ↦ z.2 p)]
    simp only [realize,if_pos p]
  rw [if_neg d,at_clock u l a b q h m,if_neg d]

omit [Field F] in
theorem read_spare (h : Shape T) (d : Tall T i) :
    spare T (realize T u l a b q) i = b i := by
  by_cases m : Initial T i
  case neg => rw [spare, if_neg m]; rfl
  have y : Mated T i := d.resolve_left (not_not.mpr m)
  rw [spare,if_pos m,at_clock u l a b q h m,if_pos y]

omit [Field F] in
theorem read_rate (h : Shape T) (e : Edge n) (i : Fin n) :
    rate T e i (a i) (spare T (realize T u l a b q) i) = rate T e i (a i) (b i) := by
  unfold rate
  split
  · next y => exact read_spare _ _ _ _ _ h y.2
  rfl

theorem read_inner (h : Shape T) (m : p ∈ inner T e) :
    mask (realize T u l a b q) p = q p := by
  rw [inner] at m
  split at m
  · next t =>
    obtain ⟨i,x,j,y,ne,rfl⟩ := Extra.crossing.mp m
    exact both_initial _ _ _ _ _ (t.1.2.before (le_last x)) (t.1.2.before (le_last y))
      (noninitial h) ne (no_opening t _)
  exact (notMem_empty p m).elim

theorem read_fee (h : Shape T) (s : Sink T v) (m : p ∈ outside T v) :
    fee T v p a (mask (realize T u l a b q)) = fee T v p a q := by
  unfold fee
  split
  · rfl
  next f =>
    obtain ⟨i,x,j,y,ne,rfl⟩ := Extra.crossing.mp m
    exact both_initial _ _ _ _ _ (sink_initial h s (left_lt s x))
      (sink_initial h s (right_lt s y)) (at_two s) ne f

end
end Three
