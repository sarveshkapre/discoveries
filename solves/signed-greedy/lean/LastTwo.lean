import TwoLocal
import FourHoles

/-!
A rule of sum one and length at most five, ending in 2 or -2,
has eventually periodic gaps. The argument uses a finite grid, so
it gives a contradiction entirely inside the ordinary sequence.
-/

namespace SignedGreedy

theorem periodic_of_two {r : Rule} {a : ℕ → ℤ} (g : Greedy r a) (hs : r.total = 1)
    (hu : |r.u| = 2) (hw : r.h ≤ 4) : PeriodicGaps a := by
  by_contra bad
  let D := (8*(r.weight+1)).toNat+30
  let P := 12*D
  have dp : 30 ≤ D := by unfold D; omega
  have hd : 8*(r.weight+1) ≤ D := by unfold D; omega
  have size : P = 12*D := rfl
  obtain ⟨z,raw⟩ := long_grid g hs bad P (by omega)
  rw [hu] at raw
  obtain ⟨s,sz⟩ := raw 0 le_rfl (by omega)
  simp only [mul_zero,add_zero] at sz
  rw [← sz] at raw
  have steps := (grid_steps g s P raw).2
  have marks := grid_marks g hs hw s P D hd raw
  have shift (j) (jl : s+2*D ≤ j) (ju : j ≤ s+8*D) : a (j+3) = a j+4 := by
    have h := local_two g hs hu hw (a s) (j-1)
      (by
        intro k hk
        rw [show j-1+k = s+(j-1+k-s) by omega]
        exact steps _ (by omega))
      (by
        intro k hk
        rw [show j-1+k = s+(j-1+k-s) by omega]
        exact (marks _ (by omega) (by omega)).2)
    rwa [show j-1+1=j by omega] at h
  apply four_holes g hs (i := s+5*D) (by omega) (by omega) shift
  intro k hk
  have ab := (marks (5*D+k) (by omega) (by omega)).1
  rw [← Nat.add_assoc,abs_le] at ab
  have lo := g.mono.monotone (show s+5*D ≤ s+5*D+k by omega)
  have hi := g.mono.monotone (show s+5*D+k ≤ s+5*D+2 by omega)
  have first := (steps (5*D) (by omega)).1
  have second := (steps (5*D+1) (by omega)).1
  rw [← Nat.add_assoc] at second
  unfold gap at first second
  rw [show s+5*D+1+1=s+5*D+2 by omega] at second
  have x : |r.old a (s+5*D+k)-a (s+5*D)| ≤ (D:ℤ)+4 := by
    rw [abs_le]; omega
  omega

end SignedGreedy
