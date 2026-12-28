import FiveFirst

/-! The second jump of size (m+23)/3 and the two neighboring marks. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

theorem second_jump (g : Greedy (rule m) a) (hq : 4 ≤ q)
    (em : m=9*q+4) (er : r=3*q+9) (Y U : ℤ) (ey : Y=3*m+15+r)
    (eu : U=2*m+12+r+m*(r-1)+1) :
    ∃ n : ℕ, (n:ℤ)=16*q+10 ∧
      Land m a n Y r 2 (fun z => z=4*m+14 ∨ z=4*m+15 ∨ z=U) ∧
      Band a 6 (2*m+4) := by
  let X := 2*m+12+r
  have ex : X=2*m+12+r := rfl
  let M := 3*m+11
  have e : M=3*m+11 := rfl
  have hm : 40 ≤ m := by omega
  have hu : M+2*m < U := by nlinarith
  obtain ⟨j,ij,w,b0,h4⟩ := first_jump g hq em er X ex
  have hv : X+2*m+(4-m)*r < 0 := by nlinarith
  obtain ⟨u,b⟩ := w.prepare g (by omega) U (by rw [eu,ex];ring) (by omega)
    (by intro z lo hi;omega) (negative g hv) (by omega)
  obtain ⟨l,t,c,il⟩ := u.until g b (by omega) (M-3) (by omega) (by omega)
    (by intro z lo hi hz;omega)
  have s : Reg m a l (M-3) (fun z => z=M ∨ z=U) := by
    unfold Reg at t ⊢
    exact t.replace (by intro z hz;omega)
  have side := phase_zero s g hm (by omega) (by intro z lo hi;omega)
    (mt (c (M-7) (by omega) (by omega)).mp (by omega))
  unfold Side at side
  have next := side.jump g Y r 2 4 (fun z => z=4*m+14 ∨ z=4*m+15 ∨ z=U)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [ey,e,em,er];unfold dot;ring) h4 (by omega)
    (fun z lo hi hz => (b0 z (by omega) (by omega)).mpr (by omega))
    (by intro z hi;omega)
  exact ⟨_,by omega,next,b0⟩

theorem pair_marks (w : Reg m a n (M-3) (fun z => z=M ∨ z=M+1 ∨ F z))
    (g : Greedy (rule m) a) (hc : Clear F (M-3) (M+3))
    (hole : ¬ Hit a (M-13)) : Land m a (n+2) (M+3) 5 2 F ∧ ¬Hit a M := by
  unfold Reg at w
  rw [show M-3-5=M-8 by omega,show M-3-3=M-6 by omega,
    show M-3-2=M-5 by omega,show M-3+2=M-1 by omega] at w
  have w1 := w.simple g (M-2) (M+2) (fun z => z=M-1 ∨ z=M ∨ z=M+1 ∨ z=M+2 ∨ F z)
    (by omega) (by simp only [hc (M-2) (by omega) (by omega),or_false];omega)
    (by unfold dot;ring) (by omega) (.inl (by omega))
    (by intros;omega) (by intro z _;tauto)
  have w2 := w1.simple g (M+3) (M-13) F
    (by omega) (by simp only [hc (M+3) (by omega) (by omega),or_false];omega)
    (by unfold dot;ring) (by omega) (.inr hole)
    (by intro z l u;left; by_cases hz : F z <;> simp only [hz,or_true,or_false]; omega)
    (by intro z hz;simp only [show z ≠ M-1 by omega,show z ≠ M by omega,
      show z ≠ M+1 by omega,show z ≠ M+2 by omega,show z ≠ M-13 by omega,false_or,or_false])
  refine ⟨?_,w2.hole g (by omega) (by omega)⟩
  unfold Land
  rw [show M+3-5-1-2=M-5 by omega,show M+3-5-1=M-3 by omega,show M+3-5=M-2 by omega]
  exact w2

end SignedGreedy.Five
