import FivePrepare

/-! The two phases of an obstruction and the marks left by each. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

def Side (m : ℤ) (a : ℕ → ℤ) (n : ℕ) (M : ℤ) (F : ℤ → Prop) :=
  Frame m a n (M-2) (M+1) (M+3) (M+4)
    (fun z => z=M+m+3 ∨ z=M+m+4 ∨ F z)

def Ready (m : ℤ) (a : ℕ → ℤ) (n : ℕ) (M p : ℤ) (F : ℤ → Prop) :=
  Frame m a n (M+1-2*p) (M+3-p) (M+4-p) (M+5-p) F

/-- The phase zero row, excluding the last choice. An additional mark
at M-1 or any earlier position except M-2 has no effect. -/
theorem phase_zero (w : Reg m a n (M-3) (fun z => z=M ∨ F z)) (g : Greedy (rule m) a)
    (hm : 40 ≤ m) (hf : ¬F (M-2)) (hc : Clear F M (M+4))
    (hole : ¬ Hit a (M-7)) : Side m a (n+4) M F := by
  unfold Reg at w
  rw [show M-3-5=M-8 by omega,show M-3-3=M-6 by omega,
    show M-3-2=M-5 by omega,show M-3+2=M-1 by omega] at w
  have w1 := w.simple g (M-2) (M+2) (fun z => z=M-1 ∨ z=M ∨ z=M+2 ∨ F z)
    (by omega) (by simp only [hf,or_false];omega) (by unfold dot;ring)
    (by omega) (.inl (by omega)) (by intros;omega) (by intro z hz; tauto)
  have w2 := w1.simple g (M+1) (M-7) (fun z => z=M+2 ∨ F z)
    (by omega) (by simp only [hc (M+1) (by omega) (by omega),or_false];omega)
    (by unfold dot;ring) (by omega) (.inr hole)
    (by intro z l h;left; by_cases e : z=M;exact .inr (.inl e);exact .inl (by omega))
    (by intro z hz; simp [show z ≠ M-1 by omega,show z ≠ M by omega,show z ≠ M-7 by omega])
  have w3 := w2.simple g (M+3) (M+m+3) (fun z => z=M+m+3 ∨ F z)
    (by omega) (by simp only [hc (M+3) (by omega) (by omega),or_false];omega)
    (by unfold dot;ring) (by omega) (.inl (by omega))
    (by intro z l h;left;left;omega)
    (by intro z hz; simp only [show z ≠ M+2 by omega,false_or];exact or_comm)
  exact w3.simple g (M+4) (M+m+4) (fun z => z=M+m+3 ∨ z=M+m+4 ∨ F z)
    (by omega) (by simp only [hc (M+4) (by omega) (by omega),or_false];omega)
    (by unfold dot;ring) (by omega) (.inl (by omega))
    (by intros;omega) (by intro z hz;tauto)

theorem Side.finish (w : Side m a n M F) (g : Greedy (rule m) a)
    (hm : 40 ≤ m) (hf : ¬ F (M+5)) (hole : ¬ Hit a (M+13-2*m)) :
    Ready m a (n+1) M 0 (fun z => z=M+m+3 ∨ z=M+m+4 ∨ F z) := by
  unfold Side at w
  unfold Ready
  simp only [mul_zero,sub_zero]
  exact w.simple g (M+5) (M+13-2*m) (fun z => z=M+m+3 ∨ z=M+m+4 ∨ F z)
    (by omega) (by simp only [hf,or_false];omega)
    (by unfold dot;ring) (by omega) (.inr hole) (by intros;omega)
    (by intro z hz; simp [show z ≠ M+13-2*m by omega])

theorem phase_one (w : Reg m a n (M-1) (fun z => z=M ∨ F z)) (g : Greedy (rule m) a)
    (hm : 40 ≤ m) (hc : Clear F M (M+4)) (hole : ¬ Hit a (M+8-m)) :
    Ready m a (n+3) M 1 (fun z => z=M+2*m+3 ∨ F z) := by
  unfold Reg at w
  rw [show M-1-5=M-6 by omega,show M-1-3=M-4 by omega,
    show M-1-2=M-3 by omega,show M-1+2=M+1 by omega] at w
  have w1 := w.simple g (M+2) (M-2) F
    (by omega) (by simp only [hc (M+2) (by omega) (by omega),or_false];omega)
    (by unfold dot;ring) (by omega) (.inr (w.hole g (by omega) (by omega)))
    (by intro z l h;left; by_cases e : z=M;exact .inr (.inl e);exact .inl (by omega))
    (by intro z hz; simp [show z ≠ M+1 by omega,show z ≠ M by omega,show z ≠ M-2 by omega])
  have w2 := w1.simple g (M+3) (M+2*m+3) (fun z => z=M+2*m+3 ∨ F z)
    (by omega) (hc _ (by omega) (by omega))
    (by unfold dot;ring) (by omega) (.inl (by omega))
    (by intros;omega) (by intro z _;exact or_comm)
  unfold Ready
  rw [show M+1-2*1=M-1 by omega,show M+3-1=M+2 by omega,
    show M+4-1=M+3 by omega,show M+5-1=M+4 by omega]
  exact w2.simple g (M+4) (M+8-m) (fun z => z=M+2*m+3 ∨ F z)
    (by omega) (by simp only [hc (M+4) (by omega) (by omega),or_false];omega)
    (by unfold dot;ring) (by omega) (.inr hole)
    (by intros;omega)
    (by intro z hz;simp [show z ≠ M+8-m by omega])

end SignedGreedy.Five
