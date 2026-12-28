import FiveSecond
import FiveReturn

/-! The gap of size 9q² + 20q + 16 clears all the remaining marks. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

theorem third_jump (g : Greedy (rule m) a) (hq : 4 ≤ q)
    (em : m=9*q+4) (E V : ℤ) (ee : E=4*m+14) (ev : V=E+27*q*q+69*q+39) :
    ∃ n : ℕ, (n:ℤ)=20*q+6 ∧
      Land m a n (E+3) 5 2 (fun z => z=V ∨ z=V-7) ∧
      ¬Hit a E ∧ ¬Hit a (m+37) := by
  let r := 3*q+9
  let Y := 3*m+15+r
  have er : r=3*q+9 := rfl
  have ey : Y=3*m+15+r := rfl
  have far : E+3*m+20 < V := by nlinarith
  obtain ⟨j,ij,w,b0⟩ := second_jump g hq em er Y (V-7) ey
    (by rw [ev,ee,em,er];ring)
  have hv : Y+2*m+(4-m)*r < 0 := by nlinarith
  obtain ⟨u,b⟩ := w.prepare g (by omega) V (by rw [ey,ev,ee,em,er];ring) (by omega)
    (by intro z lo hi;omega) (negative g hv) (by omega)
  obtain ⟨l,t,c,il⟩ := u.until g b (by omega) (E-3) (by omega) (by omega)
    (by intro z lo hi hz;omega)
  have s : Reg m a l (E-3) (fun z => z=E ∨ z=E+1 ∨ z=V ∨ z=V-7) := by
    unfold Reg at t ⊢
    exact t.replace (by intro z hz;omega)
  obtain ⟨lands,hole⟩ := pair_marks s g (by intro z lo hi;omega)
    (mt (c (E-13) (by omega) (by omega)).mp (by omega))
  exact ⟨_,by omega,lands,hole,mt (b0 (m+37) (by omega) (by omega)).mp (by omega)⟩

theorem initial (g : Greedy (rule (9*q+4)) a) (hq : 4 ≤ q) :
    ∃ n : ℕ, (n:ℤ)+3 = 18*(q*q)+66*q+37 ∧
      Start (9*q+4) a n (36*(q*q)+125*q+90) (9*q*q+20*q+16) := by
  let m := 9*q+4
  let E := 4*m+14
  let V := E+27*(q*q)+69*q+39
  let G := 9*(q*q)+20*q+16
  let X := 36*(q*q)+125*q+90
  have em : m=9*q+4 := rfl
  have ee : E=4*m+14 := rfl
  have ev : V=E+27*(q*q)+69*q+39 := rfl
  have eg : G=9*(q*q)+20*q+16 := rfl
  have ex : X=36*(q*q)+125*q+90 := rfl
  have sq' : 4*q ≤ q*q := by nlinarith
  have sq : 16 ≤ q*q := by nlinarith
  have hm : 40 ≤ m := by omega
  have far : E+3*m+20 < V := by omega
  obtain ⟨j,ij,w,hole,h37⟩ := third_jump g hq em E V ee (by rw [ev];ring)
  obtain ⟨u,b⟩ := w.prepare g (by decide) (E+8+3*m) (by ring) (by omega)
    (by intro z lo hi;omega)
    (by rw [show E+3+2*m+(4-m)*5=m+37 by omega];exact h37) (by omega)
  obtain ⟨l,t,c,il⟩ := u.until g b (by omega) (V-3) (by omega) (by omega)
    (by intro z lo hi hz;omega)
  have s : Reg m a l (V-3) (fun z => z=V ∨ empty z) := by
    unfold Reg at t ⊢
    exact t.replace (by intro z hz;simp only [empty,or_false];omega)
  have side := phase_zero s g hm (by simp [empty]) (fun _ _ _ f => f)
    (mt (c (V-7) (by omega) (by omega)).mp (by omega))
  have ready := side.finish g hm (by simp [empty])
    (mt (c (V+13-2*m) (by omega) (by omega)).mp (by omega))
  have lands := ready.jump g hm (by left;rfl) X G E empty (by omega) (by omega)
    (by simp only [empty,or_false];omega)
    (by rw [mul_zero];omega) hole
    (fun z lo hi hz => (c z (by omega) hi).mpr (by omega))
    (by intro z hz; simp [empty];omega)
  rw [show 9*q*q+20*q+16=G by rw [eg];ring]
  exact ⟨_,by omega,⟨hm,by omega,by omega,by omega,lands⟩⟩

end SignedGreedy.Five
