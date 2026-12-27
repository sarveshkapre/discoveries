import Enter
namespace SignedGreedy.Six

variable {a : ℕ → ℤ} {n : ℕ} {p q r s t x y X G R Z v : ℤ} {F H : ℤ → Prop}

/-- Through the long middle stretch each six candidate positions give
three successes. The persistent distant marks miss all three. -/
theorem advance (g : Greedy rule a) (h : Good X G) (w : Core a n X G R)
    (stop : R+6 ≤ X+15*G-14) : Core a (n+3) X G (R+6) := by
  obtain ⟨w0,_,_,col,phase⟩ := w
  obtain ⟨hG,even,unit,hX⟩ := h
  have avoid : (2*G-2)%6 = 0 ∨ (2*G-2)%6 = 2 := by omega
  have w1 := w0.small g (R+1) (R-4) (Far X G)
    (by simp only [dot, Far]; omega) (.inr (w0.hole g (by omega)))
    (by intro y lo hi; simp only [dot, Far]; omega)
    (by intro z hz; simp only [Far]; omega)
  have w2 := w1.small g (R+3) (R-2) (Far X G)
    (by simp only [dot, Far]; omega) (.inr (w0.hole g (by omega)))
    (by intro y lo hi; simp only [dot, Far]; omega)
    (by intro z hz; simp only [Far]; omega)
  have w3 := w2.small g (R+6) (R-2) (Far X G)
    (by simp only [dot, Far]; omega) (.inr (w0.hole g (by omega)))
    (by intro y lo hi; simp only [dot, Far]; omega)
    (by intro z hz; simp only [Far]; omega)
  refine ⟨?_,w0.hole g (by omega),w0.hole g (by omega),?_,by omega⟩
  · rw [show R+6-9=R-3 by omega,show R+6-6=R by omega,
      show R+6-5=R+1 by omega,show R+6-3=R+3 by omega]
    exact w3
  · intro z lo hi hz
    by_cases le : z ≤ R
    · exact col z lo le hz
    have poss : z=R+3 ∨ z=R+6 := by omega
    rcases poss with he|he
    · exact ⟨_,w2.h4.trans he.symm⟩
    · exact ⟨_,w3.h4.trans he.symm⟩

/-- Traverse exactly the required number of complete blocks. -/
theorem traverse (g : Greedy rule a) (h : Good X G) (w : Start a n X G) :
    Core a (n+9+3*((15*G-30)/6).toNat) X G (X+15*G-14) := by
  have walk (j : ℕ) (hj : 6*(j:ℤ) ≤ 15*G-30) :
      Core a (n+9+3*j) X G (X+16+6*j) := by
    induction j with
    | zero => simpa using enter g h w
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc, Nat.cast_succ,
        show X+16+6*((j:ℤ)+1) = X+16+6*j+6 by omega]
      exact advance g h (ih (by omega)) (by omega)
  obtain ⟨hG,even,_,_⟩ := h
  have hlen : 6*(((15*G-30)/6).toNat:ℤ) = 15*G-30 := by omega
  have done := walk ((15*G-30)/6).toNat hlen.le
  rwa [show X+16+6*(((15*G-30)/6).toNat:ℤ) = X+15*G-14 by omega] at done

end SignedGreedy.Six
