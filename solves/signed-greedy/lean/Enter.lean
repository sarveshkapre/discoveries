import Frame
namespace SignedGreedy.Six

variable {a : ℕ → ℤ} {n : ℕ} {p q r s t x y X G R Z v : ℤ} {F H : ℤ → Prop}

/-- Scanning the first sixteen leaves nine new terms. -/
theorem enter (g : Greedy rule a) (h : Good X G) (w0 : Start a n X G) :
    Core a (n+9) X G (X+16) := by
  obtain ⟨hG,even,unit,hX⟩ := h
  unfold Start at w0
  have w1 := w0.small g (X+1) (X-16*G+14) (Plain)
    (by simp [dot, Plain]; omega) (.inr (by rintro ⟨j,he⟩; have := g.lower j; omega))
    (by intro y lo hi; simp [dot, Plain]; omega)
    (by intro z hz; simp [Plain]; omega)
  have w2 := w1.small g (X+3) (X-2) (Plain)
    (by simp [dot, Plain]; omega) (.inr (w0.hole g (by omega)))
    (by intro y lo hi; simp [dot, Plain]; omega)
    (by intro z hz; simp [Plain]; omega)
  have w3 := w2.small g (X+4) (X+2*G-2) (fun z => z=X+2*G-2)
    (by simp [dot, Plain]; omega) (.inl (by omega))
    (by intro y lo hi; simp [dot, Plain]; omega)
    (by intro z hz; simp [Plain])
  have w4 := w3.small g (X+5) (X+15*G-13) (Far X G)
    (by simp [dot]; omega) (.inl (by omega))
    (by intro y lo hi; simp [dot]; omega)
    (by intro z hz; simp [Far])
  have w5 := w4.small g (X+7) (X+2) (Far X G)
    (by simp [dot, Far]; omega) (.inr (w2.hole g (by omega)))
    (by intro y lo hi; simp [dot, Far]; omega)
    (by intro z hz; simp [Far]; omega)
  have w6 := w5.small g (X+10) (X-2) (Far X G)
    (by simp [dot, Far]; omega) (.inr (w0.hole g (by omega)))
    (by intro y lo hi; simp [dot, Far]; omega)
    (by intro z hz; simp [Far]; omega)
  have w7 := w6.small g (X+11) (X-24) (Far X G)
    (by simp [dot, Far]; omega) (.inr (w0.hole g (by omega)))
    (by intro y lo hi; simp [dot, Far]; omega)
    (by intro z hz; simp [Far]; omega)
  have w8 := w7.small g (X+13) (X+8) (Far X G)
    (by simp [dot, Far]; omega) (.inr (w6.hole g (by omega)))
    (by intro y lo hi; simp [dot, Far]; omega)
    (by intro z hz; simp [Far]; omega)
  have w9 := w8.small g (X+16) (X+8) (Far X G)
    (by simp [dot, Far]; omega) (.inr (w6.hole g (by omega)))
    (by intro y lo hi; simp [dot, Far]; omega)
    (by intro z hz; simp [Far]; omega)
  refine ⟨?_,w2.hole g (by omega),w5.hole g (by omega),?_,by omega⟩
  · rw [show X+16-9=X+7 by omega,show X+16-6=X+10 by omega,
        show X+16-5=X+11 by omega,show X+16-3=X+13 by omega]
    exact w9
  · intro z lo hi hz
    have poss : z=X+1 ∨ z=X+4 ∨ z=X+7 ∨ z=X+10 ∨ z=X+13 ∨ z=X+16 := by omega
    rcases poss with he|he|he|he|he|he
    · exact ⟨_,w1.h4.trans he.symm⟩
    · exact ⟨_,w3.h4.trans he.symm⟩
    · exact ⟨_,w5.h4.trans he.symm⟩
    · exact ⟨_,w6.h4.trans he.symm⟩
    · exact ⟨_,w8.h4.trans he.symm⟩
    · exact ⟨_,w9.h4.trans he.symm⟩

end SignedGreedy.Six
