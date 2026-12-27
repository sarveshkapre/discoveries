import Middle
namespace SignedGreedy.Six

variable {a : ℕ → ℤ} {n : ℕ} {p q r s t x y X G R Z v : ℤ} {F H : ℤ → Prop}

/-- When the distant mark blocks Z+1 the last five terms shift
into a window whose trial at distance d marks exactly Z+12-3d. -/
theorem leave (g : Greedy rule a) (h : Good X G) (w : Core a n X G Z)
    (stop : Z = X+15*G-14) :
    Frame a (n+9) (Z+6) (Z+8) (Z+9) (Z+10) (Z+12)
      (fun z => z=Z+20 ∨ z=Z+34 ∨ z=Z+18) ∧ Column a X (Z+12) := by
  obtain ⟨w0,h14,h10,col,phase⟩ := w
  have hG := h.1
  have w1 := w0.small g (Z+2) (Z-7) (Plain)
    (by simp only [dot, Far]; omega) (.inr (w0.hole g (by omega)))
    (by intro y lo hi; simp only [dot, Far]; omega)
    (by intro z hz; simp [Plain, Far]; omega)
  have w2 := w1.small g (Z+3) (Z-14) (Plain)
    (by simp [dot, Plain]; omega) (.inr h14)
    (by intro y lo hi; simp [dot, Plain]; omega)
    (by intro z hz; simp [Plain]; omega)
  have w3 := w2.small g (Z+4) (Z+20) (fun z => z=Z+20)
    (by simp [dot, Plain]; omega) (.inl (by omega))
    (by intro y lo hi; simp [dot, Plain]; omega)
    (by intro z hz; simp [Plain])
  have w4 := w3.small g (Z+5) (Z+34) (fun z => z=Z+20 ∨ z=Z+34)
    (by unfold dot; omega) (.inl (by omega))
    (by intro y lo hi; unfold dot; omega)
    (by intro z hz; omega)
  have w5 := w4.small g (Z+6) (Z+18) (fun z => z=Z+20 ∨ z=Z+34 ∨ z=Z+18)
    (by unfold dot; omega) (.inl (by omega))
    (by intro y lo hi; unfold dot; omega)
    (by intro z hz; omega)
  have w6 := w5.small g (Z+8) (Z+1) (fun z => z=Z+20 ∨ z=Z+34 ∨ z=Z+18)
    (by unfold dot; omega) (.inr (w1.hole g (by omega)))
    (by intro y lo hi; unfold dot; omega)
    (by intro z hz; omega)
  have w7 := w6.small g (Z+9) (Z-10) (fun z => z=Z+20 ∨ z=Z+34 ∨ z=Z+18)
    (by unfold dot; omega) (.inr h10)
    (by intro y lo hi; unfold dot; omega)
    (by intro z hz; omega)
  have w8 := w7.small g (Z+10) (Z+7) (fun z => z=Z+20 ∨ z=Z+34 ∨ z=Z+18)
    (by unfold dot; omega) (.inr (w6.hole g (by omega)))
    (by intro y lo hi; unfold dot; omega)
    (by intro z hz; omega)
  have w9 := w8.small g (Z+12) (Z+7) (fun z => z=Z+20 ∨ z=Z+34 ∨ z=Z+18)
    (by unfold dot; omega) (.inr (w6.hole g (by omega)))
    (by intro y lo hi; unfold dot; omega)
    (by intro z hz; omega)
  refine ⟨w9,?_⟩
  intro z lo hi hz
  by_cases le : z ≤ Z
  · exact col z lo le hz
  have poss : z=Z+3 ∨ z=Z+6 ∨ z=Z+9 ∨ z=Z+12 := by omega
  rcases poss with he|he|he|he
  · exact ⟨_,w2.h4.trans he.symm⟩
  · exact ⟨_,w5.h4.trans he.symm⟩
  · exact ⟨_,w7.h4.trans he.symm⟩
  · exact ⟨_,w9.h4.trans he.symm⟩

end SignedGreedy.Six
