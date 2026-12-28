import FiveBand

/-! The six choices after a jump set up the regular pattern. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

def Land (m : ℤ) (a : ℕ → ℤ) (n : ℕ) (X G J : ℤ) (F : ℤ → Prop) :=
  Frame m a n (X-G-1-J) (X-G-1) (X-G) X F

theorem Land.prepare (w : Land m a n X G J F) (g : Greedy (rule m) a)
    (hg : 2 < G) (M : ℤ) (e : M=X+m*G+(4-m)*J-3)
    (hm : X+9 < M) (hf : Clear F X (X+9))
    (ht : ¬Hit a (X+2*m+(4-m)*G)) (small : X+2*m+(4-m)*G < X+3) :
    Reg m a (n+6) (X+9) (fun z => z=M ∨ F z) ∧ Band a X (X+9) := by
  unfold Land at w
  have w1 := w.simple g (X+1) M (fun z => z=M ∨ F z)
    (by omega) (hf _ (by omega) (by omega)) (by rw [e];unfold dot;ring)
    (by omega) (.inl (by omega)) (by intros;omega) (by intro z _; exact or_comm)
  have w2 := w1.simple g (X+3) (X-1) (fun z => z=M ∨ F z)
    (by omega) (not_or.mpr ⟨by omega,hf _ (by omega) (by omega)⟩)
    (by unfold dot;ring) (by omega) (.inr (w.hole g (by omega) (by omega)))
    (by intro z l u; right;rw [show z=X+2 by omega];unfold dot;ring)
    (by intro z hz; simp [show z ≠ X-1 by omega])
  have w3 := w2.simple g (X+4) (X+2*m+(4-m)*G) (fun z => z=M ∨ F z)
    (by omega) (not_or.mpr ⟨by omega,hf _ (by omega) (by omega)⟩)
    (by unfold dot;ring) (by omega) (.inr ht) (by intros;omega)
    (by intro z hz; simp [show z ≠ X+2*m+(4-m)*G by omega])
  have w4 := w3.simple g (X+6) (X+2) (fun z => z=M ∨ F z)
    (by omega) (not_or.mpr ⟨by omega,hf _ (by omega) (by omega)⟩)
    (by unfold dot;ring) (by omega) (.inr (w2.hole g (by omega) (by omega)))
    (by intro z l u;right;rw [show z=X+5 by omega];unfold dot;ring)
    (by intro z hz; simp [show z ≠ X+2 by omega])
  have w5 := w4.simple g (X+7) (X+11) (fun z => z=X+11 ∨ z=M ∨ F z)
    (by omega) (not_or.mpr ⟨by omega,hf _ (by omega) (by omega)⟩)
    (by unfold dot;ring) (by omega) (.inl (by omega)) (by intros;omega)
    (by intro z _;exact or_comm)
  have w6 := w5.simple g (X+9) (X+5) (fun z => z=X+11 ∨ z=M ∨ F z)
    (by omega) (not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,hf _ (by omega) (by omega)⟩⟩)
    (by unfold dot;ring) (by omega) (.inr (w4.hole g (by omega) (by omega)))
    (by intro z l u;right;rw [show z=X+8 by omega];unfold dot;ring)
    (by intro z hz; simp [show z ≠ X+5 by omega])
  have b0 : Band a X X := by
    intro z l u
    rw [show z=X by omega]
    exact iff_of_true ⟨_,w.h3⟩ (by omega)
  have b1 := b0.extend (by omega) ⟨_,w1.h3⟩
    (w2.hole g (by omega) (by omega)) ⟨_,w2.h3⟩
  have b2 := b1.extend (by omega) (by rw [show X+3+1=X+4 by omega];exact ⟨_,w3.h3⟩)
    (w4.hole g (by omega) (by omega)) (by rw [show X+3+3=X+6 by omega];exact ⟨_,w4.h3⟩)
  rw [show X+3+3=X+6 by omega] at b2
  have b3 := b2.extend (by omega) (by rw [show X+6+1=X+7 by omega];exact ⟨_,w5.h3⟩)
    (w6.hole g (by omega) (by omega)) (by rw [show X+6+3=X+9 by omega];exact ⟨_,w6.h3⟩)
  rw [show X+6+3=X+9 by omega] at b3
  refine ⟨?_,b3⟩
  unfold Reg
  rw [show X+9-5=X+4 by omega,show X+9-3=X+6 by omega,
    show X+9-2=X+7 by omega,show X+9+2=X+11 by omega]
  exact w6

end SignedGreedy.Five
