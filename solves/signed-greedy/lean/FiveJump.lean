import FivePhases

/-! Jump across an occupied progression, landing at the first hole. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

theorem Frame.jump (w : Frame m a n p q r s F) (g : Greedy (rule m) a)
    (X G J v : ℤ) (H : ℤ → Prop) (advance : s < X) (eq : X=s+G)
    (last : s=r+1) (before : r=q+J) (clear : ¬ F X) (e : dot m p q r s X = v)
    (hole : ¬ Hit a v) (le : v+3*(G-1) ≤ s)
    (block : ∀ z, v < z → z ≤ v+3*(G-1) → (z-v)%3=0 → Hit a z)
    (future : ∀ z, X < z → (F z ↔ H z)) : Land m a (n+1) X G J H := by
  unfold Land
  rw [show X-G-1-J=q by omega,show X-G-1=r by omega,show X-G=s by omega]
  apply w.go g X v H advance clear e (by omega) (.inr hole)
  · intro y l u
    right; right
    rw [show dot m p q r s y = v+3*(X-y) by rw [← e]; unfold dot;ring]
    exact ⟨by omega,block _ (by omega) (by omega) (by omega)⟩
  · intro z hz
    simpa only [show z ≠ v by omega,or_false] using future z hz

theorem Ready.jump (w : Ready m a n M p F) (g : Greedy (rule m) a)
    (hm : 40 ≤ m) (hp : p=0 ∨ p=1)
    (X G v : ℤ) (H : ℤ → Prop) (hg : 0 < G)
    (eq : X=M+5-p+G) (clear : ¬ F X)
    (e : 3*G=M+13-m+(3-m)*p-v)
    (hole : ¬ Hit a v)
    (block : ∀ z, v < z → z ≤ M-3 → (z-v)%3=0 → Hit a z)
    (future : ∀ z, X < z → (F z ↔ H z)) : Land m a (n+1) X G 1 H := by
  unfold Ready at w
  have hbound : v+3*(G-1) ≤ M-3 := by
    rcases hp with rfl|rfl <;> simp only [mul_zero,mul_one] at e <;> omega
  apply w.jump g X G 1 v H (by omega) eq (by omega) (by omega) clear
  · rw [eq]
    unfold dot
    rcases hp with rfl|rfl <;> linarith only [e]
  · exact hole
  · omega
  · exact fun z h l => block z h (l.trans hbound)
  · exact future

end SignedGreedy.Five
