import FiveTail

/-! A mark in class 0 or 1 starts another, larger, exceptional gap. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

theorem Start.before_jump (h : Start m a n X G) (g : Greedy (rule m) a)
    (M : ℤ) (e : M=X+m*(G-1)+1) (p : ℤ) (ph : G%3=p) (hp : p=0 ∨ p=1) :
    ∃ j : ℕ, ∃ F : ℤ → Prop, Ready m a j M p F ∧
      Band a X (M-3) ∧ (∀ z, M+2*m+4 < z → ¬F z) ∧
      3*((j:ℤ)-n)=2*(M-X-p)+9 := by
  obtain ⟨w,b,far,phase⟩ := h.prepare g M e
  have hm := h.hm
  have hu := h.unit
  rcases hp with rfl|rfl
  · obtain ⟨l,u,c,il⟩ := w.until g b (by omega) (M-3) (by omega) (by omega)
      (by rintro z _ h _ (h'|h');omega;exact h')
    have side := phase_zero u g hm (by simp [empty]) (fun _ _ _ f => f)
      (mt (c (M-7) (by omega) (by omega)).mp (by omega))
    have ready := side.finish g hm (by simp [empty])
      (mt (c (M+13-2*m) (by omega) (by omega)).mp (by omega))
    refine ⟨_,_,ready,c,?_,?_⟩
    · intro z hz; simp only [empty,or_false];omega
    · omega
  · obtain ⟨l,u,c,il⟩ := w.until g b (by omega) (M-1) (by omega) (by omega)
      (by rintro z _ h _ (h'|h');omega;exact h')
    have ready := phase_one u g hm (fun _ _ _ f => f)
      (mt (c (M+8-m) (by omega) (by omega)).mp (by omega))
    refine ⟨_,_,ready,fun z l k => c z l (by omega),?_,?_⟩
    · intro z hz; simp only [empty,or_false];omega
    · omega

theorem Start.next (h : Start m a n X G) (g : Greedy (rule m) a)
    (p G' : ℤ) (ph : G%3=p) (hp : p=0 ∨ p=1)
    (e : 3*G'=m*(G-2-p)+17+3*p) (inc : m*G < 4*G') :
    ∃ j : ℕ, ∃ Y, Start m a j Y G' ∧
      3*((j:ℤ)-n) = 6*G'+2*m-20+(2*m-8)*p ∧
      Y=X+4*G'+m*(1+p)-11-4*p := by
  let M := X+m*(G-1)+1
  obtain ⟨j,F,w,b,c,id⟩ := h.before_jump g M rfl p ph hp
  have hm := h.hm
  have hb := h.big
  have hu := h.upper
  have high : 5*G+2*m < G' := by nlinarith
  have hG : 2*m < G' := by omega
  let Y := M+5-p+G'
  have hy : Y=X+4*G'+m*(1+p)-11-4*p := by dsimp only [Y,M];linarith only [e]
  have hY : M+2*m+4 < Y := by dsimp only [Y];omega
  have hh := h.state
  unfold Land at hh
  have jump := w.jump g hm hp Y G' (X-3) empty (by omega) rfl (c _ hY)
    (by dsimp only [M];linarith only [e]) (hh.hole g (by omega) (by omega))
    (fun z l k u => (b z (by omega) k).mpr (by omega))
    (fun z hz => iff_of_false (c z (by omega)) (by simp [empty]))
  refine ⟨j+1,Y,⟨hm,h.unit,hG,?_,jump⟩,?_,hy⟩
  · rcases hp with rfl|rfl <;> simp only [mul_zero,mul_one,add_zero] at hy <;> linarith
  · dsimp only [M] at id
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [e,id]

end SignedGreedy.Five
