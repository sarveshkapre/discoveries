import FiveJump

/-! From the prescribed seed to the first jump of size (m+23)/3. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

theorem seed (g : Greedy (rule m) a) : Frame m a 0 0 1 2 3 empty := by
  have init (i : ℕ) (hi : i < 3) : a (i+1) = a i+1 := by
    apply le_antisymm (g.least i _ (by omega) ?_) (by have := g.step i;omega)
    exact ⟨fun j hj => by change j+4 ≤ i at hj;omega,fun h => by change 4 ≤ i+1 at h;omega⟩
  refine ⟨g.start,?_,?_,?_,?_⟩
  · rw [init 0 (by decide),g.start]
  · change a (1+1) = _
    rw [init 1 (by decide),init 0 (by decide),g.start]
    decide
  · change a (2+1) = _
    rw [init 2 (by decide),init 1 (by decide),init 0 (by decide),g.start]
    decide
  · intro z _;simp [empty]

theorem six (g : Greedy (rule m) a) : Land m a 1 6 3 1 empty ∧ ¬Hit a 4 := by
  have w := seed g
  have v := w.go g 6 (-2) empty (by decide) (by simp [empty])
    (by unfold dot;ring) (by decide) (.inr (negative g (by decide)))
    (by
      intro y l u
      rcases (show y=4 ∨ y=5 by omega) with rfl|rfl
      · right;left;unfold dot;ring
      · right;right
        rw [show dot m 0 1 2 3 5=1 by unfold dot;ring]
        exact ⟨by decide,_,w.h1⟩)
    (by intro z hz;simp [empty];omega)
  exact ⟨v,v.hole g (by decide) (by decide)⟩

theorem first_jump (g : Greedy (rule m) a) (hq : 4 ≤ q)
    (em : m=9*q+4) (er : r=3*q+9) (X : ℤ) (ex : X=2*m+12+r) :
    ∃ n : ℕ, (n:ℤ)=12*q+11 ∧
      Land m a n X r 1 (fun z => z=3*m+10 ∨ z=3*m+11) ∧
      Band a 6 (2*m+4) ∧ ¬ Hit a 4 := by
  have hm : 40 ≤ m := by omega
  obtain ⟨w,h4⟩ := six g
  let M := 2*m+7
  have e : M=2*m+7 := rfl
  obtain ⟨u,b⟩ := w.prepare g (by decide) M (by rw [e];ring) (by omega)
    (fun _ _ _ f => f) (negative g (by linarith)) (by linarith)
  obtain ⟨l,t,c,il⟩ := u.until g b (by decide) (M-3) (by omega) (by omega)
    (by rintro z _ h _ (h'|h');omega;exact h')
  have side := phase_zero t g hm (by simp [empty]) (fun _ _ _ f => f)
    (mt (c (M-7) (by omega) (by omega)).mp (by omega))
  have ready := side.finish g hm (by simp [empty])
    (mt (c (M+13-2*m) (by omega) (by omega)).mp (by omega))
  have jump := ready.jump g hm (by left;rfl) X r (-3)
    (fun z => z=3*m+10 ∨ z=3*m+11) (by omega) (by omega)
    (by simp only [empty,or_false];omega) (by rw [mul_zero];omega)
    (negative g (by decide))
    (by
      intro z l k hz
      by_cases h6 : 6 ≤ z
      · exact (c z h6 k).mpr (by omega)
      have w0 := seed g
      rcases (show z=0 ∨ z=3 by omega) with rfl|rfl
      · exact ⟨_,w0.h0⟩
      · exact ⟨_,w0.h3⟩)
    (by intro z hz; simp only [empty,or_false];omega)
  rw [show M-3=2*m+4 by omega] at c
  exact ⟨_,by omega,jump,c,h4⟩

end SignedGreedy.Five
