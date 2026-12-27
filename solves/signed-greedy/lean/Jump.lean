import ExitSix
import SeedBridge
import Survival

namespace SignedGreedy.Six

variable {a : ℕ → ℤ} {n : ℕ} {p q r s t x y X G R Z v : ℤ} {F H : ℤ → Prop}

/-- The new mark walks backwards along the entire occupied column.
At distance 5G it falls in the old hole X-2. -/
theorem jump (g : Greedy rule a) (h : Good X G) (miss : ¬ Hit a (X-2))
    (w : Core a n X G Z) (stop : Z = X+15*G-14) :
    Start a (n+10) (X+20*G-2) (5*G) := by
  obtain ⟨b,col⟩ := leave g h w stop
  have hG := h.1
  have next := b.go g (X+20*G-2) (X-2) Plain (by omega) (by omega)
    (by unfold dot; omega) (by omega) (.inr miss)
    (by
      intro y lo hi
      refine .inr (.inr ⟨?_,?_⟩)
      · unfold dot; omega
      · apply col <;> unfold dot <;> omega)
    (by intro z hz; simp [Plain]; omega)
  unfold Start
  rw [show X+20*G-2-5*G = Z+12 by omega,
    show Z+12-4=Z+8 by omega, show Z+12-3=Z+9 by omega, show Z+12-2=Z+10 by omega]
  exact next

theorem cycle_step (g : Greedy rule a) (h : Good X G) (w : Start a n X G) :
    Start a (n+9+3*((15*G-30)/6).toNat+10) (X+20*G-2) (5*G) ∧
      Good (X+20*G-2) (5*G) := by
  have hG := h.1
  have miss : ¬ Hit a (X-2) := by unfold Start at w; exact w.hole g (by omega)
  refine ⟨jump g h miss (traverse g h w) rfl,?_⟩
  obtain ⟨_,he,hu,hx⟩ := h
  unfold Good
  omega

theorem initial (g : Greedy rule a) : Start a 208 500 50 := by
  obtain ⟨h0,h1,h2,h3,h4,m⟩ := seed g
  refine ⟨h0,h1,h2,h3,h4,?_⟩
  intro z hz
  refine ⟨?_,False.elim⟩
  rintro ⟨i,hi,rfl⟩
  exact (not_lt_of_ge (m i (by omega))) hz

/-- At stage j the window starts at index n. Its last term has
one-based index n+5. We keep the index equation free of division. -/
theorem stages (g : Greedy rule a) (j : ℕ) :
    ∃ n : ℕ, 4*(n:ℤ) = 4*208+375*((5:ℤ)^j-1)+16*j ∧
      Start a n (250*(5:ℤ)^j+250-2*j) (50*5^j) ∧
      Good (250*(5:ℤ)^j+250-2*j) (50*5^j) := by
  induction j with
  | zero => exact ⟨208,by decide,by simpa using initial g,by unfold Good; decide⟩
  | succ j ih =>
    obtain ⟨n,idx,w,h⟩ := ih
    obtain ⟨w',h'⟩ := cycle_step g h w
    have he := h.2.1
    have hg := h.1
    rw [pow_succ, Nat.cast_succ]
    refine ⟨n+9+3*((15*(50*(5:ℤ)^j)-30)/6).toNat+10,by omega,?_⟩
    rw [show 250*(5^j*5)+250-2*((j:ℤ)+1) =
          250*5^j+250-2*(j:ℤ)+20*(50*5^j)-2 by ring,
        show (50:ℤ)*(5^j*5)=5*(50*5^j) by ring]
    exact ⟨w',h'⟩

end SignedGreedy.Six
