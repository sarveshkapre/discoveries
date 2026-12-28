import Density
/-!
The exact integer estimates behind the density interval. The repeated
six-position blocks give a mesh with three choices per complete block.
All estimates here apply at integer cutoffs, including cutoffs inside gaps.
-/
open Finset
namespace SignedGreedy.Six
variable {a : ℕ → ℤ}

/-- Right endpoint of jump j and last choice before jump j+1. -/
def bottom (j : ℕ) : ℕ := (250*(5:ℤ)^j + 250 - 2*j).toNat
def crest (j : ℕ) : ℕ := (1000*(5:ℤ)^j + 248 - 2*j).toNat

theorem five_grows (j : ℕ) : 1 + (j:ℤ)^2 ≤ (5:ℤ)^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ (5:ℤ), Nat.cast_succ]
    nlinarith [sq_nonneg ((j:ℤ)-1)]

theorem bottom_size (j : ℕ) : (j:ℤ)^2+1 ≤ (bottom j:ℤ) := by
  have := five_grows j
  unfold bottom
  have hh : (j:ℤ) ≤ (j:ℤ)^2 := by nlinarith
  omega

theorem endpoints (j : ℕ) :
    bottom j < crest j ∧ crest j < bottom (j+1) := by
  unfold bottom crest
  rw [pow_succ, Nat.cast_succ]
  have := bottom_size j
  unfold bottom at this
  have hh : 0 ≤ (j:ℤ)^2 := sq_nonneg _
  have hp : 0 < (5:ℤ)^j := by positivity
  omega

theorem count_mono (a : ℕ → ℤ) : Monotone (countTo a) := by
  intro x y le
  apply card_le_card
  intro i h
  simp only [mem_filter,mem_range] at h ⊢
  omega

theorem count_step (g : Greedy rule a) (x : ℕ) :
    countTo a (x+1) ≤ countTo a x + 1 := by
  by_cases hx : ∃ i, a i = (x:ℤ) + 1
  · obtain ⟨i,he⟩ := hx
    have H : (a i).toNat = x+1 := by omega
    have hc := atTerm g i
    rw [H] at hc
    have lower : range i ⊆ (range x).filter (fun j => a j ≤ x) := by
      intro j hj
      rw [mem_range] at hj
      have := g.mono hj
      have := g.lower i
      simp only [mem_filter,mem_range]
      omega
    have b := card_le_card lower
    rw [card_range] at b
    unfold countTo at *
    omega
  · suffices countTo a (x+1) ≤ countTo a x by omega
    apply card_le_card
    intro i h
    have e : a i ≠ (x:ℤ)+1 := fun he => hx ⟨i,he⟩
    have := g.lower i
    simp only [mem_filter,mem_range] at h ⊢
    omega

theorem count_lip (g : Greedy rule a) {x y : ℕ} (h : x ≤ y) :
    countTo a y + x ≤ countTo a x + y := by
  induction y, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have := count_step g n
    omega

theorem bottom_count (g : Greedy rule a) (j : ℕ) :
    8*(countTo a (bottom j):ℤ) = 3*bottom j + 204 + 38*j := by
  obtain ⟨N, pos, ix, term, _⟩ := exact_jumps g j
  have hl := g.lower (N-1)
  have he : bottom j = (a (N-1)).toNat := by rw [term]; rfl
  rw [he,atTerm g]
  omega

theorem crest_count (g : Greedy rule a) (j x : ℕ)
    (lo : crest j ≤ x) (hi : x < bottom (j+1)) :
    32*(countTo a x:ℤ) = 15*crest j + 192 + 158*j := by
  obtain ⟨N, pos, ix, term, jump⟩ := exact_jumps g (j+1)
  rw [gap, show N-2+1=N-1 by omega] at jump
  unfold bottom at hi
  rw [pow_succ,Nat.cast_succ] at ix term hi
  rw [pow_succ] at jump
  unfold crest at lo ⊢
  have lk := g.lower (N-2)
  have same : (range x).filter (fun i => a i ≤ x) = range (N-1) := by
    ext i
    simp only [mem_filter,mem_range]
    rcases Nat.lt_or_ge i (N-1) with h|h
    · have := g.mono.monotone (show i ≤ N-2 by omega)
      omega
    · have := g.mono.monotone h
      omega
  rw [countTo,same,card_range]
  omega

end SignedGreedy.Six
