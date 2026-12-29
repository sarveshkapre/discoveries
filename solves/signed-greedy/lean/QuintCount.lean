import QuintMain
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

open Finset Filter
namespace SignedGreedy.Quint

/-- For an increasing sequence starting at 1 no index i ≥ x can
contribute to the count through x. -/
def countTo (a : ℕ → ℤ) (x : ℕ) :=
  ((range x).filter (fun i => a i ≤ x)).card

variable {a : ℕ → ℤ} {r : ℕ}
theorem atTerm (g : Greedy (rule (coef r)) a) (i : ℕ) : countTo a (a i).toNat = i+1 := by
  have e : ((range (a i).toNat).filter (fun j => a j ≤ ((a i).toNat:ℤ))) =
      range (i+1) := by
    ext j
    have h := g.lower i
    rw [mem_filter,mem_range,mem_range,Int.toNat_of_nonneg (by omega),g.mono.le_iff_le]
    omega
  rw [countTo,e,card_range]

theorem count_mono (a : ℕ → ℤ) : Monotone (countTo a) := by
  intro x y le
  apply card_le_card
  intro i h
  simp only [mem_filter,mem_range] at h ⊢
  omega

theorem count_step (g : Greedy (rule (coef r)) a) (x : ℕ) :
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

theorem count_lip (g : Greedy (rule (coef r)) a) {x y : ℕ} (h : x ≤ y) :
    countTo a y + x ≤ countTo a x + y := by
  induction y, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have := count_step g n
    omega


def bottom (r j : ℕ) := (right r j+1).toNat
def crest (r j : ℕ) := (right r (j+1)-width r (j+1)+1).toNat

theorem large (r j : ℕ) : (j:ℤ)^2 + 100 ≤ width r j ∧ width r j < right r j := by
  induction j with
  | zero =>
    have := sq_nonneg (r:ℤ)
    simp only [width,right,initialG,initialX,quad,Nat.cast_zero]
    omega
  | succ j ih =>
    have h := width_growth r j
    obtain ⟨_,bound,_⟩ := advances (r:=r) (G:=width r j) (by omega)
    rw [width,right]
    unfold nextX shift
    constructor
    · rw [Nat.cast_succ]
      nlinarith [sq_nonneg ((j:ℤ)-1),ih.1]
    · have := sq_nonneg (j:ℤ)
      omega

theorem bottom_size (r j : ℕ) : (j:ℤ)^2+1 ≤ (bottom r j:ℤ) := by
  have := large r j
  unfold bottom
  omega

theorem bottom_ge_succ (r j : ℕ) : j+1 ≤ bottom r j := by
  have := bottom_size r j
  have h : (j:ℤ) ≤ (j:ℤ)^2 := by nlinarith
  omega

theorem endpoints (r j : ℕ) :
    bottom r j < crest r j ∧ crest r j < bottom r (j+1) := by
  have := width_growth r j
  have := sizeG r
  have := (large r j).2
  have := (advances (r:=r) (G:=width r j) (by omega)).2.1
  simp only [bottom,crest,right,width,nextX,shift]
  omega

theorem at_bottom (g : Greedy (rule (coef r)) a) (j : ℕ) :
    (countTo a (bottom r j):ℤ)=rank r j ∧ (bottom r j:ℤ)=right r j+1 := by
  obtain ⟨e,_,_,b⟩ := exact_jumps g j
  have h := g.lower (idx r j+3)
  unfold bottom
  rw [← e,atTerm g]
  omega

theorem at_gap (g : Greedy (rule (coef r)) a) (j x : ℕ)
    (lo : crest r j ≤ x) (hi : x < bottom r (j+1)) :
    (countTo a x:ℤ)=rank r (j+1)-1 ∧ (crest r j:ℤ)=right r (j+1)-width r (j+1)+1 := by
  obtain ⟨p,l,_,b⟩ := exact_jumps g (j+1)
  have er : (crest r j:ℤ) = right r (j+1)-width r (j+1)+1 := by
    have := (large r (j+1)).2
    unfold crest; omega
  refine ⟨?_,er⟩
  unfold bottom at hi
  generalize idx r (j+1) = m at *
  have same : (range x).filter (fun i => a i ≤ x) = range (m+3) := by
    ext i
    simp only [mem_filter,mem_range]
    have := g.lower i
    rcases Nat.lt_or_ge i (m+3) with lt|ge
    · have := g.mono.monotone (show i ≤ m+2 by omega)
      omega
    · have := g.mono.monotone ge
      omega
  rw [countTo,same,card_range]
  omega

end SignedGreedy.Quint
