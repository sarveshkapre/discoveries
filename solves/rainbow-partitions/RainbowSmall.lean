import Mathlib.Data.List.Range

/-! Exact arithmetic for the two exceptional orders. 'spectral' clears
denominators in the inequality of the paper. All subtractions on Nat
are truncated. For negative incidence bounds we reject the row first. -/
namespace RainbowSmall
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def bin (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => bin n j * (n-j) / (j+1)

def top (t j : ℕ) : ℕ → ℕ
  | 0 => 0
  | x+1 => if bin (x+1) j ≤ t then x+1 else top t j x

def kk (up : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, t =>
    if t == 0 then 0 else
    let x := top t (j+1) 11
    bin x (if up then j+2 else j) + kk up j (t - bin x (j+1))

def spectral (B d N n E M u v : ℕ) : Bool :=
  decide (((B-d)*n*M-B*N*E)^2 * v ≤ d*(B-d)*n*(N-n)*u*M^2)

def triples (d : ℕ) : ℕ :=
  kk true 5 (126 - (56-d) - kk false 5 (56-d))

def candidate (d T s p : ℕ) : Bool :=
  let g := d+2-s-p
  let j0 := g+((s+1)*(56-d)-126)
  let i0 := p+kk false 3 g
  decide (s+p ≤ d+2) && decide (g ≤ T) &&
    (g == 0 || decide (6 ≤ d)) && spectral 56 d 84 g 0 1 7 27 &&
    decide (j0 ≤ 84) && decide (i0 ≤ 36) &&
    spectral 56 d 36 p (4*(36-i0)+3*(84-j0)) 3024 5 81

def survivors : List (ℕ × ℕ × ℕ) :=
  (List.range 24).flatMap fun c =>
    let d := c+5
    let T := triples d
    (List.range 9).flatMap fun t =>
      (List.range 37).filterMap fun p =>
        if candidate d T (t+1) p then some (d,t+1,p) else none

theorem no_rows : survivors = [] := by decide +kernel

theorem nine {d s p : ℕ} (hd : 5 ≤ d ∧ d ≤ 28) (hs : 1 ≤ s ∧ s ≤ 9)
    (hp : p ≤ 36) : candidate d (triples d) s p = false := by
  by_contra h
  have yes : candidate d (triples d) s p = true := by simpa using h
  have inList : (d,s,p) ∈ survivors := by
    refine List.mem_flatMap.mpr ⟨d-5, List.mem_range.mpr (by omega), ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hd.1]
    refine List.mem_flatMap.mpr ⟨s-1, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_filterMap.mpr ⟨p, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hs.1,yes]
    rfl
  rw [no_rows] at inList
  exact List.not_mem_nil inList

theorem nine_first_cut :
    triples 39 = 35 ∧ 7697+2*36+18*35 < 298*29 := by decide +kernel

def failsPair (s p i : ℕ) : Bool :=
  let j := min 330 (792-(s+1)*191)
  !(spectral 210 19 55 p (5*(i-1)+4*j) 23100 3 88)

theorem eleven_pairs :
    [failsPair 1 5 48, failsPair 1 6 119, failsPair 1 7 190,
     failsPair 2 4 67, failsPair 2 5 137, failsPair 2 6 207,
     failsPair 3 3 152, failsPair 3 4 220, failsPair 3 5 290] =
    List.replicate 9 true := by decide +kernel

theorem eleven_triples :
    spectral 210 19 165 6 (3*104) 23100 81 616 = false ∧
    spectral 210 19 165 7 (3*135) 23100 81 616 = false ∧
    spectral 210 19 165 8 (3*165) 23100 81 616 = false ∧
    kk true 6 19 = 3 ∧ kk true 6 13 = 2 ∧ kk true 6 12 = 1 := by decide +kernel
end RainbowSmall
#print axioms RainbowSmall.nine
#print axioms RainbowSmall.nine_first_cut
#print axioms RainbowSmall.eleven_pairs
#print axioms RainbowSmall.eleven_triples
