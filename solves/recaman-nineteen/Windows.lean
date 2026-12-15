import Sequence
namespace WitnessDescent.Sequence
open Reverse.Joint
open scoped Classical

variable {n L t : ℕ} {c : ℤ}

/-- A high departure cannot test an old term. -/
lemma clear_old (hn : L*L < n) (ht : t < L) (hh : 2 ≤ walk n c t) :
    a n + (n:ℤ)*c < a (n+t) - ((n:ℤ)+t+1) := by
  have le : (t+1)*(t+1) < n := (Nat.mul_le_mul ht ht).trans_lt hn
  have h : ((t:ℤ)+1)*(t+1) < (n:ℤ) := by exact_mod_cast le
  have hv := (variation n t c).1
  nlinarith [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg n)]

lemma forced (hn : L*L < n)
    (hc : ∀ j ≤ n, a j ≤ a n + (n:ℤ)*c) : Forced (walk n c) L := by
  intro t ht hh
  have h := clear_old hn ht hh
  have hp := hc 0 (by omega)
  rw [start] at hp
  have hadd : walk n c (t+1) = walk n c t+1 ↔
      ∃ k < n+t, a k = a (n+t) - ((n:ℤ)+t+1) := by
    rw [walk,step]
    push_cast
    rw [if_congr (or_iff_right (not_lt.mpr (hp.trans h.le))) rfl rfl]
    split <;> rename_i he <;> simp [he]
    omega
  rw [hadd]
  constructor
  · rintro ⟨k,hk,eq⟩
    have hk' : n < k := by
      by_contra! he
      have := hc k he
      omega
    refine ⟨k-n,(collision c hn ht (show k-n < t by omega)).mp ?_⟩
    rw [Nat.add_sub_of_le hk'.le]
    exact eq
  · rintro ⟨s,hs⟩
    exact ⟨n+s,by have := hs.1; omega,(collision c hn ht hs.1).mpr hs⟩

/-- Block estimate allowing an arbitrary upper bound on the preceding prefix. -/
theorem block (K : ℤ)
    (reach : ∀ u : ℕ → ℤ, UnitWalk u L → u 0 ≤ 0 → Forced u L →
      19*u L ≤ (L:ℤ)+K) (hn : L*L < n)
    (B : ℤ) (hb : ∀ j ≤ n, 38*a j ≤ B) :
    38*a (n+L) ≤ B + 2*(n:ℤ)*L + (2*K+38)*n + 38*(L:ℤ)*L := by
  let x := B-38*a n
  let y := 38*(n:ℤ)
  let c := x/y+1
  have hy : 0 < y := by dsimp [y]; omega
  have hx : 0 ≤ x := by dsimp [x]; have := hb n le_rfl; omega
  have he := Int.emod_add_mul_ediv x y
  have low := Int.emod_nonneg x (ne_of_gt hy)
  have high := Int.emod_lt_of_pos x hy
  have hc : 0 ≤ c := by have := Int.ediv_nonneg hx hy.le; unfold c; omega
  have covers : x ≤ y*c := by dsimp [c]; linarith
  have excess : y*c ≤ x+y := by dsimp [c]; linarith
  have h : ∀ j ≤ n, a j ≤ a n + (n:ℤ)*c := by
    intro j hj
    dsimp [x,y] at covers
    linarith only [hb j hj,covers]
  have w := reach _ (units n L c) (by rw [walk]; omega) (forced hn h)
  have hv := (variation n L c).2
  dsimp [x,y] at excess
  linarith only [mul_le_mul_of_nonneg_left w (Int.natCast_nonneg n),excess,hv]

end WitnessDescent.Sequence
