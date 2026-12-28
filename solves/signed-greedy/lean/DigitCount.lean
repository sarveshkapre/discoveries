import Ternary

/-!
Counts in full blocks of residues of the arithmetic recurrence,
independent of the lower cutoff on q in the greedy application.
-/
namespace SignedGreedy.Ternary
open Finset

theorem digit_bounds (q : ℤ) (i : ℕ) : 0 ≤ digit q i ∧ digit q i < 3 := by
  unfold digit
  omega

theorem one_representative (p : ℕ → ℤ) (hp : ∀ i, 0 ≤ p i ∧ p i < 3) (n : ℕ) :
    ∃! q : ℕ, q < 3^n ∧ ∀ i < n, digit q i = p i := by
  obtain ⟨a,ha⟩ := word_class p hp n
  let M : ℤ := 3^n
  have hm : 0 < M := by unfold M; positivity
  have hcast : ((3^n : ℕ) : ℤ) = M := by unfold M; norm_cast
  obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a hm.ne')
  have hu := Int.emod_lt_of_pos a hm
  refine ⟨r, ⟨by omega, (ha r).mpr ⟨-(a/M), ?_⟩⟩, ?_⟩
  · have := Int.emod_add_mul_ediv a M
    change (r:ℤ) = a + M * (-(a/M))
    rw [mul_neg]
    omega
  · rintro q ⟨hq,h⟩
    obtain ⟨z,hz⟩ := (ha q).mp h
    have he : (q:ℤ) % M = a % M := by
      rw [hz]
      exact Int.add_mul_emod_self_left a M z
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at he
    omega

def classes (n L : ℕ) : Finset ℕ :=
  (range (3^L)).filter (fun q => ∀ i < L, (digit q i = 2 ↔ n ≤ i))

def ones (q n : ℕ) : Finset ℕ :=
  (range n).filter (fun i => digit q i = 1)

/-- For L = n this counts the survivors after n digits. For L = n+1
it counts those that stop at exactly n. -/
theorem class_count (n L : ℕ) (hn : n ≤ L) : #(classes n L) = 2^n := by
  have he : #((range n).powerset) = 2^n := by rw [card_powerset,card_range]
  rw [← he]
  apply card_bij (fun q _ => ones q n)
  · intro q _
    exact mem_powerset.mpr (filter_subset _ _)
  · intro q hq r hr hqr
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    have hs : ∀ i < L, digit r i = digit q i := by
      intro i hi
      by_cases hin : n ≤ i
      · rw [(hr' i hi).mpr hin,(hq' i hi).mpr hin]
      · have hi' : i < n := by omega
        have ho : i ∈ ones q n ↔ i ∈ ones r n := by rw [hqr]
        simp only [ones, mem_filter, mem_range, hi', true_and] at ho
        have := digit_bounds q i
        have := digit_bounds r i
        have := hr' i hi
        have := hq' i hi
        omega
    exact (one_representative (digit q) (digit_bounds q) L).unique
      ⟨mem_range.mp hq, fun _ _ => rfl⟩ ⟨mem_range.mp hr,hs⟩
  · intro b hb
    have hs := mem_powerset.mp hb
    let p : ℕ → ℤ := fun i => if n ≤ i then 2 else if i ∈ b then 1 else 0
    have hp (i : ℕ) : 0 ≤ p i ∧ p i < 3 := by dsimp [p]; split_ifs <;> omega
    obtain ⟨q,⟨hq,hq'⟩,_⟩ := one_representative p hp L
    refine ⟨q, mem_filter.mpr ⟨mem_range.mpr hq,?_⟩,?_⟩
    · intro i hi
      rw [hq' i hi]
      dsimp [p]
      split_ifs <;> omega
    · ext i
      by_cases hi : i < n
      · simp [ones,hi,hq' i (hi.trans_le hn),p,hi.not_ge]
      · have hb' : i ∉ b := fun h => hi (mem_range.mp (hs h))
        simp [ones,hi,hb']

theorem survivors (n : ℕ) :
    #((range (3^n)).filter fun (q : ℕ) => ∀ i < n, digit q i ≠ 2) = 2^n := by
  rw [← class_count n n le_rfl]
  apply congrArg Finset.card
  ext q
  simp only [classes,mem_filter]
  exact and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun (hi : i < n) => by simp [hi.not_ge]

theorem first_stop (n : ℕ) :
    #((range (3^(n+1))).filter fun (q : ℕ) =>
      (∀ i < n, digit q i ≠ 2) ∧ digit q n = 2) = 2^n := by
  rw [← class_count n (n+1) (by omega)]
  apply congrArg Finset.card
  ext q
  simp only [classes,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h,g⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
    · simp [h'.not_ge,h i h']
    · simp [g]
  · intro h
    exact ⟨fun i hi he => hi.not_ge ((h i (by omega)).mp he),
      (h n (by omega)).mpr le_rfl⟩

end SignedGreedy.Ternary
