import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Wilson's bounds on the number of decimal trimorphic numbers (A074755)

Robert Israel lists the 15 possible residue classes. We derive this description
and show that at most five representatives have a leading zero. The second step
uses reflection modulo half of the decimal modulus.
-/

namespace Trimorphic

open Finset

/-- All solutions, including zero and representatives shorter than the chosen width. -/
def roots (m : ℕ) := (range m).filter fun x => x ^ 3 ≡ x [MOD m]

/-- Among the residues modulo 10^n, keep only those with n decimal digits. -/
def count (n : ℕ) : ℕ :=
  ((roots (10 ^ n)).filter fun x => 10 ^ (n - 1) ≤ x).card

private lemma cube_succ (x m : ℕ) :
    (x + 1) ^ 3 ≡ x + 1 [MOD m] ↔ m ∣ (x + 1) * (x * (x + 2)) := by
  conv_lhs => lhs; rw [show (x + 1) ^ 3 = x + 1 + (x + 1) * (x * (x + 2)) by ring]
  exact Nat.ModEq.comm.trans ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).trans
    (by rw [Nat.add_sub_cancel_left]))

private lemma coprime_five {x : ℕ} (h : ¬5 ∣ x) (k : ℕ) : Nat.Coprime (5 ^ k) x :=
  ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).pow_left k

private lemma five (x k : ℕ) :
    x ^ 3 ≡ x [MOD 5 ^ k] ↔ 5 ^ k ∣ x ∨ x ≡ 1 [MOD 5 ^ k] ∨ 5 ^ k ∣ x + 1 := by
  cases x with
  | zero => simp [Nat.ModEq]
  | succ x =>
    rw [cube_succ, Nat.ModEq.comm (a := x + 1) (b := 1),
      Nat.modEq_iff_dvd' (by omega : 1 ≤ x + 1), Nat.add_sub_cancel]
    constructor
    · intro h
      by_cases h₁ : 5 ∣ x + 1
      · exact .inl (((coprime_five (x := x) (by omega) k).mul_right
          (coprime_five (x := x + 2) (by omega) k)).dvd_of_dvd_mul_right h)
      have h' := (coprime_five h₁ k).dvd_of_dvd_mul_left h
      by_cases h₀ : 5 ∣ x
      · exact .inr (.inl ((coprime_five (x := x + 2) (by omega) k).dvd_of_dvd_mul_right h'))
      · exact .inr (.inr ((coprime_five h₀ k).dvd_of_dvd_mul_left h'))
    · rintro (h | h | h)
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _

private lemma coprime_two {x : ℕ} (h : ¬2 ∣ x) (k : ℕ) : Nat.Coprime (2 ^ k) x :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left k

/-- Of two consecutive even numbers, one has exactly one factor of two. -/
private lemma even_pair {x k : ℕ} (hx : 2 ∣ x) :
    2 * 2 ^ k ∣ x * (x + 2) ↔ 2 ^ k ∣ x ∨ 2 ^ k ∣ x + 2 := by
  constructor
  · intro h
    by_cases h₀ : 4 ∣ x
    · obtain ⟨s, hs⟩ : 2 ∣ x + 2 := by omega
      have hu : ¬2 ∣ s := by omega
      rw [hs, Nat.mul_left_comm] at h
      exact .inl ((coprime_two hu k).dvd_of_dvd_mul_right
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h))
    · obtain ⟨s, hs⟩ := hx
      have hu : ¬2 ∣ s := by omega
      conv_rhs at h => lhs; rw [hs]
      rw [Nat.mul_assoc] at h
      exact .inr ((coprime_two hu k).dvd_of_dvd_mul_left
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h))
  · rintro (h | h)
    · rw [Nat.mul_comm 2]
      exact Nat.mul_dvd_mul h (by omega)
    · exact Nat.mul_dvd_mul hx h

private lemma two (x k : ℕ) (hk : 0 < k) :
    x ^ 3 ≡ x [MOD 2 ^ (k + 1)] ↔
      2 ^ (k + 1) ∣ x ∨ x ≡ 1 [MOD 2 ^ k] ∨ 2 ^ k ∣ x + 1 := by
  cases x with
  | zero => simp [Nat.ModEq]
  | succ x =>
    rw [cube_succ, Nat.ModEq.comm (a := x + 1) (b := 1),
      Nat.modEq_iff_dvd' (by omega : 1 ≤ x + 1), Nat.add_sub_cancel]
    have hd : 2 ∣ 2 ^ k := dvd_pow_self _ hk.ne'
    by_cases h : 2 ∣ x
    · rw [← even_pair (k := k) h, Nat.mul_comm 2, ← pow_succ]
      constructor
      · exact fun h' => .inr ((coprime_two (x := x + 1) (by omega) _).dvd_of_dvd_mul_left h')
      · exact fun h' => h'.elim (fun d => dvd_mul_of_dvd_left d _)
          (fun d => dvd_mul_of_dvd_right d _)
    · constructor
      · intro h'
        exact .inl (((coprime_two h _).mul_right
          (coprime_two (x := x + 2) (by omega) _)).dvd_of_dvd_mul_right h')
      · rintro (h' | h' | h')
        · exact dvd_mul_of_dvd_left h' _
        · exact (h (hd.trans h')).elim
        · have := hd.trans h'
          omega

private def signed (m : ℕ) : Finset ℕ := {0, 1, m - 1}

private def lifted (p : ℕ) : Finset ℕ := {0, 1, p - 1, p + 1, 2 * p - 1}

private lemma right_edge {x m : ℕ} (hm : 2 < m) :
    m ∣ x + 1 ↔ x % m = m - 1 := by
  have hx := Nat.mod_lt x (show 0 < m by omega)
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
  by_cases he : x % m + 1 = m
  · rw [he, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : x % m + 1 < m)]
    omega

private lemma mem_signed {m x : ℕ} (hm : 2 < m) :
    x % m ∈ signed m ↔ m ∣ x ∨ x ≡ 1 [MOD m] ∨ m ∣ x + 1 := by
  simp only [signed, mem_insert, mem_singleton, right_edge hm, Nat.ModEq,
    Nat.mod_eq_of_lt (by omega : 1 < m), Nat.dvd_iff_mod_eq_zero]

private lemma mem_lifted {p x : ℕ} (hp : 2 < p) :
    x % (2 * p) ∈ lifted p ↔ 2 * p ∣ x ∨ x ≡ 1 [MOD p] ∨ p ∣ x + 1 := by
  rw [right_edge hp, Nat.dvd_iff_mod_eq_zero]
  simp only [lifted, mem_insert, mem_singleton, Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hx := Nat.mod_lt x (show 0 < 2 * p by omega)
  rw [← Nat.mod_mod_of_dvd x (by exact dvd_mul_left p 2 : p ∣ 2 * p)]
  by_cases h : x % (2 * p) < p
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ x % (2 * p)), Nat.mod_eq_of_lt (by omega : x % (2 * p) - p < p)]
    omega

private lemma signed_data {m : ℕ} (hm : 2 < m) :
    (signed m).card = 3 ∧ ∀ x ∈ signed m, x < m := by
  constructor
  · unfold signed
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega)]
    rfl
  · simp [signed]
    omega

private lemma lifted_data {p : ℕ} (hp : 2 < p) :
    (lifted p).card = 5 ∧ ∀ x ∈ lifted p, x < 2 * p := by
  constructor
  · unfold lifted
    repeat rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
    rfl
  · simp [lifted]
    omega

/-- Count arbitrary allowed residue pairs via the Chinese remainder theorem. -/
private lemma pairs {m n : ℕ} (hc : m.Coprime n) (hm : 0 < m) (hn : 0 < n)
    {u v : Finset ℕ} (hu : ∀ x ∈ u, x < m) (hv : ∀ y ∈ v, y < n) :
    ((range (m * n)).filter fun x => x % m ∈ u ∧ x % n ∈ v).card = u.card * v.card := by
  rw [← card_product]
  apply card_bij fun x _ => (x % m, x % n)
  · intro x hx
    exact mem_product.mpr (mem_filter.mp hx).2
  · intro x hx y hy h
    have he : x ≡ y [MOD m * n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    exact he.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    let z := Nat.chineseRemainder hc x y
    have h₁ : z.val % m = x := Eq.trans z.property.1 (Nat.mod_eq_of_lt (hu x hx))
    have h₂ : z.val % n = y := Eq.trans z.property.2 (Nat.mod_eq_of_lt (hv y hy))
    refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
    · exact Nat.chineseRemainder_lt_mul hc x y hm.ne' hn.ne'
    · rw [h₁, h₂]
      exact ⟨hx, hy⟩
    · exact Prod.ext h₁ h₂

private lemma sizes {k : ℕ} (hk : 2 ≤ k) :
    2 < 2 ^ k ∧ 2 < 5 ^ (k + 1) := by
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ k + 1 by omega)
  omega

private lemma coprime (k l : ℕ) : (2 ^ k).Coprime (5 ^ l) :=
  ((by decide : Nat.Coprime 2 5).pow_left k).pow_right l

private lemma root_iff {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    x ^ 3 ≡ x [MOD 10 ^ (k + 1)] ↔
      x % (2 * 2 ^ k) ∈ lifted (2 ^ k) ∧ x % (5 ^ (k + 1)) ∈ signed (5 ^ (k + 1)) := by
  obtain ⟨hp, hq⟩ := sizes hk
  rw [show 10 ^ (k + 1) = 2 ^ (k + 1) * 5 ^ (k + 1) from mul_pow 2 5 _,
    ← Nat.modEq_and_modEq_iff_modEq_mul (coprime _ _), mem_lifted hp, mem_signed hq,
    two x k (by omega), five, pow_succ' 2]

theorem fifteen {k : ℕ} (hk : 2 ≤ k) : (roots (10 ^ (k + 1))).card = 15 := by
  obtain ⟨hp, hq⟩ := sizes hk
  have h := pairs (coprime (k + 1) (k + 1)) (Nat.pow_pos (by decide)) (by omega)
    (u := lifted (2 ^ k)) (by rw [pow_succ']; exact (lifted_data hp).2) (signed_data hq).2
  unfold roots
  simp only [root_iff hk]
  rw [show 10 ^ (k + 1) = 2 ^ (k + 1) * 5 ^ (k + 1) from mul_pow 2 5 _]
  rw [pow_succ' 2, (lifted_data hp).1, (signed_data hq).1] at h
  rw [pow_succ' 2]
  exact h

/-- Negating any of the three residues 0, 1, −1 preserves that set. -/
private lemma reflect_signed {m x y : ℕ} (hm : 2 < m) (hs : m ∣ x + y)
    (hx : x % m ∈ signed m) : y % m ∈ signed m := by
  rw [mem_signed hm] at hx ⊢
  rcases hx with h | h | h
  · exact .inl ((Nat.dvd_add_iff_right h).mpr hs)
  · right
    right
    rw [Nat.add_comm, Nat.dvd_iff_mod_eq_zero]
    exact Eq.trans (h.symm.add_right y) (Nat.mod_eq_zero_of_dvd hs)
  · right
    left
    have he : x + y ≡ x + 1 [MOD m] :=
      (Nat.mod_eq_zero_of_dvd hs).trans (Nat.mod_eq_zero_of_dvd h).symm
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he

private lemma project {k x : ℕ} (hk : 2 ≤ k) (hx : x ∈ roots (10 ^ (k + 1))) :
    x % (2 ^ k) ∈ signed (2 ^ k) ∧ x % (5 ^ (k + 1)) ∈ signed (5 ^ (k + 1)) := by
  obtain ⟨hp, _⟩ := sizes hk
  obtain ⟨h₁, h₂⟩ := (root_iff hk x).mp (mem_filter.mp hx).2
  refine ⟨(mem_signed hp).mpr ?_, h₂⟩
  exact ((mem_lifted hp).mp h₁).imp_left ((dvd_mul_left _ _).trans ·)

/-- In an interval shorter than a half-circle, positive points and their reflections
occupy disjoint slots. The zero slot may be counted only once. -/
private lemma short_interval (s t : Finset ℕ) (m : ℕ)
    (h : ∀ x ∈ s, 2 * x < m) (hs : s ⊆ t)
    (hr : ∀ x ∈ s, x ≠ 0 → m - x ∈ t) (ht : t.card = 9) : s.card ≤ 5 := by
  let u := (s.erase 0).image (m - ·)
  have hu : u.card = (s.erase 0).card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have h₁ := h x (mem_of_mem_erase hx)
    have h₂ := h y (mem_of_mem_erase hy)
    change m - x = m - y at he
    omega
  have hd : Disjoint s u := by
    apply disjoint_left.mpr
    intro x hx hu'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu'
    have := h _ hx
    have := h _ (mem_of_mem_erase hy)
    omega
  have sub : s ∪ u ⊆ t := by
    refine union_subset hs ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hr y (mem_of_mem_erase hy) (mem_erase.mp hy).1
  have hcard := card_le_card sub
  rw [card_union_of_disjoint hd, hu, ht] at hcard
  have : s.card - 1 ≤ (s.erase 0).card := pred_card_le_card_erase
  omega

private def short (k : ℕ) :=
  (roots (10 ^ (k + 1))).filter fun x => ¬10 ^ k ≤ x

private lemma split_count {k : ℕ} (hk : 2 ≤ k) : count (k + 1) + (short k).card = 15 := by
  unfold count short
  rw [Nat.add_sub_cancel, card_filter_add_card_filter_not, fifteen hk]

private lemma few_short {k : ℕ} (hk : 2 ≤ k) : (short k).card ≤ 5 := by
  obtain ⟨hp, hq⟩ := sizes hk
  let p := 2 ^ k
  let q := 5 ^ (k + 1)
  let t := (range (p * q)).filter fun x => x % p ∈ signed p ∧ x % q ∈ signed q
  have he : p * q = 5 * 10 ^ k := by
    unfold p q
    rw [pow_succ' 5, Nat.mul_left_comm, ← mul_pow]
    rfl
  have hsmall (x : ℕ) (hx : x ∈ short k) : 2 * x < p * q := by
    have := (mem_filter.mp hx).2
    rw [he]
    omega
  apply short_interval (short k) t (p * q) hsmall
  · intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (by have := hsmall x hx; omega),
      project hk (mem_filter.mp hx).1⟩
  · intro x hx hne
    obtain ⟨h₁, h₂⟩ := project hk (mem_filter.mp hx).1
    have := hsmall x hx
    have hs : x + (p * q - x) = p * q := by omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      reflect_signed hp (by rw [hs]; exact dvd_mul_right p q) h₁,
      reflect_signed hq (by rw [hs]; exact dvd_mul_left q p) h₂⟩
  · have ht := pairs (coprime k (k + 1)) (by omega) (by omega)
      (signed_data hp).2 (signed_data hq).2
    rw [(signed_data hp).1, (signed_data hq).1] at ht
    exact ht

private lemma two_short {k : ℕ} (hk : 2 ≤ k) : 2 ≤ (short k).card := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hu := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k + 1 by omega)
  have sub : ({0, 1} : Finset ℕ) ⊆ short k := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [short, mem_filter, roots, mem_filter, mem_range]
    rcases hx with rfl | rfl <;> exact ⟨⟨by omega, by simp [Nat.ModEq]⟩, by omega⟩
  simpa using card_le_card sub

/-- Wilson's bounds for every width n ≥ 3. -/
theorem bounds {n : ℕ} (hn : 3 ≤ n) : 10 ≤ count n ∧ count n ≤ 13 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : 2 ≤ k := by omega
  change 10 ≤ count (k + 1) ∧ count (k + 1) ≤ 13
  have he := split_count hk
  have hl := two_short hk
  have hu := few_short hk
  omega

/-- Both endpoints occur. The witnesses require checking only 18 cubes. -/
theorem sharp : count 3 = 13 ∧ count 13 = 10 := by
  constructor
  · let w : Finset ℕ := {125, 249, 251, 375, 376, 499, 501, 624, 625, 749, 751, 875, 999}
    have h : ∀ x ∈ w, (x < 10 ^ 3 ∧ x ^ 3 ≡ x [MOD 10 ^ 3]) ∧ 10 ^ 2 ≤ x := by
      decide +kernel
    have hl : w ⊆ (roots (10 ^ 3)).filter (fun x => 10 ^ 2 ≤ x) := by
      intro x hx
      simpa only [roots, mem_filter, mem_range] using h x hx
    exact le_antisymm (bounds (n := 3) (by decide)).2
      (le_trans (show 13 ≤ w.card by decide +kernel) (card_le_card hl))
  · let w : Finset ℕ := {0, 1, 81787109375, 81787109376, 163574218751}
    have h : ∀ x ∈ w, (x < 10 ^ 13 ∧ x ^ 3 ≡ x [MOD 10 ^ 13]) ∧ ¬10 ^ 12 ≤ x := by
      decide +kernel
    have hs : w ⊆ short 12 := by
      intro x hx
      simpa only [short, roots, mem_filter, mem_range] using h x hx
    have hl : 5 ≤ (short 12).card :=
      le_trans (show 5 ≤ w.card by decide +kernel) (card_le_card hs)
    have he := split_count (k := 12) (by decide)
    rw [show (12 : ℕ) + 1 = 13 from rfl] at he
    have := (bounds (n := 13) (by decide)).1
    omega

end Trimorphic
