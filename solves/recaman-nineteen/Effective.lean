import Windows
import Nineteen
namespace WitnessDescent.Sequence
open Reverse.Joint

lemma elementary (N : ℕ) : 2*a N ≤ (N:ℤ)*(N+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [step]
    push_cast
    split <;> linarith

def majorant (N : ℕ) : ℤ := (N:ℤ)*N + 464*(N:ℤ)*(N.sqrt+3)

lemma increasing {i j : ℕ} (h : i ≤ j) : majorant i ≤ majorant j := by
  have h1 : (i:ℤ) ≤ j := by exact_mod_cast h
  have h2 : (i.sqrt:ℤ) ≤ j.sqrt := by exact_mod_cast Nat.sqrt_le_sqrt h
  unfold majorant
  nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg i),
    mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg j.sqrt)]

lemma smooth {N k n L : ℕ} (hk : 4 ≤ k) (hk' : k = N.sqrt)
    (hL : L+1 = k) (he : n+L = N) :
    majorant n + 2*(n:ℤ)*L + (2*(194:ℤ)+38)*n + 38*(L:ℤ)*L ≤ majorant N := by
  have lo : (k:ℤ)*k ≤ N := by exact_mod_cast (hk' ▸ Nat.sqrt_le N : k*k ≤ N)
  have hi : (N:ℤ) < ((k:ℤ)+1)*(k+1) := by
    subst k
    exact_mod_cast Nat.lt_succ_sqrt N
  have sum : (n:ℤ)+L = N := by omega
  have lk : (L:ℤ) = (k:ℤ)-1 := by omega
  have hk4 : (4:ℤ) ≤ k := by omega
  have cost : (n:ℤ) ≤ (L:ℤ)*(k+3) := by
    rw [lk] at *
    linarith
  have small : (L:ℤ)*L ≤ n := by rw [lk] at *; linarith
  have hs : (n.sqrt:ℤ) ≤ N.sqrt := by
    exact_mod_cast Nat.sqrt_le_sqrt (show n ≤ N by omega)
  have e : (N:ℤ)*N = (n:ℤ)*n + 2*(n:ℤ)*L + (L:ℤ)*L := by rw [← sum]; ring
  have b : (N:ℤ)*(N.sqrt+3) = (n:ℤ)*(N.sqrt+3) + (L:ℤ)*(k+3) := by
    rw [← sum, hk']; ring
  unfold majorant
  linarith only [e,b,cost,small,mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg n),
    Int.natCast_nonneg n]

/-- Explicit bound at every index of the actual recurrence. -/
theorem finite_growth (N : ℕ) :
    38*a N ≤ (N:ℤ)*N + 464*(N:ℤ)*(N.sqrt+3) := by
  change 38*a N ≤ majorant N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    let k := N.sqrt
    have hk : k = N.sqrt := rfl
    by_cases h : 4 ≤ k
    · let L := k-1
      let n := N-L
      have e : L+1 = k := by unfold L; omega
      have ls : (L+1)*(L+1) ≤ N := by rw [e]; exact Nat.sqrt_le N
      have nn : L*L < n := by
        have : L*L+L < N := by nlinarith
        unfold n; omega
      have sum : n+L = N := by unfold n; omega
      have hb : ∀ j ≤ n, 38*a j ≤ majorant n :=
        fun j hj => (ih j (by omega)).trans (increasing hj)
      have hw := block 194 (fun _ hu h0 hf => reach_nineteen hu h0 hf L le_rfl) nn _ hb
      rw [sum] at hw
      exact hw.trans (smooth h hk e sum)
    · have lt : N < (k+1)*(k+1) := Nat.lt_succ_sqrt N
      have : N < 16 := by nlinarith
      have hN : (N:ℤ) < 16 := by omega
      unfold majorant
      nlinarith [elementary N,Int.natCast_nonneg N.sqrt]
end WitnessDescent.Sequence
