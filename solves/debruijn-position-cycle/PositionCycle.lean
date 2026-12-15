import FirstReturn
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Ring

/- A395616, proposed by Noah Weninger, Timothy Christopher Miller and
Bailey Parrish. Compare the registered formulation of @esracummings31-blip.
This theorem takes a trace as input. The large binary data are checked separately. -/
namespace PositionCycle
open Equiv FirstReturn

variable {n : ℕ}
abbrev R (n : ℕ) := ZMod (2 ^ n)

def block (w : R n → R n) (i : R n) : ℕ → R n
  | 0 => 0
  | k+1 => 2 * block w i k + w (i+k)

theorem overlap (w : R n → R n) (i : R n) (k : ℕ) :
    block w (i+1) k + 2^k * w i = block w i (k+1) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, block, ← ih, pow_succ]
    have h : i+1+(k : R n) = i+↑(k+1) := by push_cast; ring
    rw [h]
    ring

theorem follows (w : R n → R n) (bits : ∀ i, w i = 0 ∨ w i = 1) (i : R n) :
    block w (i+1) n = 2 * block w i n ∨
    block w (i+1) n = 2 * block w i n + 1 := by
  have h := overlap w i n
  have z : (2 : R n)^n = 0 := by
    have a := ZMod.natCast_self (2^n)
    rw [Nat.cast_pow, Nat.cast_ofNat] at a
    exact a
  rw [z, zero_mul, add_zero, block] at h
  rcases bits (i+n) with h0 | h1
  · exact Or.inl (by simpa [h0] using h)
  · exact Or.inr (by simpa [h1] using h)

def admissible (p : Perm (R n)) : Prop :=
  p.IsCycle ∧ p.support = Finset.univ ∧ ∀ i, p (i+1) = 2 * p i ∨ p (i+1) = 2 * p i + 1

/-- A trace with no premature visit implies all parts of the OEIS condition. -/
theorem of_trace (hn : 0 < n) (w : R n → R n) (bits : ∀ i, w i = 0 ∨ w i = 1)
    (B : R n → Prop) (ho : B 0) (ds : List ℕ)
    (ht : Trace (fun i => block w i n) B 0 0 ds) (hs : ds.sum = 2^n) :
    ∃ p : Perm (R n), (∀ i, p i = block w i n) ∧ admissible p := by
  let f := fun i => block w i n
  have hc : ds.sum = Fintype.card (R n) := hs.trans (ZMod.card (2^n)).symm
  obtain ⟨hf, hy⟩ := permutation f B 0 ho ds ht hc
  let p : Perm (R n) := Equiv.ofBijective f hf
  have h0 : p 0 ≠ 0 := by
    have h2 : 1 < 2^n := one_lt_pow₀ (by decide) (by omega)
    exact (trace_closes f B 0 ho 0 ds ht).2 1 (by decide) (by omega)
  have hsame (i) : p.SameCycle 0 i := by
    obtain ⟨j, _, hj⟩ := hy i
    refine ⟨j, ?_⟩
    rw [zpow_natCast, Perm.coe_pow]
    exact hj
  refine ⟨p, fun _ => rfl, ⟨0,h0,fun {_} _ => hsame _⟩, ?_, follows w bits⟩
  apply Finset.eq_univ_iff_forall.mpr
  intro i
  exact Perm.mem_support.mpr (mt (hsame i).apply_eq_self_iff.mpr h0)

#print axioms overlap
#print axioms follows
#print axioms of_trace
end PositionCycle
