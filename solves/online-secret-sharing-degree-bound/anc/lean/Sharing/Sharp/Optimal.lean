import Sharing.Sharp.Policy
import Sharing.Sharp.Fields
import Sharing.Separation.Exact

/-! # Exact common linear cost and the corresponding unrestricted construction
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

open Module OnlineLinear

/-- The same family-independent policy works for every valid order.
For the converse it suffices to demand the three-group subproblem.
The denominator is a number of symbols, independent of field size. -/
theorem optimal (n : ℕ) [NeZero n] (hn : 5 ≤ n)
    (F : Type) [Field F] [Fintype F] (q : n+2 ≤ Fintype.card F) :
    (∃ D : Scheme F n (Key F (n-3) × Seed F n (n-3)) (Fin (2*(2*n-4)-1) → F)
        (Key F (n-3)), finrank F (Key F (n-3)) = 2*n-4 ∧ D.Uniform 2 (2*(2*n-4)-1)) ∧
    (∀ {U V K : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
        [AddCommGroup K] [Module F K] [FiniteDimensional F V] [FiniteDimensional F K]
        (D : Scheme F n U V K) (b p : ℕ),
        (∀ T, OnlineLinear.Small T → D.Works T b) → b+p ≤ 2*finrank F K → (2*n-4)*p ≤ finrank F K) := by
  obtain ⟨z,good⟩ := labels n F q
  exact ⟨⟨scheme z,dimension F (by omega),correct (by omega) good⟩,
    fun D _ _ work cap ↦ linear_limit hn work cap⟩

theorem one_saved (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Type) [Field F] [Fintype F] (q : n+2 ≤ Fintype.card F) :
    SymbolBound (n:=n) (fun T ↦ Valid T 2) 2 (Fintype.card F) (2*n-4) 1 := by
  obtain ⟨_,good⟩ := labels n F q
  exact symbols hn good

theorem achievable (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    universal n 2 (2-1/(2*(n:ℝ)-4)) := by
  obtain ⟨p,large,pr⟩ := Nat.exists_infinite_primes (n+2)
  let : Fact p.Prime := ⟨pr⟩
  have u := one_saved n hn (ZMod p) (by rwa [ZMod.card])
  have ans := u.entropy Fintype.one_lt_card (by omega) (by omega)
  simpa only [universal,Nat.cast_sub (by omega : 4 ≤ 2*n),Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat] using ans

end
end Incidence
