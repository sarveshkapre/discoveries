import Sharing.General.LinePolicy
import Mathlib.Data.Nat.Prime.Infinite

/-! # The improved price for arbitrary groups

For a saving of one symbol, the field and length are independent of the cap.
Both perfect sharing and the alphabet bound refer to the same policy.
-/
namespace Lines
open Hyper Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n}
variable {F : Type} [Field F] [Fintype F] {z : Fin n → F}

theorem correct (inj : Function.Injective z) (g : Valid T d) (hd : 2 ≤ d) (h : ℕ) :
    (run (policy z d h) T).perfect (wins T) := by
  apply perfect_of_translation
  · rw [key_size]
    exact le_trans (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
      (Nat.le_self_pow (by positivity : 2*h+1≠0) _)
  · exact fun _ yes _ _ _ _ ↦ recover g hd yes
  exact fun _ no ↦ hide inj g hd no

/-- A finite alphabet bound with the uniform secret and privacy for the same policy.
Pairing all completions allows r = floor(d/2) when one extra line is available. -/
theorem symbols_saved {r : ℕ} (hz : Function.Injective z) (hd : 2 ≤ d)
    (wh : n-2 ≤ h) (want : 2*r ≤ d) (extra : 2*r = d → 4 ≤ d → n-2 < h) :
    SymbolBound (fun T : Family n ↦ Valid T d) d (Fintype.card F) (2*h+1) r := by
  refine ⟨policy z d h,key_size F h,uniform_mass _,fun T g ↦ ⟨correct hz g hd _,fun v ↦ ?_⟩⟩
  exact (packet_size F T v d h).le.trans
    (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_sub_of_add_le (Extra.saving g hd wh want extra v)))

/-- A uniform secret of 2(n−2)+1 symbols and a saving of one symbol. -/
theorem one_saved (hz : Function.Injective z) (hd : 2 ≤ d) :
    SymbolBound (fun T : Family n ↦ Valid T d) d (Fintype.card F) (2*(n-2)+1) 1 :=
  symbols_saved hz hd le_rfl (by omega) (by omega)

/-- The number of ordinary lines sufficient for the saving floor(d/2).
Taking h = n−1 for every d works as well. -/
def copies (n d : ℕ) := n-2 + if 4 ≤ d ∧ d % 2 = 0 then 1 else 0

theorem half_saved (hz : Function.Injective z) (hd : 2 ≤ d) :
    SymbolBound (fun T : Family n ↦ Valid T d) d (Fintype.card F) (2*copies n d+1) (d/2) := by
  apply symbols_saved hz hd
  · unfold copies; split <;> omega
  · omega
  · intro eq big
    rw [copies, if_pos ⟨big, by omega⟩]
    omega

theorem field_rate {r : ℕ} (inj : Function.Injective z) (hd : 2 ≤ d) (wh : n-2 ≤ h)
    (want : 2*r ≤ d) (extra : 2*r = d → 4 ≤ d → n-2 < h) :
    universal n d (d - r/(2*(h:ℝ)+1)) := by
  unfold universal
  have ans := (symbols_saved inj hd wh want extra).entropy Fintype.one_lt_card
    (by omega) ((show r ≤ d by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using ans

/-- No field is part of the hypothesis on the input family. -/
theorem price {r : ℕ} (hd : 2 ≤ d) (wh : n-2 ≤ h)
    (want : 2*r ≤ d) (extra : 2*r = d → 4 ≤ d → n-2 < h) :
    universal n d (d - r/(2*(h:ℝ)+1)) := by
  obtain ⟨p,large,pr⟩ := Nat.exists_infinite_primes n
  let : Fact p.Prime := ⟨pr⟩
  let a : Fin n → ZMod p := fun i ↦ i.val
  have hin : Function.Injective a := by
    intro i j hi
    apply Fin.ext
    have w := congrArg ZMod.val hi
    unfold a at w
    rwa [ZMod.val_natCast_of_lt (i.isLt.trans_le large), ZMod.val_natCast_of_lt (j.isLt.trans_le large)] at w
  exact field_rate hin hd wh want extra

/-- The gain grows with the degree bound, with no restriction on group sizes. -/
theorem degree_rate (n d : ℕ) [NeZero n] (hd : 2 ≤ d) :
    universal n d (d - ((d/2:ℕ):ℝ)/(2*(copies n d:ℝ)+1)) := by
  apply price hd
  · unfold copies; split <;> omega
  · omega
  · intro eq big
    rw [copies, if_pos ⟨big, by omega⟩]
    omega

/-- The general, family-independent guarantee in terms of the actual n. -/
theorem inverse_linear (n d : ℕ) [NeZero n] (hn : 2 ≤ n) (hd : 2 ≤ d) :
    universal n d ((d:ℝ) - 1/(2*n-3)) := by
  have e : 2*(n:ℝ)-3 = 2*((n-2:ℕ):ℝ)+1 := by rw [Nat.cast_sub hn,Nat.cast_ofNat]; ring
  rw [e]
  simpa only [Nat.cast_one] using price (n:=n) (h:=n-2) (r:=1) hd le_rfl (by omega) (by omega)

end
end Lines
