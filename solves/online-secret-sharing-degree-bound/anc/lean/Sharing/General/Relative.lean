import Sharing.General.VectorPolicy
import Mathlib.Data.Nat.Prime.Infinite

/-! # A uniform fraction of the degree bound

Two independent scalar coordinates give three different projections.
An odd number of completions costs no more per group than an even number.
-/
namespace Degree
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
      (Nat.le_self_pow (by positivity : 2*h+2≠0) _)
  · exact fun _ yes _ _ _ _ ↦ recover g hd yes
  exact fun _ no ↦ hide inj g hd no

theorem saved (hz : Function.Injective z) (hd : 2 ≤ d)
    (wh : 2*(n-2)+1 ≤ h) :
    SymbolBound (fun T : Family n ↦ Valid T d) d (Fintype.card F) (2*h+2) d := by
  refine ⟨policy z d h,key_size F h,uniform_mass _,fun T g ↦ ⟨correct hz g hd _,fun v ↦ ?_⟩⟩
  exact (packet_size F T v d h).le.trans (Nat.pow_le_pow_right Fintype.card_pos
    (Nat.le_sub_of_add_le (VectorSharing.width g hd wh v)))

/-- One symbol per permitted incidence, over any field with n distinct labels. -/
theorem proportional (hz : Function.Injective z) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    SymbolBound (fun T : Family n ↦ Valid T d) d (Fintype.card F) (4*n-4) d := by
  rw [show 4*n-4 = 2*(2*(n-2)+1)+2 by omega]
  exact saved hz hd le_rfl

theorem relative (n d : ℕ) [NeZero n] (hn : 2 ≤ n) (hd : 2 ≤ d) :
    universal n d (d - (d:ℝ)/(4*n-4)) := by
  obtain ⟨p,large,pr⟩ := Nat.exists_infinite_primes n
  let : Fact p.Prime := ⟨pr⟩
  let a : Fin n → ZMod p := fun i ↦ i.val
  have hin : Function.Injective a := by
    intro i j hi
    apply Fin.ext
    have w := congrArg ZMod.val hi
    unfold a at w
    rwa [ZMod.val_natCast_of_lt (i.isLt.trans_le large), ZMod.val_natCast_of_lt (j.isLt.trans_le large)] at w
  unfold universal
  have ans := (proportional hin hn hd).entropy Fintype.one_lt_card
    (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  simpa only [Nat.cast_sub (by omega : 4 ≤ 4*n),Nat.cast_mul,Nat.cast_ofNat] using ans

end
end Degree
