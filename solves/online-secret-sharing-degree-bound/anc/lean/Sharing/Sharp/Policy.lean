import Sharing.Sharp.Signals
import Sharing.Sharp.Budget

/-! # Attaining the exact degree-two cost with a common linear dealer
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

open Module OnlineLinear

def scheme (z : Fin n → F) :
    Scheme F n (Key F (n-3) × Seed F n (n-3)) (Fin (2*(2*n-4)-1) → F) (Key F (n-3)) :=
  fixed (encode (h:=n-3) z) (2*(2*n-4)-1)

theorem cost (F : Type) [Field F] (hn : 3 ≤ n) (g : Valid T 2) (v : Fin n) :
    finrank F (Packet F (n-3) (report T v)) ≤ 2*(2*n-4)-1 := by
  unfold Packet report
  rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_coe,Fintype.card_coe]
  simp only [known,Ordinary.known]
  exact budget hn g v

omit [NeZero n] in
theorem dimension (F : Type) [Field F] (hn : 3 ≤ n) :
    finrank F (Key F (n-3)) = 2*n-4 := by
  simp only [Key,Ordinary.Key,Ordinary.Line,Plane,finrank_prod,finrank_pi,
    Fintype.card_fin,finrank_self]
  omega

theorem correct {z : Fin n → F} (hn : 3 ≤ n) (good : Labels z) :
    (scheme z).Uniform 2 (2*(2*n-4)-1) := by
  intro T g
  apply fixed_works
  · exact cost F hn g
  · rintro e he ⟨s,r⟩ a
    exact determined g he a
  exact fun I no ↦ hidden_key g good no

omit [NeZero n] in
theorem alphabet (F : Type) [Fintype F] (hn : 3 ≤ n) :
    Fintype.card (Key F (n-3)) = Fintype.card F ^ (2*n-4) := by
  simp only [Key,Ordinary.Key,Ordinary.Line,Plane,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [show 2*n-4 = ((n-3)+(n-3))+(1+1) by omega,pow_add,pow_add,pow_add,pow_one]

theorem symbols [Fintype F] {z : Fin n → F} (hn : 3 ≤ n) (good : Labels z) :
    SymbolBound (n:=n) (fun T ↦ Valid T 2) 2 (Fintype.card F) (2*n-4) 1 := by
  apply OnlineLinear.symbols (scheme z) rfl (correct hn good) _ (alphabet F hn) rfl
  rw [alphabet F hn]
  exact le_trans (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
    (Nat.le_self_pow (show 2*n-4 ≠ 0 by omega) _)

end
end Incidence
