import Sharing.Three.Checked

/-! # A common dealer for one triple and two pairs
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

open Module OnlineLinear

def scheme (z : Fin n → F) :
    Scheme F n (Key F (n-4) × Seed F n (n-4)) (Fin (2*(2*n-5)-1) → F) (Key F (n-4)) :=
  fixed (encode (h:=n-4) z) (2*(2*n-5)-1)

theorem cost (F : Type) [Field F] (hn : 4 ≤ n) (g : Shape T) (v : Fin n) :
    finrank F (Packet F (n-4) (report T v)) ≤ 2*(2*n-5)-1 := by
  unfold Packet report
  rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_coe,Fintype.card_coe]
  simp only [known,Ordinary.known]
  exact budget hn g v

omit [NeZero n] in
theorem dimension (F : Type) [Field F] (hn : 4 ≤ n) :
    finrank F (Key F (n-4)) = 2*n-5 := by
  simp only [Key,ExtraKey,Ordinary.Key,Ordinary.Line,Plane,finrank_prod,finrank_pi,
    Fintype.card_fin,finrank_self]
  omega

theorem correct {z : Fin n → F} (hn : 4 ≤ n) (inj : Function.Injective z)
    (odd : (2:F) ≠ 0) (T : Family n) (g : Shape T) : (scheme z).Works T (2*(2*n-5)-1) := by
  apply fixed_works
  · exact cost F hn g
  · rintro e he ⟨s,r⟩ a
    exact determined g odd he a
  exact fun I no ↦ hidden_key g inj odd no

omit [NeZero n] in
theorem alphabet (F : Type) [Fintype F] (hn : 4 ≤ n) :
    Fintype.card (Key F (n-4)) = Fintype.card F ^ (2*n-5) := by
  simp only [Key,ExtraKey,Ordinary.Key,Ordinary.Line,Plane,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin]
  rw [show 2*n-5 = ((n-4)+(n-4))+(1+(1+1)) by omega,pow_add,pow_add,pow_add,pow_add,pow_one]

theorem symbols [Fintype F] {z : Fin n → F} (hn : 4 ≤ n) (inj : Function.Injective z)
    (odd : (2:F) ≠ 0) : SymbolBound (n:=n) Shape 2 (Fintype.card F) (2*n-5) 1 := by
  apply OnlineLinear.symbols_for (scheme z) rfl (correct hn inj odd) _ (alphabet F hn) rfl
  rw [alphabet F hn]
  exact le_trans (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
    (Nat.le_self_pow (show 2*n-5 ≠ 0 by omega) _)

end
end Three
