import Sharing.Sharp.Dealer
import Sharing.General.Size

/-! # The last slot fits for every possible report
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem at_most (hn : 3 ≤ n) (T : Family n) (v : Fin n) : #(places T v) ≤ n := by
  have l := Extra.partners_bound v
  rw [places,card_disjSum,card_disjSum,card_univ,Fintype.card_bool]
  by_cases k : Thin T v
  · rw [if_pos k,if_neg k.inactive,card_univ,Fintype.card_unit,card_empty]
    omega
  rw [if_neg k,card_empty]
  split
  · omega
  rw [card_empty]
  omega

theorem budget (hn : 3 ≤ n) (g : Valid T 2) (v : Fin n) :
    #(Ordinary.positions T v 2 (n-3)) + #(places T v) ≤ 2*(2*n-4)-1 := by
  have a := back_size g v
  have b := at_most hn T v
  rw [Extra.ordinary_size]
  by_cases d : #(back T v) = 2
  · have t : Thin T v := .inl d
    simp only [d,OfNat.ofNat_ne_zero,if_false,places,if_pos t,if_neg t.inactive,
      card_disjSum,card_univ,Fintype.card_bool,Fintype.card_unit,card_empty]
    omega
  have u : #(back T v) = 0 ∨ #(back T v) = 1 := by omega
  rcases u with u|u <;> rw [u] <;> norm_num <;> omega

end
end Incidence
