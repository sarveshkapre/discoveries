import Sharing.Three.Packet
import Sharing.Three.ReadGrid
import Sharing.Three.Unchanged

/-! # Combining the line packets and the three-coordinate packet
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable {h : ℕ} {z : Fin n → F} {s : Key F h} {r : Seed F n h}

theorem encoded : (∀ i ∈ I, encode z (report T i) (s,r) = 0) ↔
    Ordinary.Same z T I s.1 0 r.1 0 ∧ Silent z T s.2 r.2 I := by
  constructor
  · intro a
    constructor
    · intro i hi p m
      have q : p ∈ Ordinary.positions (past T i) i 2 h := by rwa [Ordinary.known]
      rw [zero_symbol,←Ordinary.history _ _ _ _ _ _ m]
      exact congrFun (congrArg Prod.fst (a i hi)) ⟨p,q⟩
    intro i hi p m
    have q : p ∈ places (past T i) i := by rwa [known]
    rw [←history _ _ _ _ _ _]
    exact congrFun (congrArg Prod.snd (a i hi)) ⟨p,q⟩
  rintro ⟨u,w⟩ i hi
  apply Prod.ext
  · funext p
    have m : p.val ∈ Ordinary.positions T i 2 h := by rw [←Ordinary.known T i]; exact p.property
    exact (Ordinary.history _ _ _ _ _ _ m).trans
      ((u i hi _ m).trans (zero_symbol _ _ _ _))
  funext p
  have m : p.val ∈ places T i := by rw [←known T i]; exact p.property
  exact (history _ _ _ _ _ _).trans (w i hi _ m)

theorem determined (g : Shape T) (odd : (2:F) ≠ 0) (he : e ∈ T)
    (a : ∀ i ∈ e, encode z (report T i) (s,r) = 0) : s = 0 := by
  obtain ⟨u,w⟩ := encoded.mp a
  exact Prod.ext (Ordinary.recover g.1 ⟨_,he,Subset.rfl⟩ u) (w.recover g odd he Subset.rfl)

theorem hidden_key (g : Shape T) (inj : Function.Injective z)
    (odd : (2:F) ≠ 0) (no : ¬wins T I) (s : Key F h) :
    ∃ r, ∀ i ∈ I, encode z (report T i) (s,r) = 0 := by
  obtain ⟨u,hu⟩ := Ordinary.hide inj g.1 no 0 s.1
  obtain ⟨x,hx⟩ := private_shift g inj odd no s.2
  refine ⟨(u,x),encoded.mpr ⟨?_,hx⟩⟩
  have a := hu 0
  rw [zero_add] at a
  exact fun i hi p m ↦ (a i hi p m).symm

theorem budget (hn : 4 ≤ n) (g : Shape T) (v : Fin n) :
    #(Ordinary.positions T v 2 (n-4)) + #(places T v) ≤ 2*(2*n-5)-1 := by
  have a := back_size g.1 v
  have b := Extra.partners_bound v
  rw [Extra.ordinary_size]
  by_cases d : #(back T v) = 2
  · have t : Sink T v := d
    simp only [d,OfNat.ofNat_ne_zero,if_false,places,if_neg (at_two t),
      card_disjSum,card_univ,Fintype.card_bool,Fintype.card_unit,card_empty]
    omega
  have u : #(back T v) = 0 ∨ #(back T v) = 1 := by omega
  rcases u with u|u <;> by_cases m : Initial T v <;>
    simp [places,m,u] <;> omega

end
end Three
