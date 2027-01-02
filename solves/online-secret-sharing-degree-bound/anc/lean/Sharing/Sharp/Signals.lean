import Sharing.Sharp.LinearPacket
import Sharing.Sharp.Privacy
import Sharing.Sharp.Recovery

/-! # What a zero packet means on the completed family
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable {h : ℕ} {z : Fin n → F} {s : Key F h} {r : Seed F n h}

theorem zero_symbol (z : Fin n → F) (T : Family n) (v : Fin n) (p : Ordinary.Part n h) :
    Ordinary.symbol z T v 0 (0 : Ordinary.Seed F n 2 h) p = 0 := by
  have k := mix_symbol (1:F) (0 : Ordinary.Seed F n 2 h) 0 0 0 z T v p
  simp at k
  exact k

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
    rw [←history _ _ _ _ _ _ m]
    exact congrFun (congrArg Prod.snd (a i hi)) ⟨p,q⟩
  rintro ⟨u,w⟩ i hi
  apply Prod.ext
  · funext p
    have m : p.val ∈ Ordinary.positions T i 2 h := by rw [←Ordinary.known T i]; exact p.property
    exact (Ordinary.history _ _ _ _ _ _ m).trans
      ((u i hi _ m).trans (zero_symbol _ _ _ _))
  funext p
  have m : p.val ∈ places T i := by rw [←known T i]; exact p.property
  exact (history _ _ _ _ _ _ m).trans (w i hi _ m)

theorem determined (g : Valid T 2) (he : e ∈ T)
    (a : ∀ i ∈ e, encode z (report T i) (s,r) = 0) : s = 0 := by
  obtain ⟨u,w⟩ := encoded.mp a
  exact Prod.ext (Ordinary.recover g ⟨_,he,Subset.rfl⟩ u) (w.recover g he Subset.rfl)

theorem hidden_key (g : Valid T 2) (good : Labels z) (no : ¬wins T I) (s : Key F h) :
    ∃ r, ∀ i ∈ I, encode z (report T i) (s,r) = 0 := by
  obtain ⟨u,hu⟩ := Ordinary.hide good.distinct g no 0 s.1
  obtain ⟨x,hx⟩ := adjust g good no s.2
  refine ⟨(u,tape T x),encoded.mpr ⟨?_,hx.silent g⟩⟩
  have a := hu 0
  rw [zero_add] at a
  exact fun i hi p m ↦ (a i hi p m).symm

end
end Incidence
