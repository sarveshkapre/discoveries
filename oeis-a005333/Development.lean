module

public import ProblemData

@[expose] public section

-- Sarvesh Kapre, 2026. Licensed under the Apache License, Version 2.0.
-- Lean 4.36 module port of a separately authored proof. The proposition replaces the reference to the upstream placeholder.

namespace OMA.S_oeis_a005333

open Relation

private theorem trackFromLeft {n : ℕ} (D : Matrix n) (a : Fin n)
    {v : Fin n ⊕ Fin n} (h : ReflTransGen (incidence D).Adj (.inl a) v) :
    match v with
    | .inl x => ReflTransGen (commonOut D) a x
    | .inr y => ∃ x, ReflTransGen (commonOut D) a x ∧ D x y = true := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail u v earlier edge ih =>
      cases u <;> cases v
      · exact False.elim edge
      · exact ⟨_,ih,edge⟩
      · obtain ⟨x,hx,he⟩ := ih
        exact hx.tail ⟨_,he,edge⟩
      · exact False.elim edge

private theorem trackFromRight {n : ℕ} (D : Matrix n) (a : Fin n)
    {v : Fin n ⊕ Fin n} (h : ReflTransGen (incidence D).Adj (.inr a) v) :
    match v with
    | .inl x => ∃ y, ReflTransGen (commonIn D) a y ∧ D x y = true
    | .inr y => ReflTransGen (commonIn D) a y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail u v earlier edge ih =>
      cases u <;> cases v
      · exact False.elim edge
      · obtain ⟨y,hy,he⟩ := ih
        exact hy.tail ⟨_,he,edge⟩
      · exact ⟨_,ih,edge⟩
      · exact False.elim edge

private theorem liftLeft {n : ℕ} (D : Matrix n) {x y : Fin n}
    (h : ReflTransGen (commonOut D) x y) :
    (incidence D).Reachable (.inl x) (.inl y) := by
  apply (incidence D).reachable_iff_reflTransGen .. |>.mpr
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail u v earlier edge ih =>
      obtain ⟨z,hu,hv⟩ := edge
      exact (ih.tail (c := Sum.inr z) hu).tail hv

private theorem liftRight {n : ℕ} (D : Matrix n) {x y : Fin n}
    (h : ReflTransGen (commonIn D) x y) :
    (incidence D).Reachable (.inr x) (.inr y) := by
  apply (incidence D).reachable_iff_reflTransGen .. |>.mpr
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail u v earlier edge ih =>
      obtain ⟨z,hu,hv⟩ := edge
      exact (ih.tail (c := Sum.inl z) hu).tail hv

private theorem last_step {α : Type*} {R : α → α → Prop} {a b : α}
    (h : ReflTransGen R a b) (hne : a ≠ b) : ∃ z, R z b := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | tail earlier edge => exact ⟨_,edge⟩

theorem connected_iff {n : ℕ} (hn : 1 < n) (D : Matrix n) :
    (incidence D).Connected ↔
      stronglyConnected (commonOut D) ∧ stronglyConnected (commonIn D) := by
  constructor
  · intro h
    exact ⟨fun x y => trackFromLeft D x
      (((incidence D).reachable_iff_reflTransGen _ _).mp (h.preconnected (.inl x) (.inl y))),
      fun x y => trackFromRight D x
      (((incidence D).reachable_iff_reflTransGen _ _).mp (h.preconnected (.inr x) (.inr y)))⟩
  · rintro ⟨hL,hR⟩
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have hij : i ≠ j := by intro he; have hv := congrArg Fin.val he; simp [i,j] at hv
    obtain ⟨a,b,hia,hja⟩ := last_step (hL i j) hij
    have hArc : (incidence D).Reachable (.inl a) (.inr b) :=
      (((incidence D).reachable_iff_reflTransGen _ _).mpr (ReflTransGen.single hia))
    have : Nonempty (Fin n ⊕ Fin n) := ⟨.inl i⟩
    refine ⟨?_⟩
    intro x y
    cases x with
    | inl x =>
        cases y with
        | inl y => exact liftLeft D (hL x y)
        | inr y => exact (liftLeft D (hL x a)).trans (hArc.trans (liftRight D (hR b y)))
    | inr x =>
        cases y with
        | inl y =>
            exact (liftRight D (hR x b)).trans (hArc.symm.trans (liftLeft D (hL a y)))
        | inr y => exact liftRight D (hR x y)

end OMA.S_oeis_a005333

theorem OMA.solution : OMA.S_oeis_a005333.RegistryClaim := by
  intro n hn
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (OMA.S_oeis_a005333.connected_iff hn)
