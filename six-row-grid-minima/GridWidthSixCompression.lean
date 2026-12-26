module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Choose

@[expose] public section

namespace GridWidthSix

open Relation

/-- A coloring is constant across every edge of the relation. -/
def Respects {α : Type*} (adj : α → α → Prop) (color : α → Bool) : Prop :=
  ∀ u v, adj u v → color u = color v

/-- Any edge-constant binary coloring is constant on the retained vertices. -/
def OneComponent {α : Type*} (present : α → Prop) (adj : α → α → Prop) : Prop :=
  ∀ color : α → Bool, Respects adj color →
    ∀ u v, present u → present v → color u = color v

theorem respects_eqvGen {α : Type*} {adj : α → α → Prop} {color : α → Bool}
    (h : Respects adj color) : Respects (EqvGen adj) color := by
  intro u v huv
  induction huv with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihu ihv => exact ihu.trans ihv

theorem oneComponent_iff_eqvGen {α : Type*} (present : α → Prop) (adj : α → α → Prop) :
    OneComponent present adj ↔ ∀ u v, present u → present v → EqvGen adj u v := by
  constructor
  · intro h u v hu hv
    classical
    let color (r : α) := decide (EqvGen adj u r)
    have hColor : Respects adj color := by
      intro a b hab
      have hab' := EqvGen.rel _ _ hab
      have hIff : EqvGen adj u a ↔ EqvGen adj u b :=
        ⟨fun h => h.trans _ _ _ hab', fun h => h.trans _ _ _ (hab'.symm _ _)⟩
      unfold color
      exact Bool.decide_congr hIff
    have hSame := h color hColor u v hu hv
    have hTrue : color u = true := by simp [color, EqvGen.refl]
    have hAnswer : color v = true := hSame.symm.trans hTrue
    exact of_decide_eq_true hAnswer
  · intro h color hr u v hu hv
    exact respects_eqvGen hr u v (h u v hu hv)

section Compression

variable {α β : Type*}
variable (left : α → α → Prop) (right : β → β → Prop) (join : α → β → Prop)

def expandedAdj : (α ⊕ β) → (α ⊕ β) → Prop
  | .inl u, .inl v => left u v
  | .inr u, .inr v => right u v
  | .inl u, .inr v => join u v
  | .inr u, .inl v => join v u

def reducedAdj (u v : β) : Prop :=
  right u v ∨ ∃ a b, join a u ∧ EqvGen left a b ∧ join b v

def combinedPresent (lp : α → Prop) (rp : β → Prop) : (α ⊕ β) → Prop
  | .inl u => lp u
  | .inr v => rp v

/-- Every retained vertex in the eliminated part belongs to a component that
meets the retained part. -/
def Covered (lp : α → Prop) (rp : β → Prop) : Prop :=
  ∀ a, lp a → ∃ b c, EqvGen left a b ∧ join b c ∧ rp c

/-- Replacing a component by edges between the vertices it joins preserves
connectivity, provided each component meets the retained side. -/
theorem compression_iff (lp : α → Prop) (rp : β → Prop)
    (hLeft : ∀ a b, left a b → lp a ∧ lp b)
    (hJoin : ∀ a b, join a b → lp a ∧ rp b)
    (hRight : ∃ u, rp u) :
    OneComponent (combinedPresent lp rp) (expandedAdj left right join) ↔
      Covered left join lp rp ∧ OneComponent rp (reducedAdj left right join) := by
  classical
  constructor
  · intro hConnected
    have hCover : Covered left join lp rp := by
      intro a ha
      by_contra hMiss
      let leftColor (b : α) := decide (EqvGen left a b)
      let color : α ⊕ β → Bool := Sum.elim leftColor (fun _ => false)
      have hLeftColor : Respects left leftColor := by
        intro u v huv
        have e := EqvGen.rel _ _ huv
        unfold leftColor
        exact Bool.decide_congr ⟨fun h => h.trans _ _ _ e, fun h => h.trans _ _ _ (e.symm _ _)⟩
      have hJoinColor : ∀ u v, join u v → leftColor u = false := by
        intro u v hv
        apply decide_eq_false
        intro hr
        exact hMiss ⟨u, v, hr, hv, (hJoin _ _ hv).2⟩
      have hRespects : Respects (expandedAdj left right join) color := by
        intro u v huv
        cases u <;> cases v
        · exact hLeftColor _ _ huv
        · exact hJoinColor _ _ huv
        · exact (hJoinColor _ _ huv).symm
        · rfl
      obtain ⟨z, hz⟩ := hRight
      have h := hConnected color hRespects (.inl a) (.inr z) ha hz
      change leftColor a = false at h
      simp [leftColor, EqvGen.refl] at h
    refine ⟨hCover, ?_⟩
    intro tail hTail u v hu hv
    choose exit dest hLink hExit hDest using hCover
    let head (a : α) := if ha : lp a then tail (dest a ha) else false
    let color : α ⊕ β → Bool := Sum.elim head tail
    have hHead (a b : α) (hab : left a b) : head a = head b := by
      obtain ⟨ha, hb⟩ := hLeft _ _ hab
      have link := ((hLink a ha).symm _ _).trans _ _ _
        ((EqvGen.rel _ _ hab).trans _ _ _ (hLink b hb))
      have same := hTail (dest a ha) (dest b hb)
        (.inr ⟨exit a ha, exit b hb, hExit a ha, link, hExit b hb⟩)
      simpa only [head, dif_pos ha, dif_pos hb] using same
    have hCross (a : α) (b : β) (hab : join a b) : head a = tail b := by
      have ha := (hJoin _ _ hab).1
      have same := hTail (dest a ha) b
        (.inr ⟨exit a ha, a, hExit a ha, (hLink a ha).symm _ _, hab⟩)
      simpa only [head, dif_pos ha] using same
    have hColor : Respects (expandedAdj left right join) color := by
      intro a b hab
      cases a <;> cases b
      · exact hHead _ _ hab
      · exact hCross _ _ hab
      · exact (hCross _ _ hab).symm
      · exact hTail _ _ (.inl hab)
    exact hConnected color hColor (.inr u) (.inr v) hu hv
  · rintro ⟨hCover, hConnected⟩ color hColor u v hu hv
    let tail (b : β) := color (.inr b)
    have hLeftColor : Respects left (fun a => color (.inl a)) :=
      fun a b hab => hColor (.inl a) (.inl b) hab
    have hTail : Respects (reducedAdj left right join) tail := by
      intro a b hab
      rcases hab with hab | ⟨x, y, hx, hxy, hy⟩
      · exact hColor (.inr a) (.inr b) hab
      · exact (hColor (.inl x) (.inr a) hx).symm.trans
          ((respects_eqvGen hLeftColor _ _ hxy).trans (hColor (.inl y) (.inr b) hy))
    obtain ⟨z, hz⟩ := hRight
    have hAll (a : α ⊕ β) (ha : combinedPresent lp rp a) : color a = tail z := by
      cases a with
      | inl a =>
        obtain ⟨b, c, hab, hb, hc⟩ := hCover a ha
        exact (respects_eqvGen hLeftColor a b hab).trans
          ((hColor (.inl b) (.inr c) hb).trans (hConnected tail hTail c z hc hz))
      | inr a => exact hConnected tail hTail a z ha hz
    exact (hAll u hu).trans (hAll v hv).symm

/-- If the retained side is empty, all retained vertices lie in the
eliminated part, and connectivity reduces to that part alone. -/
theorem compression_empty_right (lp : α → Prop) (rp : β → Prop)
    (hJoin : ∀ a b, join a b → rp b) (hEmpty : ∀ b, ¬ rp b) :
    OneComponent (combinedPresent lp rp) (expandedAdj left right join) ↔ OneComponent lp left := by
  constructor
  · intro h head hHead u v hu hv
    let color : α ⊕ β → Bool := Sum.elim head (fun _ => false)
    have hColor : Respects (expandedAdj left right join) color := by
      intro a b hab
      rcases a with a | a <;> rcases b with b | b
      · exact hHead a b hab
      · exact False.elim (hEmpty b (hJoin a b hab))
      · exact False.elim (hEmpty a (hJoin b a hab))
      · rfl
    exact h color hColor (.inl u) (.inl v) hu hv
  · intro h color hColor u v hu hv
    rcases u with u | u
    · rcases v with v | v
      · exact h (fun w => color (.inl w)) (fun a b hab => hColor (.inl a) (.inl b) hab)
          u v hu hv
      · exact False.elim (hEmpty v hv)
    · exact False.elim (hEmpty u hu)

end Compression

end GridWidthSix
