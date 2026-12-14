import Mathlib

namespace OMA.Lozenge

abbrev Point := ℕ × ℕ × ℕ

def rotatePoint (p : Point) : Point := (p.2.2, p.1, p.2.1)

@[simp] theorem rotatePoint_three (p : Point) : rotatePoint (rotatePoint (rotatePoint p)) = p := by
  rcases p with ⟨x, y, z⟩
  rfl

theorem rotatePoint_injective : Function.Injective rotatePoint := by
  intro p q hpq
  simpa only [Function.comp_apply, rotatePoint_three] using congrArg (rotatePoint ∘ rotatePoint) hpq

abbrev Anchor (n : ℕ) := {p : Fin n × Fin n × Fin n //
  (p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) + 2 = n}

abbrev Tile (n : ℕ) := Anchor n × Fin 3

def anchorPoint {n : ℕ} (p : Anchor n) : Point := (p.val.1.val, p.val.2.1.val, p.val.2.2.val)

def rotateAnchor {n : ℕ} (p : Anchor n) : Anchor n :=
  ⟨(p.val.2.2, p.val.1, p.val.2.1), by have h := p.property; dsimp at h ⊢; omega⟩

@[simp] theorem rotateAnchor_three {n : ℕ} (p : Anchor n) :
    rotateAnchor (rotateAnchor (rotateAnchor p)) = p := by
  rcases p with ⟨⟨x, y, z⟩, h⟩
  rfl

def rotateDirection (d : Fin 3) : Fin 3 := d + 1

@[simp] theorem rotateDirection_three (d : Fin 3) :
    rotateDirection (rotateDirection (rotateDirection d)) = d := by
  fin_cases d <;> rfl

def rotateTile {n : ℕ} (t : Tile n) : Tile n := (rotateAnchor t.1, rotateDirection t.2)

@[simp] theorem rotateTile_three {n : ℕ} (t : Tile n) :
    rotateTile (rotateTile (rotateTile t)) = t := by
  apply Prod.ext <;> simp [rotateTile]

def rotation (n : ℕ) : Equiv.Perm (Tile n) where
  toFun := rotateTile
  invFun := rotateTile ∘ rotateTile
  left_inv := rotateTile_three
  right_inv := rotateTile_three

def down {n : ℕ} (t : Tile n) : Point := anchorPoint t.1

def up {n : ℕ} (t : Tile n) : Point :=
  let (x, y, z) := down t
  if t.2.val = 0 then (x+1, y, z) else if t.2.val = 1 then (x, y+1, z) else (x, y, z+1)

@[simp] theorem down_rotation {n : ℕ} (t : Tile n) : down (rotation n t) = rotatePoint (down t) := rfl

@[simp] theorem up_rotation {n : ℕ} (t : Tile n) : up (rotation n t) = rotatePoint (up t) := by
  rcases t with ⟨p, d⟩
  fin_cases d <;> rfl

def Compatible {n : ℕ} (p q : Tile n) : Prop := down p ≠ down q ∧ up p ≠ up q

instance {n : ℕ} (p q : Tile n) : Decidable (Compatible p q) := by
  unfold Compatible
  infer_instance

@[simp] theorem compatible_rotation {n : ℕ} (p q : Tile n) :
    Compatible (rotation n p) (rotation n q) ↔ Compatible p q := by
  simp only [Compatible, down_rotation, up_rotation]
  constructor
  · exact fun ⟨hd, hu⟩ => ⟨fun he => hd (congrArg rotatePoint he), fun he => hu (congrArg rotatePoint he)⟩
  · exact fun ⟨hd, hu⟩ => ⟨fun he => hd (rotatePoint_injective he), fun he => hu (rotatePoint_injective he)⟩

def GoodMatching {n : ℕ} (s : Finset (Tile n)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Compatible p q

instance {n : ℕ} (s : Finset (Tile n)) : Decidable (GoodMatching s) := by
  unfold GoodMatching
  exact @Finset.decidableDforallFinset _ s (fun p _ => ∀ q ∈ s, p ≠ q → Compatible p q)
    (fun p _ => @Finset.decidableDforallFinset _ s (fun q _ => p ≠ q → Compatible p q) (fun _ _ => inferInstance))

abbrev Matching (n k : ℕ) := {s : Finset (Tile n) // s.card = k ∧ GoodMatching s}

noncomputable def tilings (n k : ℕ) : ℕ := Fintype.card (Matching n k)

def rotateMatching {n k : ℕ} : Function.End (Matching n k) := fun s =>
  ⟨s.val.map (rotation n).toEmbedding, by
    refine ⟨by simpa only [Finset.card_map] using s.property.1, ?_⟩
    intro p hp q hq hpq
    obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
    exact (compatible_rotation p' q').mpr (s.property.2 p' hp' q' hq' (fun he => hpq (by rw [he])))⟩

theorem rotateMatching_three {n k : ℕ} (s : Matching n k) :
    rotateMatching (rotateMatching (rotateMatching s)) = s := by
  apply Subtype.ext
  change ((s.val.map (rotation n).toEmbedding).map
    (rotation n).toEmbedding).map (rotation n).toEmbedding = s.val
  simp only [Finset.map_map]
  have h : (((rotation n).toEmbedding.trans (rotation n).toEmbedding).trans
      (rotation n).toEmbedding) = Function.Embedding.refl (Tile n) := by
    apply Function.Embedding.ext
    intro t
    exact rotateTile_three t
  rw [h, Finset.map_refl]

def IsInvariant {n k : ℕ} (s : Matching n k) : Prop := rotateMatching s = s

instance {n k : ℕ} (s : Matching n k) : Decidable (IsInvariant s) := by
  unfold IsInvariant
  infer_instance

abbrev InvariantMatching (n k : ℕ) := {s : Matching n k // IsInvariant s}

theorem card_modEq_invariant (n k : ℕ) :
    tilings n k ≡ Fintype.card (InvariantMatching n k) [MOD 3] := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h : (@rotateMatching n k) ^ 3 ^ 1 = 1 := by
    funext s
    exact rotateMatching_three s
  exact Equiv.Perm.card_fixedPoints_modEq h

end OMA.Lozenge
