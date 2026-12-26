module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145Count.lean

public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
The marked-gap generating function can be realized by a weight-preserving bijection.
This file counts the gap parameters. The correspondence with the Stufken–Tang
normal forms and with array isomorphism classes is a separate step.
-/

namespace A130145

/-- The marker is 0 (the smallest magnitude) or the index of the marked drop.
The four gap variables already have the extra unit for a marked drop removed. -/
structure Gaps where
  first : ℕ
  second : ℕ
  third : ℕ
  fourth : ℕ
  padding : ℕ
  smallest : ℕ
  marker : Fin 5
  positive : Bool
  deriving DecidableEq

/-- Bound index minus one, expressed in gap coordinates. -/
def Gaps.weight (g : Gaps) : ℕ :=
  g.first + 2 * g.second + 3 * g.third + 4 * g.fourth +
    2 * g.padding + g.marker.val +
    if g.positive then 3 * g.smallest else 1 + 5 * g.smallest

/-- Three part types of weight one, one of weight two, two of weight three. -/
structure Parts where
  oneA : ℕ
  oneB : ℕ
  slack : ℕ
  two : ℕ
  threeA : ℕ
  threeB : ℕ
  deriving DecidableEq

def Parts.weight (p : Parts) : ℕ :=
  p.oneA + p.oneB + p.slack + 2 * p.two + 3 * p.threeA + 3 * p.threeB

def toParts (g : Gaps) : Parts :=
  let t := 5 * g.smallest + g.marker.val
  let q := if g.positive then min g.marker.val 3 else t % 3
  let b := if g.positive && decide (g.marker.val < 4) then 0 else 1
  let z := if g.positive then g.smallest else t / 3
  ⟨g.first, 4 * g.fourth + q, 2 * g.padding + b, g.second, g.third, z⟩

def toGaps (p : Parts) : Gaps :=
  let q := p.oneB % 4
  let b := p.slack % 2
  let isPositive := b == 0 || q == 3
  let t := 3 * p.threeB + q
  let marker := if isPositive then q + b else t % 5
  have hm : marker < 5 := by
    dsimp [marker]
    split <;> omega
  ⟨p.oneA, p.two, p.threeA, p.oneB / 4, p.slack / 2,
    if isPositive then p.threeB else t / 5, ⟨marker, hm⟩, isPositive⟩

theorem toParts_weight (g : Gaps) : (toParts g).weight = g.weight := by
  rcases g with ⟨a, b, c, d, k, z, ⟨m, hm⟩, positive⟩
  cases positive
  · simp [toParts, Parts.weight, Gaps.weight]
    omega
  · simp [toParts, Parts.weight, Gaps.weight]
    split <;> omega

theorem toParts_toGaps (p : Parts) : toParts (toGaps p) = p := by
  rcases p with ⟨a, b, s, u, v, w⟩
  by_cases h0 : s % 2 = 0
  · have hq : b % 4 < 4 := Nat.mod_lt _ (by decide)
    have hl : min (b % 4) 3 = b % 4 := Nat.min_eq_left (by omega)
    simp [toParts, toGaps, h0, hl, show b % 4 < 4 by omega]
    omega
  · have h1 : s % 2 = 1 := by omega
    by_cases h3 : b % 4 = 3
    · simp [toParts, toGaps, h1, h3]
      omega
    · have ht : 5 * ((3 * w + b % 4) / 5) + (3 * w + b % 4) % 5 =
          3 * w + b % 4 := by omega
      have hq : (3 * w + b % 4) % 3 = b % 4 := by omega
      have hw : (3 * w + b % 4) / 3 = w := by omega
      simp [toParts, toGaps, h1, h3, ht, hq, hw]
      omega

theorem toGaps_toParts (g : Gaps) : toGaps (toParts g) = g := by
  rcases g with ⟨a, b, c, d, k, z, ⟨m, hm⟩, positive⟩
  cases positive
  · let t := 5 * z + m
    have hq : (4 * d + t % 3) % 4 = t % 3 := by omega
    have hd : (4 * d + t % 3) / 4 = d := by omega
    have ht : 3 * (t / 3) + t % 3 = t := by omega
    have hne : t % 3 ≠ 3 := by omega
    have hmark : t % 5 = m := by dsimp [t]; omega
    have hz : t / 5 = z := by dsimp [t]; omega
    change toGaps ⟨a, 4*d + t%3, 2*k+1, b, c, t/3⟩ = _
    simp [toGaps, hq, hd, ht, hne, hmark, hz]
    omega
  · by_cases hl : m < 4
    · have hmin : min m 3 = m := Nat.min_eq_left (by omega)
      have hq : (4 * d + m) % 4 = m := by omega
      have hd : (4 * d + m) / 4 = d := by omega
      simp [toParts, toGaps, hl, hmin, hq, hd]
    · obtain rfl : m = 4 := by omega
      simp [toParts, toGaps, show (4 * d + 3) % 4 = 3 by omega,
        show (4 * d + 3) / 4 = d by omega]
      omega

def gapsEquivParts (n : ℕ) : {g : Gaps // g.weight = n} ≃ {p : Parts // p.weight = n} where
  toFun g := ⟨toParts g, (toParts_weight g).trans g.property⟩
  invFun p := ⟨toGaps p, by rw [← toParts_weight, toParts_toGaps]; exact p.property⟩
  left_inv g := Subtype.ext (toGaps_toParts g)
  right_inv p := Subtype.ext (toParts_toGaps p)

theorem gapCount (n : ℕ) :
    Nat.card {g : Gaps // g.weight = n} = Nat.card {p : Parts // p.weight = n} :=
  Nat.card_congr (gapsEquivParts n)

/-- Reduced odd magnitudes of the four ordinary coordinates and the
distinguished coordinate. In either normal form the ordinary magnitudes
are decreasing, and the sign choice belongs to the overall minimum. -/
structure MarkedMagnitudes where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  padding : ℕ
  positive : Bool

def MarkedMagnitudes.ordered (o : MarkedMagnitudes) : Prop :=
  o.d ≤ o.c ∧ o.c ≤ o.b ∧ o.b ≤ o.a

def MarkedMagnitudes.weight (o : MarkedMagnitudes) : ℤ :=
  (o.a : ℤ) + o.b + o.c + o.d + o.e + 2 * o.padding +
    if o.positive then -(2 * (min o.d o.e : ℕ) : ℤ) else 1

def restore (g : Gaps) (i x : ℕ) : ℕ :=
  x + if g.marker.val = i then 1 else 0

def toMagnitudes (g : Gaps) : MarkedMagnitudes :=
  let w := g.smallest
  let z := w + restore g 4 g.fourth
  let y := z + restore g 3 g.third
  let x := y + restore g 2 g.second
  let v := x + restore g 1 g.first
  match g.marker.val with
  | 0 => ⟨v, x, y, z, w, g.padding, g.positive⟩
  | 1 => ⟨x, y, z, w, v, g.padding, g.positive⟩
  | 2 => ⟨v, y, z, w, x, g.padding, g.positive⟩
  | 3 => ⟨v, x, z, w, y, g.padding, g.positive⟩
  | _ => ⟨v, x, y, w, z, g.padding, g.positive⟩

def fromMagnitudes (o : MarkedMagnitudes) : Gaps :=
  let any := fun a b c d z (p : Fin 5) => Gaps.mk a b c d o.padding z p o.positive
  if o.e ≤ o.d then any (o.a - o.b) (o.b - o.c) (o.c - o.d) (o.d - o.e) o.e 0
  else if o.e ≤ o.c then any (o.a - o.b) (o.b - o.c) (o.c - o.e) (o.e - o.d - 1) o.d 4
  else if o.e ≤ o.b then any (o.a - o.b) (o.b - o.e) (o.e - o.c - 1) (o.c - o.d) o.d 3
  else if o.e ≤ o.a then any (o.a - o.e) (o.e - o.b - 1) (o.b - o.c) (o.c - o.d) o.d 2
  else any (o.e - o.a - 1) (o.a - o.b) (o.b - o.c) (o.c - o.d) o.d 1

theorem toMagnitudes_ordered (g : Gaps) : (toMagnitudes g).ordered := by
  rcases g with ⟨a, b, c, d, k, z, ⟨p, hp⟩, sign⟩
  have hm : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp [toMagnitudes, MarkedMagnitudes.ordered, restore] <;> omega

theorem toMagnitudes_weight (g : Gaps) : (toMagnitudes g).weight = g.weight := by
  rcases g with ⟨a, b, c, d, k, z, ⟨p, hp⟩, sign⟩
  have hm : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> cases sign <;>
    simp [toMagnitudes, MarkedMagnitudes.weight, restore, Gaps.weight] <;> omega

theorem from_to_magnitudes (g : Gaps) : fromMagnitudes (toMagnitudes g) = g := by
  rcases g with ⟨a, b, c, d, k, z, ⟨p, hp⟩, sign⟩
  have hm : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp [toMagnitudes, fromMagnitudes, restore] <;>
    (try split_ifs) <;> simp_all <;> omega

theorem to_from_magnitudes (o : MarkedMagnitudes) (ho : o.ordered) :
    toMagnitudes (fromMagnitudes o) = o := by
  rcases o with ⟨a, b, c, d, e, k, sign⟩
  simp only [MarkedMagnitudes.ordered] at ho
  simp only [fromMagnitudes]
  split_ifs <;> simp [toMagnitudes, restore] <;> omega

def markedEquiv (n : ℕ) :
    {g : Gaps // g.weight = n} ≃ {o : MarkedMagnitudes // o.ordered ∧ o.weight = n} where
  toFun g := ⟨toMagnitudes g, toMagnitudes_ordered g, by
    rw [toMagnitudes_weight, g.property]⟩
  invFun o := ⟨fromMagnitudes o, by
    have h := toMagnitudes_weight (fromMagnitudes o)
    rw [to_from_magnitudes o o.property.1, o.property.2] at h
    omega⟩
  left_inv g := Subtype.ext (from_to_magnitudes g)
  right_inv o := Subtype.ext (to_from_magnitudes o o.property.1)

/-- The two colors of weight one, single color of weight two, and two
colors of weight three from A115266. -/
structure ColoredParts where
  oneA : ℕ
  oneB : ℕ
  two : ℕ
  threeA : ℕ
  threeB : ℕ

def ColoredParts.weight (p : ColoredParts) : ℕ :=
  p.oneA + p.oneB + 2 * p.two + 3 * p.threeA + 3 * p.threeB

def Parts.colored (p : Parts) : ColoredParts :=
  ⟨p.oneA, p.oneB, p.two, p.threeA, p.threeB⟩

theorem Parts.weight_split (p : Parts) : p.weight = p.colored.weight + p.slack := by
  simp only [Parts.weight, Parts.colored, ColoredParts.weight]
  omega

def removeSlack (n : ℕ) :
    {p : Parts // p.weight = n} ≃ (Σ j : Fin (n + 1),
      {p : ColoredParts // p.weight = j.val}) where
  toFun p := ⟨⟨p.1.colored.weight, by have := p.property; rw [Parts.weight_split] at this; omega⟩,
    ⟨p.1.colored, rfl⟩⟩
  invFun entry := by
    obtain ⟨j, ⟨p, h⟩⟩ := entry
    refine ⟨⟨p.oneA, p.oneB, n - j.val, p.two, p.threeA, p.threeB⟩, ?_⟩
    rw [Parts.weight_split]
    change p.weight + (n - j.val) = n
    have := j.isLt
    omega
  left_inv p := by
    obtain ⟨⟨a, b, slack, c, d, e⟩, h⟩ := p
    apply Subtype.ext
    simp only [Parts.weight, Parts.colored, ColoredParts.weight] at h ⊢
    congr 1
    omega
  right_inv entry := by
    obtain ⟨⟨j, hj⟩, ⟨⟨a, b, c, d, e⟩, h⟩⟩ := entry
    change _ = j at h
    subst j
    rfl

theorem coloredParts_finite (j : ℕ) : Finite {p : ColoredParts // p.weight = j} := by
  let code (p : {p : ColoredParts // p.weight = j}) :
      Fin (j + 1) × Fin (j + 1) × Fin (j + 1) × Fin (j + 1) × Fin (j + 1) :=
    (⟨p.1.oneA, by have := p.property; simp only [ColoredParts.weight] at this; omega⟩,
      ⟨p.1.oneB, by have := p.property; simp only [ColoredParts.weight] at this; omega⟩,
      ⟨p.1.two, by have := p.property; simp only [ColoredParts.weight] at this; omega⟩,
      ⟨p.1.threeA, by have := p.property; simp only [ColoredParts.weight] at this; omega⟩,
      ⟨p.1.threeB, by have := p.property; simp only [ColoredParts.weight] at this; omega⟩)
  apply Finite.of_injective code
  rintro ⟨⟨a, b, c, d, e⟩, ha⟩ ⟨⟨a', b', c', d', e'⟩, hb⟩ h
  have h0 : a = a' := congrArg (fun v => v.1.val) h
  have h1 : b = b' := congrArg (fun v => v.2.1.val) h
  have h2 : c = c' := congrArg (fun v => v.2.2.1.val) h
  have h3 : d = d' := congrArg (fun v => v.2.2.2.1.val) h
  have h4 : e = e' := congrArg (fun v => v.2.2.2.2.val) h
  subst_vars
  rfl

open scoped BigOperators in
theorem coloredPartitionSum (n : ℕ) :
    Nat.card {g : Gaps // g.weight = n} =
      ∑ j : Fin (n + 1), Nat.card {p : ColoredParts // p.weight = j.val} := by
  rw [Nat.card_congr ((gapsEquivParts n).trans (removeSlack n))]
  have (j : Fin (n + 1)) : Finite {p : ColoredParts // p.weight = j.val} :=
    coloredParts_finite j.val
  exact Nat.card_sigma

#print axioms gapCount
#print axioms markedEquiv
#print axioms coloredPartitionSum

end A130145
