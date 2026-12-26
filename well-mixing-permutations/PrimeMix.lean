module

public import LatinBridge

@[expose] public section

namespace WellMixingCounts

variable {p : ℕ} [Fact p.Prime]

def slopeMap (r : ZMod p) (u : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (u.1 + u.2, u.1 + r*u.2)

private theorem additive_scalar (g : ZMod p →+ ZMod p) (s : ZMod p) :
    g s = s * g 1 := by
  calc
    g s = g (s.val • (1 : ZMod p)) := by simp
    _ = s.val • g 1 := map_nsmul g _ _
    _ = s * g 1 := by simp [nsmul_eq_mul]

/-- A relabeling that preserves both square coordinates must preserve this ratio.
    No linearity of the four symbol maps is assumed. -/
private theorem ratio_constraint (s A B C D : ZMod p)
    (U V P Q : ZMod p → ZMod p) (hQ : Function.Injective Q)
    (hU : ∀ x y, U (x+y) = A*P x + B*Q y)
    (hV : ∀ x y, V (x+s*y) = C*P x + D*Q y) :
    A*D = s*B*C := by
  have ux (x) := hU x 0
  have uy (y) := hU 0 y
  have vx (x) := hV x 0
  have vy := hV 0 1
  simp only [add_zero, zero_add, mul_zero, mul_one] at ux uy vx vy
  let g : ZMod p →+ ZMod p := {
    toFun := fun x => U x - U 0
    map_zero' := sub_self _
    map_add' := fun x y => by
      linear_combination hU x y - ux x - uy y + ux 0 }
  have hs : U s - U 0 = s*(U 1 - U 0) := additive_scalar g s
  have ea : A*(P s - P 0) = s*B*(Q 1-Q 0) := by
    linear_combination hs - ux s + ux 0 + s*(uy 1 - uy 0)
  have ec : C*(P s-P 0) = D*(Q 1-Q 0) := by
    linear_combination vy - vx s
  have hp : (A*D-s*B*C)*(Q 1-Q 0) = 0 := by
    linear_combination C*ea - A*ec
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right
    (sub_ne_zero.mpr (fun h => one_ne_zero (hQ h))))

/-- The prime-alphabet linear examples are equivalent exactly for equal or
    inverse slopes, even under arbitrary permutations of all four alphabets. -/
theorem slope_classification (s r : ZMod p) :
    trisotopicPairs (slopeMap s) (slopeMap r) ↔ r = s ∨ s*r = 1 := by
  constructor
  · rintro ⟨row,col,first,second,t,e,h⟩
    cases t <;> cases e
    · left
      simpa using ratio_constraint s 1 1 1 r first.symm second.symm row col col.injective
        (fun x y => by simpa [slopeMap,swapIf] using congrArg (fun z => first.symm z.1) (h x y))
        (fun x y => by simpa [slopeMap,swapIf] using congrArg (fun z => second.symm z.2) (h x y))
    · right
      symm
      simpa using ratio_constraint s 1 r 1 1 second.symm first.symm row col col.injective
        (fun x y => by simpa [slopeMap,swapIf] using congrArg (fun z => second.symm z.1) (h x y))
        (fun x y => by simpa [slopeMap,swapIf] using congrArg (fun z => first.symm z.2) (h x y))
    · right
      symm
      simpa using ratio_constraint s 1 1 r 1 first.symm second.symm col row row.injective
        (fun x y => by simpa [slopeMap,swapIf,add_comm] using congrArg (fun z => first.symm z.1) (h x y))
        (fun x y => by simpa [slopeMap,swapIf,add_comm] using congrArg (fun z => second.symm z.2) (h x y))
    · left
      simpa using ratio_constraint s r 1 1 1 second.symm first.symm col row row.injective
        (fun x y => by simpa [slopeMap,swapIf,add_comm] using congrArg (fun z => second.symm z.1) (h x y))
        (fun x y => by simpa [slopeMap,swapIf,add_comm] using congrArg (fun z => first.symm z.2) (h x y))
  · rintro (rfl | h)
    · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _, false, false, fun _ _ => rfl⟩
    · have hs : s ≠ 0 := fun e => by simp [e] at h
      refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.mulLeft₀ s hs, true, false, ?_⟩
      intro x y
      apply Prod.ext
      · exact add_comm _ _
      · change x + s*y = s*(y+r*x)
        rw [mul_add, ← mul_assoc, h, one_mul, add_comm]

/-- Mixing two prime-field letters by independent linear forms. -/
def slopePerm (r : ZMod p) (hr : r ≠ 1) : Equiv.Perm (ZMod p × ZMod p) where
  toFun := slopeMap r
  invFun := fun v =>
    let y := (v.2-v.1)/(r-1)
    (v.1-y, y)
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp [slopeMap] <;> field_simp [sub_ne_zero.mpr hr] <;> ring
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp [slopeMap] <;> field_simp [sub_ne_zero.mpr hr] <;> ring

def transport {X Y : Type*} (e : X ≃ Y) (T : Y × Y → Y × Y) (v : X × X) : X × X :=
  let out := T (e v.1, e v.2)
  (e.symm out.1, e.symm out.2)

private theorem transport_compatible {X Y : Type*} (e : X ≃ Y) (S T : Y × Y → Y × Y)
    (h : trisotopicPairs S T) : trisotopicPairs (transport e S) (transport e T) := by
  obtain ⟨a,b,c,d,t,s,h⟩ := h
  let relabel (f : Equiv.Perm Y) := (e.trans f).trans e.symm
  refine ⟨relabel a,relabel b,relabel c,relabel d,t,s,?_⟩
  intro i j
  cases t <;> cases s <;>
    simpa [transport,swapIf,relabel] using
      congrArg (fun z => (e.symm z.1,e.symm z.2)) (h (e i) (e j))

theorem transport_iff {X Y : Type*} (e : X ≃ Y) (S T : Y × Y → Y × Y) :
    trisotopicPairs (transport e S) (transport e T) ↔ trisotopicPairs S T := by
  refine ⟨fun h => ?_, transport_compatible e S T⟩
  have undo (F : Y × Y → Y × Y) : transport e.symm (transport e F) = F := by
    funext v
    simp [transport]
  simpa only [undo] using transport_compatible e.symm _ _ h

def finSlope (r : ZMod p) (hr : r ≠ 1) : Equiv.Perm (Mixing.Square p) :=
  let e := (ZMod.finEquiv p).toEquiv
  ((Equiv.prodCongr e e).trans (slopePerm r hr)).trans (Equiv.prodCongr e.symm e.symm)

theorem finSlope_mixes (r : ZMod p) (hr : r ≠ 1) (hn : r ≠ 0) :
    Mixing.WellMixing (finSlope r hr) := by
  apply (wellMixing_iff _).mpr
  let e := (ZMod.finEquiv p).toEquiv
  change Mixing.Latin (fun i j => e.symm (e i + e j)) ∧
    Mixing.Latin (fun i j => e.symm (e i + r*e j))
  exact ⟨⟨fun _ _ _ h => e.injective (add_left_cancel (e.symm.injective h)),
          fun _ _ _ h => e.injective (add_right_cancel (e.symm.injective h))⟩,
         ⟨fun _ _ _ h => e.injective (mul_left_cancel₀ hn (add_left_cancel (e.symm.injective h))),
          fun _ _ _ h => e.injective (add_right_cancel (e.symm.injective h))⟩⟩

theorem finSlope_isotopic (s r : ZMod p) (hs : s ≠ 1) (hr : r ≠ 1) :
    Mixing.Isotopic (finSlope s hs) (finSlope r hr) ↔ r = s ∨ s*r = 1 := by
  rw [isotopic_iff]
  change trisotopicPairs (transport (ZMod.finEquiv p).toEquiv (slopeMap s))
    (transport (ZMod.finEquiv p).toEquiv (slopeMap r)) ↔ _
  rw [transport_iff,slope_classification]

end WellMixingCounts

#print axioms WellMixingCounts.slope_classification
#print axioms WellMixingCounts.finSlope_isotopic
#print axioms WellMixingCounts.finSlope_mixes
