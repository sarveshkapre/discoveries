import ExactTime

/- Two points and two supporting affine inequalities suffice for an exact nonempty window. -/
namespace ProofMesh.Proof
open Spec Algorithm Linear

def supports (rs : List (Row 7)) (w : List Rat) (s c : Rat) : Bool :=
  let r := foldWeights (rs.zip w)
  decide (w.length = rs.length ∧ (∀ a ∈ w, 0 ≤ a) ∧
    (∀ i, r.coef i = if i = 6 then s else 0) ∧ r.bias = c)

theorem supports_sound {rs : List (Row 7)} {w : List Rat} {s c : Rat}
    (ok : supports rs w s c = true) (x : Fin 7 → ℝ)
    (hx : ∀ r ∈ rs, 0 ≤ r.value x) : 0 ≤ (c:ℝ) + s * x 6 := by
  obtain ⟨_,hw,hc,hb⟩ := of_decide_eq_true ok
  have hn := nonnegative_combination rs w x hx hw
  simpa [Row.value,hb,hc,apply_ite Rat.cast,ite_mul] using hn

structure Bounds where
  first : Fin 7 → Rat
  last : Fin 7 → Rat
  lower : List Rat
  upper : List Rat

def verifyBounds (q : Sweep) (a b : Face) (z : Bounds) : Bool :=
  let rs := sweepSystem q a b
  assignmentWorks rs z.first && assignmentWorks rs z.last &&
    supports rs z.lower 1 (-z.first 6) && supports rs z.upper (-1) (z.last 6)

theorem bounds_correct (q : Sweep) (a b : Face) (z : Bounds)
    (ok : verifyBounds q a b z = true) (t : ℝ) :
    ContactAt q a b t ↔ (z.first 6:ℝ) ≤ t ∧ t ≤ z.last 6 := by
  simp only [verifyBounds,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hl,hr⟩,l⟩,r⟩ := ok
  constructor
  · intro h
    obtain ⟨x,he,hx⟩ := (sweep_fiber_iff q a b t).mpr h
    change x 6 = t at he
    have lo := supports_sound l x hx
    have hi := supports_sound r x hx
    push_cast at lo hi
    constructor <;> linarith
  · rintro ⟨h,k⟩
    have ha := (timeWindow_correct q a b _).mpr
      (sweep_contact_at q a b _ (assignment_satisfies _ _ hl))
    have hb := (timeWindow_correct q a b _).mpr
      (sweep_contact_at q a b _ (assignment_satisfies _ _ hr))
    exact (timeWindow_correct q a b t).mp ⟨ha.1.trans h,k.trans hb.2⟩

/-- Every passing certificate actually attains both endpoints. -/
theorem bounds_ordered (q : Sweep) (a b : Face) (z : Bounds)
    (ok : verifyBounds q a b z = true) : z.first 6 ≤ z.last 6 := by
  have ho := ok
  simp only [verifyBounds,Bool.and_eq_true] at ho
  have h := sweep_contact_at q a b _ (assignment_satisfies _ _ ho.1.1.1)
  exact_mod_cast ((bounds_correct q a b z ok _).mp h).2

end ProofMesh.Proof

#print axioms ProofMesh.Proof.supports_sound
#print axioms ProofMesh.Proof.bounds_correct
#print axioms ProofMesh.Proof.bounds_ordered
