import MovingTriangles
import RationalProjection

/- Adapted from the ProofMesh geometry engine.
Copyright (c) 2026 ProofMesh contributors. See ProofMesh-license.txt. -/

namespace ProofMesh.Algorithm
open Linear Spec

def sweepUnit (i : Fin 7) : Row 7 := ⟨fun j => if j=i then 1 else 0,0⟩
def sweepFlip (r : Row 7) (b : Rat) : Row 7 := ⟨fun i => -r.coef i,b-r.bias⟩
def sweepSumA : Row 7 := ⟨![1,1,1,0,0,0,0],-1⟩
def sweepSumB : Row 7 := ⟨![0,0,0,1,1,1,0],-1⟩

def spread (q : Sweep) (a b : Face) (k : Axis) : Row 7 :=
  let v (m : Mesh) (i : Nat) : Rat := ((m.point i).coord k : Rat) / m.denominator
  ⟨![v q.moving a.a,v q.moving a.b,v q.moving a.c,-v q.fixed b.a,-v q.fixed b.b,-v q.fixed b.c,
     q.travel.component k],0⟩

def sweepSystem (q : Sweep) (a b : Face) : List (Row 7) :=
  List.ofFn (fun i => sweepUnit i) ++ [sweepFlip (sweepUnit 6) 1] ++
    [sweepSumA,sweepFlip sweepSumA 0,sweepSumB,sweepFlip sweepSumB 0] ++
    ([Axis.x,.y,.z].flatMap fun k =>
      let r := spread q a b k
      [{r with bias := q.tolerance},sweepFlip r q.tolerance])

def sweepClear (q : Sweep) := q.moving.faces.all fun a =>
  q.fixed.faces.all fun b => !(feasible (sweepSystem q a b))

end ProofMesh.Algorithm

namespace ProofMesh.Algorithm
open Spec Linear

/-- Consume exactly one evidence item per input. Reject incomplete and extra rows. -/
def checkEvidence {α β : Type} (check : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => check a b && checkEvidence check as bs
  | _, _ => false

def sweepEvidenceClear (q : Sweep) (evidence : List (List (List Rat))) : Bool :=
  checkEvidence (fun a row => checkEvidence
    (fun b weights => combinationInvalidates (sweepSystem q a b) weights)
    q.fixed.faces row) q.moving.faces evidence

end ProofMesh.Algorithm

namespace ProofMesh.Proof
open Spec Algorithm Linear

private abbrev Y := Fin 7 → ℝ
private def ua (x : Y) : Weights := ⟨x 0,x 1,x 2⟩
private def vb (x : Y) : Weights := ⟨x 3,x 4,x 5⟩
private def pack (u v : Weights) (t : ℝ) : Y := ![u.a,u.b,u.c,v.a,v.b,v.c,t]

private theorem unit_val (i : Fin 7) (x : Y) : (sweepUnit i).value x = x i := by
  classical
  simp [Row.value,sweepUnit,apply_ite Rat.cast,ite_mul]

private theorem flip_val (r : Row 7) (b : Rat) (x : Y) :
    (sweepFlip r b).value x = (b:ℝ)-r.value x := by
  simp [Row.value,sweepFlip,Finset.sum_neg_distrib]
  ring

private theorem sumA (x : Y) : sweepSumA.value x = x 0+x 1+x 2-1 := by
  simp [sweepSumA,Row.value,Fin.sum_univ_succ]; ring
private theorem sumB (x : Y) : sweepSumB.value x = x 3+x 4+x 5-1 := by
  simp [sweepSumB,Row.value,Fin.sum_univ_succ]; ring_nf

private theorem spread_val (q : Sweep) (a b : Face) (k : Axis) (x : Y) :
    (spread q a b k).value x = location q.moving a (ua x) k / q.moving.denominator +
     x 6 * q.travel.component k - location q.fixed b (vb x) k / q.fixed.denominator := by
  simp [spread,Row.value,location,mix,ua,vb,Fin.sum_univ_succ,div_eq_mul_inv]
  ring_nf

private theorem bumped (q : Sweep) (a b : Face) (k : Axis) (x : Y) :
    ({spread q a b k with bias := q.tolerance} : Row 7).value x = q.tolerance + (spread q a b k).value x := by
  simp [Row.value,spread]

private theorem constraints (q : Sweep) (a b : Face) (x : Y) :
    (∀ r ∈ sweepSystem q a b, 0 ≤ r.value x) ↔
    (ua x).InSimplex ∧ (vb x).InSimplex ∧ 0 ≤ x 6 ∧ x 6 ≤ 1 ∧
      (∀ k, |(spread q a b k).value x| ≤ (q.tolerance : ℝ)) := by
  simp only [sweepSystem,List.forall_mem_append,List.forall_mem_ofFn_iff]
  simp [unit_val,flip_val,sumA,sumB,bumped]
  constructor
  · rintro ⟨⟨⟨hn,ht⟩,ha,ha',hb,hb'⟩,hx,hx',hy,hy',hz,hz'⟩
    refine ⟨⟨hn 0,hn 1,hn 2,?_⟩,⟨hn 3,hn 4,hn 5,?_⟩,hn 6,ht,?_⟩
    · change x 0+x 1+x 2=1
      linarith
    · change x 3+x 4+x 5=1
      linarith
    · intro k
      cases k <;> apply abs_le.mpr <;> constructor <;> linarith
  · rintro ⟨⟨ha,hb,hc,hs⟩,⟨hd,he,hf,hr⟩,ht,ht',hall⟩
    change x 0+x 1+x 2=1 at hs
    change x 3+x 4+x 5=1 at hr
    have hn (j : Fin 7) : 0 ≤ x j := by
      fin_cases j <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf | exact ht
    obtain ⟨hx,hx'⟩ := abs_le.mp (hall .x)
    obtain ⟨hy,hy'⟩ := abs_le.mp (hall .y)
    obtain ⟨hz,hz'⟩ := abs_le.mp (hall .z)
    exact ⟨⟨⟨hn,ht'⟩,by linarith,by linarith,by linarith,by linarith⟩,
      by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem sweep_contact_at (q : Sweep) (a b : Face) (x : Fin 7 → ℝ)
    (h : ∀ r ∈ sweepSystem q a b, 0 ≤ r.value x) : ContactAt q a b (x 6) := by
  obtain ⟨hu,hv,ht,ht',hc⟩ := (constraints q a b x).mp h
  exact ⟨ua x,vb x,hu,hv,ht,ht',fun k => by simpa only [spread_val] using hc k⟩

/-- Keep the time coordinate fixed, including either endpoint. -/
theorem sweep_fiber_iff (q : Sweep) (a b : Face) (t : ℝ) :
    (∃ x : Fin 7 → ℝ, x (Fin.last 6) = t ∧ ∀ r ∈ sweepSystem q a b, 0 ≤ r.value x) ↔
    ContactAt q a b t := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact sweep_contact_at q a b x hx
  · rintro ⟨u,v,hu,hv,ht,ht',hc⟩
    refine ⟨pack u v t,rfl,(constraints _ _ _ _).mpr ⟨hu,hv,ht,ht',?_⟩⟩
    intro k
    rw [spread_val]
    exact hc k

theorem sweep_pair_correct (q : Sweep) (a b : Face) :
    feasible (sweepSystem q a b) = true ↔ CloseDuring q a b := by
  rw [feasible_correct]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hu,hv,ht,ht',hc⟩ := (constraints _ _ _ _).mp hx
    exact ⟨ua x,vb x,x 6,hu,hv,ht,ht',fun k => by simpa only [spread_val] using hc k⟩
  · rintro ⟨u,v,t,hu,hv,ht,ht',hc⟩
    refine ⟨pack u v t,(constraints _ _ _ _).mpr ⟨hu,hv,ht,ht',?_⟩⟩
    intro k
    rw [spread_val]
    exact hc k

theorem sweep_clear_correct (q : Sweep) : sweepClear q = true ↔ SweepClear q := by
  have flip (b : Bool) : (b=false) ↔ ¬ b=true := by cases b <;> simp
  simp only [sweepClear,List.all_eq_true,Bool.not_eq_true',flip,sweep_pair_correct,SweepClear]
end ProofMesh.Proof

namespace ProofMesh.Proof
open Spec Algorithm Linear

private theorem evidence_for_each {α β : Type} (check : α → β → Bool) (P : α → Prop)
    (sound : ∀ a b, check a b = true → P a) (xs : List α) (es : List β)
    (ok : checkEvidence check xs es = true) : ∀ a ∈ xs, P a := by
  induction xs generalizing es with
  | nil => simp
  | cons x xs ih =>
    cases es with
    | nil => simp [checkEvidence] at ok
    | cons e es =>
      simp only [checkEvidence, Bool.and_eq_true] at ok
      obtain ⟨hx, hs⟩ := ok
      simpa only [List.forall_mem_cons] using And.intro (sound x e hx) (ih es hs)

theorem sweep_clear_of_evidence (q : Sweep) (es : List (List (List Rat)))
    (ok : sweepEvidenceClear q es = true) : SweepClear q := by
  unfold SweepClear
  refine evidence_for_each _ (fun a => ∀ b ∈ q.fixed.faces, ¬ CloseDuring q a b) ?_ q.moving.faces es ok
  intro a row hrow
  refine evidence_for_each _ (fun b => ¬ CloseDuring q a b) ?_ q.fixed.faces row hrow
  intro b w hw hab
  exact contradiction_sound _ _ hw ((feasible_correct _).mp ((sweep_pair_correct q a b).mpr hab))

theorem sweep_contact_of_evidence (q : Sweep) (a b : Face)
    (ha : a ∈ q.moving.faces) (hb : b ∈ q.fixed.faces) (x : Fin 7 → Rat)
    (hw : assignmentWorks (sweepSystem q a b) x = true) :
    ¬SweepClear q ∧ ContactAt q a b (x 6) := by
  have hat := sweep_contact_at q a b _ (assignment_satisfies _ _ hw)
  refine ⟨?_, hat⟩
  obtain ⟨u,v,hu,hv,ht,ht',hc⟩ := hat
  exact fun clear => clear a ha b hb ⟨u,v,x 6,hu,hv,ht,ht',hc⟩

end ProofMesh.Proof

#print axioms ProofMesh.Proof.sweep_contact_at
#print axioms ProofMesh.Proof.sweep_fiber_iff
#print axioms ProofMesh.Proof.sweep_pair_correct
#print axioms ProofMesh.Proof.sweep_clear_correct
#print axioms ProofMesh.Proof.sweep_clear_of_evidence
#print axioms ProofMesh.Proof.sweep_contact_of_evidence
