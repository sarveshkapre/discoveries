import ConditionalGluing
import Csirmaz175

/-! The five-variable MMRV inequality. The gluing law preserves the abc
and bcde marginals. On that law the correction 3 I(a;de | bc) vanishes. -/
namespace CsirmazAudit.Counterexample175
open Finset

private abbrev A : Finset (Fin 5) := groups 1
private abbrev B : Finset (Fin 5) := groups 24
private abbrev C : Finset (Fin 5) := groups 6
private abbrev L : Finset (Fin 5) := groups 7
private abbrev R : Finset (Fin 5) := groups 30
private abbrev F : Finset (Fin 5) := groups 31

private theorem info_nonnegative {D : ObservationLaw (Fin 5)} (a b c : ℕ)
    (meet : groups (a ||| c) ∩ groups (b ||| c) = groups c)
    (join : groups (a ||| c) ∪ groups (b ||| c) = groups (a ||| b ||| c)) :
    0 ≤ info (fun m ↦ D.profile (groups m)) a b c := by
  have sub := D.profile_submod (groups (a ||| c)) (groups (b ||| c))
  rw [meet,join] at sub
  unfold info
  linarith

private theorem mmrv_corrected (D : ObservationLaw (Fin 5)) :
    0 ≤ mmrv (fun m ↦ D.profile (groups m)) + 3 * info (fun m ↦ D.profile (groups m)) 1 24 6 := by
  have p₁ := info_nonnegative (D := D) 1 8 2 (by decide) (by decide)
  have p₂ := info_nonnegative (D := D) 1 8 4 (by decide) (by decide)
  have p₃ := info_nonnegative (D := D) 1 16 2 (by decide) (by decide)
  have p₄ := info_nonnegative (D := D) 1 16 4 (by decide) (by decide)
  have p₅ := info_nonnegative (D := D) 2 4 9 (by decide) (by decide)
  have p₆ := info_nonnegative (D := D) 2 4 17 (by decide) (by decide)
  have p₇ := info_nonnegative (D := D) 1 6 24 (by decide) (by decide)
  have p₈ := info_nonnegative (D := D) 8 16 1 (by decide) (by decide)
  have p₉ := info_nonnegative (D := D) 1 16 14 (by decide) (by decide)
  have p₁₀ := info_nonnegative (D := D) 1 8 22 (by decide) (by decide)
  simp only [mmrv, info, Nat.reduceOr] at *
  linarith

variable {X : Type} [Fintype X] [DecidableEq X]

private abbrev CopyRow (X : Type) := (X × (X × X)) × (X × X)
private def leftView (x : Fin 5 → X) : X := x 0
private def rightView (x : Fin 5 → X) : X × X := (x 3, x 4)
private def sharedView (x : Fin 5 → X) : X × X := (x 1, x 2)
private def toLeft (z : CopyRow X) : X × (X × X) := (z.1.1,z.2)
private def toRight (z : CopyRow X) : (X × X) × (X × X) := (z.1.2,z.2)

private def collect (z : CopyRow X) : Fin 5 → X := ![z.1.1,z.2.1,z.2.2,z.1.2.1,z.1.2.2]
private def emitL (z : X × (X × X)) (i : Fin 5) : X := if i = 0 then z.1 else if i = 1 then z.2.1 else z.2.2
private def emitR (z : (X × X) × (X × X)) (i : Fin 5) : X :=
  if i = 1 then z.2.1 else if i = 2 then z.2.2 else if i = 3 then z.1.1 else z.1.2
private def emitC (z : X × X) (i : Fin 5) : X := if i = 1 then z.1 else z.2

private abbrev original (p : FiniteLaw (Fin 5 → X)) : ObservationLaw (Fin 5) :=
  ⟨Fin 5 → X, inferInstance, p, fun _ ↦ X, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun i row ↦ row i⟩

private noncomputable abbrev glued (p : FiniteLaw (Fin 5 → X)) : ObservationLaw (Fin 5) :=
  ⟨CopyRow X, inferInstance, glue p leftView rightView sharedView, fun _ ↦ X,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun i z ↦ collect z i⟩

private theorem left_old (p : FiniteLaw (Fin 5 → X)) {S : Finset (Fin 5)} (incl : S ⊆ L) :
    (original p).restrict S = (fun v (i : S) ↦ emitL v i.val) ∘ (fun x ↦ (leftView x,sharedView x)) := by
  funext x ⟨i,hi⟩
  have m := incl hi
  fin_cases i <;> first | rfl | (exfalso; exact (by decide : _ ∉ L) m)

private theorem left_new (p : FiniteLaw (Fin 5 → X)) {S : Finset (Fin 5)} (incl : S ⊆ L) :
    (glued p).restrict S = (fun v (i : S) ↦ emitL v i.val) ∘ toLeft := by
  funext x ⟨i,hi⟩
  have m := incl hi
  fin_cases i <;> first | rfl | (exfalso; exact (by decide : _ ∉ L) m)

private theorem right_old (p : FiniteLaw (Fin 5 → X)) {S : Finset (Fin 5)} (incl : S ⊆ R) :
    (original p).restrict S = (fun v (i : S) ↦ emitR v i.val) ∘ (fun x ↦ (rightView x,sharedView x)) := by
  funext x ⟨i,hi⟩
  have m := incl hi
  fin_cases i <;> first | rfl | (exfalso; exact (by decide : _ ∉ R) m)

private theorem right_new (p : FiniteLaw (Fin 5 → X)) {S : Finset (Fin 5)} (incl : S ⊆ R) :
    (glued p).restrict S = (fun v (i : S) ↦ emitR v i.val) ∘ toRight := by
  funext x ⟨i,hi⟩
  have m := incl hi
  fin_cases i <;> first | rfl | (exfalso; exact (by decide : _ ∉ R) m)

private theorem fixed_left (p : FiniteLaw (Fin 5 → X)) {S : Finset (Fin 5)} (incl : S ⊆ L) :
    (glued p).profile S = (original p).profile S := by
  unfold ObservationLaw.profile
  rw [left_new p incl, left_old p incl, ← margin_comp, ← margin_comp]
  rw [show margin toLeft (glued p).law.prob = _ from glue_left p leftView rightView sharedView]

private theorem fixed_right (p : FiniteLaw (Fin 5 → X)) {S : Finset (Fin 5)} (incl : S ⊆ R) :
    (glued p).profile S = (original p).profile S := by
  unfold ObservationLaw.profile
  rw [right_new p incl, right_old p incl, ← margin_comp, ← margin_comp]
  rw [show margin toRight (glued p).law.prob = _ from glue_right p leftView rightView sharedView]

private theorem left_entropy (p : FiniteLaw (Fin 5 → X)) :
    (original p).profile L = entropy (margin (fun x ↦ (leftView x,sharedView x)) p.prob) := by
  let e : X × (X × X) ↪ (L → X) :=
    ⟨fun v i ↦ emitL v i.val, fun x y eq ↦ Prod.ext (congrFun eq ⟨0,by decide⟩)
      (Prod.ext (congrFun eq ⟨1,by decide⟩) (congrFun eq ⟨2,by decide⟩))⟩
  unfold ObservationLaw.profile
  rw [left_old p (Subset.rfl : L ⊆ L)]
  exact entropy_margin_embedding _ e _

private theorem right_entropy (p : FiniteLaw (Fin 5 → X)) :
    (original p).profile R = entropy (margin (fun x ↦ (rightView x,sharedView x)) p.prob) := by
  let e : (X × X) × (X × X) ↪ (R → X) :=
    ⟨fun v i ↦ emitR v i.val, fun x y eq ↦
      Prod.ext (Prod.ext (congrFun eq ⟨3,by decide⟩) (congrFun eq ⟨4,by decide⟩))
        (Prod.ext (congrFun eq ⟨1,by decide⟩) (congrFun eq ⟨2,by decide⟩))⟩
  unfold ObservationLaw.profile
  rw [right_old p (Subset.rfl : R ⊆ R)]
  exact entropy_margin_embedding _ e _

private theorem shared_entropy (p : FiniteLaw (Fin 5 → X)) :
    (original p).profile C = entropy (margin sharedView p.prob) := by
  let e : X × X ↪ (C → X) :=
    ⟨fun v i ↦ emitC v i.val, fun _ _ eq ↦
      Prod.ext (congrFun eq ⟨1,by decide⟩) (congrFun eq ⟨2,by decide⟩)⟩
  have h : (original p).restrict C = e ∘ sharedView := by
    funext x ⟨i,hi⟩
    fin_cases i <;> first | rfl | (exfalso; exact (by decide : _ ∉ C) hi)
  unfold ObservationLaw.profile
  rw [h]
  exact entropy_margin_embedding _ e _

private theorem full_entropy (p : FiniteLaw (Fin 5 → X)) :
    (glued p).profile F = entropy (glue p leftView rightView sharedView).prob := by
  let e : CopyRow X ↪ (F → X) :=
    ⟨fun z i ↦ collect z i.val, fun _ _ eq ↦
      Prod.ext (Prod.ext (congrFun eq ⟨0,by decide⟩)
        (Prod.ext (congrFun eq ⟨3,by decide⟩) (congrFun eq ⟨4,by decide⟩)))
        (Prod.ext (congrFun eq ⟨1,by decide⟩) (congrFun eq ⟨2,by decide⟩))⟩
  have relabel := entropy_margin_embedding id e (glue p leftView rightView sharedView).prob
  have idm : margin id (glue p leftView rightView sharedView).prob =
      (glue p leftView rightView sharedView).prob := by
    funext v
    simp [margin]
  rw [idm] at relabel
  exact relabel

private theorem copy_condition (p : FiniteLaw (Fin 5 → X)) :
    info (fun m ↦ (glued p).profile (groups m)) 1 24 6 = 0 := by
  have eq := entropy_glue p leftView rightView sharedView
  rw [← full_entropy p, ← left_entropy p, ← right_entropy p, ← shared_entropy p,
    ← fixed_left p (by decide : C ⊆ L), ← fixed_left p (Subset.rfl : L ⊆ L),
    ← fixed_right p (Subset.rfl : R ⊆ R)] at eq
  change (glued p).profile (groups 31) + (glued p).profile (groups 6) =
    (glued p).profile (groups 7) + (glued p).profile (groups 30) at eq
  simp only [info, Nat.reduceOr]
  linarith

set_option maxHeartbeats 4000000 in
theorem mmrv_profile (D : ObservationLaw (Fin 5)) :
    0 ≤ mmrv (fun m ↦ D.profile (groups m)) := by
  obtain ⟨d,p,e⟩ := observation_jointLaw D
  have same (m : ℕ) : D.profile (groups m) = (original p).profile (groups m) := (e _).symm
  have copy := mmrv_corrected (glued p)
  rw [copy_condition p, mul_zero, add_zero] at copy
  simp only [mmrv, info, Nat.reduceOr] at copy ⊢
  rw [show (glued p).profile (groups 5) = _ from fixed_left p (by decide : groups 5 ⊆ L),
    show (glued p).profile (groups 6) = _ from fixed_left p (by decide : groups 6 ⊆ L),
    show (glued p).profile (groups 7) = _ from fixed_left p (by decide : groups 7 ⊆ L),
    show (glued p).profile (groups 4) = _ from fixed_left p (by decide : groups 4 ⊆ L),
    show (glued p).profile (groups 3) = _ from fixed_left p (by decide : groups 3 ⊆ L),
    show (glued p).profile (groups 1) = _ from fixed_left p (by decide : groups 1 ⊆ L),
    show (glued p).profile (groups 2) = _ from fixed_left p (by decide : groups 2 ⊆ L),
    show (glued p).profile (groups 10) = _ from fixed_right p (by decide : groups 10 ⊆ R),
    show (glued p).profile (groups 12) = _ from fixed_right p (by decide : groups 12 ⊆ R),
    show (glued p).profile (groups 14) = _ from fixed_right p (by decide : groups 14 ⊆ R),
    show (glued p).profile (groups 8) = _ from fixed_right p (by decide : groups 8 ⊆ R),
    show (glued p).profile (groups 18) = _ from fixed_right p (by decide : groups 18 ⊆ R),
    show (glued p).profile (groups 20) = _ from fixed_right p (by decide : groups 20 ⊆ R),
    show (glued p).profile (groups 22) = _ from fixed_right p (by decide : groups 22 ⊆ R),
    show (glued p).profile (groups 16) = _ from fixed_right p (by decide : groups 16 ⊆ R),
    show (glued p).profile (groups 24) = _ from fixed_right p (by decide : groups 24 ⊆ R),
    show (glued p).profile (groups 0) = _ from fixed_right p (by decide : groups 0 ⊆ R)] at copy
  simpa only [same] using copy

#print axioms mmrv_profile
end CsirmazAudit.Counterexample175
