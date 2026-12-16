import TranslationProof

/- Project onto time. An interval with reversed bounds represents the empty set. -/
namespace ProofMesh.Linear

def projectTime : {n : Nat} → List (Row (n+1)) → List (Row 1)
  | 0, rs => rs
  | _+1, rs => projectTime (eliminate rs)

theorem projectTime_correct {n : Nat} (rs : List (Row (n+1))) (t : ℝ) :
    (∀ r ∈ projectTime rs, 0 ≤ r.value (fun _ => t)) ↔
    (∃ y : Fin (n+1) → ℝ, y (Fin.last n) = t ∧ ∀ r ∈ rs, 0 ≤ r.value y) := by
  induction n with
  | zero =>
    rw [projectTime]
    constructor
    · exact fun h => ⟨fun _ => t,rfl,h⟩
    · rintro ⟨y,rfl,h⟩
      have hy : (fun _ : Fin 1 => y (Fin.last 0)) = y :=
        funext fun i => congrArg y (Subsingleton.elim _ i)
      rw [hy]
      exact h
  | succ n ih =>
    rw [projectTime,ih]
    exact eliminate_over rs (fun y => y (Fin.last n) = t)

def clip : List (Row 1) → Rat × Rat
  | [] => (0,1)
  | r :: rs =>
    let bounds := clip rs
    if 0 < r.coef 0 then (max bounds.1 (-r.bias / r.coef 0), bounds.2)
    else if r.coef 0 < 0 then (bounds.1, min bounds.2 (-r.bias / r.coef 0))
    else if 0 ≤ r.bias then bounds else (1,0)

def Holds (b : Rat × Rat) (t : ℝ) : Prop := (b.1 : ℝ) ≤ t ∧ t ≤ b.2

theorem clip_correct (rs : List (Row 1)) (t : ℝ) :
    Holds (clip rs) t ↔ 0 ≤ t ∧ t ≤ 1 ∧ ∀ r ∈ rs, 0 ≤ r.value (fun _ => t) := by
  induction rs with
  | nil => simp [Holds,clip]
  | cons r rs ih =>
    have eqn : r.value (fun _ => t) = r.bias + (r.coef 0 : ℝ) * t := by
      simp [Row.value]
    rw [List.forall_mem_cons,eqn]
    have hstep : Holds (clip (r :: rs)) t ↔
        Holds (clip rs) t ∧ 0 ≤ (r.bias : ℝ) + r.coef 0 * t := by
      unfold Holds
      rcases lt_trichotomy (r.coef 0) 0 with h | h | h
      · have h' : (r.coef 0 : ℝ) < 0 := by exact_mod_cast h
        simp only [clip, ite_eq_right (not_lt.mpr h.le), ite_eq_left h, Rat.cast_min,
          Rat.cast_div,Rat.cast_neg,le_min_iff,le_div_iff_of_neg h']
        constructor
        · rintro ⟨a,b,c⟩
          exact ⟨⟨a,b⟩,by linarith⟩
        · rintro ⟨⟨a,b⟩,c⟩
          exact ⟨a,b,by linarith⟩
      · by_cases hb : 0 ≤ r.bias
        · have hb' : (0:ℝ) ≤ r.bias := by exact_mod_cast hb
          simp [clip,h,hb,hb']
        · have hb' : ¬ (0:ℝ) ≤ r.bias := by exact_mod_cast hb
          have he : ¬ ((1:ℝ) ≤ t ∧ t ≤ 0) := by rintro ⟨h₁,h₂⟩; linarith
          simp [clip,h,hb,hb',he]
      · have h' : 0 < (r.coef 0 : ℝ) := by exact_mod_cast h
        simp only [clip,ite_eq_left h,Rat.cast_max,Rat.cast_div,Rat.cast_neg,
          max_le_iff,div_le_iff₀ h']
        constructor
        · rintro ⟨⟨a,b⟩,c⟩
          exact ⟨⟨a,c⟩,by linarith⟩
        · rintro ⟨⟨a,b⟩,c⟩
          exact ⟨⟨a,by linarith⟩,b⟩
    rw [hstep,ih]
    tauto

end ProofMesh.Linear

namespace ProofMesh.Proof
open Spec Algorithm Linear

/-- Bounding times are rational. Equality of the bounds allows a singleton. -/
def timeWindow (q : Sweep) (a b : Face) := clip (projectTime (sweepSystem q a b))

theorem timeWindow_correct (q : Sweep) (a b : Face) (t : ℝ) :
    Holds (timeWindow q a b) t ↔ ContactAt q a b t := by
  rw [timeWindow,clip_correct,projectTime_correct,sweep_fiber_iff]
  constructor
  · exact fun h => h.2.2
  · intro h
    rcases h with ⟨u,v,hu,hv,h0,h1,hc⟩
    exact ⟨h0,h1,u,v,hu,hv,h0,h1,hc⟩

theorem timeWindow_nonempty (q : Sweep) (a b : Face) :
    (timeWindow q a b).1 ≤ (timeWindow q a b).2 ↔ CloseDuring q a b := by
  constructor
  · intro h
    have h' : Holds (timeWindow q a b) (timeWindow q a b).1 :=
      ⟨le_rfl,by exact_mod_cast h⟩
    obtain ⟨u,v,hc⟩ := (timeWindow_correct q a b _).mp h'
    exact ⟨u,v,_,hc⟩
  · rintro ⟨u,v,t,hc⟩
    have h := (timeWindow_correct q a b t).mpr ⟨u,v,hc⟩
    exact_mod_cast h.1.trans h.2

end ProofMesh.Proof

#print axioms ProofMesh.Linear.projectTime_correct
#print axioms ProofMesh.Linear.clip_correct
#print axioms ProofMesh.Proof.timeWindow_correct
#print axioms ProofMesh.Proof.timeWindow_nonempty
