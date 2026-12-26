module

public import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
public import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace GreedyQuasipolynomial

section carries

/-- Evaluate coefficients with the constant term first. -/
def horner (t : ℤ) : List ℤ → ℤ
  | [] => 0
  | e :: es => e + t * horner t es

/-- The next carry is chosen from a bounded set of integers. -/
def HasCarry (t C state : ℤ) : List ℤ → Prop
  | [] => state = 0
  | e :: es => ∃ next : ℤ, |next| ≤ 2*C ∧ e + state = t*next ∧ HasCarry t C next es

theorem hasCarry_iff_horner {t C state : ℤ} {es : List ℤ}
    (ht : 2 ≤ t) (hC : 0 ≤ C) (hs : |state| ≤ 2*C)
    (he : ∀ x ∈ es, |x| ≤ C*t) :
    HasCarry t C state es ↔ horner t es + state = 0 := by
  induction es generalizing state with
  | nil => simp [HasCarry, horner]
  | cons e es ih =>
    have ht0 : 0 < t := by omega
    have he0 := he e (List.mem_cons_self)
    have he' : ∀ x ∈ es, |x| ≤ C*t := fun x hx => he x (List.mem_cons_of_mem _ hx)
    simp only [HasCarry, horner]
    constructor
    · rintro ⟨next, hn, hEq, hRest⟩
      have hNext := (ih hn he').mp hRest
      linear_combination hEq + t*hNext
    · intro hEq
      let next := -horner t es
      have hNext : e + state = t*next := by
        dsimp [next]
        linear_combination hEq
      have hAbs : t*|next| ≤ t*(2*C) := by
        rw [← abs_of_pos ht0, ← abs_mul, ← hNext]
        have hsum := abs_add_le e state
        have htwo := mul_le_mul_of_nonneg_left ht hC
        rw [abs_of_pos ht0]
        nlinarith only [hs,he0,hsum,htwo]
      have hb : |next| ≤ 2*C := (mul_le_mul_iff_right₀ ht0).mp hAbs
      exact ⟨next,hb,hNext,(ih hb he').mpr (by simp [next])⟩

end carries

/-- Affine integer expressions in a finite natural-number tuple. -/
structure IntAffine (ι : Type*) where
  const : ℤ
  linear : (ι → ℕ) →+ ℤ

namespace IntAffine

def eval {ι : Type*} (a : IntAffine ι) (v : ι → ℕ) : ℤ :=
  a.const + a.linear v

def constant {ι : Type*} (c : ℤ) : IntAffine ι :=
  ⟨c, 0⟩

def shift {ι : Type*} (a : IntAffine ι) (s : ℤ) : IntAffine ι :=
  ⟨a.const+s, a.linear⟩

def coordinate {ι : Type*} (i : ι) (c : ℤ := 1) : IntAffine ι :=
  ⟨0, {
    toFun := fun v => c*(v i : ℤ)
    map_zero' := by simp
    map_add' := by intro a b; simp [mul_add]
  }⟩

theorem eval_shift {ι : Type*} (a : IntAffine ι) (s : ℤ) (v : ι → ℕ) :
    (a.shift s).eval v = a.eval v+s := by
  simp [shift,eval]
  ring

@[simp] theorem eval_coordinate {ι : Type*} (i : ι) (c : ℤ) (v : ι → ℕ) :
    (coordinate i c).eval v = c*(v i : ℤ) := by simp [eval,coordinate]

@[simp] theorem eval_constant {ι : Type*} (c : ℤ) (v : ι → ℕ) :
    (constant c).eval v = c := by simp [eval,constant]

theorem eq_semilinear {ι : Type*} [Finite ι] (a b : IntAffine ι) :
    IsSemilinearSet {v | a.eval v = b.eval v} :=
  isSemilinearSet_setOfPred_eq a.const b.const a.linear b.linear

theorem le_semilinear {ι : Type*} [Finite ι] (a b : IntAffine ι) :
    IsSemilinearSet {v | a.eval v ≤ b.eval v} := by
  let l : ((ι → ℕ) × ℕ) →+ ℤ :=
    { toFun := fun z => a.linear z.1+(z.2 : ℤ)
      map_zero' := by simp
      map_add' := by intro x y; simp; ring }
  let r : ((ι → ℕ) × ℕ) →+ ℤ :=
    { toFun := fun z => b.linear z.1
      map_zero' := by simp
      map_add' := by intros; simp }
  let fst : ((ι → ℕ) × ℕ) →+ (ι → ℕ) :=
    { toFun := Prod.fst
      map_zero' := rfl
      map_add' := by intros; rfl }
  have hL := (isSemilinearSet_setOfPred_eq a.const b.const l r).image fst
  convert hL using 1
  ext x
  constructor
  · intro hx
    change a.eval x ≤ b.eval x at hx
    let slack := (b.eval x-a.eval x).toNat
    have hSlack : (slack : ℤ) = b.eval x-a.eval x :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hx)
    refine ⟨(x,slack), ?_, rfl⟩
    change a.const + (a.linear x + (slack : ℤ)) = b.const + b.linear x
    unfold eval at hSlack
    omega
  · rintro ⟨⟨v,n⟩,h,rfl⟩
    change a.const + (a.linear v + (n : ℤ)) = b.const+b.linear v at h
    change a.const+a.linear v ≤ b.const+b.linear v
    omega

end IntAffine

/-- Bounded carries yield an ordinary semilinear relation in the parameter and digit tuple. -/
theorem carry_semilinear {ι : Type*} [Finite ι] (param : ι) (C state : ℤ)
    (es : List (IntAffine ι)) :
    IsSemilinearSet {v | HasCarry (v param : ℤ) C state (es.map fun e => e.eval v)} := by
  classical
  induction es generalizing state with
  | nil =>
    by_cases hz : state=0
    · simpa [HasCarry,hz] using (IsSemilinearSet.univ : IsSemilinearSet (Set.univ : Set (ι → ℕ)))
    · simpa [HasCarry,hz] using (IsSemilinearSet.empty : IsSemilinearSet (∅ : Set (ι → ℕ)))
  | cons e es ih =>
    let S (c : ℤ) : Set (ι → ℕ) :=
      {v | (e.shift state).eval v = (IntAffine.coordinate param c).eval v} ∩
      {v | HasCarry (v param : ℤ) C c (es.map fun b => b.eval v)}
    have hS (c : ℤ) : IsSemilinearSet (S c) :=
      (IntAffine.eq_semilinear _ _).inter (ih c)
    let B : Finset ℤ := Finset.Icc (-2*C) (2*C)
    have h := IsSemilinearSet.biUnion_finset (s := B) (t := S) (fun c _ => hS c)
    convert h using 1
    ext v
    simp only [List.map_cons, HasCarry, mem_ofPred_eq, mem_iUnion, S, mem_inter_iff,
      B, Finset.mem_Icc, IntAffine.eval_shift, IntAffine.eval_coordinate, mul_comm (v param : ℤ)]
    constructor
    · rintro ⟨c,hc,hp,hrest⟩
      have h := abs_le.mp hc
      exact ⟨c,⟨by omega,h.2⟩,hp,hrest⟩
    · rintro ⟨c,⟨hlo,hhi⟩,hp,hrest⟩
      exact ⟨c,abs_le.mpr ⟨by omega,hhi⟩,hp,hrest⟩

/-- For a semilinear digit domain with a uniform coefficient bound, polynomial evaluation
at the parameter can be tested by an ordinary semilinear relation on the digits. -/
theorem bounded_horner_zero_semilinear {ι : Type*} [Finite ι] (param : ι)
    (C : ℤ) (hC : 0 ≤ C) (es : List (IntAffine ι)) {D : Set (ι → ℕ)}
    (hD : IsSemilinearSet D)
    (ht : ∀ v ∈ D, 2 ≤ v param)
    (he : ∀ v ∈ D, ∀ e ∈ es, |e.eval v| ≤ C*(v param : ℤ)) :
    IsSemilinearSet {v | v ∈ D ∧ horner (v param : ℤ) (es.map fun e => e.eval v)=0} := by
  have h := hD.inter (carry_semilinear param C 0 es)
  convert h using 1
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff]
  apply and_congr_right
  intro hV
  have hg : ∀ z ∈ es.map (fun e => e.eval v), |z| ≤ C*(v param : ℤ) := by
    intro z hz
    obtain ⟨e,hmem,rfl⟩ := List.mem_map.mp hz
    exact he v hV e hmem
  have hi := hasCarry_iff_horner (state := 0) (by exact_mod_cast ht v hV) hC (by simp; omega) hg
  simpa using hi.symm

/-- At each step choose the Euclidean quotient as the next carry. -/
def RoundedCarry (t C state : ℤ) : List ℤ → Prop
  | [] => 0 ≤ state
  | e :: es =>
    ∃ next : ℤ, |next| ≤ 2*C ∧ t*next ≤ e+state ∧
      e+state < t*(next+1) ∧ RoundedCarry t C next es

private theorem rounded_step_sign {t z e s c : ℤ} (ht : 0 ≤ t)
    (hlo : t*c ≤ e+s) (hhi : e+s < t*(c+1)) :
    0 ≤ e+t*z+s ↔ 0 ≤ z+c := by
  rw [mul_add, mul_one] at hhi
  constructor
  · intro h
    by_contra! hn
    have hmul := mul_le_mul_of_nonneg_left (show z+c ≤ -1 by omega) ht
    simp only [mul_add, mul_neg, mul_one] at hmul
    omega
  · intro hn
    have hmul := mul_nonneg ht hn
    rw [mul_add] at hmul
    omega

theorem roundedCarry_iff_horner_nonneg {t C state : ℤ} {es : List ℤ}
    (ht : 2 ≤ t) (hC : 0 ≤ C) (hs : |state| ≤ 2*C)
    (he : ∀ x ∈ es, |x| ≤ C*t) :
    RoundedCarry t C state es ↔ 0 ≤ horner t es + state := by
  induction es generalizing state with
  | nil => simp [RoundedCarry, horner]
  | cons e es ih =>
    have ht0 : 0 < t := by omega
    have he0 := he e (List.mem_cons_self)
    have he' : ∀ x ∈ es, |x| ≤ C*t := fun x hx => he x (List.mem_cons_of_mem _ hx)
    simp only [RoundedCarry, horner]
    constructor
    · rintro ⟨next,hb,hlo,hhi,hrest⟩
      exact (rounded_step_sign ht0.le hlo hhi).mpr ((ih hb he').mp hrest)
    · intro h
      let next := (e+state)/t
      have hrest := Int.ediv_mul_add_emod (e+state) t
      have hmod0 := Int.emod_nonneg (e+state) ht0.ne'
      have hmod1 := Int.emod_lt_of_pos (e+state) ht0
      have hmul : t*next = (e+state)/t*t := mul_comm _ _
      have hlo : t*next ≤ e+state := by omega
      have hhi : e+state < t*(next+1) := by rw [mul_add,mul_one]; omega
      have habs : |e+state| ≤ t*(2*C) := by
        have htwo := mul_le_mul_of_nonneg_left ht hC
        nlinarith only [abs_add_le e state, he0, hs, htwo]
      have hb : |next| ≤ 2*C := by
        rw [abs_le] at habs ⊢
        constructor
        · apply Int.le_ediv_of_mul_le ht0
          have hh : -(2*C)*t = -(t*(2*C)) := by ring
          rw [hh]
          exact habs.1
        · by_contra! hbad
          have hc := mul_le_mul_of_nonneg_left (show 2*C+1 ≤ next by omega) ht0.le
          rw [mul_add,mul_one] at hc
          omega
      exact ⟨next,hb,hlo,hhi,(ih hb he').mpr ((rounded_step_sign ht0.le hlo hhi).mp h)⟩

theorem roundedCarry_semilinear {ι : Type*} [Finite ι] (param : ι) (C state : ℤ)
    (es : List (IntAffine ι)) :
    IsSemilinearSet {v | RoundedCarry (v param : ℤ) C state (es.map fun e => e.eval v)} := by
  classical
  induction es generalizing state with
  | nil =>
    by_cases hz : 0 ≤ state
    · simpa [RoundedCarry,hz] using (IsSemilinearSet.univ : IsSemilinearSet (Set.univ : Set (ι → ℕ)))
    · simpa [RoundedCarry,hz] using (IsSemilinearSet.empty : IsSemilinearSet (∅ : Set (ι → ℕ)))
  | cons e es ih =>
    let S (c : ℤ) : Set (ι → ℕ) :=
      {v | (IntAffine.coordinate param c).eval v ≤ (e.shift state).eval v} ∩
      {v | (IntAffine.coordinate param (c+1)).eval v ≤ (e.shift state).eval v}ᶜ ∩
      {v | RoundedCarry (v param : ℤ) C c (es.map fun b => b.eval v)}
    have hS (c : ℤ) : IsSemilinearSet (S c) :=
      ((IntAffine.le_semilinear _ _).inter (IntAffine.le_semilinear _ _).compl).inter (ih c)
    let B : Finset ℤ := Finset.Icc (-2*C) (2*C)
    have h := IsSemilinearSet.biUnion_finset (s := B) (t := S) (fun c _ => hS c)
    convert h using 1
    ext v
    simp only [List.map_cons, RoundedCarry, mem_ofPred_eq, mem_iUnion, S, mem_inter_iff,
      B, Finset.mem_Icc, IntAffine.eval_shift, IntAffine.eval_coordinate, mem_compl_iff, not_le,
      mul_comm (v param : ℤ)]
    constructor
    · rintro ⟨c,hc,hp,hlt,hrest⟩
      have h := abs_le.mp hc
      exact ⟨c,⟨by omega,h.2⟩,⟨hp,hlt⟩,hrest⟩
    · rintro ⟨c,⟨hlo,hhi⟩,⟨hp,hlt⟩,hrest⟩
      exact ⟨c,abs_le.mpr ⟨by omega,hhi⟩,hp,hlt,hrest⟩

theorem bounded_horner_nonneg_semilinear {ι : Type*} [Finite ι] (param : ι)
    (C : ℤ) (hC : 0 ≤ C) (es : List (IntAffine ι)) {D : Set (ι → ℕ)}
    (hD : IsSemilinearSet D)
    (ht : ∀ v ∈ D, 2 ≤ v param)
    (he : ∀ v ∈ D, ∀ e ∈ es, |e.eval v| ≤ C*(v param : ℤ)) :
    IsSemilinearSet {v | v ∈ D ∧ 0 ≤ horner (v param : ℤ) (es.map fun e => e.eval v)} := by
  have h := hD.inter (roundedCarry_semilinear param C 0 es)
  convert h using 1
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff]
  apply and_congr_right
  intro hV
  have hg : ∀ z ∈ es.map (fun e => e.eval v), |z| ≤ C*(v param : ℤ) := by
    intro z hz
    obtain ⟨e,hmem,rfl⟩ := List.mem_map.mp hz
    exact he v hV e hmem
  have hi := roundedCarry_iff_horner_nonneg (state := 0) (by exact_mod_cast ht v hV) hC
    (by simp; omega) hg
  simpa using hi.symm

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.bounded_horner_zero_semilinear
#print axioms GreedyQuasipolynomial.bounded_horner_nonneg_semilinear
