/- Derived from Sarvesh Kapre's EightPositiveRoots.lean under Apache 2.0.
   https://github.com/sarveshkapre/eight-positive-roots/tree/6d650fe316d1d3160f038f885e4b77d25a7e8c8a
   Keep the initial segment through testTwo_neg_of_window and restore
   the restricted six-term appendix. The evaluator is now expSumValue. Some tactics, the module header and Real import
   have been adapted to Lean 4.33.1. See LICENSE-Apache-2.0. -/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Eval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ConeCert
structure Ops (α : Type) where
  zero : α
  lit : ℤ → α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  good : α → Bool
structure Laws {α : Type} (o : Ops α) (v : α → ℝ) : Prop where
  z : v (o.zero)=0
  lit : ∀ i, v (o.lit i)=(i:ℝ)
  add : ∀ a b, v (o.add a b)=v a+v b
  neg : ∀ a, v (o.neg a)= -(v a)
  mul : ∀ a b, v (o.mul a b)=v a*v b
  good : ∀ a, o.good a=true → 0 ≤ v a

def ints : Ops ℤ := ⟨0,id,(·+·),Neg.neg,(·*·),fun x => decide (0 ≤ x)⟩
theorem intLaws : Laws ints (fun x => (x:ℝ)) := by
  constructor
  · simp [ints]
  · simp [ints]
  · simp [ints]
  · simp [ints]
  · simp [ints]
  · intro a h;simpa [ints] using h

def plus {α} (o : Ops α) : List α → List α → List α
  | [],bs => bs
  | as,[] => as
  | a::as,b::bs => o.add a b :: plus o as bs
def times {α} (o : Ops α) (as bs : List α) : List α :=
  match as,bs with
  | [],_ | _,[] => []
  | a::xs, b::ys => plus o ((b::ys).map (o.mul a)) (o.zero :: times o xs (b::ys))
termination_by structural as
def lift {α} (o : Ops α) : Ops (List α) :=
  ⟨[],fun i => [o.lit i],plus o,fun p => p.map o.neg,times o,fun p => p.all o.good⟩
def hor {α} (v : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a::as => v a+x*hor v x as

theorem liftLaws {α} {o : Ops α} {v : α → ℝ} (L : Laws o v) (x : ℝ) (hx : 0 ≤ x) :
    Laws (lift o) (hor v x) := by
  have addH (a b : List α) : hor v x (plus o a b)=hor v x a+hor v x b := by
    induction a generalizing b with
    | nil => simp [plus,hor]
    | cons a as ih => cases b with
      | nil => simp [plus,hor]
      | cons b bs => simp only [plus,hor,L.add,ih];ring
  have scale (a : α) (b : List α) : hor v x (b.map (o.mul a))=v a*hor v x b := by
    induction b with
    | nil => simp [hor]
    | cons b bs ih => simp only [List.map_cons,hor,L.mul,ih];ring
  refine ⟨rfl,?_,addH,?_,?_,?_⟩
  · intro i;simp [lift,hor,L.lit]
  · intro a;change hor v x (a.map o.neg)= -(hor v x a)
    induction a with
    | nil => simp [hor]
    | cons a as ih => simp only [List.map_cons,hor,L.neg,ih];ring
  · intro a b;change hor v x (times o a b)=_
    induction a with
    | nil => cases b <;> simp [times,hor]
    | cons a as ih =>
      cases b with
      | nil => simp [times,hor]
      | cons b bs =>
        rw [times,addH,scale]
        simp only [hor,L.z,zero_add] at ih ⊢
        rw [ih];ring
  · intro a h
    change a.all o.good=true at h
    induction a with
    | nil => simp [hor]
    | cons a as ih =>
      simp only [List.all_cons,Bool.and_eq_true] at h
      exact add_nonneg (L.good _ h.1) (mul_nonneg hx (ih h.2))

inductive T where
  | num (n : ℤ)
  | v0 | v1 | v2 | v3
  | plus (a b : T)
  | neg (a : T)
  | times (a b : T)
deriving Inhabited
instance : OfNat T n := ⟨T.num n⟩
instance : Add T := ⟨T.plus⟩
instance : Neg T := ⟨T.neg⟩
instance : Sub T := ⟨fun x y => x+ -y⟩
instance : Mul T := ⟨T.times⟩

def run {α} (o : Ops α) (x y z w : α) : T → α
 | .num i => o.lit i
 | .v0 => x
 | .v1 => y
 | .v2 => z
 | .v3 => w
 | .plus a b => o.add (run o x y z w a) (run o x y z w b)
 | .neg a => o.neg (run o x y z w a)
 | .times a b => o.mul (run o x y z w a) (run o x y z w b)
def val (x y z w : ℝ) : T → ℝ
 | .num i => i
 | .v0 => x
 | .v1 => y
 | .v2 => z
 | .v3 => w
 | .plus a b => val x y z w a+val x y z w b
 | .neg a => -(val x y z w a)
 | .times a b => val x y z w a*val x y z w b

theorem run_eq {α} {o : Ops α} {v : α → ℝ} (L : Laws o v) (x y z w : α) (e : T) :
    v (run o x y z w e)=val (v x) (v y) (v z) (v w) e := by
  induction e <;> simp_all [run,val,L.lit,L.add,L.neg,L.mul]

abbrev O1 := lift ints
abbrev O2 := lift O1
abbrev O3 := lift O2
abbrev O4 := lift O3
def X : List (List (List (List ℤ))) := [[],[[[1]]]]
def Y : List (List (List (List ℤ))) := [[[],[[1]]]]
def Z : List (List (List (List ℤ))) := [[[[],[1]]]]
def W : List (List (List (List ℤ))) := [[[[0,1]]]]
def check (t : T) := O4.good (run O4 X Y Z W t)

theorem check_sound (e : T) (h : check e=true) (x y z w : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) : 0 ≤ val x y z w e := by
  have L := liftLaws (liftLaws (liftLaws (liftLaws intLaws w hw) z hz) y hy) x hx
  have cert := L.good _ h
  rw [run_eq L] at cert
  simpa [X,Y,Z,W,hor] using cert
#print axioms check_sound
end ConeCert


namespace ConeCert
theorem valA (x y z w : ℝ) (a b : T) : val x y z w (a+b)=val x y z w a+val x y z w b := rfl
theorem valM (x y z w : ℝ) (a b : T) : val x y z w (a*b)=val x y z w a*val x y z w b := rfl
theorem valS (x y z w : ℝ) (a b : T) : val x y z w (a-b)=val x y z w a-val x y z w b := by
  rw [sub_eq_add_neg];rfl
theorem valN (x y z w : ℝ) (n : ℕ) : val x y z w (T.num (n:ℤ))=(n:ℝ) := by simp [val]
theorem val0 (x y z w : ℝ) : val x y z w 0=0 := by
  change ((0 : ℤ) : ℝ) = 0
  exact Int.cast_zero
theorem val1 (x y z w : ℝ) : val x y z w 1=1 := by
  change ((1 : ℤ) : ℝ) = 1
  exact Int.cast_one
theorem val5 (x y z w : ℝ) : val x y z w 5=5 := rfl
theorem val6 (x y z w : ℝ) : val x y z w 6=6 := rfl

/- Finite integer-coefficient certificates for four real polynomial bounds. -/
namespace Bounds

def up (u v d j : T) := (d+j)*(d+j-u)*(d+j-v)
def down (u v d j : T) := (d-j)*(d+u-j)*(d+v-j)
def AL (u v d : T) := ((d+v)*(d+v))*(d+u)*(d+v-u)
def AR (u v d : T) := ((d-v)*(d-v))*(d+u-v)*(d-u)
def highL (u v a b : T) := AL u v b * (up u v a 0 * up u v (a+b) v)
def highR (u v a b : T) := AR u v b * (up u v a v * up u v (a+b) 0)
def lowL (u v a b : T) := AL u v a * (down u v (a+b) 0 * down u v b v)
def lowR (u v a b : T) := AR u v a * (down u v (a+b) v * down u v b 0)
def highDelta (s u v a b : T) :=
  (s+a)*(s+(a+v)+b)*highL u v a b - (s+(a+v))*(s+a+b)*highR u v a b
def lowDelta (s u v a b : T) :=
  s*(s+v+a)*lowL u v a b - (s+v)*(s+a)*lowR u v a b

def sLa (u v a : T) := (a+v)*(a-u)*((a+v-u)*(a+v-u))
def sRa (u v a : T) := (a+u)*(a-v)*((a+u-v)*(a+u-v))
def sLb (u v a b : T) := (a+b-u)*(a+b+v-u)*(b-v)*(b+u-v)
def sRb (u v a b : T) := (a+b-v)*(a+b+u-v)*(b-u)*(b+v-u)
def SL (u v a b : T) := sLa u v a*sLb u v a b
def SR (u v a b : T) := sRa u v a*sRb u v a b
def firstDelta (s u v a b : T) :=
    (s+u)*(s+a+v)*SL u v a b-(s+v)*(s+a+u)*SR u v a b


set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

def gapForm : T :=
  let u := T.v0
  let w := T.v1
  let x := T.v2
  let y := T.v3
  highDelta 0 u (u+w) (u+w+x+y) (u+w+2*x)

theorem gapForm_checked : check gapForm = true := by decide +kernel

def offsetForm : T :=
  let u := T.v0
  let w := T.v1
  let t := T.v2
  let y := T.v3
  let x := 2*t
  lowDelta t u (u+w) (u+w+x) (u+w+2*x+y)

theorem offsetForm_checked : check offsetForm = true := by decide +kernel

def slopeLeft : T :=
  let u := T.v0
  let w := T.v1
  let x := T.v2
  let y := T.v3
  let v := u+w
  let a := v+x
  let b := v+2*x+y
  SL u v a b - SR u v a b

theorem slopeLeft_checked : check slopeLeft = true := by decide +kernel

def slopeRight : T :=
  let u := T.v0
  let w := T.v1
  let x := T.v2
  let y := T.v3
  let v := u+w
  let a := v+x
  let b := v+2*x+y
  let A := SL u v a b
  let B := SR u v a b
  7*(2*(x*x)*(A-B)+11*(u*(a+v)*A-v*(a+u)*B))+11*x*(u+2*v)*(A-B)

theorem slopeRight_checked : check slopeRight = true := by decide +kernel

def fiveForm : T :=
  let x := T.v0
  let y := T.v1
  let w := T.v2
  let t := T.v3
  let u := x+y
  let v := u+w
  firstDelta 0 u v (v+5*x) (v+10*x+t)

theorem fiveForm_checked : check fiveForm = true := by decide +kernel

theorem val2 (x y z w : ℝ) : val x y z w 2 = 2 := rfl
theorem val7 (x y z w : ℝ) : val x y z w 7 = 7 := rfl
theorem val10 (x y z w : ℝ) : val x y z w 10 = 10 := rfl
theorem val11 (x y z w : ℝ) : val x y z w 11 = 11 := rfl
theorem valVar0 (x y z w : ℝ) : val x y z w T.v0 = x := rfl
theorem valVar1 (x y z w : ℝ) : val x y z w T.v1 = y := rfl
theorem valVar2 (x y z w : ℝ) : val x y z w T.v2 = z := rfl
theorem valVar3 (x y z w : ℝ) : val x y z w T.v3 = w := rfl
end Bounds
end ConeCert

namespace SparseProductRoots
open Real Set
open scoped BigOperators

def HasZeros (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ t : Fin n → ℝ, StrictMono t ∧ ∀ i, f (t i) = 0

/-- An exponentially rescaled derivative loses at most one distinct real zero. -/
theorem rolle_step {n : ℕ} {f g : ℝ → ℝ} (m : ℝ) (roots : HasZeros (n+1) f)
    (diff : ∀ x, HasDerivAt (fun t => exp (-m*t) * f t) (exp (-m*x) * g x) x) :
    HasZeros n g := by
  obtain ⟨t, ht, zero⟩ := roots
  have interval (i : Fin n) : ∃ z ∈ Ioo (t i.castSucc) (t i.succ), g z = 0 := by
    obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_zero (ht i.castSucc_lt_succ)
      (fun x _ => (diff x).continuousAt.continuousWithinAt)
      (by simp only [zero,mul_zero]) (fun x _ => diff x)
    exact ⟨z,hz,(mul_eq_zero.mp ez).resolve_left (exp_pos _).ne'⟩
  choose z hz ez using interval
  refine ⟨z, ?_, ez⟩
  intro i j hij
  have le : i.succ ≤ j.castSucc := by
    change i.val+1 ≤ j.val
    exact hij
  exact (hz i).2.trans_le ((ht.monotone le).trans (hz j).1.le)

noncomputable def expSumValue {ι : Type*} [Fintype ι] (w c : ι → ℝ) (t : ℝ) :=
  ∑ i, c i * exp (w i * t)

theorem remove_exponent {ι : Type*} [Fintype ι] {n : ℕ} (w c : ι → ℝ) (m : ℝ)
    (h : HasZeros (n+1) (expSumValue w c)) : HasZeros n (expSumValue w (fun i => c i * (w i-m))) := by
  apply rolle_step m h
  intro x
  have split (t : ℝ) : exp (-m*t) * expSumValue w c t = ∑ i, c i * exp ((w i-m)*t) := by
    unfold expSumValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (w i-m)*t = -m*t+w i*t by ring, exp_add]
    ring
  simp_rw [split]
  have term (i : ι) : HasDerivAt (fun t => c i * exp ((w i-m)*t))
      (c i * (exp ((w i-m)*x) * (w i-m))) x := by
    simpa using ((((hasDerivAt_id x).const_mul (w i-m)).exp).const_mul (c i))
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => term i) using 1 <;> try rfl
  unfold expSumValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (w i-m)*x = -m*x+w i*x by ring, exp_add]
  ring

/-- Apply any list of exponential eliminations. Its entries need not be consecutive. -/
theorem remove_many {ι : Type*} [Fintype ι] {n : ℕ} (w c : ι → ℝ) (ms : List ℝ)
    (h : HasZeros (n+ms.length) (expSumValue w c)) :
    HasZeros n (expSumValue w (fun i => c i * (ms.map (fun m => w i-m)).prod)) := by
  induction ms generalizing c with
  | nil => simpa using h
  | cons m ms ih =>
    have h' : HasZeros ((n+ms.length)+1) (expSumValue w c) := by simpa [Nat.add_assoc] using h
    have step := ih (fun i => c i*(w i-m)) (remove_exponent w c m h')
    simpa [mul_assoc] using step

/-- At two distinct zeros of an alternating three-term exponential sum, its middle
log-weight is strictly above the interpolated endpoint log-weights. -/
theorem two_zeros_strict {p q low mid high t₀ t₁ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (distinct : t₀ ≠ t₁)
    (first : q * exp (low-p*t₀) + p * exp (high+q*t₀) = (p+q)*exp mid)
    (second : q * exp (low-p*t₁) + p * exp (high+q*t₁) = (p+q)*exp mid) :
    q*low+p*high < (p+q)*mid := by
  have one {t : ℝ} (ne : low-p*t ≠ high+q*t)
      (root : q * exp (low-p*t) + p * exp (high+q*t) = (p+q)*exp mid) :
      q*low+p*high < (p+q)*mid := by
    have pos : 0 < p+q := by positivity
    have sum : q/(p+q) + p/(p+q) = 1 := by field_simp; ring
    have strict := strictConvexOn_exp.2 (mem_univ (low-p*t)) (mem_univ (high+q*t)) ne
      (div_pos hq pos) (div_pos hp pos) sum
    simp only [smul_eq_mul] at strict
    have avg : q/(p+q)*(low-p*t) + p/(p+q)*(high+q*t) = (q*low+p*high)/(p+q) := by ring
    have val : q/(p+q)*exp (low-p*t) + p/(p+q)*exp (high+q*t) = exp mid := by
      field_simp
      linarith
    rw [avg,val,exp_lt_exp] at strict
    linarith [(div_lt_iff₀ pos).mp strict]
  by_cases eq : low-p*t₀ = high+q*t₀
  · apply one (t := t₁) _ second
    intro eq'
    apply distinct
    have prod : (p+q)*(t₀-t₁) = 0 := by nlinarith [eq,eq']
    rcases mul_eq_zero.mp prod with no | no
    · linarith
    · linarith
  · exact one eq first

#print axioms remove_many
#print axioms two_zeros_strict
end SparseProductRoots

open Real Set
namespace EightRootAudit
theorem minorant {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    1+h*x/(1+x) ≤ (1+x)^h := by
  have hp : 0 < 1+x := by linarith
  have e := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at e
  have row : x/(1+x) = 1-(1+x)⁻¹ := by field_simp; ring
  have hlog : x/(1+x) ≤ Real.log (1+x) := by linarith
  rw [Real.rpow_def_of_pos hp]
  nlinarith [mul_le_mul_of_nonneg_left hlog hh, Real.add_one_le_exp (Real.log (1+x)*h),
    show h*(x/(1+x)) = h*x/(1+x) by ring]

theorem threshold {z a d e p q r t L k : ℝ}
    (hz : 0 < z) (hz' : z < 1) (ha : 0 < a) (hd : 0 < d)
    (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (hL : 0 < L)
    (window : 0 ≤ d-(1-z)*a*(p/r)/L-z*e*(q/t))
    (hcoef : (t/z)*(r*L/((1-z)*(t/z)))^(1-z) < k) :
    0 < t/z-e*q/d ∧ (t/z)*((a*p/d)/(t/z-e*q/d))^(1-z) < k := by
  let T := t/z
  let C := r*L/((1-z)*T)
  have hT : 0 < T := div_pos ht hz
  have hz1 : 0 < 1-z := by linarith
  have hC : 0 < C := div_pos (mul_pos hr hL) (mul_pos hz1 hT)
  have hP : 0 < a*p/d := by positivity
  have iden : (C*(T-e*q/d)-a*p/d)*((1-z)*d/(r*L)) =
      d-(1-z)*a*(p/r)/L-z*e*(q/t) := by
    dsimp [C,T]
    field_simp
    ring
  have multpos : 0 < (1-z)*d/(r*L) := by positivity
  have row : a*p/d ≤ C*(T-e*q/d) := by
    rw [← iden] at window
    have := nonneg_of_mul_nonneg_left window multpos
    linarith
  have hdiff : 0 < T-e*q/d := pos_of_mul_pos_right (hP.trans_le row) hC.le
  have ratio := (div_le_iff₀ hdiff).mpr row
  exact ⟨hdiff, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos hP hdiff).le ratio hz1.le) hT.le) hcoef⟩

theorem wronskian {u v P Q T k : ℝ} (hu : 0 < u) (huv : u<v)
    (hp : 0<P) (hqt : Q<T) (ht : 0<T)
    (hk : T*(P/(T-Q))^(1-u/v)<k) (x : ℝ) :
    0 < k*(u*P*exp ((u-v)*x)+(v-u)*(T-Q)*exp (u*x))-v*P*T := by
  have hv : 0<v := hu.trans huv
  have hb : 0<T-Q := sub_pos.mpr hqt
  have hR : 0<P/(T-Q) := div_pos hp hb
  let c := log (P/(T-Q))/v
  have hc : exp (v*c) = P/(T-Q) := by
    dsimp [c]
    rw [show v*(log (P/(T-Q))/v)=log (P/(T-Q)) by field_simp, exp_log hR]
  have pc : P=(T-Q)*exp (v*c) := by rw [hc]; field_simp
  have rt : (P/(T-Q))^(1-u/v) = exp ((v-u)*c) := by
    rw [rpow_def_of_pos hR];congr 1;dsimp [c];field_simp
  rw [rt] at hk
  have kpos : 0 < k := (mul_pos ht (exp_pos _)).trans hk
  have kup : P*T < k*((T-Q)*exp (u*c)) := by
    have step := mul_lt_mul_of_pos_right hk (mul_pos hb (exp_pos (u*c)))
    calc
      P*T = T*exp ((v-u)*c)*((T-Q)*exp (u*c)) := by
        rw [pc]
        rw [show T*exp ((v-u)*c)*((T-Q)*exp (u*c)) =
          T*(T-Q)*(exp ((v-u)*c)*exp (u*c)) by ring, ← exp_add]
        rw [show (v-u)*c+u*c=v*c by ring];ring
      _ < _ := step
  have sum : v ≤ u*exp ((u-v)*(x-c))+(v-u)*exp (u*(x-c)) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp ((u-v)*(x-c))) hu.le,
      mul_le_mul_of_nonneg_left (add_one_le_exp (u*(x-c))) (sub_nonneg.mpr huv.le)]
  have iden : u*P*exp ((u-v)*x)+(v-u)*(T-Q)*exp (u*x) =
      ((T-Q)*exp (u*c))*(u*exp ((u-v)*(x-c))+(v-u)*exp (u*(x-c))) := by
    conv_lhs => rw [pc]
    have v1 : exp (v*c)*exp ((u-v)*x)=exp (u*c)*exp ((u-v)*(x-c)) := by
      rw [←exp_add,←exp_add];congr 1;ring
    have v2 : exp (u*x)=exp (u*c)*exp (u*(x-c)) := by
      rw [← exp_add];congr 1;ring
    linear_combination u*(T-Q)*v1 + (v-u)*(T-Q)*v2
  rw [iden]
  apply sub_pos.mpr
  calc
    v*P*T = v*(P*T) := by ring
    _ < v*(k*((T-Q)*exp (u*c))) := mul_lt_mul_of_pos_left kup hv
    _ = (k*((T-Q)*exp (u*c)))*v := by ring
    _ ≤ (k*((T-Q)*exp (u*c)))*(u*exp ((u-v)*(x-c))+(v-u)*exp (u*(x-c))) :=
      mul_le_mul_of_nonneg_left sum (mul_pos kpos (mul_pos hb (exp_pos (u*c)))).le
    _ = _ := by ring
#print axioms minorant
#print axioms threshold
#print axioms wronskian

noncomputable def band (P Q k u v x : ℝ) : ℝ := P-k*exp (u*x)+Q*exp (v*x)
noncomputable def slope (Q k u v x : ℝ) : ℝ :=
  -k*(exp (u*x)*u)+Q*(exp (v*x)*v)

theorem band_diff (P Q k u v x : ℝ) :
    HasDerivAt (band P Q k u v) (slope Q k u v x) x := by
  have term (w : ℝ) : HasDerivAt (fun y : ℝ => exp (w*y)) (exp (w*x)*w) x := by
    simpa using (((hasDerivAt_id x).const_mul w).exp)
  unfold band slope
  simpa only [zero_sub,neg_mul] using
    (((hasDerivAt_const x P).fun_sub ((term u).const_mul k)).fun_add ((term v).const_mul Q))

theorem numerator {u v P Q T k : ℝ} (hu : 0 < u) (huv : u<v)
    (hp : 0<P) (hqt : Q<T) (ht : 0<T) (hk : T*(P/(T-Q))^(1-u/v)<k) (x : ℝ) :
    0 < slope Q k u v x * band 0 T k u v x -
        band P Q k u v x * slope T k u v x := by
  have w := wronskian hu huv hp hqt ht hk x
  have iden : slope Q k u v x * band 0 T k u v x - band P Q k u v x * slope T k u v x =
      exp (v*x)*(k*(u*P*exp ((u-v)*x)+(v-u)*(T-Q)*exp (u*x))-v*P*T) := by
    unfold slope band
    rw [show (u-v)*x=u*x-v*x by ring,exp_sub]
    field_simp
    ring
  rw [iden]
  exact mul_pos (exp_pos _) w

/-- There cannot be three distinct ordered real zeros after the fifth Rolle step. -/
theorem no_three {u v P Q T k H a : ℝ} (hu : 0 < u) (huv : u<v)
    (hp : 0<P) (hqt : Q<T) (ht : 0<T) (hk : T*(P/(T-Q))^(1-u/v)<k)
    (hH : 0<H) (ha : 0<a) :
    ¬ ∃ x y z : ℝ, x<y ∧ y<z ∧
      (∀ w ∈ ({x,y,z} : Set ℝ), band P Q k u v w + H*exp (a*w)*band 0 T k u v w=0) := by
  let A := band P Q k u v
  let B := band 0 T k u v
  let G := fun w => A w + H*exp (a*w)*B w
  let f := fun w => A w/B w + H*exp (a*w)
  have hk0 : 0<k := (mul_pos ht (rpow_pos_of_pos (div_pos hp (sub_pos.mpr hqt)) _)).trans hk
  let c := log (k/T)/(v-u)
  have bp (x : ℝ) : B x=0 ↔ x=c := by
    have fac : B x = exp (u*x)*(T*exp ((v-u)*x)-k) := by
      dsimp [B,band]
      rw [show (v-u)*x=v*x-u*x by ring, exp_sub]
      field_simp
      ring
    rw [fac,mul_eq_zero]
    simp only [(exp_pos (u*x)).ne',false_or,sub_eq_zero]
    constructor
    · intro h
      have hh : exp ((v-u)*x)=k/T := (eq_div_iff ht.ne').mpr (by linarith)
      apply (eq_div_iff (sub_ne_zero.mpr huv.ne')).mpr
      rw [← hh,log_exp];ring
    · intro h
      have hvc : (v-u)*x=log (k/T) := by rw [h];dsimp [c];field_simp [sub_ne_zero.mpr huv.ne']
      rw [hvc,exp_log (div_pos hk0 ht)];field_simp
  have wc (x : ℝ) := numerator hu huv hp hqt ht hk x
  have gc : G c ≠ 0 := by
    intro ng
    have bc := (bp c).mpr rfl
    have ac : A c = 0 := by simpa [G,bc] using ng
    have w := wc c
    change 0 < _*B c - A c*_ at w
    simp [bc,ac] at w
  have strictly (x : ℝ) (hx : x ≠ c) : HasDerivAt f
      ((slope Q k u v x * B x - A x * slope T k u v x)/(B x)^2 + H*(exp (a*x)*a)) x := by
    have br : B x ≠ 0 := fun h => hx ((bp x).mp h)
    have dA := band_diff P Q k u v x
    have dB := band_diff 0 T k u v x
    have de : HasDerivAt (fun w : ℝ => H*exp (a*w)) (H*(exp (a*x)*a)) x := by
      simpa using ((((hasDerivAt_id x).const_mul a).exp).const_mul H)
    exact (dA.div dB br).add de
  have noPair {x y : ℝ} (hxy : x<y) (hx : G x=0) (hy : G y=0)
      (same : y<c ∨ c<x) : False := by
    have avoid (w : ℝ) (hw : w ∈ Icc x y) : w ≠ c := by
      rcases same with h|h
      · exact (hw.2.trans_lt h).ne
      · exact (h.trans_le hw.1).ne'
    have eq0 {w : ℝ} (hg : G w=0) (hw : w ∈ Icc x y) : f w = 0 := by
      have br : B w ≠ 0 := fun h => avoid w hw ((bp w).mp h)
      dsimp [f];field_simp [br];dsimp [G] at hg;linarith
    obtain ⟨w,hw,hzero⟩ := exists_hasDerivAt_eq_zero hxy
      (fun w hw => (strictly w (avoid w hw)).continuousAt.continuousWithinAt)
      ((eq0 hx ⟨le_rfl,hxy.le⟩).trans (eq0 hy ⟨hxy.le,le_rfl⟩).symm)
      (fun w hw => strictly w (avoid w ⟨hw.1.le,hw.2.le⟩))
    have nb : B w ≠ 0 := fun h => avoid w ⟨hw.1.le,hw.2.le⟩ ((bp w).mp h)
    exact (add_pos (div_pos (wc w) (sq_pos_of_ne_zero nb))
      (mul_pos hH (mul_pos (exp_pos _) ha))).ne' hzero
  rintro ⟨x,y,z,hxy,hyz,roots⟩
  have gx : G x=0 := roots _ (by simp)
  have gy : G y=0 := roots _ (by simp)
  have gz : G z=0 := roots _ (by simp)
  rcases lt_trichotomy y c with h|h|h
  · exact noPair hxy gx gy (Or.inl h)
  · exact gc (h ▸ gy)
  · exact noPair hyz gy gz (Or.inr h)
#print axioms no_three

theorem twice_crossing {z u v alfa beta k x y : ℝ} (hz : 0<z) (hz1 : z<1)
    (huv : z*v=u) (hv : 0<v) (ha : 0<alfa) (hb : 0<beta) (hxy : x≠y)
    (rx : alfa*exp (-u*x)+beta*exp ((v-u)*x)=k)
    (ry : alfa*exp (-u*y)+beta*exp ((v-u)*y)=k) :
    exp ((1-z)*log (alfa/(1-z))+z*log (beta/z))<k := by
  have hz0 : 0<1-z := by linarith
  let l := log (alfa/(1-z))
  let h := log (beta/z)
  have r {w : ℝ} (root : alfa*exp (-u*w)+beta*exp ((v-u)*w)=k)
      (ne : l+(-u)*w ≠ h+(v-u)*w) : exp ((1-z)*l+z*h)<k := by
    have eqw : 1-z+z=1 := by ring
    have stric := strictConvexOn_exp.2 (mem_univ (l+(-u)*w))
      (mem_univ (h+(v-u)*w)) ne hz0 hz eqw
    simp only [smul_eq_mul] at stric
    have eq1 : (1-z)*(l+ -u*w)+z*(h+(v-u)*w)=(1-z)*l+z*h := by
      linear_combination w*huv
    rw [eq1, exp_add l (-u*w),exp_add h ((v-u)*w)] at stric
    dsimp [l,h] at stric ⊢
    rw [exp_log (div_pos ha hz0),exp_log (div_pos hb hz)] at stric
    convert stric using 1 <;> try rfl
    rw [←root]; field_simp
  by_cases hxx : l+ -u*x=h+(v-u)*x
  · apply r ry
    intro hyy
    have hprod : v*(x-y)=0 := by linear_combination hyy-hxx
    exact hxy (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hv.ne'))
  · exact r rx hxx

theorem two_to_coef {z u v r t k A B L x y : ℝ} (hz : 0<z) (hz1 : z<1)
    (huv : z*v=u) (hv : 0<v) (hr : 0<r) (ht : 0<t) (ha : 0<A)
    (hb : 0<B) (hL : 0<L) (minor : L≤A*B^(z/(1-z))) (hxy : x≠y)
    (rx : (r*A)*exp (-u*x)+(t*B)*exp ((v-u)*x)=k)
    (ry : (r*A)*exp (-u*y)+(t*B)*exp ((v-u)*y)=k) :
    (t/z)*(r*L/((1-z)*(t/z)))^(1-z)<k := by
  have hz0 : 0<1-z := by linarith
  have t0 := div_pos ht hz
  have aux := twice_crossing hz hz1 huv hv (mul_pos hr ha) (mul_pos ht hb) hxy rx ry
  have hm := (Real.log_le_log hL minor)
  rw [Real.log_mul ha.ne' (rpow_pos_of_pos hb _).ne',log_rpow hb] at hm
  have hi := mul_le_mul_of_nonneg_left hm hz0.le
  have divEq : (1-z)*(z/(1-z))=z := by field_simp
  have hsum : (1-z)*log L ≤ (1-z)*log A+z*log B := by
    calc
      _ ≤ (1-z)*(log A+(z/(1-z))*log B) := hi
      _ = _ := by linear_combination log B*divEq
  apply lt_of_le_of_lt _ aux
  rw [rpow_def_of_pos (div_pos (mul_pos hr hL) (mul_pos hz0 t0))]
  nth_rw 1 [← exp_log t0]
  rw [←exp_add]
  apply exp_le_exp.mpr
  simp only [log_div (mul_pos hr hL).ne' (mul_pos hz0 t0).ne',log_mul hr.ne' hL.ne',
    log_mul hz0.ne' t0.ne',log_div ht.ne' hz.ne',
    log_div (mul_pos hr ha).ne' hz0.ne',log_mul hr.ne' ha.ne',
    log_div (mul_pos ht hb).ne' hz.ne',log_mul ht.ne' hb.ne']
  linarith only [hsum]

theorem single_factor {d u v : ℝ} (hd : 0<d) (hu : 0<u) (huv : u<v) :
    (d/(d+u))*(1+u/(d+v)) ≤ (d/(d+u))*((d+v)/(d+u))^(u/(v-u)) := by
  have hdu := add_pos hd hu
  have hvu := sub_pos.mpr huv
  have hv := hu.trans huv
  have hx := div_pos hvu hdu
  have hh := div_pos hu hvu
  apply mul_le_mul_of_nonneg_left _ (div_pos hd hdu).le
  have h := minorant hx hh.le
  have fr : 1+(v-u)/(d+u)=(d+v)/(d+u) := by field_simp;ring
  rw [fr] at h
  convert h using 1 <;> try rfl
  field_simp
#print axioms twice_crossing
#print axioms two_to_coef
#print axioms single_factor

def es (u v a : ℝ) : Fin 6 → ℝ := ![0,u,v,a,a+u,a+v]
def cs (p q r t k H : ℝ) : Fin 6 → ℝ := ![p,-k,q,-H*r,H*k,-H*t]
def mult3 (e u v : ℝ) := e*(e-u)*(e-v)

theorem six_to_two {u v a p q r t k H : ℝ} (hu : 0 < u) (huv : u < v) (hva : v < a)
    (hH : 0 < H)
    (five : SparseProductRoots.HasZeros 5 (SparseProductRoots.expSumValue (es u v a) (cs p q r t k H))) :
    ∃ x y : ℝ, x≠y ∧
      ∀ w ∈ ({x,y} : Set ℝ),
      (r*(mult3 a u v/mult3 (a+u) u v))*exp (-u*w)+
      (t*(mult3 (a+v) u v/mult3 (a+u) u v))*exp ((v-u)*w)=k := by
  have hv := hu.trans huv
  have ha := hv.trans hva
  have hb : 0 < mult3 (a+u) u v := by
    unfold mult3
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have rem := SparseProductRoots.remove_many (n:=2) (es u v a) (cs p q r t k H) [0,u,v] five
  obtain ⟨w,hw,z⟩ := rem
  have one (i : Fin 2) := z i
  have atIndex (i : Fin 2) : (r*(mult3 a u v/mult3 (a+u) u v))*exp (-u*w i)+
        (t*(mult3 (a+v) u v/mult3 (a+u) u v))*exp ((v-u)*w i)=k := by
    have h0 := one i
    simp [SparseProductRoots.expSumValue,es,cs,Fin.sum_univ_succ] at h0
    have scale : 0  <  H * exp (a*w i) := mul_pos hH (exp_pos _)
    have split (e : ℝ) : exp ((a+e)*w i)=exp (a*w i)*exp (e*w i) := by rw [add_mul,exp_add]
    rw [split u,split v] at h0
    have h1 : r*mult3 a u v -k*mult3 (a+u) u v*exp (u*w i)+
        t*mult3 (a+v) u v*exp (v*w i)=0 := by
      apply (mul_eq_zero.mp (show H*exp (a*w i)*(_)=0 from ?_)).resolve_left scale.ne'
      unfold mult3;linear_combination -h0
    rw [show -u*w i= -(u*w i) by ring,exp_neg,show (v-u)*w i=v*w i-u*w i by ring,exp_sub]
    field_simp
    ring_nf at h1 ⊢
    linear_combination h1
  refine ⟨w 0,w 1,(hw (by decide : (0 : Fin 2) < 1)).ne,?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact atIndex 0
  · exact atIndex 1

theorem six_to_four {u v a p q r t k H : ℝ} (hu : 0 < u) (hva : u < a)
    (five : SparseProductRoots.HasZeros 5 (SparseProductRoots.expSumValue (es u v a) (cs p q r t k H))) :
    ∃ x y z : ℝ, x < y ∧ y < z ∧ ∀ w ∈ ({x,y,z} : Set ℝ),
      band (a*p/(a-u)) ((a-v)*q/(a-u)) k u v w +
      (H*u/(a-u))*exp (a*w)* band 0 (v*t/u) k u v w = 0 := by
  obtain ⟨w,hw,zero⟩ := SparseProductRoots.remove_exponent (n:=4) (es u v a) (cs p q r t k H) a five
  have atIndex (i : Fin 4) : band (a*p/(a-u)) ((a-v)*q/(a-u)) k u v (w i)+
       (H*u/(a-u))*exp (a*w i)*band 0 (v*t/u) k u v (w i)=0 := by
    have h := zero i
    simp [SparseProductRoots.expSumValue,es,cs,Fin.sum_univ_succ] at h
    rw [show (a+u)*w i=a*w i+u*w i by ring,exp_add,
      show (a+v)*w i=a*w i+v*w i by ring,exp_add] at h
    unfold band
    field_simp [sub_ne_zero.mpr hva.ne']
    ring_nf at h ⊢
    linear_combination -h
  refine ⟨w 0,w 1,w 2,hw (by decide),hw (by decide),?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl
  · exact atIndex 0
  · exact atIndex 1
  · exact atIndex 2
#print axioms six_to_two
#print axioms six_to_four

noncomputable def lower (d u v : ℝ) := (d/(d+u))*(1+u/(d+v))
noncomputable def low3 (a u v : ℝ) := lower a u v * lower (a-u) u v * lower (a-v) u v

theorem product_minor {u v a : ℝ} (hu : 0 < u) (huv : u < v) (hva : v < a) :
    low3 a u v ≤ (mult3 a u v / mult3 (a+u) u v)*
      (mult3 (a+v) u v / mult3 (a+u) u v)^(u/(v-u)) := by
  have aa : 0 < a := (hu.trans huv).trans hva
  have au := sub_pos.mpr (huv.trans hva)
  have av := sub_pos.mpr hva
  have vp := hu.trans huv
  let b := fun (d : ℝ) => (d+v)/(d+u)
  let w := u/(v-u)
  have bp {d : ℝ} (hd : 0 < d) : 0 < b d := div_pos (add_pos hd vp) (add_pos hd hu)
  have lp {d : ℝ} (hd : 0 < d) : 0 < lower d u v := by unfold lower;positivity
  have h {d : ℝ} (hd : 0 < d) : lower d u v ≤ (d/(d+u))*((b d)^w) :=
    single_factor hd hu huv
  have hprod := mul_le_mul_of_nonneg (mul_le_mul_of_nonneg (h aa) (h au) (lp aa).le ((lp au).le.trans (h au)))
    (h av) (mul_pos (lp aa) (lp au)).le ((lp av).le.trans (h av))
  have ratio : (mult3 (a+v) u v/mult3 (a+u) u v) = b a * b (a-u) * b (a-v) := by
    dsimp [mult3,b]
    rw [show a+u-u=a by ring,show a+v-v=a by ring,show a-u+u=a by ring,
        show a-v+v=a by ring,show a-u+v=a+v-u by ring,show a-v+u=a+u-v by ring]
    field_simp
  have first : mult3 a u v/mult3 (a+u) u v =
      (a/(a+u))*((a-u)/(a-u+u))*((a-v)/(a-v+u)) := by
    dsimp [mult3]
    rw [show a+u-u=a by ring,show a-u+u=a by ring,show a-v+u=a+u-v by ring]
    field_simp
  unfold low3
  apply hprod.trans
  rw [first,ratio,Real.mul_rpow (mul_pos (bp aa) (bp au)).le (bp av).le,
        Real.mul_rpow (bp aa).le (bp au).le]
  dsimp [w]
  exact le_of_eq (by ring)

theorem exclude_five {u v a p q r t k H : ℝ} (hu : 0 < u) (huv : u < v)
    (hva : v < a) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (hH : 0 < H)
    (window : 0 ≤ (a-u)-(1-u/v)*a*(p/r)/low3 a u v-(u/v)*(a-v)*(q/t)) :
    ¬ SparseProductRoots.HasZeros 5 (SparseProductRoots.expSumValue (es u v a) (cs p q r t k H)) := by
  intro five
  have vp := hu.trans huv
  have ap := vp.trans hva
  have au := sub_pos.mpr (huv.trans hva)
  have av := sub_pos.mpr hva
  have zpos := div_pos hu vp
  have zlt := (div_lt_one vp).mpr huv
  have zrel : (u/v)*v=u := by field_simp
  have low_pos {d : ℝ} (hd : 0 < d) : 0 < lower d u v := by unfold lower;positivity
  have Lpos : 0 < low3 a u v := mul_pos (mul_pos (low_pos ap) (low_pos au)) (low_pos av)
  have mhigh {e : ℝ} (he : v < e) : 0 < mult3 e u v := by
    unfold mult3
    exact mul_pos (mul_pos (vp.trans he) (sub_pos.mpr (huv.trans he))) (sub_pos.mpr he)
  have ao := mhigh hva
  have am := mhigh (e:=a+u) (by linarith)
  have ab := mhigh (e:=a+v) (by linarith)
  obtain ⟨x,y,hxy,hroot⟩ := six_to_two hu huv hva hH five
  have rho := product_minor hu huv hva
  have zz : (u/v)/(1-u/v)=u/(v-u) := by field_simp
  rw [←zz] at rho
  have hk := two_to_coef zpos zlt zrel vp hr ht (div_pos ao am) (div_pos ab am) Lpos rho hxy
    (hroot x (by simp)) (hroot y (by simp))
  obtain ⟨qs,hs⟩ := threshold zpos zlt ap au hp hr ht Lpos window hk
  have eqT : t/(u/v)=v*t/u := by field_simp
  rw [eqT] at qs hs
  have posT : 0 < v*t/u := by positivity
  apply no_three hu huv (div_pos (mul_pos ap hp) au) (sub_pos.mp qs) posT hs
    (div_pos (mul_pos hH hu) au) ap
  exact six_to_four hu (huv.trans hva) five
#print axioms exclude_five

end EightRootAudit


namespace GapAudit
open Real Set SparseProductRoots
open EightRootAudit

def rectE (w d : ℝ) : Fin 4 → ℝ := ![0,w,d,d+w]
def rectC (A B C D : ℝ) : Fin 4 → ℝ := ![A,-B,C,-D]

theorem edge_log {w d A B C D : ℝ} (hw : 0 < w) (hwd : w < d)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (roots : HasZeros 3 (expSumValue (rectE w d) (rectC A B C D))) :
    (1-w/d)*log (((d+w)/(d-w))*A)+(w/d)*log C < log B := by
  have hd := hw.trans hwd
  have hu := div_pos hw hd
  have hu' := (div_lt_one hd).mpr hwd
  have hθ : 0 < 1-w/d := by linarith
  have hp : 0 < (d+w)/d*A := mul_pos (div_pos (add_pos hd hw) hd) hA
  have hq : 0 < (w/d)*C := mul_pos hu hC
  obtain ⟨x,inc,z⟩ := remove_exponent (n:=2) _ _ (d+w) roots
  have eqn (i : Fin 2) : ((d+w)/d*A)*exp (-w*x i)+((w/d)*C)*exp ((d-w)*x i)=B := by
    have h := z i
    simp [expSumValue,rectE,rectC,Fin.sum_univ_succ] at h
    rw [show -w*x i= -(w*x i) by ring, exp_neg,show (d-w)*x i=d*x i-w*x i by ring,exp_sub]
    field_simp
    ring_nf at h ⊢
    linear_combination -h
  have key := twice_crossing hu hu' (show w/d*d=w by field_simp) hd hp hq
    (inc (by decide : (0:Fin 2)<1)).ne (eqn 0) (eqn 1)
  have e1 : ((d+w)/d*A)/(1-w/d)=(d+w)/(d-w)*A := by field_simp
  have e2 : (w/d*C)/(w/d)=C := by field_simp
  rw [e1,e2] at key
  exact (Real.lt_log_iff_exp_lt hB).mpr key

theorem reversed {w d A B C D : ℝ}
    (roots : HasZeros 3 (expSumValue (rectE w d) (rectC A B C D))) :
    HasZeros 3 (expSumValue (rectE w d) (rectC D C B A)) := by
  obtain ⟨x,inc,hs⟩ := roots
  refine ⟨fun i => -x (Fin.rev i),?_,?_⟩
  · intro i j h; exact neg_lt_neg (inc (Fin.rev_lt_rev.mpr h))
  · intro i
    have z := hs (Fin.rev i)
    let t := x (Fin.rev i)
    change expSumValue _ _ t=0 at z
    change expSumValue _ _ (-t)=0
    simp [expSumValue,rectE,rectC,Fin.sum_univ_succ] at z ⊢
    simp only [exp_neg,add_mul,exp_add] at z ⊢
    field_simp
    ring_nf at z ⊢
    linear_combination -z

theorem rectangle {w d A B C D : ℝ} (hw : 0 < w) (hwd : w < d)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (roots : HasZeros 3 (expSumValue (rectE w d) (rectC A B C D))) :
    (d+w)^2*A*D < (d-w)^2*B*C := by
  let R := (d+w)/(d-w)
  have hsum := add_pos (hw.trans hwd) hw
  have hdif := sub_pos.mpr hwd
  have hR : 0 < R := div_pos hsum hdif
  have fl := edge_log hw hwd hA hB hC roots
  have gl := edge_log hw hwd hD hC hB (reversed roots)
  change (1-w/d)*log (R*A)+(w/d)*log C < log B at fl
  change (1-w/d)*log (R*D)+(w/d)*log B < log C at gl
  rw [log_mul hR.ne' hA.ne'] at fl
  rw [log_mul hR.ne' hD.ne'] at gl
  have hgap : 0 < 1-w/d := sub_pos.mpr ((div_lt_one (hw.trans hwd)).mpr hwd)
  have cmp : (1-w/d)*(2*log R+log A+log D-log B-log C) < 0 := by
    linear_combination fl+gl
  have less := neg_of_mul_neg_right cmp hgap.le
  have raw : log (R*R*A*D) < log (B*C) := by
    rw [log_mul (by positivity : R*R*A≠0) hD.ne',log_mul (by positivity : R*R≠0) hA.ne',
      log_mul hR.ne' hR.ne',log_mul hB.ne' hC.ne']
    linarith
  have rr := (log_lt_log_iff (by positivity : 0<R*R*A*D) (mul_pos hB hC)).mp raw
  dsimp [R] at rr
  field_simp at rr
  nlinarith only [rr]
#print axioms rectangle

def tenE (s u v a b : ℝ) : Fin 10 → ℝ :=
    ![0,s,s+u,s+v,s+a,s+(a+u),s+(a+v),s+(a+b),s+(a+b+u),s+(a+b+v)]
def tenC (M h j k : ℝ) : Fin 10 → ℝ :=
    ![1,-M,M*k,-M,M*h,-M*h*k,M*h,-M*h*j,M*h*j*k,-M*h*j]
noncomputable def original (s u v a b M h j k x : ℝ) : ℝ :=
    1-M*exp (s*x)*(1-h*exp (a*x)+h*j*exp ((a+b)*x))*(1-k*exp (u*x)+exp (v*x))
theorem ten_eq (s u v a b M h j k x : ℝ) : original s u v a b M h j k x =
    expSumValue (tenE s u v a b) (tenC M h j k) x := by
  simp [original,expSumValue,tenE,tenC,Fin.sum_univ_succ,add_mul,exp_add]
  ring

def weight (s u v a b e : ℝ) := (s+e)*(a+b-e)*(a+b+u-e)*(a+b+v-e)
theorem weight_pos {s u v a b e : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u < v)
    (hvb : v < b) (he : 0 ≤ e) (he' : e ≤ a+v) : 0  <  weight s u v a b e := by
  unfold weight
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem nine_to_five {s u v a b M h j k : ℝ}
    (hs : 0 < s) (hu : 0 < u) (huv : u < v) (hva : v < a) (hvb : v < b) (hM : 0 < M)
    (nine : HasZeros 9 (original s u v a b M h j k)) :
    let W := weight s u v a b
    HasZeros 5 (expSumValue (EightRootAudit.es u v a)
      (EightRootAudit.cs (W 0/W u) (W v/W u) (W a/W (a+u)) (W (a+v)/W (a+u))
          k (h*W (a+u)/W u))) := by
  let W := weight s u v a b
  change HasZeros 5 (expSumValue _ (EightRootAudit.cs (W 0/W u) (W v/W u) (W a/W (a+u))
    (W (a+v)/W (a+u)) k (h*W (a+u)/W u)))
  have eqn : original s u v a b M h j k = expSumValue (tenE s u v a b) (tenC M h j k) :=
    funext (ten_eq s u v a b M h j k)
  rw [eqn] at nine
  let L := [0,s+(a+b),s+(a+b+u),s+(a+b+v)]
  have cf : (fun i => tenC M h j k i*(L.map (fun l => tenE s u v a b i-l)).prod) =
       ![0,M*W 0,-M*k*W u,M*W v,-M*h*W a,M*h*k*W (a+u),-M*h*W (a+v),0,0,0] := by
    funext i
    fin_cases i  <;> simp [tenE,tenC,L,W,weight] <;> ring_nf <;> simp
  have left := remove_many (n:=5) (tenE s u v a b) (tenC M h j k) L nine
  obtain ⟨x,inc,hx⟩ := left
  have wu : 0  <  W u := weight_pos hs hu huv hvb hu.le (by linarith)
  have wau : 0  <  W (a+u) := weight_pos hs hu huv hvb (by linarith) (by linarith)
  refine ⟨x,inc,?_⟩
  intro i
  have eqz := hx i
  rw [cf] at eqz
  have sc := mul_pos (mul_pos hM wu) (exp_pos (s*x i))
  apply (mul_eq_zero.mp (show M*W u*exp (s*x i)*(_)=0 from ?_)).resolve_left sc.ne'
  conv_rhs => rw [←eqz]
  simp [expSumValue,tenE,EightRootAudit.es,EightRootAudit.cs,Fin.sum_univ_succ,add_mul,exp_add]
  field_simp [wu.ne',wau.ne']
#print axioms nine_to_five
def weightH (s u v a e : ℝ) := (s+a+e)*(a+e)*(a+e-u)*(a+e-v)
theorem weightH_pos {s u v a e : ℝ} (hs : 0<s) (hu : 0<u) (huv : u<v) (hva : v<a)
    (he : 0≤e) : 0 < weightH s u v a e := by
  unfold weightH
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
theorem nine_to_high {s u v a b M h j k : ℝ}
    (hs : 0 < s) (hu : 0 < u) (huv : u < v) (hva : v < a) (hvb : v < b) (hM : 0 < M) (hh : 0 < h)
    (nine : HasZeros 9 (original s u v a b M h j k)) :
    let W := weightH s u v a
    HasZeros 5 (expSumValue (EightRootAudit.es u v b)
      (EightRootAudit.cs (W 0/W u) (W v/W u) (W b/W (b+u)) (W (b+v)/W (b+u))
          k (j*W (b+u)/W u))) := by
  let W := weightH s u v a
  change HasZeros 5 (expSumValue _ (EightRootAudit.cs (W 0/W u) (W v/W u) (W b/W (b+u))
    (W (b+v)/W (b+u)) k (j*W (b+u)/W u)))
  have eqn : original s u v a b M h j k = expSumValue (tenE s u v a b) (tenC M h j k) :=
    funext (ten_eq s u v a b M h j k)
  rw [eqn] at nine
  let L := [0,s,s+u,s+v]
  have cf : (fun i => tenC M h j k i*(L.map (fun l => tenE s u v a b i-l)).prod) =
       ![0,0,0,0,M*h*W 0,-M*h*k*W u,M*h*W v,-M*h*j*W b,M*h*j*k*W (b+u),-M*h*j*W (b+v)] := by
    funext i
    fin_cases i  <;> simp [tenE,tenC,L,W,weightH] <;> ring_nf <;> simp
  have left := remove_many (n:=5) (tenE s u v a b) (tenC M h j k) L nine
  obtain ⟨x,inc,hx⟩ := left
  have wu : 0  <  W u := weightH_pos hs hu huv hva hu.le
  have wau : 0  <  W (b+u) := weightH_pos hs hu huv hva (by linarith)
  refine ⟨x,inc,?_⟩
  intro i
  have eqz := hx i
  rw [cf] at eqz
  have sc := mul_pos (mul_pos (mul_pos hM hh) wu) (exp_pos ((s+a)*x i))
  apply (mul_eq_zero.mp (show M*h*W u*exp ((s+a)*x i)*(_)=0 from ?_)).resolve_left sc.ne'
  conv_rhs => rw [←eqz]
  simp [expSumValue,tenE,EightRootAudit.es,EightRootAudit.cs,Fin.sum_univ_succ,add_mul,exp_add]
  field_simp [wu.ne',wau.ne']
#print axioms nine_to_high

theorem six_inner {u v d p q r t k H : ℝ} (hu : 0 < u) (huv : u < v) (hvd : v < d)
    (hq : 0 < q) (ht : 0 < t) (hk : 0 < k) (hH : 0 < H)
    (five : HasZeros 5 (expSumValue (EightRootAudit.es u v d) (EightRootAudit.cs p q r t k H))) :
    (d+(v-u))^2*(d-u)*(d+v)*t < (d-(v-u))^2*(d-v)*(d+u)*q := by
  have hv := hu.trans huv
  have hd := hv.trans hvd
  have ww := sub_pos.mpr huv
  have gap : v-u < d := by linarith
  let A := k*u*(d-u)
  let B := q*v*(d-v)
  let C := H*k*(d+u)*u
  let D := H*t*(d+v)*v
  have hfour : HasZeros 3 (expSumValue (rectE (v-u) d) (rectC A B C D)) := by
    obtain ⟨x,inc,hs⟩ := remove_many (n:=3) (EightRootAudit.es u v d)
      (EightRootAudit.cs p q r t k H) [0,d] five
    refine ⟨x,inc,?_⟩
    intro i
    have h := hs i
    apply (mul_eq_zero.mp (show exp (u*x i)*(_)=0 from ?_)).resolve_left (exp_pos _).ne'
    rw [←h]
    simp [expSumValue,EightRootAudit.es,EightRootAudit.cs,rectE,rectC,A,B,C,D,
      Fin.sum_univ_succ,add_mul,sub_mul,exp_add,exp_sub]
    field_simp
    ring
  have hA : 0 < A := by dsimp [A]; exact mul_pos (mul_pos hk hu) (sub_pos.mpr (huv.trans hvd))
  have hB : 0 < B := by dsimp [B]; exact mul_pos (mul_pos hq hv) (sub_pos.mpr hvd)
  have hC : 0 < C := by dsimp [C];positivity
  have hD : 0 < D := by dsimp [D];positivity
  have h := rectangle ww gap hA hB hC hD hfour
  have sc : 0 < k*u*H*v := by positivity
  apply lt_of_mul_lt_mul_right _ sc.le
  dsimp [A,B,C,D] at h
  linear_combination h
#print axioms six_inner

theorem six_outer {u v d p q r t k H : ℝ} (hu : 0 < u) (huv : u < v) (hvd : v < d)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ht : 0 < t) (hH : 0 < H)
    (five : HasZeros 5 (expSumValue (EightRootAudit.es u v d) (EightRootAudit.cs p q r t k H))) :
    (d+v)^2*(d+u)*(d+v-u)*p*t < (d-v)^2*(d+u-v)*(d-u)*q*r := by
  have hv := hu.trans huv
  have hd := hv.trans hvd
  have ww := sub_pos.mpr huv
  let A := p*u*(d+u)
  let B := q*(v-u)*(d+u-v)
  let C := H*r*(d-u)*u
  let D := H*t*(d+v-u)*(v-u)
  have hfour : HasZeros 3 (expSumValue (rectE v d) (rectC A B C D)) := by
    obtain ⟨x,inc,hs⟩ := remove_many (n:=3) (EightRootAudit.es u v d)
      (EightRootAudit.cs p q r t k H) [u,d+u] five
    refine ⟨x,inc,?_⟩
    intro i
    have h := hs i
    rw [←h]
    simp [expSumValue,EightRootAudit.es,EightRootAudit.cs,rectE,rectC,A,B,C,D,Fin.sum_univ_succ,add_mul,exp_add]
    ring
  have hA : 0 < A := by dsimp [A];positivity
  have hB : 0 < B := by dsimp [B];exact mul_pos (mul_pos hq ww) (by linarith)
  have hC : 0 < C := by dsimp [C];exact mul_pos (mul_pos (mul_pos hH hr) (by linarith)) hu
  have hD : 0 < D := by dsimp [D];exact mul_pos (mul_pos (mul_pos hH ht) (by linarith)) ww
  have h := rectangle hv hvd hA hB hC hD hfour
  have sc : 0 < u*H*(v-u) := by positivity
  apply lt_of_mul_lt_mul_right _ sc.le
  dsimp [A,B,C,D] at h
  linear_combination h
#print axioms six_outer

def up (u v d j : ℝ) := (d+j)*(d+j-u)*(d+j-v)
def down (u v d j : ℝ) := (d-j)*(d+u-j)*(d+v-j)
def midNum (u v a b j : ℝ) := up u v a j * down u v b j
def topNum (u v a b j : ℝ) := up u v (a+b) j * up u v b j

theorem offset {s x y d A B : ℝ} (hs : 0 ≤ s) (hx : 0<x) (hxy : x<y)
    (hd : 0<d) (hA : 0≤A)
    (h : (s+x)*(s+y+d)*A < (s+y)*(s+x+d)*B) :
    x*(y+d)*A < y*(x+d)*B := by
  have posY := hx.trans hxy
  have py := mul_pos posY (add_pos hx hd)
  have pf : 0 < (s+y)*(s+x+d) := by positivity
  have cmp : x*(y+d)*((s+y)*(s+x+d)) ≤ y*(x+d)*((s+x)*(s+y+d)) := by
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hxy.le)) hs)
      (show 0 ≤ s+x+y+d by positivity)]
  apply lt_of_mul_lt_mul_right _ pf.le
  calc
    x*(y+d)*A*((s+y)*(s+x+d)) = (x*(y+d)*((s+y)*(s+x+d)))*A := by ring
    _ ≤ (y*(x+d)*((s+x)*(s+y+d)))*A := mul_le_mul_of_nonneg_right cmp hA
    _ = ((s+x)*(s+y+d)*A)*(y*(x+d)) := by ring
    _ < ((s+y)*(s+x+d)*B)*(y*(x+d)) := mul_lt_mul_of_pos_right h py
    _ = _ := by ring

theorem tests {s u v a b M h j k : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u < v)
    (hva : v < a) (hvb : v < b) (hM : 0 < M) (hh : 0 < h) (hj : 0 < j) (hk : 0 < k)
    (nine : HasZeros 9 (original s u v a b M h j k)) :
    let W := weight s u v a b
    (up u v a v * down u v a u)*(W u*W (a+v)) <
       (up u v a u * down u v a v)*(W v*W (a+u)) ∧
    (a-u) - (1-u/v)*a*((W 0/W u)/(W a/W (a+u)))/EightRootAudit.low3 a u v -
       (u/v)*(a-v)*((W v/W u)/(W (a+v)/W (a+u))) < 0 ∧
    ((a+u)*midNum u v a b u)*((a+b+v)*topNum u v a b v) <
       ((a+v)*midNum u v a b v)*((a+b+u)*topNum u v a b u) := by
  let W := weight s u v a b
  let V := weightH s u v a
  have hv := hu.trans huv
  have ha := hv.trans hva
  have hb := hv.trans hvb
  have au := sub_pos.mpr (huv.trans hva)
  have bU := sub_pos.mpr (huv.trans hvb)
  have bV := sub_pos.mpr hvb
  have w (e : ℝ) (h0 : 0≤e) (h1 : e≤a+v) : 0 < W e := weight_pos hs hu huv hvb h0 h1
  have whi (e : ℝ) (he : 0≤e) : 0 < V e := weightH_pos hs hu huv hva he
  have w0 := w 0 le_rfl (by linarith)
  have wu := w u hu.le (by linarith)
  have wv := w v hv.le (by linarith)
  have wa := w a ha.le (by linarith)
  have wA := w (a+u) (by positivity) (by linarith)
  have wB := w (a+v) (by positivity) le_rfl
  have five := nine_to_five hs hu huv hva hvb hM nine
  have six := nine_to_high hs hu huv hva hvb hM hh nine
  have inner := six_inner hu huv hva (div_pos wv wu) (div_pos wB wA) hk
    (div_pos (mul_pos hh wA) wu) five
  have vu := whi u hu.le
  have vv := whi v hv.le
  have vA := whi (b+u) (by positivity)
  have vB := whi (b+v) (by positivity)
  have last := six_inner hu huv hvb (div_pos vv vu) (div_pos vB vA) hk
    (div_pos (mul_pos hj vA) vu) six
  change _ ∧ _ ∧ _
  constructor
  · change (up u v a v * down u v a u)*(W u*W (a+v)) < (up u v a u * down u v a v)*(W v*W (a+u))
    have sm : (a+(v-u))^2*(a-u)*(a+v)*(W (a+v)*W u) <
        (a-(v-u))^2*(a-v)*(a+u)*(W v*W (a+u)) := by
      field_simp [wA.ne',wu.ne'] at inner
      linear_combination inner
    unfold up down
    linear_combination (a^2)*sm
  constructor
  · apply lt_of_not_ge
    intro he
    exact EightRootAudit.exclude_five hu huv hva (div_pos w0 wu) (div_pos wa wA)
      (div_pos wB wA) (div_pos (mul_pos hh wA) wu) he five
  · have sm : (b+(v-u))^2*(b-u)*(b+v)*(V (b+v)*V u) <
        (b-(v-u))^2*(b-v)*(b+u)*(V v*V (b+u)) := by
      field_simp [vA.ne',vu.ne'] at last
      linear_combination last
    have m : 0 < midNum u v a b u := by
      unfold midNum up down
      exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
        (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    have n : 0 < topNum u v a b v := by
      unfold topNum up
      exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
        (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    have atS : (s+(a+u))*(s+(a+v)+b)*(midNum u v a b u*topNum u v a b v) <
         (s+(a+v))*(s+(a+u)+b)*(midNum u v a b v*topNum u v a b u) := by
      let U := up u v a u
      let X := up u v a v
      let Y := up u v (a+b) u
      let Z := up u v (a+b) v
      have a0 : V u = (s+(a+u))*U := by dsimp [V,weightH,U,up];ring
      have a1 : V v = (s+(a+v))*X := by dsimp [V,weightH,X,up];ring
      have b0 : V (b+u) = (s+(a+u)+b)*Y := by dsimp [V,weightH,Y,up];ring
      have b1 : V (b+v) = (s+(a+v)+b)*Z := by dsimp [V,weightH,Z,up];ring
      rw [a0,a1,b0,b1] at sm
      unfold midNum topNum
      change (s+(a+u))*(s+(a+v)+b)*(U*down u v b u*(Z*up u v b v)) <
        (s+(a+v))*(s+(a+u)+b)*(X*down u v b v*(Y*up u v b u))
      unfold down up
      linear_combination (b^2)*sm
    have at0 := offset hs.le (x:=a+u) (y:=a+v) (by linarith) (by linarith) hb (mul_pos m n).le atS
    linear_combination at0
#print axioms tests

def factorN (a u v i : ℝ) := (a-i)*(a+v+u-i)
def lowerN (a u v : ℝ) := factorN a u v 0 * factorN a u v u * factorN a u v v
def lowerD (a u v : ℝ) := up u v a u * up u v a v

theorem lower_eq {d u v : ℝ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    lower d u v = d*(d+v+u)/((d+u)*(d+v)) := by
  unfold lower
  field_simp

theorem low3_eq {a u v : ℝ} (hu : 0 < u) (huv : u < v) (hva : v < a) :
    low3 a u v = lowerN a u v / lowerD a u v := by
  have hv := hu.trans huv
  have ha := hv.trans hva
  unfold low3
  rw [lower_eq ha hu hv, lower_eq (sub_pos.mpr (huv.trans hva)) hu hv,
      lower_eq (sub_pos.mpr hva) hu hv]
  simp only [div_mul_div_comm]
  congr 1 <;> simp only [lowerN,factorN,lowerD,up] <;> ring

def testOne (s u v a b : ℝ) :=
  let W := weight s u v a b
  (up u v a v * down u v a u)*(W u*W (a+v)) -
    (up u v a u * down u v a v)*(W v*W (a+u))
def testTwo (s u v a b z : ℝ) :=
  let W := weight s u v a b
  let xd := W u*W (a+v)
  let yd := W u*W a
  (a-u)*lowerN a u v*yd*xd -
    (1-z)*a*(W 0*W (a+u))*lowerD a u v*xd -
    z*(a-v)*(W v*W (a+u))*lowerN a u v*yd
def testThree (u v a b : ℝ) :=
  ((a+u)*midNum u v a b u)*((a+b+v)*topNum u v a b v) -
    ((a+v)*midNum u v a b v)*((a+b+u)*topNum u v a b u)

theorem clear_sign {a u v z xn xd yn yd n d : ℝ}
    (hx : 0 < xd) (hy : 0 < yd) (hn : 0 < n) (_hd : 0 < d)
    (h : (a-u)-(1-z)*a*(yn/yd)/(n/d)-z*(a-v)*(xn/xd) < 0) :
    (a-u)*n*yd*xd-(1-z)*a*yn*d*xd-z*(a-v)*xn*n*yd < 0 := by
  have q := mul_neg_of_neg_of_pos h (mul_pos (mul_pos hn hy) hx)
  convert q using 1 <;> try rfl
  field_simp


theorem testTwo_neg_of_window {s u v a b : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u < v)
    (hva : v < a) (hvb : v < b)
    (h2 : let W := weight s u v a b
          (a-u) - (1-u/v)*a*((W 0/W u)/(W a/W (a+u)))/low3 a u v -
             (u/v)*(a-v)*((W v/W u)/(W (a+v)/W (a+u))) < 0) :
    testTwo s u v a b (u/v) < 0 := by
  let W := weight s u v a b
  have hv := hu.trans huv
  have ha := hv.trans hva
  have w (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ a+v) : 0 < W e := weight_pos hs hu huv hvb h0 h1
  have wu := w u hu.le (by linarith)
  have wa := w a ha.le (by linarith)
  have wb := w (a+v) (by positivity) le_rfl
  have fn (i : ℝ) (hi : i ≤ v) : 0 < factorN a u v i := by
    unfold factorN
    exact mul_pos (by linarith) (by linarith)
  have n := mul_pos (mul_pos (fn 0 hv.le) (fn u huv.le)) (fn v le_rfl)
  have upt (j : ℝ) (h0 : 0 ≤ j) : 0 < up u v a j := by
    unfold up
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have d := mul_pos (upt u hu.le) (upt v hv.le)
  apply clear_sign (mul_pos wu wb) (mul_pos wu wa) n d
  rw [low3_eq hu huv hva] at h2
  have fr (c m e n : ℝ) : (c/m)/(e/n) = (c*n)/(m*e) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simpa only [fr,W,lowerN,lowerD] using h2


theorem reduced_test_two {s u v a b k H : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u < v)
    (hva : v < a) (hvb : v < b) (hH : 0 < H)
    (five : let W := weight s u v a b
       HasZeros 5 (expSumValue (es u v a) (cs (W 0/W u) (W v/W u) (W a/W (a+u)) (W (a+v)/W (a+u)) k H))) :
    testTwo s u v a b (u/v) < 0 := by
  let W := weight s u v a b
  have hv := hu.trans huv
  have ha := hv.trans hva
  have w (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ a+v) : 0 < W e := weight_pos hs hu huv hvb h0 h1
  apply testTwo_neg_of_window hs hu huv hva hvb
  apply lt_of_not_ge
  intro he
  exact exclude_five hu huv hva (div_pos (w 0 le_rfl (by linarith)) (w u hu.le (by linarith)))
    (div_pos (w a ha.le (by linarith)) (w (a+u) (by positivity) (by linarith)))
    (div_pos (w (a+v) (by positivity) le_rfl) (w (a+u) (by positivity) (by linarith)))
    hH he five

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem unit_sign {a b : ℝ} (ha : 12 ≤ a) (hb : a ≤ b) : 0 ≤ testTwo 1 1 2 a b (1/2) := by
  obtain ⟨x,hx,rfl⟩ := le_iff_exists_nonneg_add.mp ha
  obtain ⟨y,hy,rfl⟩ := le_iff_exists_nonneg_add.mp hb
  unfold testTwo weight lowerN factorN lowerD up
  ring_nf
  positivity

theorem spaced_five_excluded {a b k H : ℝ} (ha : 12 ≤ a) (hb : a ≤ b) (hH : 0 < H) :
    let W := weight 1 1 2 a b
    ¬ HasZeros 5 (expSumValue (es 1 2 a) (cs (W 0/W 1) (W 2/W 1) (W a/W (a+1)) (W (a+2)/W (a+1)) k H)) := by
  dsimp only
  intro five
  exact (not_lt_of_ge (unit_sign ha hb)) (reduced_test_two (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hH five)
#print axioms spaced_five_excluded

theorem degree85_window :
    let W := weight 1 1 2 25 57
    (25-1) - (1-1/2)*25*((W 0/W 1)/(W 25/W 26))/low3 25 1 2
       -(1/2)*(25-2)*((W 2/W 1)/(W 27/W 26)) = (5591560:ℝ)/8672587 := by
  norm_num [weight,low3,lower]
#print axioms degree85_window

end GapAudit
