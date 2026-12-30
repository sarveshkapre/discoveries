module

public import QuetJump
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

/-!
# Polynomial jumps at every fixed depth

Give t weight one and x i weight 2^i. Separate the degree in t from the
total weight to control the number of samples needed by interpolation.
-/

namespace Quet.Fast
open Finset Polynomial

abbrev Inputs := ℕ → ℕ
abbrev Formula := ℕ → Inputs → ℚ

def weight (w : List ℕ) := (w.map (fun j => 2^j : ℕ → ℕ)).sum

def mono (c : ℚ) (p : ℕ) (w : List ℕ) : Formula :=
  fun t x => c * (t:ℚ)^p * (w.map (fun i => (x i:ℚ))).prod

inductive Form (d l u : ℕ) : Formula → Prop where
  | zero : Form d l u (fun _ _ => 0)
  | leaf (c : ℚ) (p : ℕ) (w : List ℕ) (hd : p + weight w ≤ d) (hl : l ≤ p) (hu : p ≤ u) :
      Form d l u (mono c p w)
  | add {f g : Formula} (hf : Form d l u f) (hg : Form d l u g) :
      Form d l u (fun t x => f t x + g t x)

namespace Form
variable {d l u d' l' u' : ℕ} {f g : Formula}

theorem widen (h : Form d l u f) (hd : d ≤ d') (hl : l' ≤ l) (hu : u ≤ u') :
    Form d' l' u' f := by
  induction h with
  | zero => exact zero
  | leaf c p w hp hr hs => exact leaf c p w (by omega) (by omega) (by omega)
  | add _ _ h₁ h₂ => exact add h₁ h₂

theorem mul (hf : Form d l u f) (hg : Form d' l' u' g) :
    Form (d+d') (l+l') (u+u') (fun t x => f t x * g t x) := by
  induction hf with
  | zero => simpa using (zero (d:=d+d') (l:=l+l') (u:=u+u'))
  | add _ _ h₁ h₂ => simpa only [add_mul] using add h₁ h₂
  | leaf c p w hp hl hu =>
    induction hg with
    | zero => simp [zero]
    | add _ _ h₁ h₂ => simpa only [mul_add] using add h₁ h₂
    | leaf e q v hq hr hs =>
      have eq : (fun t x => mono c p w t x * mono e q v t x) =
          mono (c*e) (p+q) (w++v) := by
        funext t x
        simp only [mono,pow_add,List.map_append,List.prod_append]
        ring
      rw [eq]
      refine leaf _ _ _ ?_ (by omega) (by omega)
      have hw : weight (w++v) = weight w + weight v := by simp [weight]
      omega

theorem sum {ι : Type} (s : Finset ι) (F : ι → Formula)
    (h : ∀ i ∈ s, Form d l u (F i)) :
    Form d l u (fun t x => ∑ i ∈ s, F i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add (h i (by simp)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem discrete_integral (h : Form d 0 u f) :
    Form (d+1) 1 (u+1) (fun t x => ∑ i ∈ range t, f i x) := by
  induction h with
  | zero => simp [zero]
  | add _ _ h₁ h₂ => simpa only [sum_add_distrib] using add h₁ h₂
  | leaf c p w hd _ hu =>
    let C := fun i => c * bernoulli i * (p+1).choose i / ((p:ℚ)+1)
    have eq : (fun t x => ∑ i ∈ range t, mono c p w i x) =
        fun t x => ∑ i ∈ range (p+1), mono (C i) (p+1-i) w t x := by
      funext t x
      simp only [mono,← Finset.sum_mul,← Finset.mul_sum,sum_range_pow]
      rw [Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold C
      ring
    rw [eq]
    apply sum _ (fun i => mono (C i) (p+1-i) w)
    intro i hi
    rw [mem_range] at hi
    exact leaf _ _ _ (by omega) (by omega) (by omega)

theorem eval_poly (hf : Form d l u f) (x : Inputs) :
    ∃ p : ℚ[X], p.natDegree ≤ u ∧ ∀ t : ℕ, p.eval (t:ℚ) = f t x := by
  induction hf with
  | zero => exact ⟨0,by simp,by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨p,hp,he⟩ := h₁
    obtain ⟨q,hq,hf⟩ := h₂
    exact ⟨p+q,natDegree_add_le _ _ |>.trans (max_le hp hq),by simp [he,hf]⟩
  | leaf c p w _ _ hu =>
    refine ⟨C (c * (w.map (fun i => (x i:ℚ))).prod) * X^p,?_,?_⟩
    · exact (natDegree_mul_le (p:=C _) (q:=X^p)).trans (by simpa only [natDegree_C,natDegree_X_pow,zero_add])
    intro t
    simp only [eval_mul,eval_C,eval_pow,eval_X,mono]
    ring

theorem coord (i : ℕ) : Form (2^i) 0 0 (fun _ x => (x i:ℚ)) := by
  rw [show (fun (_ : ℕ) (x : Inputs) => (x i:ℚ)) = mono 1 0 [i] by funext; simp [mono]]
  exact (leaf (d:=2^i) (l:=0) (u:=0) 1 0 [i] (by simp [weight]) le_rfl le_rfl)

theorem inProd (y : ℕ → Inputs → Inputs)
    (hy : ∀ i, Form (2*2^i) 0 (2^i) (fun t x => ((y t x i):ℚ))) (w : List ℕ) :
    Form (2*weight w) 0 (weight w)
      (fun t x => (w.map (fun i => (y t x i:ℚ))).prod) := by
  induction w with
  | nil =>
    have hz : mono 1 0 [] = (fun _ _ => 1) := by funext; simp [mono]
    simpa [hz,weight] using (leaf (d:=0) (l:=0) (u:=0) 1 0 [] (by simp [weight]) le_rfl le_rfl)
  | cons i w ih =>
    simpa [weight,mul_add] using mul (hy i) ih

/-- Substitution of the first coordinate for t removes at least one
unit before the remaining weight doubles. -/
theorem substitute {j : ℕ} (h : Form (2^j) 1 u f) (y : ℕ → Inputs → Inputs)
    (hy : ∀ i, Form (2*2^i) 0 (2^i) (fun t x => ((y t x i):ℚ))) :
    Form (2^(j+1)-1) 0 (2^j-1) (fun t x => f (x 0) (y t x)) := by
  induction h with
  | zero => exact zero
  | add _ _ h₁ h₂ => exact add h₁ h₂
  | leaf c p w hd hl _ =>
    have hh : Form p 0 0 (fun _ x => c*(x 0:ℚ)^p) := by
      have hz : mono c 0 (List.replicate p 0) = (fun _ x => c*(x 0:ℚ)^p) := by
        funext; simp [mono,List.map_replicate,List.prod_replicate]
      simpa [hz] using
        (leaf (d:=p) (l:=0) (u:=0) c 0 (List.replicate p 0)
          (by simp [weight,List.map_replicate,List.sum_replicate]) le_rfl le_rfl)
    exact (mul hh (inProd y hy w)).widen (by rw [pow_succ]; omega) (by omega) (by omega)

end Form

theorem jump_weight (k : ℕ) :
    Form (2^k) 1 (2^(k-1)) (fun t x => (jump k t x:ℚ)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have hz : mono 1 1 [] = (fun (t:ℕ) (_:Inputs) => (t:ℚ)) := by funext; simp [mono]
      simpa [jump,hz] using
        (Form.leaf (d:=1) (l:=1) (u:=1) 1 1 [] (by simp [weight]) le_rfl le_rfl)
    | succ j =>
      have hy (i : ℕ) : Form (2*2^i) 0 (2^i) (fun t x => (child j t x i:ℚ)) := by
        by_cases h : i < j
        · have h₁ := (Form.coord (i+1)).widen (d':=2*2^i) (l':=0) (u':=2^i)
            (by rw [pow_succ, mul_comm]) le_rfl (Nat.zero_le _)
          have h₂ := (ih (i+1) (by omega)).widen (d':=2*2^i) (l':=0) (u':=2^i)
            (by rw [pow_succ,mul_comm]) (by omega) (by simp)
          simpa only [child,ite_eq_left h,Nat.cast_add] using h₁.add h₂
        simpa [child,h] using (Form.zero (d:=2*2^i) (l:=0) (u:=2^i))
      have hi := ((ih j (by omega)).substitute (child j) hy).discrete_integral
      rw [Nat.sub_add_cancel (show 1 ≤ 2^(j+1) from Nat.one_le_two_pow),
          Nat.sub_add_cancel (show 1 ≤ 2^j from Nat.one_le_two_pow)] at hi
      simpa only [jump_succ,Nat.add_sub_cancel,Nat.cast_sum] using hi

theorem jump_polynomial (k : ℕ) (x : Inputs) :
    ∃ p : ℚ[X], p.natDegree ≤ 2^(k-1) ∧ ∀ t : ℕ, p.eval (t:ℚ) = (jump k t x:ℚ) :=
  (jump_weight k).eval_poly x

end Quet.Fast
