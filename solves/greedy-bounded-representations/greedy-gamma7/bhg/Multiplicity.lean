import GreedySearchFormula

namespace BoundedGreedy

/-- Positive weights in reverse order. Unused places in each row are zeroes. -/
abbrev VectorN (k : ℕ) := Fin k → ℕ
def push {k : ℕ} (x : ℕ) (w : VectorN k) : VectorN (k+1) :=
  Fin.cons x w

@[simp] theorem push_zero {k x : ℕ} (w : VectorN k) : push x w 0 = x := by simp [push]
@[simp] theorem push_succ {k x : ℕ} (w : VectorN k) (i : Fin k) : push x w i.succ = w i := by simp [push]

def val {k : ℕ} (w u : VectorN k) : ℕ := ∑ j, u j * w j
def wt {k : ℕ} (u : VectorN k) : ℕ := ∑ j, u j
def last {k : ℕ} (w : VectorN k) : ℕ := Finset.univ.sup w

theorem val_le {k : ℕ} (w u : VectorN k) : val w u ≤ wt u * last w := by
  unfold val wt
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j hj => Nat.mul_le_mul_left _ (Finset.le_sup (f:=w) hj))

/-- At most G representations of each number as an unordered sum of h
terms of the weights including zero. Each multiplicity vector of weight at
most h uniquely determines the missing zero count. -/
def Good {k : ℕ} (G h : ℕ) (w : VectorN k) : Prop :=
  ¬ ∃ a : Fin (G+1) → VectorN k, Function.Injective a ∧
    (∀ r, wt (a r) ≤ h) ∧ (∀ r t, val w (a r) = val w (a t))

def Clash {k G : ℕ} (h : ℕ) (w : VectorN k) (x : ℕ)
    (s : VectorN (G+1)) (a : Fin (G+1) → VectorN k) : Prop :=
  (∀ r t, s r = s t → (∀ i, a r i = a t i) → r=t) ∧
  (∀ r, s r + wt (a r) ≤ h) ∧
  (∀ r t, s r*x+val w (a r) = s t*x+val w (a t))

theorem Clash.bad {k G h x : ℕ} {w : VectorN k}
    {s : VectorN (G+1)} {a : Fin (G+1) → VectorN k}
    (hc : Clash h w x s a) : ¬ Good G h (push x w) := by
  intro H
  apply H
  refine ⟨fun r => push (s r) (a r),?_,?_,?_⟩
  · intro r t he
    apply hc.1 r t
    · simpa using congrFun he 0
    · intro i
      simpa using congrFun he i.succ
  · intro r
    simpa [wt, Fin.sum_univ_succ] using hc.2.1 r
  · intro r t
    simpa [val, Fin.sum_univ_succ] using hc.2.2 r t

/-- Subtract the same number of copies of x from all G+1 rows. -/
theorem normalize {k G h x : ℕ} {w : VectorN k}
    (hb : ¬ Good G h (push x w)) :
    ∃ (s : VectorN (G+1)) (a : Fin (G+1) → VectorN k),
      Clash h w x s a ∧ ∀ r, s r * x ≤ h * last w := by
  classical
  unfold Good at hb
  obtain ⟨A,hinj,hsize,hsums⟩ := not_not.mp hb
  let a (r : Fin (G+1)) (i : Fin k) := A r i.succ
  let b (r : Fin (G+1)) := A r 0
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  have hj' (r) := hj r (Finset.mem_univ _)
  let s (r) := b r - b j
  have hs (r) : b r = s r + b j := (Nat.sub_add_cancel (hj' r)).symm
  have hlen (r) : s r + wt (a r) ≤ h := by
    have H : b r + wt (a r) ≤ h := by
      simpa only [wt, Fin.sum_univ_succ, b, a] using hsize r
    have := hs r
    omega
  have heq (r t) : s r*x + val w (a r) = s t*x + val w (a t) := by
    have H : b r*x + val w (a r) = b t*x + val w (a t) := by
      simpa only [val, Fin.sum_univ_succ, push_zero, push_succ, a, b] using hsums r t
    rw [hs r,hs t,add_mul,add_mul] at H
    omega
  refine ⟨s,a,⟨?_,hlen,heq⟩,?_⟩
  · intro r t hr ht
    apply hinj
    funext i
    cases i using Fin.cases with
    | zero => exact (hs r).trans ((congrArg (·+b j) hr).trans (hs t).symm)
    | succ i => exact ht i
  · intro r
    have H := heq r j
    rw [show s j = 0 by simp [s],zero_mul,zero_add] at H
    have H' := (val_le w (a j)).trans (Nat.mul_le_mul_right _ (show wt (a j) ≤ h by
      have := hlen j
      omega))
    omega

theorem large_valid {k G h : ℕ} {w : VectorN k} (hw : Good G h w) :
    Good G h (push (h*last w+1) w) := by
  by_contra hb
  obtain ⟨s,a,⟨hinj,hsize,hsums⟩,hc⟩ := normalize hb
  have hs (r) : s r = 0 := by
    by_contra! hi
    have H := Nat.mul_le_mul_right (h*last w+1) (Nat.one_le_iff_ne_zero.mpr hi)
    have := hc r
    omega
  simp only [hs,zero_mul,zero_add] at hsize hsums
  exact hw ⟨a,fun r t he => hinj r t ((hs r).trans (hs t).symm) (congrFun he),hsize,hsums⟩

def Allowed {k : ℕ} (G h : ℕ) (w : VectorN k) (x : ℕ) : Prop :=
  last w < x ∧ Good G h (push x w)

noncomputable def next {k : ℕ} (G h : ℕ) (w : VectorN k) : ℕ :=
  sInf {x | Allowed G h w x}

noncomputable def weights (G h : ℕ) : (k : ℕ) → VectorN k
  | 0 => Fin.elim0
  | k+1 => push (next G h (weights G h k)) (weights G h k)

noncomputable def gamma (G h k : ℕ) := last (weights G h k)

@[simp] theorem gamma_zero (G h : ℕ) : gamma G h 0 = 0 := by
  simp [gamma,weights,last]

theorem next_good {k G h : ℕ} (hh : 1 ≤ h) {w : VectorN k} (hw : Good G h w) :
    Allowed G h w (next G h w) ∧ next G h w ≤ h*last w+1 := by
  have hm : last w ≤ h*last w := by simpa using Nat.mul_le_mul_right (last w) hh
  have ha : h*last w+1 ∈ {x | Allowed G h w x} := ⟨by omega,large_valid hw⟩
  exact ⟨Nat.sInf_mem ⟨_,ha⟩,Nat.sInf_le ha⟩

theorem prefix_good {G h : ℕ} (hG : 1 ≤ G) (hh : 1 ≤ h) (k : ℕ) :
    Good G h (weights G h k) := by
  induction k with
  | zero =>
    rintro ⟨a,hi,_⟩
    have H : (0 : Fin (G+1)) = ⟨1,by omega⟩ := hi (Subsingleton.elim _ _)
    have := congrArg Fin.val H
    simp at this
  | succ k ih => exact (next_good hh ih).1.2

theorem gamma_succ {G h : ℕ} (hG : 1 ≤ G) (hh : 1 ≤ h) (k : ℕ) :
    gamma G h (k+1) = next G h (weights G h k) := by
  unfold gamma last
  rw [weights]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [push_succ]
      exact (Finset.le_sup (f:=weights G h k) (Finset.mem_univ i)).trans
        (next_good hh (prefix_good hG hh k)).1.1.le
  · exact (push_zero _).symm.le.trans (Finset.le_sup (f:=push _ _) (Finset.mem_univ 0))

theorem gamma_valid {G h : ℕ} (hG : 1 ≤ G) (hh : 1 ≤ h) (k : ℕ) :
    Allowed G h (weights G h k) (gamma G h (k+1)) := by
  rw [gamma_succ hG hh]
  exact (next_good hh (prefix_good hG hh k)).1

theorem gamma_min {G h k x : ℕ} (hG : 1 ≤ G) (hh : 1 ≤ h)
    (ha : Allowed G h (weights G h k) x) : gamma G h (k+1) ≤ x := by
  rw [gamma_succ hG hh]
  exact Nat.sInf_le (s:={x | Allowed G h (weights G h k) x}) ha

theorem prefix_entry {G h : ℕ} (hG : 1 ≤ G) (hh : 1 ≤ h) (k : ℕ) (i : Fin k) :
    weights G h k i = gamma G h (k-i.val) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [weights]
    cases i using Fin.cases with
    | zero => simp [gamma_succ hG hh]
    | succ j => simp [ih]

theorem gamma_upper {G h : ℕ} (hG : 1 ≤ G) (hh : 1 ≤ h) (k : ℕ) :
    gamma G h (k+1) ≤ (h+1)^k := by
  have step (i : ℕ) : gamma G h (i+1) ≤ h * gamma G h i + 1 := by
    rw [gamma_succ hG hh]
    exact (next_good hh (prefix_good hG hh i)).2
  induction k with
  | zero => simpa using step 0
  | succ k ih =>
    calc
      _ ≤ h*gamma G h (k+1)+1 := step (k+1)
      _ ≤ h*(h+1)^k+(h+1)^k := Nat.add_le_add (Nat.mul_le_mul_left h ih) (Nat.one_le_pow _ _ (by omega))
      _ = _ := by ring

end BoundedGreedy
#print axioms BoundedGreedy.gamma_upper
