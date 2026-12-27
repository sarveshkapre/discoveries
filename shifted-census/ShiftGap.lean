module

public import ShiftTree

@[expose] public section

/-! Sparse two-row shapes have the same truncated tree before the first
possible interaction with either of their two long rows. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

variable {c e i j : ℕ}
def ext (a b : ℕ) (u : Word) : Word := u ++ [a,b]

theorem ext_good : Good (ext a b u) ↔ Good u ∧ Small a u ∧ a<b := by
  unfold ext Good
  rw [List.pairwise_append]
  constructor
  · rintro ⟨g,h,l⟩
    exact ⟨g,fun x hx => l x hx a (by simp),by simpa using h⟩
  · rintro ⟨g,s,t⟩
    refine ⟨g,by simp [t],?_⟩
    intro x hx y hy
    simp at hy
    rcases hy with rfl|rfl
    · exact s _ hx
    · exact lt_trans (s _ hx) t

theorem ext_bumps (a b : ℕ) (u : Word) :
    bumps (ext a b u) = (bumps u).map (ext a b) ++ [ext (a+1) b u,ext a (b+1) u] := by
  induction u with
  | nil => rfl
  | cons x t ih =>
    change bumps (x::ext a b t) = _
    rw [bumps,ih, List.map_append,bumps]
    simp only [List.map_cons,List.map_map]
    rfl

theorem ext_kids (gu : Good u) (su : Small m u) (x : m<a) (y : a<b) :
    kids (ext a b u) = (kids u).map (ext a b) ++
      (if a+1<b then [ext (a+1) b u] else []) ++ [ext a (b+1) u] := by
  let l := (0::u)::bumps u
  have filter_eq (r : List Word) (sub : r ⊆ l) :
      ((r.map (ext a b)).filter (fun v => decide (Good v))) =
        (r.filter (fun v => decide (Good v))).map (ext a b) := by
    induction r with
    | nil => rfl
    | cons t r ih =>
      have rest := ih (fun _ hh => sub (.tail _ hh))
      have eq : Good (ext a b t) ↔ Good t := by
        refine ⟨fun z => (ext_good.mp z).1,fun gt => ?_⟩
        have z : t ∈ kids u := mem_kids.mpr ⟨List.mem_cons.mp (sub (by simp)),gt⟩
        exact ext_good.mpr ⟨gt,(small_kid su z).weaken x,y⟩
      by_cases h : Good t
      · simp only [List.map_cons, List.filter_cons,decide_eq_true_eq, if_pos h,
          if_pos (eq.mpr h), rest]
      · simp only [List.map_cons, List.filter_cons,decide_eq_true_eq, if_neg h,
          if_neg (mt eq.mp h), rest]
  have g2 : Good (ext a (b+1) u) := ext_good.mpr ⟨gu,su.weaken x.le,by omega⟩
  have g1 : Good (ext (a+1) b u) ↔ a+1 < b := by
    rw [ext_good]
    simp only [gu,su.weaken (show m≤a+1 by omega),true_and]
  unfold kids
  rw [ext_bumps]
  change ((l.map (ext a b) ++ [ext (a+1) b u,ext a (b+1) u]).filter
    (fun v => decide (Good v))) = _
  rw [List.filter_append, filter_eq _ (by exact fun _ h => h),List.append_assoc]
  dsimp only [l]
  by_cases h : a+1<b
  · simp only [List.filter_cons,decide_eq_true_eq,if_pos g2,if_pos (g1.mpr h),if_pos h]
    rfl
  · simp only [List.filter_cons,decide_eq_true_eq,if_pos g2,if_neg (mt g1.mp h),if_neg h]
    rfl

theorem spaced (n : ℕ) (gu : Good u) (su : Small m u) (x : m+n≤a) (y : a+n<b)
    (z : m+n≤c) (t : c+n<e) : Twin n (ext a b u) (ext c e u) := by
  induction n generalizing u m a b c e with
  | zero => trivial
  | succ n ih =>
    refine ⟨_,List.Perm.refl _,?_⟩
    rw [ext_kids gu su (show m<a by omega) (by omega),
        ext_kids gu su (show m<c by omega) (by omega),
        if_pos (show a+1<b by omega), if_pos (show c+1<e by omega),
        List.append_assoc,List.append_assoc]
    have cond (l : List Word) (s : l ⊆ kids u) :
        List.Forall₂ (Twin n)
          (l.map (ext a b) ++ ([ext (a+1) b u] ++ [ext a (b+1) u]))
          (l.map (ext c e) ++ ([ext (c+1) e u] ++ [ext c (e+1) u])) := by
      induction l with
      | nil =>
        exact .cons (ih gu su (by omega) (by omega) (by omega) (by omega))
          (.cons (ih gu su (by omega) (by omega) (by omega) (by omega)) .nil)
      | cons v l h =>
        have hv : v ∈ kids u := s (.head _)
        exact .cons (ih (mem_kids.mp hv).2 (small_kid su hv) (by omega)
          (by omega) (by omega) (by omega)) (h (fun _ he => s (.tail _ he)))
    exact cond _ (fun _ h => h)

def parent (t : ℕ) : Word := [t+1,2*t+3]
def left (t : ℕ) : Word := [t+1,2*t+4]
def right (t : ℕ) : Word := [t+2,2*t+3]

theorem long_siblings (t : ℕ) :
    Good (parent t) ∧ left t ∈ kids (parent t) ∧ right t ∈ kids (parent t) ∧
    left t ≠ right t ∧ Twin t (left t) (right t) := by
  have g : Good (parent t) := by simp [parent, Above]; omega
  have l : left t ∈ kids (parent t) := by
    apply mem_kids.mpr
    exact ⟨.inr (by simp [bumps,left,parent]),by simp [left,Above]; omega⟩
  have r : right t ∈ kids (parent t) := by
    apply mem_kids.mpr
    exact ⟨.inr (by simp [bumps,right,parent]),by simp [right,Above]; omega⟩
  refine ⟨g,l,r,by simp [left,right],?_⟩
  exact spaced t good_nil (m:=0) small_nil (a:=t+1) (b:=2*t+4) (c:=t+2)
    (e:=2*t+3) (by omega) (by omega) (by omega) (by omega)

end Shift
