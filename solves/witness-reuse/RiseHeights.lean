import Cut
namespace Valley
open Finset WitnessDescent

def heights (u : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | t+1 => if u (t+1) = u t+1 then u t :: heights u t else heights u t

def weight (u : ℕ → ℤ) (y : ℤ) (i : ℕ) : ℤ :=
  if u (i+1) = u i+1 then 2*(u i-y)+3 else 0

def quad (r h : ℤ) := (h-r)*(h-r+1)

variable {u : ℕ → ℤ} {s t N : ℕ} {y c : ℤ}

/-- Up-step counterpart to the down-step identity. -/
lemma rise_sum (h : UnitWalk u N) (ht : t ≤ N) (w : Witness u s t) :
    ∑ i ∈ Ico s t, weight u (u t) i = 0 := by
  have eq : 2 * (∑ i ∈ Ico s t, weight u (u t) i) =
      2 * (∑ i ∈ Ico s t, (u i-u s)) + (quad (u s) (u t) - quad (u s) (u s)) := by
    rw [← sum_Ico_sub (fun i => quad (u s) (u i)) w.1.le,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    unfold weight quad
    rcases h i ((mem_Ico.mp hi).2.trans_le ht) with a|a
    · rw [if_pos a,a,w.2.1]; ring
    · rw [if_neg (by omega),a]; ring
  rw [w.2.2,w.2.1] at eq
  simp [quad] at eq
  rw [← w.2.1] at eq
  omega

lemma valid (h : UnitWalk u N) (ht : t ≤ N) (le : y ≤ u t) :
    allowed y (heights u t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [heights]
    split
    · simp only [allowed,decide_eq_true_eq];omega
    · have := h t (by omega)
      exact ih (by omega) (by omega)

lemma scan_complete (h : UnitWalk u N) (st : s ≤ t) (ht : t ≤ N) (hy : y = u s + 1)
    (hc : c + ∑ i ∈ Ico s t, weight u y i = 0) :
    scan y c (heights u t) = true ∨
      (u t ≤ u s ∧ allowed (y-1) (heights u t) = true ∧ c=0) := by
  induction t generalizing c with
  | zero =>
    have : s = 0 := by omega
    subst s
    exact .inr ⟨le_rfl,rfl,by simpa using hc⟩
  | succ t ih =>
    by_cases e : s = t+1
    · subst s
      exact .inr ⟨le_rfl,valid h ht (by omega),by simpa using hc⟩
    have lt : s ≤ t := by omega
    rw [sum_Ico_succ_top lt] at hc
    have step := h t (by omega)
    rw [heights]
    split
    · rename_i up
      rw [weight,if_pos up] at hc
      have prev := ih (c:=c+(2*(u t-y)+3)) lt (by omega) (by omega)
      left
      rw [scan,Bool.or_eq_true]
      rcases prev with a|⟨small,ok,z⟩
      · exact .inr a
      · left
        simp [z,show u t < y by omega,ok]
    · rename_i dn
      rw [weight,if_neg dn,add_zero] at hc
      exact (ih lt (by omega) hc).imp_right (fun a => ⟨by omega,a.2⟩)

theorem realizes (h : UnitWalk u N) (ht : t < N) (r : Rise u t) :
    hit (u t) (heights u t) = true := by
  obtain ⟨_,s,w⟩ := r
  have eq := rise_sum h ht.le w
  have yes := scan_complete h w.1.le ht.le w.2.1 (c:=0) (by omega)
  exact yes.resolve_right (fun no => by have := w.2.1;omega)

end Valley
#print axioms Valley.realizes
