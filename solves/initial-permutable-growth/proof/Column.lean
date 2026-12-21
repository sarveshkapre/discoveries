import Vertical
namespace InitialPermutable.Swap
noncomputable section
open scoped Classical
variable {h k : ℕ}
abbrev Vec (h : ℕ) := State h → ℕ

def T (h : ℕ) (d : Bit) (v : Vec h) (p : State h) : ℕ :=
  ∑ g : Diagram h 1, if p = left g ∧ (d = 0 → clearFirst g) then v (right g) else 0

theorem Tzero (d : Bit) (v : Vec 0) (p : State 0) : T 0 d v p = v p := by
  let a : Diagram 0 1 := ⟨fun _ _ => 0,by simp [Fits]⟩
  have ha (b : Diagram 0 1) : b = a := grid_ext fun _ _ hr _ => by omega
  rw [T, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
    (fun b _ hn => (hn (ha b)).elim)]
  have he : p = left a := Subsingleton.elim _ _
  have hc : clearFirst a := fun _ => rfl
  rw [if_pos ⟨he,fun _ => hc⟩, show right a = p from Subsingleton.elim _ _]

theorem twoCols (b q d : Bit) (v : Vec h) (p : State h) :
    (∑ g : Diagram h 2, if b = q → clearFirst g then
      (if p = left g ∧ (d = 0 → clearFirst (sliceD 1 1 g)) then v (right g) else 0)
      else 0) = T h (b-q) (T h d v) p := by
  let F (a c : Diagram h 1) := if b = q → clearFirst a then
       (if p = left a ∧ (d = 0 → clearFirst c) then v (right c) else 0) else 0
  refine Eq.trans ?_ ((split_sum F).trans ?_)
  · apply Finset.sum_congr rfl
    intro g _
    unfold F
    simp only [left_slice (k:=1) (l:=1) g,right_slice (k:=1) (l:=1) g,← same_clear]
  · rw [T]
    apply Finset.sum_congr rfl
    intro a _
    unfold F
    by_cases ha : p = left a ∧ (b = q → clearFirst a)
    · rw [if_pos ⟨ha.1,by simpa only [sub_eq_zero] using ha.2⟩, T]
      apply Finset.sum_congr rfl
      intro c _
      simp only [if_pos ha.2,ha.1,true_and,← ite_and]
    · rw [if_neg (by simpa only [sub_eq_zero] using ha)]
      apply Finset.sum_eq_zero
      intro c _
      by_cases hl : p = left a
      · simp [show ¬(b = q → clearFirst a) from fun h => ha ⟨hl,h⟩]
      · simp [hl]

theorem Tstep (d b : Bit) (v : Vec (h+1)) (p : State h) :
    T (h+1) d v (b,p) =
      ∑ q : Bit, if d = 0 → q = 0 then T h (b-q) (T h d (fun u => v (q,u))) p else 0 := by
  let F (x q : Bit) (w : Diagram h 2) :=
    if b = x then
      if d = 0 → q = 0 then
        if p = left w ∧ (d = 0 → clearFirst (sliceD 1 1 w)) then v (q,right w) else 0
      else 0
    else 0
  rw [T]
  refine Eq.trans ?_ ((vertical_sum F).trans ?_)
  · apply Finset.sum_congr rfl
    intro g _
    unfold F
    simp only [below_left,below_right,below_clear,Prod.mk.injEq,← ite_and]
    congr 1
    apply propext
    tauto
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · apply Finset.sum_congr rfl
      intro q _
      unfold F
      by_cases hq : d = 0 → q = 0
      · simp only [if_pos hq, if_true]
        exact twoCols b q d (fun u => v (q,u)) p
      · simp [hq]
    · intro x _ hx
      simp [F,Ne.symm hx]

def total (k : ℕ) (v : Vec h) := ∑ g : Diagram h k, v (right g)

theorem total_step (v : Vec h) (k : ℕ) : total (k+1) v = total k (T h 1 v) := by
  refine Eq.trans ?_ ((split_sum (fun (_ : Diagram h k) (b : Diagram h 1) => v (right b))).trans ?_)
  · exact Finset.sum_congr rfl fun g _ => congrArg v (right_slice g).symm
  · simp [total,T]

end
end InitialPermutable.Swap
