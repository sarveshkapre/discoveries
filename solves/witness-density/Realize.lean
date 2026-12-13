import Height
namespace Strip.Build
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {v w p q r : List ℤ} {l h : ℤ} {m : ℕ}

def path (w : Word) (t : ℕ) := (w.take t).sum
theorem at_split (p q : Word) : path (p++q) p.length=p.sum := by simp [path]
lemma dir (p q : Word) (a : ℤ) :
    path (p++(a::q)) (p.length+1) = path (p++(a::q)) p.length + a := by
  rw [at_split,show p.length+1 = (p++[a]).length by simp,
      show p++(a::q) = (p++[a])++q by simp,at_split,List.sum_append]
  simp

theorem legal (ok : Ok w) : Walk (path w) w.length := by
  intro i hi
  let p := w.take i
  let a := w[i]
  let q := w.drop (i+1)
  have eq : w=p++(a::q) := by
    unfold p a q
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have e : p.length=i := by simp [p,hi.le]
  have f := dir p q a
  rw [← eq,e] at f
  have step := ok a (List.getElem_mem hi)
  omega

lemma bound {k : ℕ} (d : Depth k w) : InBand (path w) w.length (- (k:ℤ)-1) (k+3) := by
  intro i _
  have f := d (w.take i) (w.drop i) (List.take_append_drop i w).symm
  unfold path; omega

lemma area_prefix (p q : Word) :
    ∑ i ∈ range p.length, path (p++q) i = A p := by
  induction p using List.reverseRecOn generalizing q with
  | nil => simp [A]
  | append_singleton p a ih =>
    rw [List.length_append,List.length_singleton,sum_range_succ,app,List.append_assoc,
      ih,at_split]
    simp [A]

theorem actual {a : ℤ} (e : a=1) (r : Ready p) (q : Word) :
    Hit (path (p++(a::q))) p.length := by
  refine ⟨by unfold Up;rw [dir,e],?_⟩
  obtain ⟨x,z,eq,v,j⟩ := r
  have lt : x.length < p.length := by
    have nz : z.length ≠ 0 := fun l => by
      rw [List.length_eq_zero_iff.mp l] at v; simp at v
    rw [eq,List.length_append]; omega
  have y : path (p++(a::q)) x.length = x.sum := by rw [eq,List.append_assoc,at_split]
  refine ⟨x.length,lt,?_,?_⟩
  · rw [at_split,y,eq,List.sum_append,v]
  · let u := path (p++(a::q))
    have g : ∑ i ∈ range x.length, u i = A x := by
      unfold u
      rw [eq,List.append_assoc,area_prefix]
    have add : (∑ i ∈ range x.length, u i) + (∑ i ∈ Ico x.length p.length, u i) =
        ∑ i ∈ range p.length, u i := by
      rw [range_eq_Ico,range_eq_Ico, sum_Ico_consecutive _ (Nat.zero_le _) lt.le]
    rw [g,show ∑ i ∈ range p.length, u i = A p from area_prefix _ _] at add
    rw [sum_sub_distrib,sum_const, nsmul_eq_mul, Nat.card_Ico,y,
      show p.length-x.length = z.length by rw [eq,List.length_append];omega]
    change (∑ i ∈ Ico x.length p.length, u i) - _ = _
    have eA : A p = A x + -1 + z.length*x.sum := by rw [eq,app,j]
    linarith

lemma earned (p w : Word) :
    score p w ≤ ((Ico p.length (p++w).length).filter (Hit (path (p++w)))).card := by
  induction w generalizing p with
  | nil => simp [score]
  | cons a w ih =>
    let u := path (p++(a::w))
    have lt : p.length < (p++(a::w)).length := by simp
    have h := ih (p++[a])
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at h
    rw [score,← show (∑ i ∈ Ico p.length (p++(a::w)).length,
      if Hit u i then (1:ℕ) else 0) = ((Ico p.length (p++(a::w)).length).filter (Hit u)).card by
        rw [← sum_filter];simp]
    rw [← sum_Ico_consecutive _ (Nat.le_succ _) lt, Nat.Ico_succ_singleton, sum_singleton]
    refine Nat.add_le_add ?_ ?_
    · split
      · rename_i yes
        rw [if_pos (actual yes.1 yes.2 w)]
      · omega
    · rw [← sum_filter]; simp
      simpa [u] using h

lemma counted (w : Word) : score [] w ≤ W (path w) w.length := by
  simpa [W,← range_eq_Ico] using earned [] w

end
end Strip.Build
#print axioms Strip.Build.actual
#print axioms Strip.Build.counted
