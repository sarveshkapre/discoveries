import Lift

/-! The three classes of relative shifts and their integral constraints. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p q : Point J} {k : ℕ}

def grp (u : Rows J) (j : J) := u 2 j - u 1 j
def pick (u : Rows J) (j : J) (b : Color) := u 1 j - (b + grp u j)
def label (u : Rows J) (j : J) (c : Color) := (u 1 j - c) - grp u j

omit [Fintype J] in
lemma label_pick (u : Rows J) (j : J) (b : Color) : label u j (pick u j b) = b := by
  simp [label,pick]

omit [Fintype J] in
lemma pick_label (u : Rows J) (j : J) (c : Color) : pick u j (label u j c) = c := by
  simp [pick,label]

def tab (u : Rows J) (p : Point J) (t b : Color) : ℚ :=
  ∑ j, if grp u j = t then p j (pick u j b) else 0

def size (u : Rows J) (t : Color) : ℕ := (univ.filter fun j => grp u j = t).card

lemma tab_total (u : Rows J) (hp : Valid p) (t : Color) :
    ∑ b, tab u p t b = (size u t : ℚ) := by
  unfold tab size
  rw [sum_comm, ← sum_boole]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_irrel]
  by_cases h : grp u j = t
  · rw [if_pos h,if_pos h,← hp.mass j]
    exact Fintype.sum_equiv ⟨pick u j,label u j,label_pick u j,pick_label u j⟩ _ _ (fun _ => rfl)
  · simp [h]

lemma tab_first (u : Rows J) (p : Point J) (c : Color) :
    massAt u p 1 c = ∑ t, tab u p t (c-t) := by
  simp only [massAt,stat_test,tab]
  rw [sum_comm]
  simp [pick, query]

lemma tab_second (u : Rows J) (p : Point J) (c : Color) :
    massAt u p 2 c = ∑ t, tab u p t (c+t) := by
  simp only [massAt,stat_test,tab]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_eq _ _ (fun t => p j (pick u j (c+t))),if_pos (mem_univ _)]
  congr 1
  unfold query pick grp
  generalize u 1 j = a
  generalize u 2 j = b
  revert a b c
  decide +kernel

def ExactPair (u : Rows J) (p : Point J) (k : ℕ) :=
  (∀ c, massAt u p 1 c = center k) ∧ (∀ c, massAt u p 2 c = center k)

lemma grid_relation (u : Rows J) (hp : Valid p) (he : ExactPair u p k)
    (s t b : Color) :
    3 * tab u p s b - 3 * tab u p t b = (size u s : ℚ) - size u t := by
  have h1 (c : Color) := (tab_first u p c).symm.trans (he.1 c)
  have h2 (c : Color) := (tab_second u p c).symm.trans (he.2 c)
  have e (s b : Color) : 3 * tab u p s b = (size u s : ℚ) +
      (∑ t, tab u p t b) + 2 * center k - ∑ t, ∑ a, tab u p t a := by
    rw [← tab_total u hp, two_mul, ← h1 (b+s)]
    have eq := (h1 (b+s)).trans (h2 (b-s)).symm
    conv => rhs; lhs; rhs; rhs; rw [eq]
    simp only [Fin.sum_univ_three]
    revert s b
    have iden : ∀ (t b : Color) (M : Color → Color → ℚ),
        3 * M t b = (M t 0 + M t 1 + M t 2) + (M 0 b + M 1 b + M 2 b) +
          (M 0 (b+t-0) + M 1 (b+t-1) + M 2 (b+t-2) +
            (M 0 (b-t+0) + M 1 (b-t+1) + M 2 (b-t+2))) -
          (M 0 0 + M 0 1 + M 0 2 + (M 1 0 + M 1 1 + M 1 2) + (M 2 0 + M 2 1 + M 2 2)) := by
      intro x y M
      fin_cases x <;> fin_cases y <;> ring!
    exact fun x y _ => iden x y (tab u p)
  rw [e s b,e t b]
  ring

def Grid (u : Rows J) (p : Point J) : Prop :=
  ∀ t b, ∃ n : ℤ, 3 * tab u p t b = n

lemma two_free (u : Rows J) (hp : Valid p) (he : ExactPair u p k)
    (bad : ¬ Grid u p) :
    ∃ b c : Color, b ≠ c ∧ (∀ t, ¬ ∃ n : ℤ, tab u p t b = n) ∧
                          (∀ t, ¬ ∃ n : ℤ, tab u p t c = n) := by
  unfold Grid at bad
  obtain ⟨t,ht⟩ := not_forall.mp bad
  obtain ⟨b,hb⟩ := not_forall.mp ht
  have never (a : Color) (h : ¬ ∃ n : ℤ, 3 * tab u p t a = n) (s : Color) :
      ¬ ∃ n : ℤ, tab u p s a = n := by
    rintro ⟨m,hm⟩
    apply h
    refine ⟨3*m + (size u t : ℤ) - size u s,?_⟩
    push_cast
    linarith [grid_relation u hp he t s a]
  have hx : ∃ c : Color, b ≠ c ∧ ¬ ∃ n : ℤ, 3 * tab u p t c = n := by
    by_contra! hn
    have hy (c : Color) : ∃ n : ℤ, (if b = c then 0 else 3 * tab u p t c) = (n : ℚ) := by
      split
      · exact ⟨0,by simp⟩
      · next e => exact hn c e
    choose z hz using hy
    apply hb
    refine ⟨3*(size u t : ℤ) - ∑ c, z c,?_⟩
    have hsum : ∑ c, (if b = c then 0 else 3 * tab u p t c) = ∑ c, (z c : ℚ) :=
      sum_congr rfl (fun c _ => hz c)
    have hsub (c : Color) : (if b = c then 0 else 3 * tab u p t c) =
        3 * tab u p t c - (if b = c then 3 * tab u p t c else 0) := by split <;> ring
    simp only [hsub,sum_sub_distrib,← mul_sum,tab_total u hp,sum_ite_eq,mem_univ,if_true] at hsum
    push_cast
    linarith
  obtain ⟨c,ne,hc⟩ := hx
  exact ⟨b,c,ne,never b hb,never c hc⟩

lemma shared (u : Rows J) (hp : Valid p) (t b : Color)
    (h : ¬ ∃ n : ℤ, tab u p t b = n) :
    ∃ j a, grp u j = t ∧ a ≠ b ∧ p j (pick u j b) ≠ 0 ∧ p j (pick u j a) ≠ 0 := by
  by_contra! he
  apply h
  refine ⟨((univ.filter (fun j => grp u j = t ∧ p j (pick u j b) ≠ 0)).card : ℤ),?_⟩
  unfold tab
  rw [Int.cast_natCast,← sum_boole]
  apply sum_congr rfl
  intro j _
  by_cases g : grp u j = t
  · by_cases e : p j (pick u j b) = 0
    · simp [e]
    have hm := hp.mass j
    rw [sum_eq_single_of_mem (pick u j b) (mem_univ _) (fun c _ ne => by
      have nl : label u j c ≠ b := by
        intro eq
        exact ne ((pick_label u j c).symm.trans (congrArg (pick u j) eq))
      simpa only [pick_label] using he j (label u j c) g nl e)] at hm
    simp [g,hm]
  · simp [g]

#print axioms two_free
end
end Ternary
