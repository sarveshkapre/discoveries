import LinearExcess

/-! The only numerical hypotheses here concern one finite block. -/
namespace BinaryMode
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (out : ι → Word) (w : ι → ℚ) (regular : ι → Bool)

def repeated (x : Word) (n : Nat) : Word :=
  (List.ofFn (fun _ : Fin n => x)).flatten

omit [DecidableEq ι] in
theorem lower (hw : ∀ i, 0 ≤ w i) (x : Word)
    (h : M ≤ ∑ i, if out i = x then w i else 0)
    (n : Nat) : M ^ n ≤ joint out w n (repeated x n) := by
  let r (i : ι) := if out i = x then w i else 0
  calc
    _ ≤ (∑ i, r i) ^ n := pow_le_pow_left₀ (by norm_num [M]) h n
    _ = ∑ f : Fin n → ι, ∏ j, r (f j) := by
      simpa using Fintype.prod_sum (ι := Fin n) (κ := fun _ => ι) (fun _ i => r i)
    _ ≤ _ := by
      unfold joint
      apply Finset.sum_le_sum
      intro f _
      by_cases ok : ∀ j, out (f j) = x
      · have le : out ∘ f = fun _ => x := funext ok
        have hv : joined out f = repeated x n := by rw [joined, le, repeated]
        rw [ite_eq_left hv]
        exact le_of_eq (Finset.prod_congr rfl fun j _ => by simp [r, ok j])
      · push Not at ok
        obtain ⟨j,hj⟩ := ok
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [r, hj])]
        split
        · exact Finset.prod_nonneg fun _ _ => hw _
        · exact le_rfl

def tag (i : ι) : Option ι := if regular i then none else some i
def cost : Option ι → ℚ
  | none => M * q^44
  | some i => if regular i then 0 else w i

theorem from_block
    (hw : ∀ i, 0 ≤ w i)
    (shape : ∀ i, regular i → Marked (out i))
    (regular_bound : ∀ x, (∑ i, if regular i = true ∧ out i = x then
        w i * q ^ (out i).length else 0) ≤ M * q^44)
    (exception_mass : (∑ i, if regular i then 0 else w i) ≤ E)
    (x : Word) (witness : M ≤ ∑ i, if out i = x then w i else 0)
    (n : Nat) (hn : 0 < n) (v : Word)
    (h : joint out w n (repeated x n) ≤ joint out w n v) :
    2199 * n < 50 * v.length := by
  have hq : 0 < q := by norm_num [q]
  refine binary_gap out (tag regular) w ?_ hw (cost w regular) ?_ ?_ ?_
    n hn v (le_trans (lower out w hw x witness n) h)
  · intro i j e
    unfold tag at e
    split at e <;> split at e
    · exact Or.inr ⟨shape i (by assumption), shape j (by assumption)⟩
    · contradiction
    · contradiction
    · exact Or.inl (congrArg out (Option.some.inj e))
  · intro b
    cases b with
    | none => norm_num [cost, M, q]
    | some i =>
      simp only [cost]
      split
      · exact le_rfl
      · exact hw i
  · intro b y
    cases b with
    | none =>
      simpa [portion, tag, cost] using regular_bound y
    | some j =>
      rw [Finset.sum_eq_single j]
      · by_cases hj : regular j = true
        · simp [tag, portion, cost, hj]
        · simp [tag, portion, cost, hj]
          split
          · exact mul_le_of_le_one_right (hw j)
              (pow_le_one₀ hq.le (by norm_num [q]))
          · exact hw j
      · intro i _ hi
        by_cases hri : regular i = true <;> simp [portion, tag, hri, hi]
      · simp
  · rw [Fintype.sum_option]
    simpa only [cost] using add_le_add_right exception_mass (M * q^44)

#print axioms BinaryMode.lower
#print axioms BinaryMode.from_block
end BinaryMode
