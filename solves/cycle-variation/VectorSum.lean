import Injective
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


variable {β : Type} [Fintype β]
variable (v : Word α → β → ℝ)

def g (p : Word α) : β → ℝ := fun i =>
  v p i + v (p.2.2,p.1,p.2.1) i + s * v (p.1,p.2.2,p.2.1) i

def term (p : Quad α) := dot (g v (A p)) (g v (B p))

omit [DecidableEq α] in
lemma expand_one (p : Quad α) :
    term v p =
      dot (v (A p)) (v (B p)) + dot (v (A p)) (v (V p)) + s * dot (v (A p)) (v (T p)) +
      (dot (v (Y p)) (v (B p)) + dot (v (Y p)) (v (V p)) + s * dot (v (Y p)) (v (T p))) +
      s * (dot (v (Z p)) (v (B p)) + dot (v (Z p)) (v (V p)) + s * dot (v (Z p)) (v (T p))) := by
  unfold term dot
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold g A B V T Y Z
  ring

variable [Fintype α]

def ip (a b : Quad α → Word α) := tot fun p => dot (v (a p)) (v (b p))
lemma ip_symm (a b : Quad α → Word α) : ip v a b = ip v b a := by
  unfold ip
  exact congrArg tot (funext (fun _ => dot_symm _ _))

lemma ipAV : ip v A V = ip v A D := by
  rw [ip_symm v A D]
  exact perm4123 (fun p => dot (v (D p)) (v (A p)))

lemma ipAT : ip v A T = ip v A C := by
  rw [ip_symm v A C]
  exact perm1423 (fun p => dot (v (C p)) (v (A p)))

lemma ipYB : ip v Y B = ip v A D := by
  exact perm3124 (fun p => dot (v (A p)) (v (D p)))

lemma ipYV : ip v Y V = ip v C D := by
  exact perm3412 (fun p => dot (v (C p)) (v (D p)))

lemma ipYT : ip v Y T = ip v B D := by
  exact perm3142 (fun p => dot (v (B p)) (v (D p)))

lemma ipZB : ip v Z B = ip v A C := by
  exact perm1324 (fun p => dot (v (A p)) (v (C p)))

lemma ipZV : ip v Z V = ip v B D := by
  rw [ip_symm v B D]
  exact perm4132 (fun p => dot (v (D p)) (v (B p)))

lemma ipZT : ip v Z T = ip v B C := by
  exact perm1342 (fun p => dot (v (B p)) (v (C p)))

theorem expand_tot :
    tot (term v) = ip v A B + ip v C D + 2 * ip v A D +
      s^2 * ip v B C + 2 * s * (ip v A C + ip v B D) := by
  rw [funext (expand_one v)]
  simp only [tot_add,tot_mul]
  change ip v A B + ip v A V + s * ip v A T + (ip v Y B + ip v Y V + s * ip v Y T) +
    s * (ip v Z B + ip v Z V + s * ip v Z T) = _
  rw [ipAV,ipAT,ipYB,ipYV,ipYT,ipZB,ipZV,ipZT]
  ring

lemma path {L : ℝ} (hv : Feasible v L) (a b c : Quad α → Word α)
    (h : ∀ p, Distinct p → Good (a p) ∧ Good (b p) ∧ Good (c p)) :
    ip v a c + ip v c b ≤ L * count α + ip v a b := by
  unfold ip
  rw [← tot_add,← tot_const,← tot_add]
  apply tot_le
  intro p hp
  obtain ⟨ha,hb,hc⟩ := h p hp
  exact hv.path _ _ _ ha hb hc

lemma top {L : ℝ} (hv : Feasible v L) :
    tot (term v) ≤ 2 * L * count α + R * ip v A D := by
  have hab := path v hv A D B (by simp only [A,D,B,Distinct,Good]; tauto)
  have hac := path v hv A D C (by simp only [A,D,C,Distinct,Good]; tauto)
  have hbc := path v hv A C B (by simp only [A,C,B,Distinct,Good]; tauto)
  have hr : R = 3+2*s := by unfold R s; ring
  rw [expand_tot,hr]
  have h0 : 0 ≤ 2*s := by linarith [s_pos]
  have h1 := mul_le_mul_of_nonneg_left hab h0
  have h2 := mul_le_mul_of_nonneg_left hac h0
  have h3 := mul_le_mul_of_nonneg_left (add_le_add hbc hac) (sq_nonneg s)
  linear_combination h1 + h2 + h3 -
    (ip v A B + ip v C D - 2 * L * count α - ip v A D) * s_eq

end SDP

end
end NestedCut.Four
