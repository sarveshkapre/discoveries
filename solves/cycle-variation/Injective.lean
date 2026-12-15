import Feasible
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


def A (p : Quad α) : Word α := (p.1,p.2.1,p.2.2.1)
def B (p : Quad α) : Word α := (p.1,p.2.1,p.2.2.2)
def C (p : Quad α) : Word α := (p.1,p.2.2.1,p.2.2.2)
def D (p : Quad α) : Word α := (p.2.1,p.2.2.1,p.2.2.2)
def Y (p : Quad α) : Word α := (p.2.2.1,p.1,p.2.1)
def Z (p : Quad α) : Word α := (p.1,p.2.2.1,p.2.1)
def V (p : Quad α) : Word α := (p.2.2.2,p.1,p.2.1)
def T (p : Quad α) : Word α := (p.1,p.2.2.2,p.2.1)

variable [Fintype α]

def tot (g : Quad α → ℝ) : ℝ := ∑ p, if Distinct p then g p else 0
def count (α : Type) [DecidableEq α] [Fintype α] := tot (fun _ : Quad α => 1)

lemma tot_add (f g : Quad α → ℝ) : tot (fun p => f p + g p) = tot f + tot g := by
  simp only [tot, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  split <;> simp

lemma tot_mul (r : ℝ) (f : Quad α → ℝ) : tot (fun p => r * f p) = r * tot f := by
  simp [tot, mul_sum,mul_ite]

lemma tot_const (r : ℝ) : tot (fun _ : Quad α => r) = r * count α := by
  simpa only [mul_one,count] using tot_mul r (fun _ : Quad α => 1)

lemma tot_le {f g : Quad α → ℝ} (h : ∀ p, Distinct p → f p ≤ g p) : tot f ≤ tot g := by
  apply sum_le_sum
  intro i _
  split <;> first | exact le_rfl | apply h; assumption

lemma exchange (f : Quad α → Quad α) (hi : Function.Involutive f)
    (hd : ∀ p, Distinct p ↔ Distinct (f p)) (g : Quad α → ℝ) :
    tot (fun p => g (f p)) = tot g := by
  unfold tot
  apply Fintype.sum_equiv (⟨f,f,hi,hi⟩ : Quad α ≃ Quad α)
  intro p
  change (if Distinct p then g (f p) else 0) = if Distinct (f p) then g (f p) else 0
  by_cases hp : Distinct p
  · rw [if_pos hp, if_pos ((hd p).mp hp)]
  · rw [if_neg hp, if_neg (mt (hd p).mpr hp)]

def swapA (p : Quad α) : Quad α := (p.2.1,p.1,p.2.2)
lemma lawA (g : Quad α → ℝ) : tot (fun p => g (swapA p)) = tot g :=
  exchange swapA (fun _ => rfl) (by
    intro p
    simp only [Distinct, Good, swapA]
    grind) g

def swapB (p : Quad α) : Quad α := (p.1,p.2.2.1,p.2.1,p.2.2.2)
lemma lawB (g : Quad α → ℝ) : tot (fun p => g (swapB p)) = tot g :=
  exchange swapB (fun _ => rfl) (by
    intro p
    simp only [Distinct, Good, swapB]
    grind) g

def swapC (p : Quad α) : Quad α := (p.1,p.2.1,p.2.2.2,p.2.2.1)
lemma lawC (g : Quad α → ℝ) : tot (fun p => g (swapC p)) = tot g :=
  exchange swapC (fun _ => rfl) (by
    intro p
    simp only [Distinct, Good, swapC]
    grind) g

lemma perm2341 (g : Quad α → ℝ) : tot (fun p => g (p.2.1,p.2.2.1,p.2.2.2,p.1)) = tot g :=
  (lawA (fun p => (fun p => g (swapC p)) (swapB p))).trans ((lawB (fun p => g (swapC p))).trans ((lawC g)))

lemma perm3412 (g : Quad α → ℝ) : tot (fun p => g (p.2.2.1,p.2.2.2,p.1,p.2.1)) = tot g :=
  (lawB (fun p => (fun p => (fun p => g (swapB p)) (swapC p)) (swapA p))).trans ((lawA (fun p => (fun p => g (swapB p)) (swapC p))).trans ((lawC (fun p => g (swapB p))).trans ((lawB g))))

lemma perm1342 (g : Quad α → ℝ) : tot (fun p => g (p.1,p.2.2.1,p.2.2.2,p.2.1)) = tot g :=
  (lawB (fun p => g (swapC p))).trans ((lawC g))

lemma perm3124 (g : Quad α → ℝ) : tot (fun p => g (p.2.2.1,p.1,p.2.1,p.2.2.2)) = tot g :=
  (lawB (fun p => g (swapA p))).trans ((lawA g))

lemma perm4123 (g : Quad α → ℝ) : tot (fun p => g (p.2.2.2,p.1,p.2.1,p.2.2.1)) = tot g :=
  (lawC (fun p => (fun p => g (swapA p)) (swapB p))).trans ((lawB (fun p => g (swapA p))).trans ((lawA g)))

lemma perm1423 (g : Quad α → ℝ) : tot (fun p => g (p.1,p.2.2.2,p.2.1,p.2.2.1)) = tot g :=
  (lawC (fun p => g (swapB p))).trans ((lawB g))

lemma perm3142 (g : Quad α → ℝ) : tot (fun p => g (p.2.2.1,p.1,p.2.2.2,p.2.1)) = tot g :=
  (lawB (fun p => (fun p => g (swapC p)) (swapA p))).trans ((lawA (fun p => g (swapC p))).trans ((lawC g)))

lemma perm1324 (g : Quad α → ℝ) : tot (fun p => g (p.1,p.2.2.1,p.2.1,p.2.2.2)) = tot g :=
  (lawB g)

lemma perm4132 (g : Quad α → ℝ) : tot (fun p => g (p.2.2.2,p.1,p.2.2.1,p.2.1)) = tot g :=
  (lawC (fun p => (fun p => (fun p => g (swapC p)) (swapA p)) (swapB p))).trans ((lawB (fun p => (fun p => g (swapC p)) (swapA p))).trans ((lawA (fun p => g (swapC p))).trans ((lawC g))))


end SDP

end
end NestedCut.Four
