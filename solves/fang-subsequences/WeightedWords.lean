import BinaryBoundaries
import Mathlib

/-! Bound the mass of a fixed concatenation by first conditioning on
all block labels. Only one vector of outputs can occur for each label
vector, even though many vectors of choices can give those outputs. -/
namespace BinaryMode
open Finset

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  (out : ι → Word) (mark : ι → β)

def joint (w : ι → ℚ) (n : Nat) (v : Word) :=
  ∑ f : Fin n → ι, if joined out f = v then ∏ i, w (f i) else 0

def portion (w : ι → ℚ) (b : β) (x : Word) (i : ι) :=
  if mark i = b ∧ out i = x then w i else 0

theorem transfer
    (same : ∀ i j, mark i = mark j →
      out i = out j ∨ (Marked (out i) ∧ Marked (out j)))
    (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (cap : β → ℚ) (hc : ∀ b, 0 ≤ cap b)
    (bound : ∀ b x, (∑ i, portion out mark w b x i) ≤ cap b)
    (n : Nat) (v : Word) :
    joint out w n v ≤ (∑ b, cap b) ^ n := by
  classical
  let label (f : Fin n → ι) (j : Fin n) := mark (f j)
  have hn (b x i) : 0 ≤ portion out mark w b x i := by
    unfold portion
    split
    · apply hw
    · rfl
  have pow : (∑ b, cap b) ^ n = ∑ z : Fin n → β, ∏ j, cap (z j) := by
    simpa using Fintype.prod_sum (ι := Fin n) (κ := fun _ => β) (fun _ b => cap b)
  unfold joint
  rw [← Finset.sum_fiberwise univ label, pow]
  refine Finset.sum_le_sum ?_
  intro z _
  by_cases reach : ∃ f, label f = z ∧ joined out f = v
  · obtain ⟨f, hf, fv⟩ := reach
    let p (j : Fin n) (i : ι) := portion out mark w (z j) (out (f j)) i
    have np (j i) : 0 ≤ p j i := hn _ _ _
    calc
      _ ≤ ∑ g ∈ univ.filter (fun g => label g = z), ∏ j, p j (g j) := by
        apply Finset.sum_le_sum
        intro g hg
        have h := (Finset.mem_filter.mp hg).2
        split
        next eq =>
          have he : ∀ j, mark (g j) = mark (f j) := fun j =>
            congrFun (h.trans hf.symm) j
          have sameout := (decode out mark same g f he).2 (eq.trans fv.symm)
          apply le_of_eq
          apply Finset.prod_congr rfl
          intro j _
          have mj : mark (g j) = z j := congrFun h j
          simp [p, portion, mj, sameout j]
        next => exact Finset.prod_nonneg fun j _ => np _ _
      _ ≤ ∑ g : Fin n → ι, ∏ j, p j (g j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun g _ _ => Finset.prod_nonneg fun j _ => np _ _
      _ = ∏ j, ∑ i, p j i :=
        (Fintype.prod_sum (κ := fun _ => ι) p).symm
      _ ≤ ∏ j, cap (z j) :=
        Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun i _ => np j i)
          (fun j _ => bound (z j) (out (f j)))
  · have hz : ∀ f, label f = z → joined out f ≠ v := by
      intro f h e
      exact reach ⟨f, h, e⟩
    refine le_trans (b := 0) ?_ (Finset.prod_nonneg fun j _ => hc _)
    exact le_of_eq (Finset.sum_eq_zero fun f h =>
      ite_eq_right (hz f (Finset.mem_filter.mp h).2))

theorem tilt (w : ι → ℚ) (t : ℚ) (n : Nat) (v : Word) :
    joint out (fun i => w i * t ^ (out i).length) n v = joint out w n v * t ^ v.length := by
  unfold joint
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro f _
  by_cases h : joined out f = v
  · have ll : v.length = ∑ j, (out (f j)).length := by
      rw [← h, joined, List.length_flatten, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [ite_eq_left h, ite_eq_left h, Finset.prod_mul_distrib, ll, Finset.prod_pow_eq_pow_sum]
  · simp [h]

#print axioms BinaryMode.transfer
#print axioms BinaryMode.tilt
end BinaryMode
