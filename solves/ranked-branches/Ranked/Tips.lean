import Ranked.Starts
import Ranked.Routing

/-!
# Where the counted vertices are

All candidate addresses form a deterministic finite set. Different
words of the same length lead to disjoint subtrees. This prevents
multiplicity when the real-valued block count is compared with the
cardinality of an intersection.
-/

noncomputable section
open Finset Real
namespace Ranked

def tips (r : ℕ) : ℕ → Address → Finset Address
  | 0, v => {v}
  | l+1, v => univ.biUnion fun w : Word r => tips r l (v++word w)

def front (r L l : ℕ) : Finset Address :=
  univ.biUnion fun i : Fin L => tips r l [i.val]

theorem tip_path {r l : ℕ} {v u : Address} (h : u ∈ tips r l v) :
    v <+: u ∧ u.length = v.length + r*l := by
  induction l generalizing v with
  | zero =>
    rw [tips, mem_singleton] at h
    simp [h]
  | succ l ih =>
    rw [tips] at h
    obtain ⟨w, _, g⟩ := mem_biUnion.mp h
    obtain ⟨p, e⟩ := ih g
    refine ⟨(List.prefix_append _ _).trans p, ?_⟩
    rw [e, List.length_append, word_len, Nat.mul_succ]
    omega

theorem front_length {r L l : ℕ} {u : Address} (h : u ∈ front r L l) :
    u.length = 1 + r*l := by
  obtain ⟨_, _, g⟩ := mem_biUnion.mp h
  exact (tip_path g).2

theorem separate_tips {ι : Type*} [Fintype ι] {b : ι → Address} (r l : ℕ)
    (same : ∀ i j, (b i).length = (b j).length) (inj : Function.Injective b) :
    (↑(univ : Finset ι) : Set ι).PairwiseDisjoint fun i => tips r l (b i) := by
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have dis := cones_disjoint (same i j) (fun e => h (inj e))
  have e : (0,u) ∈ cone (b i) := (tip_path hu).1
  exact Set.disjoint_left.mp dis e (tip_path hv).1

theorem sibling_tips (r l : ℕ) (v : Address) :
    (↑(univ : Finset (Word r)) : Set (Word r)).PairwiseDisjoint
      fun w => tips r l (v++word w) :=
  separate_tips r l (fun _ _ => by simp [word_len])
    (fun _ _ h => word_inj (List.append_cancel_left h))

theorem initial_tips (r L l : ℕ) :
    (↑(univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint
      fun i => tips r l [i.val] :=
  separate_tips r l (fun _ _ => rfl) (fun _ _ e => Fin.ext (List.cons.inj e).1)

theorem tips_size (r l : ℕ) (v : Address) : ((tips r l v).card : ℝ) = width r ^ l := by
  induction l generalizing v with
  | zero => simp [tips]
  | succ l ih =>
    rw [tips, card_biUnion (sibling_tips _ _ _), Nat.cast_sum]
    simp only [ih, sum_const, nsmul_eq_mul, card_univ, word_count, pow_succ']

theorem front_size (r L l : ℕ) : ((front r L l).card : ℝ) = L * width r ^ l := by
  rw [front, card_biUnion (initial_tips _ _ _), Nat.cast_sum]
  simp only [tips_size, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

variable {Ω : Type*} {Z : Array Ω} {ω : Ω}

theorem keep_cost {r d : ℕ} {w : Word r} {v : Address}
    (h : keep Z d v w ω ≠ 0) (a : Host) : exp (-(d:ℝ)) ≤ mass Z a v (word w) ω := by
  have t : a = 0 ∨ a = 1 := by
    have p : a.val = 0 ∨ a.val = 1 := by have q := a.isLt; omega
    exact p.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
  rcases t with rfl | rfl <;> by_contra! e <;>
    simp [keep, passes, e.not_ge] at h

theorem brood_le {r d l : ℕ} {v : Address} {U : Finset Address}
    {c : ℝ} (hc : 0 < c) (start : ∀ a, c ≤ weight Z a v ω)
    (finish : ∀ u ∈ tips r l v, (∀ a, c * exp (-(d:ℝ)) ^ l ≤ weight Z a u ω) → u ∈ U) :
    brood Z r d l v ω ≤ ((tips r l v ∩ U).card : ℝ) := by
  induction l generalizing v c with
  | zero =>
    have e := finish v (by simp [tips]) (by simpa using start)
    simp [brood, tips, e]
  | succ l ih =>
    rw [brood, tips, biUnion_inter,
      card_biUnion ((sibling_tips _ _ _).mono (fun _ => inter_subset_left)), Nat.cast_sum]
    refine sum_le_sum fun w _ => ?_
    by_cases h : keep Z d v w ω = 0
    · rw [h, zero_mul]
      positivity
    have p (a : Host) : c * exp (-(d:ℝ)) ≤ weight Z a (v++word w) ω := by
      rw [weight, mass_append, List.nil_append]
      exact mul_le_mul (start _) (keep_cost h a) (exp_pos _).le (hc.le.trans (start _))
    refine (mul_le_of_le_one_left (brood_mem _ _ _ _ _ _).1 (keep_mem _ _ _ _ _).2).trans
      (ih (mul_pos hc (exp_pos _)) p ?_)
    intro u hu hx
    apply finish u (mem_biUnion.mpr ⟨w, mem_univ _, hu⟩)
    rw [pow_succ', ← mul_assoc]
    exact hx

theorem attempts_le {r d L l : ℕ} {U : Finset Address} {c : ℝ} (hc : 0 < c)
    (start : ∀ (i : Fin L) a, c ≤ weight Z a [i.val] ω)
    (finish : ∀ u ∈ front r L l, (∀ a, c * exp (-(d:ℝ)) ^ l ≤ weight Z a u ω) → u ∈ U) :
    attempts Z r d L l ω ≤ U.card := by
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card
    (show front r L l ∩ U ⊆ U from inter_subset_right)))
  rw [attempts, front, biUnion_inter,
    card_biUnion ((initial_tips _ _ _).mono (fun _ => inter_subset_left)), Nat.cast_sum]
  refine sum_le_sum fun i _ => brood_le hc (start i) fun u hu => ?_
  exact finish u (mem_biUnion.mpr ⟨i, mem_univ _, hu⟩)

end Ranked
