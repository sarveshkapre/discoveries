import Variation

/-!
The two histories at size three give the same undirected path.
At the centre the root has two children, at an end it has one.
These examples also detect an accidental root constraint in the
free statistic or an accidental ordering constraint on the children.
-/

noncomputable section
namespace Variation.Examples
open Variation.Tree Variation.Graph Finset

def two := put tip tip
def star := put tip two
def path := put two tip

theorem histories : trees 3 = [star,path] := rfl

theorem centred_end : R star path = 2 := by
  have bound {k} (h : Match star path k) : k ≤ 2 := by
    cases h with
    | root => omega
    | join p q x y =>
      have a := x.left
      have b := y.right
      simp [Cut,cuts,star,path,two] at p q
      obtain ⟨rfl,rfl⟩ := p
      obtain ⟨rfl,rfl⟩ := q
      simp at a b
      omega
  have atLeast : Match star path 2 :=
    .join (front tip two) (front two tip) (.root _ _) (.root _ _)
  unfold R
  exact_mod_cast le_antisymm (bound (optimal _ _)) atLeast.le

theorem swapped_children : R (put tip path) (put two two) = 4 := by
  have m : Match two two 2 :=
    .join (front _ _) (front _ _) (.root _ _) (.root _ _)
  have chain : Match path path 3 := .join (front _ _) (front _ _) m (.root _ _)
  have w : Match (put tip path) (put two two) 4 :=
    .join (front tip path) ((front tip tip).behind two) (.root _ _) chain
  have z : optimum (put tip path) (put two two) ≤ 4 := (optimal _ _).left
  unfold R
  exact_mod_cast le_antisymm z w.le

def small : Vertices := {[1]} ∪ {[]}
def whole : Vertices := {[0]} ∪ small

theorem one_edge : Draw words two small [] := by
  refine Draw.join (.root [1]) (.root []) ⟨by simp,by simp,by simp,⟨1,.inl rfl⟩,?_⟩
  intro a b ha hb _
  exact ⟨mem_singleton.mp ha,mem_singleton.mp hb⟩

theorem cross : Bridge words {[0]} small [0] [] := by
  refine ⟨by simp,by simp [small],by simp [small],⟨0,.inl rfl⟩,?_⟩
  intro a b ha hb e
  obtain rfl := mem_singleton.mp ha
  simp [small] at hb
  rcases hb with rfl | rfl
  · obtain ⟨_,h|h⟩ := e <;> simp at h
  exact ⟨rfl,rfl⟩

theorem free_three : Graph.size star path = 3 := by
  have c : Draw words star whole [] := .join (.root [0]) one_edge cross
  have e : Draw words path whole [0] := by
    rw [whole,union_comm]
    exact .join one_edge (.root [0]) cross.flip
  have witness : Shared star path 3 :=
    ⟨_,_,_,_,_,_,c,e,Subset.rfl,Subset.rfl,c.linked.connected ⟨_,c.mem⟩,c.order⟩
  have top : largest star path ≤ 3 := (found star path).order
  unfold Graph.size
  exact_mod_cast le_antisymm top witness.le

open Filter
open scoped Topology

/-- The intermediate rate need not be an integer. -/
example : Tendsto
    (fun n : ℕ => Real.log (realMoment Graph.size (1/2) n) / Real.log n)
    atTop (𝓝 (γ/2)) := by
  rw [div_eq_mul_one_div γ]
  exact (free_moments (by norm_num : (0:ℝ)<1/2)).2

/-- Fix the centre at either root, then allow arbitrary connected copies. -/
example {ε : ℝ} (e : 0 < ε) :
    Tendsto (fun n : ℕ => chance n (fun t u =>
      (n:ℝ)^(γ-ε) < R t u ∧ Graph.size t u < (n:ℝ)^(γ+ε))) atTop (𝓝 1) :=
  interval_likely (by linarith) (by linarith)

/-- In at least 99 percent of the geometric intervals, the same
probability lower bound works for ten times the free mean. -/
example : ∃ (H B : ℕ) (δ : ℝ), 0 < H ∧ 2 ≤ B ∧ 0 < δ ∧
    Covers (1/100) (OnBlock H B (fun n =>
      δ ≤ chance n (fun t u => 10 * pair n n Graph.size < R t u))) :=
  typical_blocks (by norm_num) (by norm_num)

/-- The free-to-rooted ratio has log moment exponent zero even
when raised to a nonintegral power. No independence of the scores. -/
example (a : ℝ) : Tendsto (fun n : ℕ => Real.log (mixed (-a) a n) / Real.log n)
    atTop (𝓝 0) := by
  simpa using mixed_moments (-a) a

/-- Both reciprocal first powers on the same pair of trees. -/
example : Tendsto (fun n : ℕ => Real.log (mixed (-1) (-1) n) / Real.log n)
    atTop (𝓝 (-2 * γ)) := by
  convert mixed_moments (-1) (-1) using 2
  ring

/-- An inverse cubic error budget for a fixed window. -/
example {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 - chance n (window (γ-ε) (γ+ε) n) ≤ (n:ℝ)^(-(3:ℝ)) :=
  rapid_window (by linarith) (by linarith) 3

end Variation.Examples
