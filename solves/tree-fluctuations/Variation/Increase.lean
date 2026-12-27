import Variation.Probability

/-!
# Extra vertices cannot spoil a match

After a growth step, either a selected branch grew or its complement
did. We derive monotonicity for the event itself, since a bound on its
expected score would not suffice for amplification.
-/

noncomputable section
namespace Variation
open Variation.Tree

theorem Tree.Cut.inside_grown {t x a : Tree} (p : Cut t x a) {z : Tree} (w : z ∈ t.inside) :
    (∃ v ∈ x.grow, Cut z v a) ∨ (∃ b ∈ a.inside, Cut z x b) := by
  induction t generalizing a z with
  | tip => simp [Cut,cuts] at p
  | put d e _ ih =>
    rw [inside_put,List.mem_append] at w
    rcases cut_put.mp p with ⟨rfl,rfl⟩ | ⟨b,g,rfl⟩
    · rcases w with u | u
      · obtain ⟨v,m,rfl⟩ := List.mem_map.mp u
        exact .inl ⟨_,m,front _ _⟩
      obtain ⟨v,m,rfl⟩ := List.mem_map.mp u
      exact .inr ⟨_,m,front _ _⟩
    rcases w with u | u
    · obtain ⟨v,m,rfl⟩ := List.mem_map.mp u
      refine .inr ⟨put v b,?_,g.behind _⟩
      rw [inside_put]
      exact List.mem_append_left _ (List.mem_map_of_mem m)
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp u
    rcases ih g m with ⟨y,h,r⟩ | ⟨c,h,r⟩
    · exact .inl ⟨_,h,r.behind _⟩
    refine .inr ⟨put d c,?_,r.behind _⟩
    exact List.mem_append_right _ (List.mem_map_of_mem h)

theorem Match.grow {t u : Tree} {k : ℕ} (h : Match t u k) {z : Tree}
    (m : z ∈ t.grow) : Match z u k := by
  induction h generalizing z with
  | root => exact .root _ _
  | join p q a b i j =>
    rcases List.mem_cons.mp m with rfl | v
    · exact .join (p.behind _) q a (j List.mem_cons_self)
    rcases p.inside_grown v with ⟨_,e,f⟩ | ⟨_,e,f⟩
    · exact .join f q (i e) b
    exact .join f q a (j (List.mem_cons_of_mem _ e))

def won (z : ℝ) (t u : Tree) : ℝ := if z < R t u then 1 else 0

def success (z : ℝ) (n m : ℕ) := pair n m (won z)

theorem won_bounds (z : ℝ) (t u : Tree) : 0 ≤ won z t u ∧ won z t u ≤ 1 := by
  unfold won
  split <;> norm_num

theorem success_nonneg (z : ℝ) (n m : ℕ) : 0 ≤ success z n m :=
  pair.nonneg fun _ _ _ _ => (won_bounds _ _ _).1

theorem success_le (z : ℝ) {n m : ℕ} (pn : 0 < n) (pm : 0 < m) : success z n m ≤ 1 :=
  (pair.mono fun _ _ _ _ => (won_bounds z _ _).2).trans_eq (pair.const pn pm 1)

theorem success_swap (z : ℝ) (n m : ℕ) : success z n m = success z m n := by
  rw [success,success,pair.swap]
  exact pair.cong fun t u _ _ => by rw [won,won,R_symm]

theorem success_inc {n : ℕ} (h : 0 < n) (m : ℕ) (z : ℝ) :
    success z n m ≤ success z (n+1) m := by
  rw [success,success,pair,pair,mean.step h]
  apply mean.mono
  intro t ht
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm,← ht,← grow_len t,← total.const]
  refine total.mono fun v hv => mean.mono fun u _ => ?_
  have high : R t u ≤ R v u := Nat.cast_le.mpr ((optimal t u).grow hv).le
  unfold won
  split_ifs with a b <;> norm_num
  linarith

theorem success_left {i n : ℕ} (hi : 0 < i) (u : i ≤ n) (m : ℕ) (z : ℝ) :
    success z i m ≤ success z n m := by
  induction u with
  | refl => exact le_rfl
  | step e ih => exact ih.trans (success_inc (hi.trans_le e) m z)

theorem success_mono {s n m : ℕ} (hs : 0 < s) (p : s ≤ n) (q : s ≤ m) (z : ℝ) :
    success z s s ≤ success z n m := by
  apply (success_left hs p s z).trans
  rw [success_swap z n s,success_swap z n m]
  exact success_left hs q n z

end Variation
