import Example65
namespace Ternary.Quad.Radii.Walsh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


set_option maxRecDepth 4096

def imbalance (p : Point J) (j : G) := p (some j) 0 - p (some j) 1

lemma identity (p : Point J) (b : ℚ) (h : ∀ j, p (some j) 0 + p (some j) 1 = b)
    (i : ℕ) :
    2 * massAt v p i 0 = 2 * p none (query v i 0 none) + 64*b +
      sgn (pick i).1 * coeff (imbalance p) (pick i).2 := by
  have g (j : G) : 2 * p (some j) (query v i 0 (some j)) = b + S i j * imbalance p j := by
    change 2 * p (some j) (digit (S i j) - 0) = _
    rcases unit i j with e|e <;> rw [e] <;> norm_num [digit,imbalance] <;> linarith [h j]
  rw [massAt,stat_test,Fintype.sum_option,mul_add,mul_sum]
  simp only [g,sum_add_distrib,sum_const,card_univ,order,nsmul_eq_mul,coeff,mul_sum,S,mul_assoc]
  push_cast
  ring

lemma at_zero (i : ℕ) (h : i ≤ 18) (p : Point J) (hp : ∀ j, p (some j) 2 = 0) :
    massAt v p i 1 = p none (query v i 1 none) := by
  rw [massAt,stat_test,Fintype.sum_option]
  have e (j : G) : query v i 1 (some j) = 2 := by
    change digit (S i j) - 1 = 2
    rw [start_sgn i h]
    rfl
  simp only [e,hp,sum_const_zero,add_zero]

lemma locked {p : Point J}
    (hb : ∀ z ∈ active (T v) (offset a) x, stat (T v z) p = 0)
    (i : ℕ) (lo : 18 < i) (hi : i ≤ 220) : massAt v p i 0 = 0 := by
  let z : Wall := (⟨i-19,by omega⟩,0)
  have e : idx z = i := by unfold idx; simp [z]; omega
  have hz : z ∈ active (T v) (offset a) x := by
    rw [active,mem_filter,show_err,e,show z.2 = 0 from rfl,shift0 _ lo]
    refine ⟨mem_univ _,?_⟩
    rw [show (i:ℚ)-4 = radius z by rw [radius,e],abs_of_pos (positive z),inv_mul_cancel₀ (positive z).ne']
  have g := hb z hz
  rw [T,scale_stat,e] at g
  exact (mul_eq_zero.mp g).resolve_left (inv_pos.mpr (positive z)).ne'

lemma pinned : Corner v x a := by
  rintro ⟨p,hr,hm,he,hb,j,c,hpos⟩
  have hp (t : G) : p (some t) 2 = 0 := hr _ _ rfl
  have hz (t : G) : p (some t) 0 + p (some t) 1 = 0 := by
    have g := hm (some t)
    rw [Fin.sum_univ_three,hp,add_zero] at g
    exact g
  have n2 : p none 2 = 0 := (at_zero 1 (by decide) p hp).symm.trans (he (0,1))
  have n0 : p none 0 = 0 := (at_zero 2 (by decide) p hp).symm.trans (he (1,1))
  have n (b : Color) : p none b = 0 := by
    have g := hm none
    rw [Fin.sum_univ_three,n2,n0] at g
    fin_cases b <;> simp_all only [Fin.zero_eta,Fin.reduceFinMk]; linarith
  have hf (r : G) : coeff (imbalance p) r = 0 := by
    have g := identity p 0 hz (pos false r)
    rw [locked hb _ (by unfold pos; omega) (by unfold pos; omega),n,decode] at g
    simpa [sgn] using g.symm
  cases j with
  | none => exact hpos.ne' (n c)
  | some t =>
    have g := trivial (imbalance p) hf t
    unfold imbalance at g
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by fin_cases c <;> decide) with rfl|rfl|rfl <;> linarith [hz t,hp t]

#print axioms pinned

end
end Ternary.Quad.Radii.Walsh
