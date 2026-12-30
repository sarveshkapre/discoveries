import OddOptimum

/-!
# From the election surplus to products with nearby factors

This companion result uses the price identity and the minimum theorem
from the first paper. The allowed factors have the forms 2u-1 and 4v-1.
-/

namespace LastEven.Products

open Real
noncomputable section

def root (n : ℕ) : ℝ := √(2*(n:ℝ)+1)
def excess (n : ℕ) : ℝ := 4*(a n:ℝ) - n - 1 - root n
def center (u v : ℕ) : ℝ := u + 2*(v:ℝ) - 1
def halfGap (u v : ℕ) : ℝ := (u:ℝ) - 2*v
def miss (n u v : ℕ) : ℝ := (2*(u:ℝ)-1)*(4*(v:ℝ)-1)-(2*n+1)
def charge (n u v : ℕ) : ℝ := 4*(offer n u v:ℝ) - n - 1 - root n

lemma root_pos (n : ℕ) : 0 < root n := by unfold root; positivity

lemma charge_eq (n u v : ℕ) :
    charge n u v = center u v - root n + max (miss n u v) (-3*miss n u v)/2 := by
  have he := congrArg (fun x : ℤ => (x:ℝ)) (price n u v)
  dsimp only [penalty] at he
  push_cast at he
  unfold charge center miss
  linarith only [he]

lemma center_diff (n u v : ℕ) :
    (center u v - root n) * (center u v + root n) = miss n u v + halfGap u v ^ 2 := by
  have hs : (root n)^2 = 2*(n:ℝ)+1 := Real.sq_sqrt (by positivity)
  rw [mul_comm,← sq_sub_sq,hs]
  unfold center miss halfGap
  ring

/-- The error pays for both the product miss and the separation of
the factors. The weight of the product miss lies in [1/2,3/2]. -/
theorem comparison (n : ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    |miss n u v|/2 + halfGap u v ^ 2 / (center u v + root n) ≤ charge n u v ∧
    charge n u v ≤ 3*|miss n u v|/2 + halfGap u v ^ 2 / (center u v + root n) := by
  have hx : 1 ≤ center u v := by
    unfold center
    linarith [show (1:ℝ) ≤ u by exact_mod_cast hu,show (1:ℝ) ≤ v by exact_mod_cast hv]
  have hp : 0 < center u v + root n := by linarith [root_pos n]
  have hm : 0 ≤ center u v + root n - 1 := by linarith [root_pos n]
  have hd := center_diff n u v
  rw [charge_eq]
  rcases le_total 0 (miss n u v) with h|h
  · rw [abs_of_nonneg h,max_eq_left (by linarith)]
    constructor
    · rw [← le_sub_iff_add_le',div_le_iff₀ hp]
      linarith only [hd,h]
    · rw [← sub_le_iff_le_add',le_div_iff₀ hp]
      linarith only [hd,mul_nonneg h hm]
  · rw [abs_of_nonpos h,max_eq_right (by linarith)]
    constructor
    · rw [← le_sub_iff_add_le',div_le_iff₀ hp]
      linarith only [hd,mul_nonpos_of_nonpos_of_nonneg h hm]
    · rw [← sub_le_iff_le_add',le_div_iff₀ hp]
      linarith only [hd,h]

/-- Pairs at this scale give odd factors near the square root.
The two bounds use the same H as the election surplus. -/
def nearby (n : ℕ) (H : ℝ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ |miss n u v| ≤ 2*H ∧ halfGap u v ^ 2 ≤ 3*root n*H

/-- From an upper bound on the surplus we get a nearby product, and
any such product gives a surplus bound within a factor of six. -/
theorem transfer {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : H ≤ root n) :
    (excess n ≤ H → nearby n H) ∧ (nearby n H → excess n ≤ 6*H) := by
  have hp := root_pos n
  have hx {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ center u v := by
    unfold center
    linarith [show (1:ℝ) ≤ u by exact_mod_cast hu,show (1:ℝ) ≤ v by exact_mod_cast hv]
  constructor
  · intro he
    obtain ⟨u,v,hu,hv,hh⟩ := (all_product_minimum hn).1
    have hc : charge n u v ≤ H := by rwa [charge,← hh]
    have h₀ := hx hu hv
    have hd := (comparison n hu hv).1.trans hc
    have hr : 0 < center u v + root n := by linarith
    have hm := div_nonneg (sq_nonneg (halfGap u v)) hr.le
    have ht : halfGap u v ^ 2 / (center u v + root n) ≤ H := by
      linarith only [hd,abs_nonneg (miss n u v)]
    have hl : center u v + root n ≤ 3*root n := by
      rw [charge_eq] at hc
      linarith only [hc,hH,le_max_left (miss n u v) (-3*miss n u v),
        le_max_right (miss n u v) (-3*miss n u v)]
    refine ⟨u,v,hu,hv,by linarith only [hd,hm],?_⟩
    rw [mul_comm (3*root n)]
    exact ((div_le_iff₀ hr).mp ht).trans (mul_le_mul_of_nonneg_left hl (hm.trans ht))
  · rintro ⟨u,v,hu,hv,hf,ht⟩
    have h₀ := hx hu hv
    have h1 : 0 ≤ H := by linarith [abs_nonneg (miss n u v)]
    have hw : halfGap u v ^ 2 / (center u v + root n) ≤ 3*H := by
      rw [div_le_iff₀ (by linarith)]
      linarith only [ht,mul_nonneg h1 h₀]
    have hl : excess n ≤ charge n u v := by
      unfold excess charge
      have ht' : (a n:ℝ) ≤ offer n u v := by exact_mod_cast all_offer_upper hn hu hv
      linarith only [ht']
    linarith only [hl,hw,hf,(comparison n hu hv).2]

/-- At H = 0 the product is exact and the two factors are equal. -/
example : nearby 24 0 := by
  refine ⟨4,2,by decide,by decide,?_,?_⟩ <;> norm_num [miss,halfGap]

example : ¬ nearby 25 0 := by
  intro h
  have hv := (transfer (n:=25) (by decide) (root_pos _).le).2 h
  have he := envelope (n:=25) (by decide)
  have hs : (root 25)^2 = 51 := by
    unfold root
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have hlo : 7 < root 25 := by nlinarith [root_pos 25]
  have hhi : root 25 < 8 := by nlinarith
  have hu : root 25 ≤ 4*(a 25:ℝ)-25-1 := by
    unfold root
    norm_num at he ⊢
    linarith only [he]
  unfold excess at hv
  norm_num at hv
  have h1 : 8 < (a 25:ℝ) := by linarith only [hu,hlo]
  have h2 : (a 25:ℝ) < 9 := by linarith only [hv,hhi]
  have h3 : 8 < a 25 := by exact_mod_cast h1
  have h4 : a 25 < 9 := by exact_mod_cast h2
  omega

#print axioms comparison
#print axioms transfer

end
end LastEven.Products
