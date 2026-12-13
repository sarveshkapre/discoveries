module

public import Beyond

@[expose] public section

/-! Unequal shells with inversion at every step. Each pair records the
number of low and high letters, from the outside inward. -/
namespace NestedCut.Unequal

def width : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => p.1 + width ps + p.2

def assemble : List (ℕ × ℕ) → Rule
  | [] => fun _ _ _ => false
  | p :: ps => layer p.1 (width ps) (flip (assemble ps))

def score3 : List (ℕ × ℕ) → ℤ → ℤ
  | [], _ => 0
  | p :: ps, k =>
    let m : ℤ := width ps
    let r := k-2*p.1
    gain k p.1 m p.2 + 6*(r-m)*m^3 + score3 ps (2*m-r)

theorem score3_identity (ps : List (ℕ × ℕ)) (k : ℤ) :
    3 * total k (assemble ps) (width ps) = score3 ps k := by
  induction ps generalizing k with
  | nil => simp [width,total,score3]
  | cons p ps ih =>
    rw [assemble,width,peel_layer,total_flip,mul_add,ih,score3]
    ring

theorem score3_count (ps : List (ℕ × ℕ)) :
    3 * literal (assemble ps) (width ps) = score3 ps (width ps) := by
  rw [count_formula]
  exact score3_identity ps _

def widths24 : List (ℕ × ℕ) :=
  [(5786189,6252645),(1297502,1914243),(418036,616741),(134685,198705),
   (43393,64020),(13981,20626),(4504,6646),(1451,2141),(468,690),
   (151,222),(48,72),(16,23),(5,7),(2,2),(0,1),(1,0)]

theorem width24 : width widths24 = 2^24 := by decide +kernel

theorem flipped_count24 :
    literal (assemble widths24) (2^24) = 60121626789114952960138160098 := by
  have h := score3_count widths24
  rw [width24] at h
  have e : score3 widths24 ((2^24:ℕ):ℤ) = 3 * 60121626789114952960138160098 := by
    decide +kernel
  exact mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) (h.trans e)

noncomputable section
def flipped24 : RealRule := liftRule (assemble widths24) (2^24)

theorem flipped_probability :
    2 * prob flipped24 = 30060813394557476480069080049/39614081257132168796771975168 := by
  unfold flipped24
  rw [transfer _ _ (by decide) _ flipped_count24]
  norm_num

theorem flipped_bound :
    BorelRule flipped24 ∧ 2 * prob flipped24 ≤ 2 * lambda3 ∧
    bestNested < 2 * prob flipped24 ∧ (758841614915536:ℝ)/10^15 < 2 * prob flipped24 := by
  refine ⟨lift_borel _ _,mul_le_mul_of_nonneg_left
    (prob_le_lambda3 (lift_borel _ _)) (by norm_num),?_⟩
  rw [flipped_probability]
  exact ⟨tight_bracket.2.trans (by norm_num),by norm_num⟩

end
end NestedCut.Unequal
#print axioms NestedCut.Unequal.flipped_probability
#print axioms NestedCut.Unequal.flipped_bound
