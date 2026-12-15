import Flipped

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

def poly (r : ℝ) := 5*r^3+3*r^2+3*r-3
def ident (r c : ℝ) := 4*c*(1+r)^2*(1+r^2)-((1+r)^2+4*r^2)
def slope (c u : ℝ) := (8-16*c)*u^3-9*u^2+6*u-1
def rate (c u : ℝ) := (9+u-3*u^2+3*u^3-(2-4*c)*u^4)/12

structure Opt (r c : ℝ) : Prop where
  r0 : 1/2 ≤ r
  r1 : r ≤ 52/100
  c0 : 285/1000 ≤ c
  c1 : c ≤ 289/1000
  root : poly r = 0
  value : ident r c = 0

structure Top (c u : ℝ) : Prop where
  u0 : 254/1000 ≤ u
  u1 : u ≤ 255/1000
  root : slope c u = 0
  rl : 75884/100000 ≤ rate c u
  rh : rate c u ≤ 75885/100000

lemma choose :
    ∃ r c u : ℝ, Opt r c ∧ Top c u ∧
    75884161491553714523/10^20 < rate c u ∧ rate c u < 75884161491553714524/10^20 := by
  obtain ⟨r,⟨ra,rb⟩,hr⟩ : ∃ r ∈ Set.Icc (512647219243780376101390648/10^27:ℝ)
      (512647219243780376101390649/10^27), poly r = 0 := by
    apply intermediate_value_Icc (by norm_num : (512647219243780376101390648/10^27:ℝ) ≤
      512647219243780376101390649/10^27) (show ContinuousOn poly _ by unfold poly; fun_prop)
    constructor <;> norm_num [poly]
  have rp : 0 < r := by linarith
  have ra2 := pow_le_pow_left₀ (by norm_num) ra 2
  have rb2 := pow_le_pow_left₀ rp.le rb 2
  have la := pow_le_pow_left₀ (by norm_num) (add_le_add_right ra 1) 2
  have lb := pow_le_pow_left₀ (by positivity) (add_le_add_right rb 1) 2
  obtain ⟨c,⟨ca,cb⟩,hc⟩ : ∃ c ∈ Set.Icc (2889262760258261999368552/10^25:ℝ)
      (2889262760258261999368553/10^25), ident r c = 0 := by
    apply intermediate_value_Icc (by norm_num : (2889262760258261999368552/10^25:ℝ) ≤
      2889262760258261999368553/10^25) (show ContinuousOn (ident r) _ by unfold ident; fun_prop)
    have x := mul_le_mul la (add_le_add_right ra2 1) (by positivity) (by positivity)
    have y := mul_le_mul lb (add_le_add_right rb2 1) (by positivity) (by positivity)
    constructor <;> unfold ident <;> linarith only [ra2,rb2,la,lb,x,y]
  obtain ⟨u,⟨ua,ub⟩,hu⟩ : ∃ u ∈ Set.Icc (254626650561430697317447/10^24:ℝ)
      (254626650561430697317448/10^24), slope c u = 0 := by
    apply intermediate_value_Icc (by norm_num : (254626650561430697317447/10^24:ℝ) ≤
      254626650561430697317448/10^24) (show ContinuousOn (slope c) _ by unfold slope; fun_prop)
    constructor <;> unfold slope <;> linarith only [ca,cb]
  refine ⟨r,c,u,⟨by linarith,by linarith,by linarith,by linarith,hr,hc⟩,
    ⟨by linarith,by linarith,hu,?_,?_⟩,?_⟩
  all_goals
    have up : 0 < u := by linarith
    have a := pow_le_pow_left₀ (by norm_num) ua 2
    have b := pow_le_pow_left₀ up.le ub 2
    have d := pow_le_pow_left₀ (by norm_num) ua 3
    have e := pow_le_pow_left₀ up.le ub 3
    have f := pow_le_pow_left₀ (by norm_num) ua 4
    have g := pow_le_pow_left₀ up.le ub 4
    have i := mul_le_mul ca f (by positivity) (by linarith)
    have j := mul_le_mul cb g (by positivity) (by norm_num)
    try constructor
    all_goals unfold rate; linarith only [ua,ub,a,b,d,e,f,g,i,j]

end
end NestedCut.Unequal.Sharp
