import QuintLengths
import QuintJump

/-! Parameters for the family. All formulas below concern the original
initial condition. The relative origin is one less than the first term. -/
namespace SignedGreedy.Quint
def coef (r : ℕ) : ℤ := 134442+279936*r
def factor (r : ℕ) : ℤ := 22407+46656*r
def loss (r : ℕ) : ℤ := 115765+241056*r
def shift (r : ℕ) : ℤ := 560153+1166400*r
def more (r : ℕ) : ℤ := 336082+699840*r

def quad (r : ℕ) (u v w : ℤ) := u+v*r+w*(r:ℤ)^2
def initialG (r : ℕ) := quad r 1773512763 7385672562 7689282048
def initialX (r : ℕ) := quad r 12416245407 51703156122 53824974336
def initialC (r : ℕ) := quad r 7094956394 29544575352 30757128192
def firstMark (r : ℕ) := quad r 10642732642 44317483560 46135692288
def ex (r : ℕ) := quad r (-3010649401) (-12541319424) (-13060694016)
def extra (r : ℕ) := quad r 3011254336 12542579136 13060694016

def nextG (r : ℕ) (G : ℤ) := factor r * G-loss r
def nextX (r : ℕ) (X G : ℤ) := X+7*nextG r G+shift r

def firstEnd (r : ℕ) : ℤ := 2151072+4478976*r
def firstHole (r : ℕ) : ℤ := 1387203+2888316*r
def resetEnd (r : ℕ) : ℤ := 806654+1679616*r
def resetHole (r : ℕ) : ℤ := 291290+606528*r

def early (r : ℕ) (z : ℤ) : Prop :=
  z = quad r 2510991983 10455508512 10883911680 ∨
  z = quad r 2732173124 11375844948 11841292800 ∨
  z = quad r 3011926595 12543978816 13060694016 ∨
  z = quad r 3013808783 12547897920 13060694016 ∨
  z = quad r 9122248904 37986220080 39544879104

structure Launch (r : ℕ) (a : ℕ → ℤ) (n : ℕ) (X G : ℤ) : Prop where
  jump : Jump (coef r) a n X G
  big : initialG r ≤ G
  ratio : X ≤ 8*G
  spare : ¬ Hit a (X+ex r)

variable {r : ℕ} {X G : ℤ}
theorem size (r : ℕ) : 25 ≤ coef r := by unfold coef;omega
theorem divides (r : ℕ) : coef r%6=0 := by unfold coef;omega
theorem sizeG (r : ℕ) : 100 ≤ initialG r := by
  unfold initialG quad
  have := sq_nonneg (r:ℤ)
  omega

theorem initial_facts (r : ℕ) :
    firstEnd r < firstMark r ∧ (firstMark r-firstEnd r)%3=1 ∧
    firstMark r+23-2*coef r-firstHole r=6*initialG r ∧
    firstMark r+2+initialG r=initialX r ∧ initialX r ≤ 8*initialG r ∧
    firstEnd r < initialX r+ex r ∧ initialX r+ex r < firstMark r ∧
    (initialX r+ex r-(firstMark r-1))%3=2 := by
  unfold firstEnd firstMark firstHole initialG initialX ex coef quad
  have := sq_nonneg (r:ℤ)
  omega

theorem early_good (r : ℕ) : Good (early r) (firstMark r) := by
  unfold Good early firstMark quad
  have := sq_nonneg (r:ℤ)
  intros;omega

theorem advances (h : initialG r ≤ G) :
    8*G+shift r ≤ nextG r G ∧ 2*G ≤ nextG r G ∧ -ex r < nextG r G := by
  have f : 20 ≤ factor r := by unfold factor;omega
  have := mul_le_mul_of_nonneg_right f (show 0 ≤ G by have := sizeG r;omega)
  unfold nextG shift loss
  unfold initialG quad at h
  unfold ex quad
  have := sq_nonneg (r:ℤ)
  omega

theorem carry_facts (h : initialG r ≤ G) (X : ℤ) :
    resetEnd r < extra r ∧ X+extra r<carry (coef r) X G ∧
    (X+extra r-carry (coef r) X G)%3=1 ∧
    (carry (coef r) X G-(X+resetEnd r))%3=1 ∧
    carry (coef r) X G+23-2*coef r-(X+resetHole r)=6*nextG r G ∧
    carry (coef r) X G+2+nextG r G=nextX r X G := by
  have f : 25 ≤ coef r := size r
  have hh := mul_le_mul_of_nonneg_right f (show 0 ≤ G by have := sizeG r;omega)
  unfold initialG quad at h
  have hc : coef r*G%3=0 := by
    rw [Int.mul_emod, show coef r%3=0 by unfold coef;omega]
    simp
  have : coef r*G=6*(factor r*G) := by unfold coef factor;ring
  have := sq_nonneg (r:ℤ)
  unfold extra quad resetEnd carry resetHole nextX nextG shift loss
  unfold coef at *
  omega

end SignedGreedy.Quint
