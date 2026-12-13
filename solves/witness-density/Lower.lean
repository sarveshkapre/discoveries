import Realize
namespace Strip.Build
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {v w p q r : List ℤ} {l h : ℤ} {m : ℕ}

lemma arithmetic (k m n j a c : ℕ)
    (hj : 16*m*5^k ≤ j) (hn : 16*m*5^k ≤ n)
    (ih : 2*m*5^k*n ≤ 2*(2*m)*5^k*a + (2*m+1)*3^k*n)
    (hc : j*(n+3*a) ≤ c) :
    m*5^(k+1)*(12*n+j*(5*n+4)) ≤
      2*m*5^(k+1)*c + (m+1)*3^(k+1)*(12*n+j*(5*n+4)) := by
  have h3 : 1 ≤ 3^k := Nat.one_le_pow k 3 (by decide)
  rw [pow_succ,pow_succ]
  have a1 := Nat.mul_le_mul_right (15*j) ih
  have a2 := Nat.mul_le_mul_left (20*m*5^k) hc
  have a3 := Nat.mul_le_mul_right (15*n) hj
  have a4 := Nat.mul_le_mul_right (5*j) hn
  have a5 := Nat.mul_le_mul_right (15*j*n) h3
  have a6 := Nat.mul_le_mul_right (3*j*n) h3
  linarith [Nat.zero_le (m*3^k*n),Nat.zero_le (3^k*n),Nat.zero_le (m*3^k*j),
    Nat.zero_le (3^k*j),Nat.zero_le (j*n)]

theorem make (k m t : ℕ) :
    ∃ w : Word, Ok w ∧ Neutral w ∧ Depth k w ∧ t<w.length ∧
      m*5^k*w.length ≤ 2*m*5^k*score [] w + (m+1)*3^k*w.length := by
  induction k generalizing m t with
  | zero =>
    let w := seed (t+1)
    have fit0 : Depth 0 w := widen (by decide) (by decide) (seed_fit _)
    have le : t < w.length := by simp [w,seed]; omega
    refine ⟨w,both (rep_ok ok_high _) (rep_ok ok_low _),seed_neutral _,fit0,le,?_⟩
    simp only [pow_zero,mul_one,add_mul,one_mul]
    omega
  | succ k ih =>
    let j := 16*m*5^k+1
    obtain ⟨w,ok,e,f,l,h⟩ := ih (2*m) (16*m*5^k+t)
    refine ⟨layer w j,built_ok ok j,built e j,built_fit e f j,?_,?_⟩
    · rw [len];omega
    rw [len]
    exact arithmetic k m _ j _ _ (by unfold j;omega) (by omega) h (reward_all e j)

theorem realize (k m t : ℕ) :
    ∃ (n : ℕ) (u : ℕ → ℤ), t<n ∧ Walk u n ∧ InBand u n (- (k:ℤ)-1) (k+3) ∧
      u 0=0 ∧ u n=0 ∧ m*5^k*E u n ≤ (m+1)*3^k*U u n := by
  obtain ⟨w,o,z,f,l,sc⟩ := make k m t
  have hw := legal o
  have a : path w 0=0 := by simp [path]
  have b : path w w.length=0 := by simpa [path] using z.1
  refine ⟨w.length,path w,l,hw,bound f,a,b,?_⟩
  obtain ⟨t1,t2,t3⟩ := parts hw
  have e1 : w.length=2*U (path w) w.length := by omega
  have le : score [] w + E (path w) w.length ≤ U (path w) w.length := by
    have := counted w; omega
  rw [e1] at sc
  have v := Nat.mul_le_mul_left (2*m*5^k) le
  linarith
end
end Strip.Build
#print axioms Strip.Build.make
#print axioms Strip.Build.realize
