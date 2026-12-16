import Signs
namespace Ternary.Quad.Radii.Walsh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


abbrev J := Option G
def x : Point J
  | none => fun _ => 1/3
  | some _ => ![1/2,1/2,0]

lemma ok : Valid x := by
  constructor
  · rintro (_|j) c <;> fin_cases c <;> norm_num [x]
  · rintro (_|j) <;> norm_num [x,Fin.sum_univ_three]; decide +kernel

lemma card : Fintype.card J = 65 := by rw [Fintype.card_option,order]

lemma sizes : (∀ j, width x j ≠ 1) ∧ Budget x 120 ∧ 10/3 ≤ stat (loss x) x := by
  have h (j : G) : width x (some j) = 2 := by
    change (univ.filter (fun c : Color => (![1/2,1/2,0] : Color → ℚ) c ≠ 0)).card = 2
    decide +kernel
  have e : width x none = 3 := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · rintro (_|j) <;> simp [h,e]
  · unfold Budget
    rw [← total_width,Fintype.sum_option]
    norm_num [e,h,card,order]
  · have g (j : G) : ∑ c, loss x (some j) c * x (some j) c = 1/2 := by
      norm_num [loss,x,Fin.sum_univ_three]; decide +kernel
    rw [stat,Fintype.sum_option]
    simp only [g,sum_const,card_univ,order]
    norm_num [loss,x,Fin.sum_univ_three]

def names : (Bool × G) ≃ Fin 128 :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,order]; decide)
def pos (b : Bool) (r : G) : ℕ := 19 + (names (b,r)).val
def pick (i : ℕ) : Bool × G :=
  if h : 19 ≤ i ∧ i < 147 then names.symm ⟨i-19,by omega⟩ else (false,W.e)

lemma decode (b : Bool) (r : G) : pick (pos b r) = (b,r) := by
  unfold pick pos
  rw [dif_pos (by omega)]
  convert names.symm_apply_apply (b,r) using 2
  ext
  simp

def sgn (b : Bool) : ℚ := if b then -1 else 1
def S (i : ℕ) (j : G) := sgn (pick i).1 * W.h (pick i).2 j
def y (i : ℕ) : ℤ := if (pick i).2 = W.e then (if (pick i).1 then -16 else 16) else 0

lemma unit (i : ℕ) (j : G) : S i j = 1 ∨ S i j = -1 := by
  unfold S sgn
  rcases W.sign (pick i).2 j with h|h <;> rw [h] <;> split <;> norm_num

lemma sumS (i : ℕ) : ∑ j, S i j = 4 * (y i:ℚ) := by
  unfold S y sgn
  rw [←mul_sum,row_sum]
  split_ifs <;> norm_num

lemma start_sgn (i : ℕ) (hi : i ≤ 18) (j : G) : S i j = 1 := by
  simp [S,pick,show ¬19 ≤ i by omega,sgn,W.top]

def digit (s : ℚ) : Color := if s = 1 then 0 else 1
def v : Rows J := fun i j => j.elim (if i = 2 then 1 else 0) (fun t => digit (S i t))
def gap (i : ℕ) : ℤ := if i ≤ 18 then 0 else (i:ℤ)-4
def a : Targets := fun i => ![32-gap i,16-y i+gap i,16+y i]

lemma centered (i : ℕ) :
    ∑ c, center (a i c) = Fintype.card J := by
  rw [card,Fin.sum_univ_three]
  simp [a,center]
  ring

lemma masses (i : ℕ) :
    massAt v x i 0 = 32 + 1/3 ∧
    massAt v x i 1 = 16 - (y i:ℚ) + 1/3 ∧
    massAt v x i 2 = 16 + (y i:ℚ) + 1/3 := by
  have e (j : G) : x (some j) (query v i 0 (some j)) = 1/2 ∧
      x (some j) (query v i 1 (some j)) = (1-S i j)/4 ∧
      x (some j) (query v i 2 (some j)) = (1+S i j)/4 := by
    rcases unit i j with h|h <;> simp [query,v,digit,x,h] <;> decide +kernel
  simp only [massAt,stat_test,Fintype.sum_option,fun j => (e j).1,fun j => (e j).2.1,
    fun j => (e j).2.2,div_eq_mul_inv,←sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    order,sumS,show ∀ c, x none c = 1/3 from fun _ => rfl]
  norm_num
  constructor <;> ring

lemma start_exact (i : ℕ) (_ : 0 < i) (hi : i ≤ 18) (c : Color) :
    massAt v x i c = center (a i c) := by
  obtain ⟨h0,h1,h2⟩ := masses i
  fin_cases c <;> simp [a,gap,hi,center,h0,h1,h2]

lemma shift0 (i : ℕ) (hi : 18 < i) :
    massAt v x i 0 - center (a i 0) = (i:ℚ)-4 := by
  simp [a,center,gap,not_le.mpr hi,(masses i).1]

lemma within : BandsOK v x a := by
  intro i hi _ c
  obtain ⟨h0,h1,h2⟩ := masses i
  have g : (18:ℚ) < i := by exact_mod_cast hi
  fin_cases c <;> simp [a,gap,not_le.mpr hi,center,h0,h1,h2] <;> first | omega | (rw [abs_le]; constructor <;> linarith)

#print axioms within
#print axioms sizes

end
end Ternary.Quad.Radii.Walsh
