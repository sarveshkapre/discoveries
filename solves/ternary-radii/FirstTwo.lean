import Integral
/-! Simultaneous rounding of the first two rows. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p : Point J} {k : ℕ}

def extended (p : Point J) : Point (Option J) := fun j => j.elim (fun _ => 1/3) p

def extra (u : Rows J) : Signed (Option J) where
  perm := fun j => j.elim (Equiv.refl _) (fun a => Equiv.subLeft (u 1 a))
  sign := Option.isSome

lemma extra_stat (u : Rows J) (x : Point (Option J)) (c : Color) :
    stat (weight (extra u) c) x = massAt u (x ∘ some) 1 c - x none c := by
  rw [weight_stat,Fintype.sum_option,massAt,stat_test]
  simp [extra,coeff,query,sub_eq_add_neg,add_comm]

def extendCost (a : Point J) : Point (Option J) := fun j => j.elim 0 a

lemma extra_cost (a : Point J) (x : Point (Option J)) :
    stat (extendCost a) x = stat a (x ∘ some) := by
  simp [stat,Fintype.sum_option,extendCost]

theorem one_row (hp : Valid p) (u : Rows J)
    (h : ∀ c, massAt u p 1 c = center k) (a : Point J) :
    ∃ w, Refines (test w) p ∧ stat a (test w) ≤ stat a p ∧
        ∀ c, |massAt u (test w) 1 c - center k| < 1 := by
  have hx : Valid (extended p) := by
    constructor
    · rintro (_|j) c
      · norm_num [extended]
      · exact hp.nonneg j c
    · rintro (_|j)
      · norm_num [extended,Fin.sum_univ_three]
      · exact hp.mass j
  have hn (c : Color) : stat (weight (extra u) c) (extended p) = (↑(k : ℤ) : ℚ) := by
    rw [extra_stat]
    change massAt u p 1 c - 1/3 = _
    rw [h,center,add_sub_cancel_right]
  obtain ⟨v,hv,ha,he⟩ := signed_round hx (extra u) (fun c => ⟨_,hn c⟩) (extendCost a)
  rw [extra_cost,extra_cost] at ha
  refine ⟨v ∘ some,fun j => hv (some j),ha,?_⟩
  intro c
  have e := (he c).trans (hn c)
  rw [extra_stat] at e
  change massAt u (test (v ∘ some)) 1 c - test v none c = _ at e
  have h0 := (test_valid v).nonneg none c
  have h1 := (test_valid v).le none c
  rw [abs_lt,center]
  constructor <;> linarith

lemma no_tie (n k i : ℕ) : |(n : ℚ) - center k| ≠ i := by
  intro h
  have e : (n : ℚ) - center k = (i : ℚ) ∨ (n : ℚ) - center k = -(i : ℚ) :=
    (abs_eq (by positivity)).mp h
  have hg (l : ℤ) (he : (n : ℚ) - center k = (l : ℚ)) : False := by
    unfold center at he
    have ht : 3 * (n : ℤ) - 3 * k - 1 = 3*l := by
      have : 3 * (n : ℚ) - 3 * (↑(k : ℤ) : ℚ) - 1 = 3*(l : ℚ) := by linarith
      exact_mod_cast this
    omega
  rcases e with e|e
  · exact hg i (by simpa using e)
  · exact hg (-(i : ℤ)) (by simpa using e)

lemma triangle {q : Point J} (hp : Valid p) (hq : Valid q) (w : J → Color) :
    stat (loss p) (test w) ≤ stat (loss p) q + stat (loss q) (test w) := by
  unfold stat
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have e (x : Point J) : ∑ c, loss x j c * test w j c = 1 - x j (w j) := by
    simp [loss,test]
  rw [e,e]
  have g := single_le_sum (s := univ)
    (fun c _ => mul_nonneg (sub_nonneg.mpr (hp.le j c)) (hq.nonneg j c)) (mem_univ (w j))
  unfold loss
  linarith [mul_nonneg (hp.nonneg j (w j)) (sub_nonneg.mpr (hq.le j (w j)))]

#print axioms one_row
end
end Ternary
