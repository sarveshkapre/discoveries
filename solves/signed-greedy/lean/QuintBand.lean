import QuintMesh

/-! Every sufficiently late counting ratio lies between the two endpoint
limits. Small fluctuations at a restart are absorbed by the margins. -/
namespace SignedGreedy.Quint
variable {r j x : ℕ} {a : ℕ → ℤ}

theorem full_band (g : Greedy (rule (coef r)) a) (late : 128 ≤ j)
    (lo : bottom r j ≤ x) (hi : x < bottom r (j+1)) :
    4*(x:ℤ) ≤ 7*countTo a x ∧ denom r*(countTo a x:ℤ) ≤ numer r*x := by
  obtain ⟨n,d,_,e,_⟩ := sizes r
  obtain ⟨lb,nb,hb⟩ := margins r late
  rcases le_total (crest r j) x with hx|hx
  · have top := crest_count g j x hx hi
    have bottom' := bottom_count g (j+1)
    have v := (at_bottom g (j+1)).1
    have t := (at_gap g j x hx hi).1
    constructor
    · omega
    · have le := mul_le_mul_of_nonneg_left (show (crest r j:ℤ) ≤ x by omega) n.le
      have p := mul_nonneg (show 0 ≤ numer r+denom r by omega) e.le
      linarith only [top,le,p,d,hb]
  obtain ⟨t,h1,h2,l,h⟩ := mesh g lo hx
  have bounds : (countTo a t:ℤ) ≤ countTo a x+resetEnd r ∧
      (countTo a x:ℤ) ≤ countTo a t+resetEnd r := by
    rcases le_total x t with le|le
    · have := count_lip g le
      have := count_mono a le
      omega
    · have := count_lip g le
      have := count_mono a le
      omega
  constructor
  · omega
  · have q := mul_le_mul_of_nonneg_left h2 n.le
    have s := mul_le_mul_of_nonneg_left bounds.2 (show 0 ≤ denom r by omega)
    linarith only [s,q,h,hb]

open Filter

noncomputable def density (a : ℕ → ℤ) (x : ℕ) : ℝ := (countTo a x:ℝ) / x
noncomputable def upper (r : ℕ) : ℝ := (numer r:ℝ)/denom r

theorem den (r : ℕ) : (1:ℝ) ≤ denom r := by exact_mod_cast (sizes r).2.1

theorem apart (r : ℕ) : 4/7 < upper r := by
  have dp : (0:ℝ)<denom r := lt_of_lt_of_le zero_lt_one (den r)
  have h : 4*(denom r:ℝ)<7*numer r := by exact_mod_cast (sizes r).2.2.1
  unfold upper
  rw [lt_div_iff₀ dp]
  linarith

theorem eventual_band (g : Greedy (rule (coef r)) a) :
    ∀ᶠ x in atTop, (4:ℝ)/7 ≤ density a x ∧ density a x ≤ upper r := by
  let J : ℕ := 128
  refine eventually_atTop.2 ⟨bottom r J, ?_⟩
  intro x hx
  have hu : ∃ j : ℕ, x < bottom r (j+1) := by
    refine ⟨x, ?_⟩
    have := bottom_ge_succ r (x+1)
    omega
  let j := Nat.find hu
  have hi : x < bottom r (j+1) := Nat.find_spec hu
  have inc : StrictMono (bottom r) := strictMono_nat_of_lt_succ
    (fun k => (endpoints r k).1.trans (endpoints r k).2)
  have hj : J ≤ j := by
    by_contra! h
    exact (not_lt_of_ge hx) (hi.trans_le (inc.monotone h))
  have lo : bottom r j ≤ x := by
    have h : 0 < j := lt_of_lt_of_le (show 0 < J by decide) hj
    have h' : ¬ x < bottom r (j-1+1) := Nat.find_min hu (show j-1 < j by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h'
    exact not_lt.mp h'
  obtain ⟨l,b⟩ := full_band g hj lo hi
  have l' : 4*(x:ℝ) ≤ 7*countTo a x := by exact_mod_cast l
  have b' : (denom r:ℝ)*countTo a x ≤ (numer r:ℝ)*x := by exact_mod_cast b
  have xp : 0 < (x:ℝ) := by
    have := bottom_ge_succ r j
    exact_mod_cast (show 0 < x by omega)
  have dp : (0:ℝ)<denom r := lt_of_lt_of_le zero_lt_one (den r)
  unfold density upper
  rw [le_div_iff₀ xp,div_le_div_iff₀ xp dp]
  constructor <;> linarith

end SignedGreedy.Quint
