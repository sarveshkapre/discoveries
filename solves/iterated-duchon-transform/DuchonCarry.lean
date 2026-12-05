import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

namespace DuchonCarry

open Finset

private theorem complementary_remainders {q x y : ℕ}
    (hq : 0 < q) (hxy : q ∣ x+y) (hx : ¬ q ∣ x) :
    x % q + y % q = q := by
  have hx₀ : x % q ≠ 0 := fun h => hx (Nat.dvd_of_mod_eq_zero h)
  have hsum : (x%q+y%q)%q = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hxy
  have hxq := Nat.mod_lt x hq
  have hyq := Nat.mod_lt y hq
  have hdiv : (x%q+y%q)/q < 2 :=
    (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  have hdecomp := Nat.mod_add_div (x%q+y%q) q
  rw [hsum, zero_add] at hdecomp
  have hnonzero : (x%q+y%q)/q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdecomp
    omega
  have hOne : (x%q+y%q)/q = 1 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp hdiv) (Nat.one_le_iff_ne_zero.mpr hnonzero)
  simpa only [hOne, mul_one] using hdecomp.symm

/-- Two nonzero complementary residues force a carry in one of the two
scaled pairs, at any digit where the three multipliers are units. -/
theorem complementary_carry {q a b x y : ℕ} (hq : 0 < q)
    (ha : q.Coprime a) (hb : q.Coprime b)
    (hxy : q ∣ x+y) (hx : ¬ q ∣ x) :
    q ≤ (a*x)%q+(b*x)%q ∨ q ≤ (a*y)%q+(b*y)%q := by
  have pair (c : ℕ) (hc : q.Coprime c) : (c*x)%q+(c*y)%q = q :=
    complementary_remainders hq
      (by simpa only [Nat.mul_add] using dvd_mul_of_dvd_right hxy c)
      (fun h => hx (hc.dvd_of_dvd_mul_left h))
  have h1 := pair a ha
  have h2 := pair b hb
  omega

/-- The binomial factor in the Bizley logarithm at an arbitrary rational slope. -/
def weight (a b j : ℕ) : ℕ := ((a+b)*j).choose (a*j)

private theorem carry_for_weight {p s a b j : ℕ} [Fact p.Prime]
    (hs : 0 < s) (h : p^s ≤ (a*j)%(p^s)+(b*j)%(p^s)) :
    1 ≤ padicValNat p (weight a b j) := by
  unfold weight
  rw [Nat.add_mul, Nat.add_comm (a*j),
    padicValNat_choose' (b := s + Nat.log p (b*j+a*j) + 1) (by omega)]
  have hmem : s ∈ (Ico 1 (s+Nat.log p (b*j+a*j)+1)).filter
      (fun i => p^i ≤ (a*j)%(p^i)+(b*j)%(p^i)) := by
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h⟩
  exact Finset.card_pos.mpr ⟨s,hmem⟩

theorem complementary_weight_dvd {p a b x y : ℕ} (hp : p.Prime)
    (ha : p.Coprime a) (hb : p.Coprime b)
    (hxy : p ∣ x+y) (hx : ¬ p ∣ x) :
    p ∣ weight a b x * weight a b y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdvd {j : ℕ} (h : p ≤ (a*j)%p+(b*j)%p) : p ∣ weight a b j := by
    have hbound := carry_for_weight (p := p) (s := 1) (j := j) (by decide)
      (by simpa only [pow_one] using h)
    simpa only [pow_one] using (padicValNat_dvd_iff 1 (weight a b j)).2 (Or.inr hbound)
  rcases complementary_carry hp.pos ha hb hxy hx with h | h
  · exact dvd_mul_of_dvd_left (hdvd h) _
  · exact dvd_mul_of_dvd_right (hdvd h) _

#print axioms complementary_weight_dvd

end DuchonCarry
