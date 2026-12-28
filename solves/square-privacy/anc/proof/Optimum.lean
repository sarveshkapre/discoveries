import Plane

/-! The exact all-size optimum. The comparator allows a different rule
and a different planar map at each population size. -/

noncomputable section
namespace WeakPrivacy.Square
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]

lemma prob_nonneg (F : G → G) (b : G → Bool) {k : ℕ} (z : Fin k → G)
    {s : ℝ} (hs : s = 1 ∨ s = -1) : 0 ≤ prob F (sign ∘ b) z s := by
  have hn (x : G) : 0 ≤ weight s (sign (b x)) := by
    rcases hs with rfl|rfl <;> cases h : b x <;> norm_num [weight, sign]
  exact div_nonneg (sum_nonneg fun _ _ => hn _) (sum_nonneg fun _ _ => hn _)

lemma weaker {F : G → G} {b : G → Bool} {k : ℕ} {p p' : ℝ} (hle : p' ≤ p)
    (h : PrivateAt F (sign ∘ b) k p) : PrivateAt F (sign ∘ b) k p' :=
  ⟨h.1, fun z =>
    ⟨(mul_le_mul_of_nonneg_right hle (prob_nonneg F b z (.inl rfl))).trans (h.2 z).1,
     (mul_le_mul_of_nonneg_right hle (prob_nonneg F b z (.inr rfl))).trans (h.2 z).2⟩⟩

/-- Universal upper bound on the achievable likelihood ratio. -/
theorem upper {r : ℕ} (hr : 3 ≤ r) (ho : Odd r) (hc : Fintype.card G = r^2)
    {p : ℝ} (hp : ∀ k, ∃ (F : G → G) (b : G → Bool), Planar F ∧
      PrivateAt F (sign ∘ b) k p) : p ≤ optimum r := by
  have hr₃ : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hb : 1 < target r := target_gt hr₃
  rw [optimum_eq hr₃]
  have ht : 0 < target r + 1 := by linarith
  by_contra! h
  have h₁ : (target r - 1) / (target r + 1) < 1 := (div_lt_iff₀ ht).2 (by linarith)
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min h h₁)
  have ha₁ : a < 1 := (lt_min_iff.mp ha').2
  let w := (1+a)/(1-a)
  have hw : target r < w := by
    apply (lt_div_iff₀ (by linarith : 0 < 1-a)).2
    linarith only [(div_lt_iff₀ ht).1 ha]
  have ha₂ : (w-1)/(w+1) = a := by
    rw [div_eq_iff (by linarith : w+1 ≠ 0)]
    unfold w
    field_simp
    ring
  have hh : ∀ k, ∃ (F : G → G) (b : G → Bool), Planar F ∧
      PrivateAt F (sign ∘ b) k ((w-1)/(w+1)) := by
    rw [ha₂]
    intro k
    obtain ⟨F,b,hF,hb'⟩ := hp k
    exact ⟨F,b,hF,weaker (lt_min_iff.mp ha').1.le hb'⟩
  have hk : target (r : ℤ) ≤ w := by simpa using hw.le
  have eq := converse (r := (r : ℤ)) (by exact_mod_cast hr) (by exact_mod_cast ho)
    (by exact_mod_cast hc) hk hh
  exact hw.ne' (by simpa using eq)

/-- The set of ratios supported at all sizes by planar rules satisfying the pairing law.
A single size k represents k visible shares and k+2 participants. -/
def achievable (K : Type) [Field K] [Fintype K] : Set ℝ :=
  {p | ∀ k, ∃ (F : K × K → K × K) (b : K × K → Bool), Planar F ∧
    PrivateAt F (sign ∘ b) k p}

/-- Exact optimum over the field plane. The upper bound itself needs only
the pairing law, so the same upper bound holds over prime-field quadratics. -/
theorem greatest {K : Type} [Field K] [Fintype K] (h₂ : (2:K) ≠ 0)
    (hp : ringChar K ≠ 2) (ho : Odd (Fintype.card K)) (hr : 3 ≤ Fintype.card K) :
    IsGreatest (achievable K) (optimum (Fintype.card K)) := by
  constructor
  · obtain ⟨d,B,_,_,_,h,_,hu⟩ := plane_exists h₂ hp ho hr
    exact fun k => ⟨plane d,fun x => decide (x.2 ∈ B),h,hu k⟩
  · intro p h
    apply upper (G := K × K) hr ho (by rw [Fintype.card_prod, sq])
    intro k
    obtain ⟨F,b,hF,hb⟩ := h k
    exact ⟨F,b,hF,hb⟩

/-- Package the field instance once for both the maximum and the fixed witness. -/
lemma prime_power_data {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hn : n ≠ 0)
    [Fintype (GaloisField p n)] :
    let K := GaloisField p n
    (2:K) ≠ 0 ∧ ringChar K ≠ 2 ∧ Odd (Fintype.card K) ∧ 3 ≤ Fintype.card K ∧
      Fintype.card K = p^n := by
  intro K
  have hh : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp
  have h₂ : (2:K) ≠ 0 := by
    rw [← Nat.cast_two, Ne, CharP.cast_eq_zero_iff K p]
    have ht : 2 ≤ p := (Fact.out : p.Prime).two_le
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hc : Fintype.card K = p^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn
  have ho := FiniteField.odd_card_of_char_ne_two hh
  have hr : 3 ≤ Fintype.card K := by
    have ht := Fintype.one_lt_card (α := K)
    omega
  exact ⟨h₂, hh, Nat.odd_iff.mpr ho, hr, hc⟩

/-- The hypothesis is exactly an odd prime p and a positive extension degree n.
The maximum is uniform over every participant count, including two. -/
theorem prime_power (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : n ≠ 0) :
    let K := GaloisField p n
    let _ : Fintype K := Fintype.ofFinite _
    IsGreatest (achievable K) (((p : ℝ)^n - 1)^2 / (((p : ℝ)^n)^2 + 1)) := by
  intro K
  let _ : Fintype K := Fintype.ofFinite _
  obtain ⟨h₂,hh,ho,hr,hc⟩ := prime_power_data (p := p) (n := n) hp hn
  simpa only [optimum, hc, Nat.cast_pow] using greatest h₂ hh ho hr

end WeakPrivacy.Square
