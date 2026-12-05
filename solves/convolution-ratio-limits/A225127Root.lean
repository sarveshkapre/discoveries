import A225127Certificate

namespace InverseNonprimes

open Finset Set

noncomputable section

def signed (n : ℕ) : ℤ := (-1 : ℤ)^n * (d n : ℤ)

def term (r : ℝ) (n : ℕ) : ℝ := (signed n : ℝ)*r^n

def evaluated (r : ℝ) : ℝ := ∑' n, term r n

theorem signed_eq_finite {n : ℕ} (hn : n < 96) : signed n = finiteSigned n := by
  simp [signed, finiteSigned, d_eq_entry hn]

theorem term_eq_scaled (r : ℝ) (n : ℕ) : term r n = (-r)^n * (d n : ℝ) := by
  simp only [term, signed, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [show -r = (-1 : ℝ)*r by ring, mul_pow]
  ring

theorem term_abs {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    |term r n| ≤ 4*((3/2)*r)^n := by
  rw [term_eq_scaled, abs_mul, abs_pow, abs_neg, abs_of_nonneg hr,
    abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
  calc
    _ ≤ r^n * (4 * (3/2 : ℝ)^n) :=
      mul_le_mul_of_nonneg_left (d_geometric n) (pow_nonneg hr _)
    _ = _ := by ring

theorem term_summable {r : ℝ} (hr : 0 ≤ r) (hr' : r < 2/3) : Summable (term r) := by
  apply summable_norm_iff.mp
  have hgeom : Summable (fun i : ℕ => 4*((3/2)*r)^i) :=
    (summable_geometric_of_lt_one (r := (3/2)*r) (by positivity) (by linarith)).mul_left _
  apply hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) _
  simpa only [Real.norm_eq_abs] using term_abs hr

theorem tail_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 2/3) (N : ℕ) :
    |∑' i : ℕ, term r (i+N)| ≤ 4 * ((3/2)*r)^N / (1-(3/2)*r) := by
  let R : ℝ := (3/2)*r
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hgeom : Summable (fun i : ℕ => (4*R^N)*R^i) :=
    (summable_geometric_of_lt_one hR0 hR1).mul_left _
  have ht (i : ℕ) : |term r (i+N)| ≤ (4*R^N)*R^i := by
    calc
      _ ≤ 4*R^(i+N) := term_abs hr _
      _ = _ := by rw [pow_add]; ring
  have hn : Summable (fun i : ℕ => ‖term r (i+N)‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using ht)
  calc
    |∑' i : ℕ, term r (i+N)| ≤ ∑' i : ℕ, |term r (i+N)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i : ℕ, (4*R^N)*R^i := by
      apply Summable.tsum_le_tsum ht _ hgeom
      simpa only [Real.norm_eq_abs] using hn
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hR0 hR1, div_eq_mul_inv]

private theorem prefix_cast (x : ℚ) :
    (prefixAt x : ℝ) = ∑ n ∈ range 96, term (x : ℝ) n := by
  simp only [prefixAt, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow]
  apply sum_congr rfl
  intro n hn
  rw [term, signed_eq_finite (mem_range.mp hn)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem root_exists :
    ∃ r : ℝ, (rootLeft : ℝ) < r ∧ r < (rootRight : ℝ) ∧ evaluated r = 0 := by
  have hL : (0 : ℝ) < (rootLeft : ℝ) := by
    exact_mod_cast endpoints.1.trans endpoints.2.1
  have hR : (rootRight : ℝ) < 2/3 := by norm_num [rootRight]
  have hLR : (rootLeft : ℝ) < (rootRight : ℝ) := by exact_mod_cast endpoints.2.2.1
  have h1 := tail_bound hL.le (hLR.trans hR) 96
  have h2 := tail_bound (hL.trans hLR).le hR 96
  have e1 := (term_summable hL.le (hLR.trans hR)).sum_add_tsum_nat_add 96
  have e2 := (term_summable (hL.trans hLR).le hR).sum_add_tsum_nat_add 96
  have s1 : (tailMajorant rootLeft : ℝ) < (prefixAt rootLeft : ℝ) := by exact_mod_cast signs.1
  have s2 : (prefixAt rootRight : ℝ) < -(tailMajorant rootRight : ℝ) := by exact_mod_cast signs.2
  simp only [tailMajorant, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one,
    Rat.cast_ofNat, prefix_cast] at s1 s2
  have hp : 0 < evaluated (rootLeft : ℝ) := by
    unfold evaluated
    linarith [(abs_le.mp h1).1]
  have hn : evaluated (rootRight : ℝ) < 0 := by
    unfold evaluated
    linarith [(abs_le.mp h2).2]
  have hc : ContinuousOn evaluated (Icc (rootLeft : ℝ) (rootRight : ℝ)) := by
    apply continuousOn_tsum (u := fun n => 4*((3/2)*(rootRight : ℝ))^n)
    · intro n
      unfold term
      fun_prop
    · exact (summable_geometric_of_lt_one (r := (3/2)*(rootRight : ℝ))
        (by have := hL.trans hLR; positivity) (by linarith)).mul_left _
    · intro n x hx
      rw [Real.norm_eq_abs]
      have hx0 : 0 ≤ x := hL.le.trans hx.1
      exact (term_abs hx0 n).trans (by gcongr; linarith [hx.2])
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hLR.le hc ⟨hn.le, hp.le⟩
  exact ⟨r, lt_of_le_of_ne hr.1 (by intro h; exact hp.ne' (h ▸ he)),
    lt_of_le_of_ne hr.2 (by intro h; exact hn.ne (h ▸ he)), he⟩

end
end InverseNonprimes
