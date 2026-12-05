import CircleAccessSymmetry
import CircleGeneralCertificate

namespace CircleAccessSymmetry

open CircleInformation CircleAccess

private def coordinates : Fin 18 → ℕ :=
  fun i => #[1,3,5,7,9,11,15,19,21,23,27,31,43,47,55,63,127,128][i.val]!

private noncomputable def atOrbit (g : Finset (Fin 8) → ℝ) (i : Fin 18) : ℝ :=
  g (coalition (coordinates i))

private def addsSecret (m : ℕ) : Bool :=
  decide (128 ≤ m) && !(CircleAccess.qualified (m % 128))

private theorem reduced (h : Finset (Fin 8) → ℝ) (ha : ExactAccess h) (m : Fin 256) :
    sym h (coalition m.val) =
      sym h (coalition (CircleAccess.orbit (m.val % 128))) +
        if addsSecret m.val then sym h (coalition 128) else 0 := by
  by_cases hlt : m.val < 128
  · rw [Nat.mod_eq_of_lt hlt]
    simp only [addsSecret, Nat.not_le_of_gt hlt, decide_false, Bool.false_and, Bool.false_eq_true,
      ite_false, add_zero]
    exact sym_orbit h ⟨m.val,hlt⟩
  · have hs := sym_access h ha ⟨m.val % 128, Nat.mod_lt _ (by decide)⟩
    have hsplit : m.val = m.val % 128 + 128 := by omega
    change sym h (coalition (m.val % 128 + 128)) =
      sym h (coalition (m.val % 128)) +
        (if CircleAccess.qualified (m.val % 128) then 0 else sym h (coalition 128)) at hs
    rw [← hsplit, sym_orbit h ⟨m.val % 128, Nat.mod_lt _ (by decide)⟩] at hs
    have hn : 128 ≤ m.val := by omega
    cases hp : CircleAccess.qualified (m.val % 128) <;> simpa [addsSecret, hn, hp] using hs

/-- Every row of the rational certificate is obtained from its literal
participant and secret masks before the calculation is checked. -/
theorem certify_sym (h : Finset (Fin 8) → ℝ) (hh : IsShannon h)
    (ha : ExactAccess h) (hc : ValidSampleSlack h) :
    50 * sym h (coalition 128) ≤ 33 * sym h (coalition 1) := by
  let g := sym h
  let v := atOrbit g
  have hSh := sym_shannon h hh
  have copies := sym_sample h hc
  have h0 : g (coalition 0) = 0 := by
    rw [show coalition 0 = ∅ by decide]
    exact hSh.zero
  have h1 : g (coalition 1) = v 0 := by
    have hm := reduced h ha (1 : Fin 256)
    change g (coalition 1) = g (coalition 1) + 0 at hm
    change g (coalition 1) = g (coalition 1)
    simpa only [h0, add_zero, zero_add] using hm
  have h2 : g (coalition 2) = v 0 := by
    have hm := reduced h ha (2 : Fin 256)
    change g (coalition 2) = g (coalition 1) + 0 at hm
    change g (coalition 2) = g (coalition 1)
    simpa only [h0, add_zero, zero_add] using hm
  have h3 : g (coalition 3) = v 1 := by
    have hm := reduced h ha (3 : Fin 256)
    change g (coalition 3) = g (coalition 3) + 0 at hm
    change g (coalition 3) = g (coalition 3)
    simpa only [h0, add_zero, zero_add] using hm
  have h6 : g (coalition 6) = v 1 := by
    have hm := reduced h ha (6 : Fin 256)
    change g (coalition 6) = g (coalition 3) + 0 at hm
    change g (coalition 6) = g (coalition 3)
    simpa only [h0, add_zero, zero_add] using hm
  have h7 : g (coalition 7) = v 3 := by
    have hm := reduced h ha (7 : Fin 256)
    change g (coalition 7) = g (coalition 7) + 0 at hm
    change g (coalition 7) = g (coalition 7)
    simpa only [h0, add_zero, zero_add] using hm
  have h8 : g (coalition 8) = v 0 := by
    have hm := reduced h ha (8 : Fin 256)
    change g (coalition 8) = g (coalition 1) + 0 at hm
    change g (coalition 8) = g (coalition 1)
    simpa only [h0, add_zero, zero_add] using hm
  have h9 : g (coalition 9) = v 4 := by
    have hm := reduced h ha (9 : Fin 256)
    change g (coalition 9) = g (coalition 9) + 0 at hm
    change g (coalition 9) = g (coalition 9)
    simpa only [h0, add_zero, zero_add] using hm
  have h10 : g (coalition 10) = v 2 := by
    have hm := reduced h ha (10 : Fin 256)
    change g (coalition 10) = g (coalition 5) + 0 at hm
    change g (coalition 10) = g (coalition 5)
    simpa only [h0, add_zero, zero_add] using hm
  have h11 : g (coalition 11) = v 5 := by
    have hm := reduced h ha (11 : Fin 256)
    change g (coalition 11) = g (coalition 11) + 0 at hm
    change g (coalition 11) = g (coalition 11)
    simpa only [h0, add_zero, zero_add] using hm
  have h12 : g (coalition 12) = v 1 := by
    have hm := reduced h ha (12 : Fin 256)
    change g (coalition 12) = g (coalition 3) + 0 at hm
    change g (coalition 12) = g (coalition 3)
    simpa only [h0, add_zero, zero_add] using hm
  have h13 : g (coalition 13) = v 5 := by
    have hm := reduced h ha (13 : Fin 256)
    change g (coalition 13) = g (coalition 11) + 0 at hm
    change g (coalition 13) = g (coalition 11)
    simpa only [h0, add_zero, zero_add] using hm
  have h14 : g (coalition 14) = v 3 := by
    have hm := reduced h ha (14 : Fin 256)
    change g (coalition 14) = g (coalition 7) + 0 at hm
    change g (coalition 14) = g (coalition 7)
    simpa only [h0, add_zero, zero_add] using hm
  have h15 : g (coalition 15) = v 6 := by
    have hm := reduced h ha (15 : Fin 256)
    change g (coalition 15) = g (coalition 15) + 0 at hm
    change g (coalition 15) = g (coalition 15)
    simpa only [h0, add_zero, zero_add] using hm
  have h16 : g (coalition 16) = v 0 := by
    have hm := reduced h ha (16 : Fin 256)
    change g (coalition 16) = g (coalition 1) + 0 at hm
    change g (coalition 16) = g (coalition 1)
    simpa only [h0, add_zero, zero_add] using hm
  have h17 : g (coalition 17) = v 4 := by
    have hm := reduced h ha (17 : Fin 256)
    change g (coalition 17) = g (coalition 9) + 0 at hm
    change g (coalition 17) = g (coalition 9)
    simpa only [h0, add_zero, zero_add] using hm
  have h20 : g (coalition 20) = v 2 := by
    have hm := reduced h ha (20 : Fin 256)
    change g (coalition 20) = g (coalition 5) + 0 at hm
    change g (coalition 20) = g (coalition 5)
    simpa only [h0, add_zero, zero_add] using hm
  have h21 : g (coalition 21) = v 8 := by
    have hm := reduced h ha (21 : Fin 256)
    change g (coalition 21) = g (coalition 21) + 0 at hm
    change g (coalition 21) = g (coalition 21)
    simpa only [h0, add_zero, zero_add] using hm
  have h22 : g (coalition 22) = v 5 := by
    have hm := reduced h ha (22 : Fin 256)
    change g (coalition 22) = g (coalition 11) + 0 at hm
    change g (coalition 22) = g (coalition 11)
    simpa only [h0, add_zero, zero_add] using hm
  have h23 : g (coalition 23) = v 9 := by
    have hm := reduced h ha (23 : Fin 256)
    change g (coalition 23) = g (coalition 23) + 0 at hm
    change g (coalition 23) = g (coalition 23)
    simpa only [h0, add_zero, zero_add] using hm
  have h26 : g (coalition 26) = v 5 := by
    have hm := reduced h ha (26 : Fin 256)
    change g (coalition 26) = g (coalition 11) + 0 at hm
    change g (coalition 26) = g (coalition 11)
    simpa only [h0, add_zero, zero_add] using hm
  have h27 : g (coalition 27) = v 10 := by
    have hm := reduced h ha (27 : Fin 256)
    change g (coalition 27) = g (coalition 27) + 0 at hm
    change g (coalition 27) = g (coalition 27)
    simpa only [h0, add_zero, zero_add] using hm
  have h30 : g (coalition 30) = v 6 := by
    have hm := reduced h ha (30 : Fin 256)
    change g (coalition 30) = g (coalition 15) + 0 at hm
    change g (coalition 30) = g (coalition 15)
    simpa only [h0, add_zero, zero_add] using hm
  have h31 : g (coalition 31) = v 11 := by
    have hm := reduced h ha (31 : Fin 256)
    change g (coalition 31) = g (coalition 31) + 0 at hm
    change g (coalition 31) = g (coalition 31)
    simpa only [h0, add_zero, zero_add] using hm
  have h43 : g (coalition 43) = v 12 := by
    have hm := reduced h ha (43 : Fin 256)
    change g (coalition 43) = g (coalition 43) + 0 at hm
    change g (coalition 43) = g (coalition 43)
    simpa only [h0, add_zero, zero_add] using hm
  have h47 : g (coalition 47) = v 13 := by
    have hm := reduced h ha (47 : Fin 256)
    change g (coalition 47) = g (coalition 47) + 0 at hm
    change g (coalition 47) = g (coalition 47)
    simpa only [h0, add_zero, zero_add] using hm
  have h59 : g (coalition 59) = v 14 := by
    have hm := reduced h ha (59 : Fin 256)
    change g (coalition 59) = g (coalition 55) + 0 at hm
    change g (coalition 59) = g (coalition 55)
    simpa only [h0, add_zero, zero_add] using hm
  have h75 : g (coalition 75) = v 9 := by
    have hm := reduced h ha (75 : Fin 256)
    change g (coalition 75) = g (coalition 23) + 0 at hm
    change g (coalition 75) = g (coalition 23)
    simpa only [h0, add_zero, zero_add] using hm
  have h79 : g (coalition 79) = v 11 := by
    have hm := reduced h ha (79 : Fin 256)
    change g (coalition 79) = g (coalition 31) + 0 at hm
    change g (coalition 79) = g (coalition 31)
    simpa only [h0, add_zero, zero_add] using hm
  have h84 : g (coalition 84) = v 8 := by
    have hm := reduced h ha (84 : Fin 256)
    change g (coalition 84) = g (coalition 21) + 0 at hm
    change g (coalition 84) = g (coalition 21)
    simpa only [h0, add_zero, zero_add] using hm
  have h85 : g (coalition 85) = v 12 := by
    have hm := reduced h ha (85 : Fin 256)
    change g (coalition 85) = g (coalition 43) + 0 at hm
    change g (coalition 85) = g (coalition 43)
    simpa only [h0, add_zero, zero_add] using hm
  have h86 : g (coalition 86) = v 12 := by
    have hm := reduced h ha (86 : Fin 256)
    change g (coalition 86) = g (coalition 43) + 0 at hm
    change g (coalition 86) = g (coalition 43)
    simpa only [h0, add_zero, zero_add] using hm
  have h87 : g (coalition 87) = v 13 := by
    have hm := reduced h ha (87 : Fin 256)
    change g (coalition 87) = g (coalition 47) + 0 at hm
    change g (coalition 87) = g (coalition 47)
    simpa only [h0, add_zero, zero_add] using hm
  have h91 : g (coalition 91) = v 14 := by
    have hm := reduced h ha (91 : Fin 256)
    change g (coalition 91) = g (coalition 55) + 0 at hm
    change g (coalition 91) = g (coalition 55)
    simpa only [h0, add_zero, zero_add] using hm
  have h107 : g (coalition 107) = v 13 := by
    have hm := reduced h ha (107 : Fin 256)
    change g (coalition 107) = g (coalition 47) + 0 at hm
    change g (coalition 107) = g (coalition 47)
    simpa only [h0, add_zero, zero_add] using hm
  have h123 : g (coalition 123) = v 15 := by
    have hm := reduced h ha (123 : Fin 256)
    change g (coalition 123) = g (coalition 63) + 0 at hm
    change g (coalition 123) = g (coalition 63)
    simpa only [h0, add_zero, zero_add] using hm
  have h143 : g (coalition 143) = v 6 + v 17 := by
    have hm := reduced h ha (143 : Fin 256)
    change g (coalition 143) = g (coalition 15) + g (coalition 128) at hm
    change g (coalition 143) = g (coalition 15) + g (coalition 128)
    simpa only [h0, add_zero, zero_add] using hm
  have h159 : g (coalition 159) = v 11 := by
    have hm := reduced h ha (159 : Fin 256)
    change g (coalition 159) = g (coalition 31) + 0 at hm
    change g (coalition 159) = g (coalition 31)
    simpa only [h0, add_zero, zero_add] using hm
  have h175 : g (coalition 175) = v 13 + v 17 := by
    have hm := reduced h ha (175 : Fin 256)
    change g (coalition 175) = g (coalition 47) + g (coalition 128) at hm
    change g (coalition 175) = g (coalition 47) + g (coalition 128)
    simpa only [h0, add_zero, zero_add] using hm
  have h207 : g (coalition 207) = v 11 := by
    have hm := reduced h ha (207 : Fin 256)
    change g (coalition 207) = g (coalition 31) + 0 at hm
    change g (coalition 207) = g (coalition 31)
    simpa only [h0, add_zero, zero_add] using hm
  have h223 : g (coalition 223) = v 15 := by
    have hm := reduced h ha (223 : Fin 256)
    change g (coalition 223) = g (coalition 63) + 0 at hm
    change g (coalition 223) = g (coalition 63)
    simpa only [h0, add_zero, zero_add] using hm
  have h246 : g (coalition 246) = v 14 + v 17 := by
    have hm := reduced h ha (246 : Fin 256)
    change g (coalition 246) = g (coalition 55) + g (coalition 128) at hm
    change g (coalition 246) = g (coalition 55) + g (coalition 128)
    simpa only [h0, add_zero, zero_add] using hm
  have h247 : g (coalition 247) = v 15 := by
    have hm := reduced h ha (247 : Fin 256)
    change g (coalition 247) = g (coalition 63) + 0 at hm
    change g (coalition 247) = g (coalition 63)
    simpa only [h0, add_zero, zero_add] using hm
  have h248 : g (coalition 248) = v 6 + v 17 := by
    have hm := reduced h ha (248 : Fin 256)
    change g (coalition 248) = g (coalition 15) + g (coalition 128) at hm
    change g (coalition 248) = g (coalition 15) + g (coalition 128)
    simpa only [h0, add_zero, zero_add] using hm
  have h249 : g (coalition 249) = v 11 := by
    have hm := reduced h ha (249 : Fin 256)
    change g (coalition 249) = g (coalition 31) + 0 at hm
    change g (coalition 249) = g (coalition 31)
    simpa only [h0, add_zero, zero_add] using hm
  have h250 : g (coalition 250) = v 13 + v 17 := by
    have hm := reduced h ha (250 : Fin 256)
    change g (coalition 250) = g (coalition 47) + g (coalition 128) at hm
    change g (coalition 250) = g (coalition 47) + g (coalition 128)
    simpa only [h0, add_zero, zero_add] using hm
  have h251 : g (coalition 251) = v 15 := by
    have hm := reduced h ha (251 : Fin 256)
    change g (coalition 251) = g (coalition 63) + 0 at hm
    change g (coalition 251) = g (coalition 63)
    simpa only [h0, add_zero, zero_add] using hm
  have h252 : g (coalition 252) = v 11 := by
    have hm := reduced h ha (252 : Fin 256)
    change g (coalition 252) = g (coalition 31) + 0 at hm
    change g (coalition 252) = g (coalition 31)
    simpa only [h0, add_zero, zero_add] using hm
  have h253 : g (coalition 253) = v 15 := by
    have hm := reduced h ha (253 : Fin 256)
    change g (coalition 253) = g (coalition 63) + 0 at hm
    change g (coalition 253) = g (coalition 63)
    simpa only [h0, add_zero, zero_add] using hm
  have h254 : g (coalition 254) = v 15 := by
    have hm := reduced h ha (254 : Fin 256)
    change g (coalition 254) = g (coalition 63) + 0 at hm
    change g (coalition 254) = g (coalition 63)
    simpa only [h0, add_zero, zero_add] using hm
  have h255 : g (coalition 255) = v 16 := by
    have hm := reduced h ha (255 : Fin 256)
    change g (coalition 255) = g (coalition 127) + 0 at hm
    change g (coalition 255) = g (coalition 127)
    simpa only [h0, add_zero, zero_add] using hm
  have mono := hSh.mono (show coalition 254 ⊆ coalition 255 by decide)
  change g (coalition 254) ≤ g (coalition 255) at mono
  rw [h254, h255] at mono
  have s1 := mutual_nonneg g hSh (coalition 2) (coalition 1) (coalition 0)
  simp only [cmi, ← coalition_or] at s1
  change (0 : ℝ) ≤ (g (coalition 2) + g (coalition 1) - g (coalition 3) - g (coalition 0)) at s1
  simp only [h2, h1, h3, h0] at s1
  have s2 := mutual_nonneg g hSh (coalition 2) (coalition 1) (coalition 8)
  simp only [cmi, ← coalition_or] at s2
  change (0 : ℝ) ≤ (g (coalition 10) + g (coalition 9) - g (coalition 11) - g (coalition 8)) at s2
  simp only [h10, h9, h11, h8] at s2
  have s3 := mutual_nonneg g hSh (coalition 2) (coalition 1) (coalition 12)
  simp only [cmi, ← coalition_or] at s3
  change (0 : ℝ) ≤ (g (coalition 14) + g (coalition 13) - g (coalition 15) - g (coalition 12)) at s3
  simp only [h14, h13, h15, h12] at s3
  have s4 := mutual_nonneg g hSh (coalition 2) (coalition 1) (coalition 20)
  simp only [cmi, ← coalition_or] at s4
  change (0 : ℝ) ≤ (g (coalition 22) + g (coalition 21) - g (coalition 23) - g (coalition 20)) at s4
  simp only [h22, h21, h23, h20] at s4
  have s5 := mutual_nonneg g hSh (coalition 2) (coalition 1) (coalition 84)
  simp only [cmi, ← coalition_or] at s5
  change (0 : ℝ) ≤ (g (coalition 86) + g (coalition 85) - g (coalition 87) - g (coalition 84)) at s5
  simp only [h86, h85, h87, h84] at s5
  have s6 := mutual_nonneg g hSh (coalition 4) (coalition 1) (coalition 2)
  simp only [cmi, ← coalition_or] at s6
  change (0 : ℝ) ≤ (g (coalition 6) + g (coalition 3) - g (coalition 7) - g (coalition 2)) at s6
  simp only [h6, h3, h7, h2] at s6
  have s7 := mutual_nonneg g hSh (coalition 4) (coalition 1) (coalition 16)
  simp only [cmi, ← coalition_or] at s7
  change (0 : ℝ) ≤ (g (coalition 20) + g (coalition 17) - g (coalition 21) - g (coalition 16)) at s7
  simp only [h20, h17, h21, h16] at s7
  have s8 := mutual_nonneg g hSh (coalition 4) (coalition 1) (coalition 26)
  simp only [cmi, ← coalition_or] at s8
  change (0 : ℝ) ≤ (g (coalition 30) + g (coalition 27) - g (coalition 31) - g (coalition 26)) at s8
  simp only [h30, h27, h31, h26] at s8
  have s9 := mutual_nonneg g hSh (coalition 4) (coalition 1) (coalition 248)
  simp only [cmi, ← coalition_or] at s9
  change (0 : ℝ) ≤ (g (coalition 252) + g (coalition 249) - g (coalition 253) - g (coalition 248)) at s9
  simp only [h252, h249, h253, h248] at s9
  have s10 := mutual_nonneg g hSh (coalition 4) (coalition 1) (coalition 250)
  simp only [cmi, ← coalition_or] at s10
  change (0 : ℝ) ≤ (g (coalition 254) + g (coalition 251) - g (coalition 255) - g (coalition 250)) at s10
  simp only [h254, h251, h255, h250] at s10
  have s11 := mutual_nonneg g hSh (coalition 8) (coalition 1) (coalition 0)
  simp only [cmi, ← coalition_or] at s11
  change (0 : ℝ) ≤ (g (coalition 8) + g (coalition 1) - g (coalition 9) - g (coalition 0)) at s11
  simp only [h8, h1, h9, h0] at s11
  have s12 := mutual_nonneg g hSh (coalition 8) (coalition 1) (coalition 22)
  simp only [cmi, ← coalition_or] at s12
  change (0 : ℝ) ≤ (g (coalition 30) + g (coalition 23) - g (coalition 31) - g (coalition 22)) at s12
  simp only [h30, h23, h31, h22] at s12
  have s13 := mutual_nonneg g hSh (coalition 8) (coalition 1) (coalition 246)
  simp only [cmi, ← coalition_or] at s13
  change (0 : ℝ) ≤ (g (coalition 254) + g (coalition 247) - g (coalition 255) - g (coalition 246)) at s13
  simp only [h254, h247, h255, h246] at s13
  have additional := copies (coalition 64) (coalition 32) (coalition 4) (coalition 16) (coalition 128) (coalition 11)
  simp only [sampleSlack, cmi, ← coalition_or] at additional
  change (0 : ℝ) ≤ (g (coalition 75) + g (coalition 27) - g (coalition 91) - g (coalition 11)) + 3 * ((g (coalition 75) + g (coalition 15) - g (coalition 79) - g (coalition 11)) + (g (coalition 47) + g (coalition 143) - g (coalition 175) - g (coalition 15)) + (g (coalition 207) + g (coalition 159) - g (coalition 223) - g (coalition 143))) + 6 * (g (coalition 107) + g (coalition 91) - g (coalition 123) - g (coalition 75)) + 10 * (g (coalition 59) + g (coalition 91) - g (coalition 123) - g (coalition 27)) - 4 * (g (coalition 75) + g (coalition 43) - g (coalition 107) - g (coalition 11)) at additional
  simp only [h11, h15, h27, h43, h47, h59, h75, h79, h91, h107, h123, h143, h159, h175, h207, h223] at additional
  change 50 * v 17 ≤ 33 * v 0
  apply CircleGeneralCertificate.ratioArithmetic v mono
  · linarith only [s1]
  · linarith only [s2]
  · linarith only [s3]
  · linarith only [s4]
  · linarith only [s5]
  · linarith only [s6]
  · linarith only [s7]
  · linarith only [s8]
  · linarith only [s9]
  · linarith only [s10]
  · linarith only [s11]
  · linarith only [s12]
  · linarith only [s13]
  · linarith only [additional]

#print axioms certify_sym

end CircleAccessSymmetry
