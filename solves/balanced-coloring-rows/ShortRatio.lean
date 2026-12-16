import Mathlib

/-! Every nonzero residue is, up to sign, a ratio of two numbers from
    1 through r when p is prime and p < (r+1)^2. -/
namespace ShortRatio
variable {p r : ℕ} [Fact p.Prime]

lemma small (n : ℕ) (a : 0 < n) (b : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => Nat.not_le_of_gt b (Nat.le_of_dvd a h)

omit [Fact p.Prime] in
lemma bins (h : 2 ≤ r) (hp : p < (r+1)^2) (y : Fin r → ℕ)
    (range : ∀ i, r < y i ∧ y i + r < p) :
    ∃ i j, i.val < j.val ∧ y i ≤ y j + r ∧ y j ≤ y i + r := by
  let b : Fin r → Fin (r-1) := fun i => ⟨y i / (r+1) - 1, by
    have l : y i / (r+1) < r := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      nlinarith [(range i).2]
    omega⟩
  obtain ⟨i,j,d,e⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simp; omega)
  have le (k : Fin r) : 1 ≤ y k / (r+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    simpa using (range k).1
  have same : y i / (r+1) = y j / (r+1) := by
    have eq : y i / (r+1)-1 = y j / (r+1)-1 := congrArg Fin.val e
    have := le i
    have := le j
    omega
  have eq := Nat.div_add_mod (y i) (r+1)
  rw [same] at eq
  have ee := Nat.div_add_mod (y j) (r+1)
  have p1 := Nat.mod_lt (y i) (show 0 < r+1 by omega)
  have p2 := Nat.mod_lt (y j) (show 0 < r+1 by omega)
  have diff : i.val ≠ j.val := fun hh => d (Fin.ext hh)
  by_cases lt : i.val < j.val
  · exact ⟨i,j,lt,by omega,by omega⟩
  · exact ⟨j,i,by omega,by omega,by omega⟩

lemma signedSmall (a b : ℕ) (u : a ≤ b+r) (v : b ≤ a+r)
    (ne : (b : ZMod p) - (a : ZMod p) ≠ 0) :
    ∃ j : ℕ, 0 < j ∧ j ≤ r ∧ ((b : ZMod p) - a = j ∨ (b : ZMod p) - a = -(j : ZMod p)) := by
  have h : a ≠ b := by
    intro e
    apply ne
    simp [e]
  by_cases t : a ≤ b
  · exact ⟨b-a, by omega, by omega, Or.inl (Nat.cast_sub t).symm⟩
  · refine ⟨a-b, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub (show b ≤ a by omega),neg_sub]

theorem ratio (h : 2 ≤ r) (hr : r < p) (hp : p < (r+1)^2)
    (z : ZMod p) (hz : z ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ r ∧ 0 < b ∧ b ≤ r ∧
      ((a : ZMod p)*z = b ∨ (a : ZMod p)*z = -(b : ZMod p)) := by
  let y : Fin r → ℕ := fun i => (((i.val+1 : ℕ) : ZMod p) * z).val
  have val (i : Fin r) : (y i : ZMod p) = ↑(i.val+1 : ℕ) * z := ZMod.natCast_zmod_val _
  have pos (i : Fin r) : 0 < y i := by
    by_contra! h0
    have q := val i
    rw [show y i = 0 by omega, Nat.cast_zero] at q
    exact mul_ne_zero (small _ (by omega) (by omega)) hz q.symm
  have lt (i : Fin r) : y i < p := ZMod.val_lt _
  by_cases out : ∀ i, r < y i ∧ y i + r < p
  · obtain ⟨i,j,ij,h1,h2⟩ := bins h hp y out
    have v : (y j : ZMod p) - y i = ((j.val-i.val : ℕ) : ZMod p)*z := by
      rw [val, val, ← sub_mul, ← Nat.cast_sub (by omega : i.val+1 ≤ j.val+1)]
      simp
    obtain ⟨b,hb,hbr,s⟩ := signedSmall _ _ h1 h2 (by
      rw [v]
      exact mul_ne_zero (small _ (by omega) (by omega)) hz)
    rw [v] at s
    exact ⟨j.val-i.val,b,by omega,by omega,hb,hbr,s⟩
  · push Not at out
    obtain ⟨i,hi⟩ := out
    have hi' := lt i
    by_cases t : y i ≤ r
    · exact ⟨i.val+1, y i, by omega, by omega, pos i,t,Or.inl (val i).symm⟩
    · have := hi (by omega)
      refine ⟨i.val+1, p-y i,by omega,by omega,by omega,by omega, Or.inr ?_⟩
      rw [← val i,Nat.cast_sub (show y i ≤ p by omega)]
      simp

#print axioms ratio
end ShortRatio
