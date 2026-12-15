import GridCollect

namespace DecimalGrid

/-- A family of rational points, represented without requiring cancellation.
    Each map acts onto the family and preserves the denominator. -/
structure Closed (A : Nat → Nat → Prop) : Prop where
  bound : ∀ {a q}, A a q → a < q
  digits : ∀ {a q}, A a q → (100*a/q)%11 ≠ 0
  fwd : ∀ {a q m}, A a q → m = 2 ∨ m = 5 → A (m*a%q) q
  back : ∀ {a q m}, A a q → m = 2 ∨ m = 5 → ∃ b, A b q ∧ m*b%q=a

theorem cell_lt {a q : Nat} (h : a < q) : atGrid a q < D := by
  exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt h)).mpr
    (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < D))

theorem block (a q : Nat) {m w : Nat} (hm : 0 < m) (e : D=m*w) :
    atGrid a q / m = w*a/q := by
  unfold atGrid
  rw [e,Nat.div_div_eq_div_mul,Nat.mul_comm q m,Nat.mul_assoc,
      Nat.mul_div_mul_left _ _ hm]

theorem step_point (a q : Nat) {m w : Nat} (hm : 0 < m) (e : D=m*w) :
    Step m w (atGrid a q) (atGrid (m*a%q) q) := by
  have key : atGrid (m*a%q) q / m = atGrid a q % w := by
    rw [block _ _ hm e,← Nat.mul_mod_mul_left, Nat.mod_mul_left_div_self]
    rw [show w*(m*a) = D*a by rw [e];ring]
    rfl
  refine ⟨_,Nat.mod_lt (atGrid (m*a%q) q) hm,?_⟩
  rw [← key, Nat.add_comm, Nat.mod_add_div]

variable {A : Nat → Nat → Prop}

theorem digit_mask {a q : Nat} (ha : a < q) (hd : (100*a/q)%11 ≠ 0) :
    Has start (atGrid a q) := by
  let v := atGrid a q
  have hv : v < 819200 := cell_lt ha
  have hg : (v/8192)%11 ≠ 0 := by
    rw [show v/8192 = 100*a/q from block _ _ (by decide) (by decide)]
    exact hd
  let i := v / 90112
  have hi : i < 9 := by unfold i; omega
  let r := v%90112-8192
  have hr : r < 81920 := by unfold r;omega
  have hp : r+8192+i*90112=v := by unfold r i;omega
  have b := copies_on 90112 hi (leftBit 8192 (ones_on hr))
  rw [hp] at b
  exact b

theorem pass_family (C : Closed A) {m w d x : Nat} (hm : m=2 ∨ m=5)
    (hw : 0 < w) (fit : w ≤ 2^d) (e : D=m*w)
    (h : ∀ a q, A a q → Has x (atGrid a q)) :
    ∀ a q, A a q → Has (pass m w d x) (atGrid a q) := by
  intro a q ha
  obtain ⟨b,hb,eb⟩ := C.back ha hm
  have pos : 0 < m := by omega
  have incoming := step_point b q pos e
  rw [eb] at incoming
  exact pass_on pos hw fit (e ▸ cell_lt (C.bound ha)) (e ▸ cell_lt (C.bound hb))
    (h _ _ ha) (h _ _ hb) (h _ _ (C.fwd ha hm)) incoming (step_point a q pos e)

theorem survives (C : Closed A) (k : Nat) : ∀ a q, A a q → Has (sieve k) (atGrid a q) := by
  induction k with
  | zero => exact fun _ _ h => digit_mask (C.bound h) (C.digits h)
  | succ k ih =>
    exact pass_family C (Or.inr rfl) (by decide) (by decide) (by decide)
      (pass_family C (Or.inl rfl) (by decide) (by decide) (by decide) ih)

end DecimalGrid
#print axioms DecimalGrid.survives
