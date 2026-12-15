import GridList

namespace DecimalGrid

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Ten possible children of a cell suffice for decimal rotation. -/
theorem gap : sieve 33 &&& foldBlocks (sieve 33 >>> 1) 1 9 = 0 := by decide +kernel

theorem apart {i j : Nat} (hi : Has (sieve 33) i) (hj : Has (sieve 33) j) (lt : i < j) :
    i+10 ≤ j := by
  by_contra h
  have hbit := fold_on (x:=sieve 33 >>> 1) (i:=i) (m:=9) (k:=j-i-1)
    1 (by omega) (rightBit (by rw [show i+(j-i-1)*1+1 = j by omega];exact hj))
  have bad := both hi hbit
  rw [gap] at bad
  simp [Has] at bad

def Thin (M : Nat) := ∀ {i j}, Has M i → Has M j → i/10 = j/10 → i=j

theorem sieve_thin : Thin (sieve 33) := by
  intro i j u v e
  have := apart u v
  have := apart v u
  omega

/-- Every forward rotation, including the zeroth, lies over a final cell. -/
def Traced (M a q : Nat) := ∀ j : Nat, Has M (atGrid (10^j*a%q) q)

variable {M : Nat}

theorem traced_here {a q : Nat} (ha : a < q) (h : Traced M a q) :
    Has M (atGrid a q) := by
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt ha] using h 0

theorem traced_next {a q : Nat} (h : Traced M a q) : Traced M (10*a%q) q := by
  intro j
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc,← Nat.pow_succ]
  exact h (j+1)

theorem traced_match (thin : Thin M) {a q b r : Nat} (ha : a < q) (hb : b < r)
    (p : Traced M a q) (s : Traced M b r) (e : atGrid a q = atGrid b r) :
    atGrid (10*a%q) q = atGrid (10*b%r) r := by
  have u := traced_here (Nat.mod_lt _ (Nat.zero_lt_of_lt ha)) (traced_next p)
  have v := traced_here (Nat.mod_lt _ (Nat.zero_lt_of_lt hb)) (traced_next s)
  obtain ⟨t,ht,e₁⟩ := step_point a q (m:=10) (w:=81920) (by decide) (by decide)
  obtain ⟨w,hw,e₂⟩ := step_point b r (m:=10) (w:=81920) (by decide) (by decide)
  rw [e] at e₁
  apply thin u v
  omega

theorem scaled_lt (thin : Thin M) (k : Nat) {a q b r : Nat} (ha : a < q) (hb : b < r)
    (p : Traced M a q) (s : Traced M b r) (e : atGrid a q = atGrid b r) :
    10^k*(a*r) < 10^k*(b*q)+q*r := by
  induction k generalizing a b with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (Nat.zero_lt_of_lt hb))
      (Nat.le_add_left _ _)
  | succ k ih =>
    have h := ih (Nat.mod_lt _ (Nat.zero_lt_of_lt ha)) (Nat.mod_lt _ (Nat.zero_lt_of_lt hb))
      (traced_next p) (traced_next s) (traced_match thin ha hb p s e)
    have hi : 10*a/q = 10*b/r := by
      rw [← block _ _ (m:=81920) (by decide) (by decide),e,
          block _ _ (w:=10) (by decide) (by decide)]
    have u : 10^(k+1)*(a*r) = 10^k*((10*a%q)*r) + 10^k*(q*r)*(10*a/q) := by
      calc
        _ = 10^k*((10*a)*r) := by rw [Nat.pow_succ];ring
        _ = 10^k*((10*a%q+q*(10*a/q))*r) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    have v : 10^(k+1)*(b*q) = 10^k*((10*b%r)*q) + 10^k*(q*r)*(10*b/r) := by
      calc
        _ = 10^k*((10*b)*q) := by rw [Nat.pow_succ];ring
        _ = 10^k*((10*b%r+r*(10*b/r))*q) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [u,v,hi,Nat.add_right_comm (10^k*((10*b%r)*q))]
    exact Nat.add_lt_add_right h _

theorem traced_equal (thin : Thin M) {a q b r : Nat} (ha : a < q) (hb : b < r)
    (p : Traced M a q) (s : Traced M b r) (e : atGrid a q = atGrid b r) :
    a*r = b*q := by
  have le {x y z : Nat} (h : 10^z*x < 10^z*y+z) : x ≤ y := by
    by_contra t
    have m := Nat.mul_le_mul_left (10^z) (show y+1 ≤ x by omega)
    rw [Nat.mul_add, Nat.mul_one] at m
    have n := Nat.lt_two_pow_self (n:=z)
    have : 2^z ≤ 10^z := Nat.pow_le_pow_left (by decide) _
    omega
  exact Nat.le_antisymm (le (scaled_lt thin (q*r) ha hb p s e)) (le (scaled_lt thin (r*q) hb ha s p e.symm))

theorem rotate {A : Nat → Nat → Prop} (C : Closed A) {a q : Nat} (h : A a q) :
    A (10*a%q) q := by
  have g := C.fwd (C.fwd h (Or.inl rfl)) (Or.inr rfl)
  rw [Nat.mul_mod_mod,← Nat.mul_assoc, show (5:Nat)*2=10 by decide] at g
  exact g

theorem traces {A : Nat → Nat → Prop} (C : Closed A) {a q : Nat} (h : A a q) :
    Traced (sieve 33) a q := by
  intro j
  apply survives C
  induction j with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt (C.bound h)]
  | succ j ih => rw [Nat.pow_succ',Nat.mul_assoc,← Nat.mul_mod_mod];exact rotate C ih

def Represented (a q : Nat) := ∃ b r, Listed b r ∧ a*r = b*q

theorem classify_traced {a q : Nat} (ha : a < q) (p : Traced (sieve 33) a q) :
    Represented a q := by
  have g := traced_here ha p
  rw [exact_bits] at g
  obtain ⟨b,r,hb,e⟩ := bit_entry entries g
  exact ⟨b,r,hb,traced_equal sieve_thin ha (listed_closed.bound hb) p (traces listed_closed hb) e.symm⟩

theorem classify_closed {A : Nat → Nat → Prop} (C : Closed A) {a q : Nat} (h : A a q) :
    Represented a q := classify_traced (C.bound h) (traces C h)

end DecimalGrid
#print axioms DecimalGrid.gap
#print axioms DecimalGrid.classify_closed
#print axioms DecimalGrid.classify_traced
