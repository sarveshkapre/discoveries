import GridClass
import GridLayers

namespace DecimalGrid

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem bucket_one {i : Nat} (h : Has (encode candidates) i) : bucket i = 2^(i%10) := by
  obtain ⟨b,r,hb,e⟩ := bit_entry candidates h
  subst i
  exact of_decide_eq_true (List.all_eq_true.mp clear_buckets _ hb)

theorem candidate_thin : Thin (encode candidates) := by
  intro i j u v e
  have m : bucket i = bucket j := by unfold bucket;rw [e]
  rw [bucket_one u,bucket_one v] at m
  rcases Nat.lt_trichotomy (i%10) (j%10) with l|l|l
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) l
    omega
  · omega
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) l
    omega

theorem entry_bit (xs : List (Nat × Nat)) {b r : Nat} (h : (b,r) ∈ xs) :
    Has (encode xs) (atGrid b r) := by
  induction xs with
  | nil => simp at h
  | cons p xs ih =>
    obtain ⟨c,d⟩ := p
    rw [encode]
    rcases List.mem_cons.mp h with e|t
    · cases e
      apply keepL
      simpa using leftBit (atGrid b r) (show Has 1 0 by unfold Has; decide)
    · exact keepR _ (ih t)

theorem extra_check : extra.all (fun p =>
    decide (p.1 < p.2) && decide ((10*p.1%p.2,p.2) ∈ extra) &&
    (List.range 16).any (fun j =>
      decide ((100*((10^j*(2^22*p.1))%p.2)/p.2)%11 = 0))) = true := by decide +kernel

theorem extra_data {b r : Nat} (h : (b,r) ∈ extra) :
    b < r ∧ (10*b%r,r) ∈ extra ∧ ∃ j : Nat, (100*((10^j*(2^22*b))%r)/r)%11=0 := by
  have k := List.all_eq_true.mp extra_check _ h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at k
  obtain ⟨j,_,e⟩ := k.2
  exact ⟨k.1.1,k.1.2,j,e⟩

theorem candidate_data {b r : Nat} (h : (b,r) ∈ candidates) :
    b < r ∧ (10*b%r,r) ∈ candidates := by
  rcases List.mem_append.mp h with l|l
  · exact ⟨listed_closed.bound l,List.mem_append.mpr (Or.inl (rotate listed_closed l))⟩
  · exact ⟨(extra_data l).1,List.mem_append.mpr (Or.inr (extra_data l).2.1)⟩

theorem tracked {b r : Nat} (h : (b,r) ∈ candidates) : Traced (encode candidates) b r := by
  intro j
  apply entry_bit
  induction j with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt (candidate_data h).1]
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,← Nat.mul_mod_mod]
    exact (candidate_data ih).2

/-- Equality of fractions survives multiplication on the circle. -/
theorem cross_mod {a q b r : Nat} (m : Nat) (e : a*r = b*q) :
    (m*a%q)*r = (m*b%r)*q := by
  rw [← Nat.mul_mod_mul_right, ← Nat.mul_mod_mul_right, Nat.mul_assoc, Nat.mul_assoc,
      e,Nat.mul_comm q r]

theorem cross_digits {a q b r : Nat} (hq : 0 < q) (hr : 0 < r) (e : a*r = b*q) :
    100*a/q = 100*b/r := by
  calc
    _ = 100*a*r/(q*r) := (Nat.mul_div_mul_right _ _ hr).symm
    _ = 100*b*q/(r*q) := by rw [Nat.mul_assoc, Nat.mul_assoc,e,Nat.mul_comm q r]
    _ = _ := Nat.mul_div_mul_right _ _ hq

theorem middle_from {a q : Nat} (pos : 0 < q) (h : Through a q 37)
    (win : Holds a q 15 (encode candidates)) :
    Represented (2^15*a%q) q := by
  let y := 2^15*a%q
  have hy : y < q := Nat.mod_lt _ pos
  have p : Traced (encode candidates) y q := by
    intro j
    unfold y
    rw [Nat.mul_mod_mod]
    exact win _ ⟨j,rfl⟩
  obtain ⟨b,r,hb,eg⟩ := bit_entry candidates (traced_here hy p)
  have br := (candidate_data hb).1
  have e := traced_equal candidate_thin hy br p (tracked hb) eg.symm
  rcases List.mem_append.mp hb with l|l
  · exact ⟨b,r,l,e⟩
  · obtain ⟨j,hj⟩ := (extra_data l).2.2
    have z := cross_digits pos (Nat.zero_lt_of_lt br) (cross_mod (10^j*2^22) e)
    have g : 10^j*2^22*y%q = 10^j*(2^37*a)%q := by
      unfold y
      rw [Nat.mul_mod_mod,Nat.mul_assoc,← Nat.mul_assoc (2^22),← Nat.pow_add]
    rw [g,Nat.mul_assoc (10^j)] at z
    have bad := h 37 (by decide) _ ⟨j,rfl⟩
    unfold Clear at bad
    rw [z] at bad
    exact False.elim (bad hj)

theorem middle {a q : Nat} (pos : 0 < q) (dec : Decimal q) (h : Through a q 37) :
    Represented (2^15*a%q) q :=
  middle_from pos h (window_bound pos dec h)

end DecimalGrid
#print axioms DecimalGrid.candidate_thin
#print axioms DecimalGrid.extra_check
#print axioms DecimalGrid.middle
