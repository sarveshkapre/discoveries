import CyclicDecimal

namespace DecimalGrid

/-- Numerator, denominator, order of 10, order of 2, number of doubling cycles. -/
abbrev Orbit := Nat × Nat × Nat × Nat × Nat
def orbits : List Orbit :=
  [(1,99,2,30,2),
   (1,33,2,10,2),
   (1,11,2,10,1),
   (1,37,3,36,1),
   (1,27,3,18,1),
   (1,41,5,20,1),
   (3,41,5,20,1),
   (1,91,6,12,6),
   (1,63,6,6,6),
   (1,39,6,12,1),
   (1,21,6,6,2),
   (1,13,6,12,1),
   (1,7,6,3,2),
   (7,39,6,12,1),
   (1,73,8,9,8),
   (1,81,9,54,1),
   (1,51,16,8,4),
   (13,399,18,18,2),
   (1,19,18,18,1),
   (37,399,18,18,2),
   (7,129,21,14,3),
   (1,23,22,11,2),
   (7,641,32,64,1),
   (11,641,32,64,1),
   (37,1923,32,64,1),
   (71,1923,32,64,1),
   (7,381,42,14,6),
   (9,251,50,50,1)]

def oneOrbit (p : Orbit) :=
  let (a,q,_,v,k) := p
  (List.range k).flatMap fun j =>
    (List.range v).map fun i => (10^j*2^i*a%q,q)

def orderOK (q m u : Nat) :=
  decide (0 < u) && decide (m^u%q = 1) &&
  (List.range u).all fun j => decide (j = 0 ∨ m^j%q ≠ 1)

def orbitOK (p : Orbit) :=
  let (a,q,u,v,k) := p
  decide (0 < a ∧ a < q ∧ 0 < k) && orderOK q 10 u && orderOK q 2 v &&
    (List.range v).any fun i => decide (10^k%q = 2^i%q)

/-- Stable binary partitions put the pairs in denominator-first order.
    Only preservation of the multiset is needed in the soundness proof. -/
def bitAt (i : Nat) (p : Nat × Nat) := (2048*p.2+p.1).testBit i

def radix (xs : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => xs
  | k+1 =>
    let ys := radix xs k
    ys.filter (fun p => !bitAt k p) ++ ys.filter (bitAt k)

theorem radix_perm (xs : List (Nat × Nat)) (n : Nat) : xs.Perm (radix xs n) := by
  have split (k : Nat) (ys : List (Nat × Nat)) :
      ys.Perm (ys.filter (fun p => !bitAt k p) ++ ys.filter (bitAt k)) := by
    induction ys with
    | nil => simp
    | cons p ys ih =>
      cases e : bitAt k p with
      | false =>
        simp only [List.filter_cons,e, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
          List.cons_append]
        exact ih.cons p
      | true =>
        simp only [List.filter_cons,e, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
        exact (ih.cons p).trans List.perm_middle.symm
  induction n with
  | zero => exact .refl xs
  | succ n ih => exact ih.trans (split n _)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem orbits_ok : orbits.length = 28 ∧ orbits.all orbitOK = true := by decide +kernel

theorem sorted_table : radix (orbits.flatMap oneOrbit) 22 = entries := by decide +kernel

theorem orbit_table : (orbits.flatMap oneOrbit).Perm entries := by
  rw [← sorted_table]
  exact radix_perm _ _

theorem orbit_distinct : (orbits.flatMap oneOrbit).Nodup := orbit_table.nodup_iff.mpr distinct

/-- Every listed pair occurs at some positive integer width. -/
theorem row_widths : rows.all (fun p =>
    (List.range 50).any fun w => decide (p.1 ∣ (10^(w+1)-1))) = true := by decide +kernel

theorem realized {b r : Nat} (h : Listed b r) :
    ∃ w a q : Nat, 10^(w+1) = q+1 ∧ a < q ∧ a*r=b*q ∧ Forever a q := by
  obtain ⟨bits,hr,lt,_⟩ := listed_iff.mp h
  have hit := List.all_eq_true.mp row_widths _ hr
  simp only [List.any_eq_true,decide_eq_true_eq] at hit
  obtain ⟨w,_,u,hu⟩ := hit
  change 10^(w+1)-1 = r*u at hu
  have g : 1 < 10^(w+1) := by
    rw [Nat.pow_succ]
    have := Nat.pow_pos (show 0 < 10 by decide) (n:=w)
    omega
  have e : 10^(w+1) = r*u+1 := by omega
  have pu : 0 < u := by
    by_contra hn
    rw [show u=0 by omega,Nat.mul_zero] at e
    omega
  have bl := Nat.mul_lt_mul_of_pos_right lt pu
  have cross : b*u*r = b*(r*u) := by ring
  exact ⟨w,b*u,r*u,e,bl,cross,rep_forever bl ⟨b,r,h,cross⟩⟩

end DecimalGrid
#print axioms DecimalGrid.orbits_ok
#print axioms DecimalGrid.orbit_table
#print axioms DecimalGrid.orbit_distinct
#print axioms DecimalGrid.realized
