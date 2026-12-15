import Mathlib

namespace SixPointPacking

private def feasible (n q m b a : ℕ) : Prop :=
  let f := n-m
  let l := b-a
  let h := min l (min (f*q*(11/q)) (m*f/5))
  0 < m ∧ m ≤ n ∧ 6*b ≤ 11*n ∧ a ≤ b ∧
    6*a ≤ f*((f-1)/5) ∧ 6*l ≤ 11*m+h ∧ 30*l ≤ m*(m-1)+10*h

private instance (n q m b a : ℕ) : Decidable (feasible n q m b a) := by
  unfold feasible; infer_instance

private def survivor (n q m b : ℕ) : Prop :=
  (n=58 ∨ n=59) ∧ q=7 ∧ m=56 ∧ b=105

private instance (n q m b : ℕ) : Decidable (survivor n q m b) := by
  unfold survivor; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table : ∀ i : Fin 4, ∀ q : Fin 60, 7 ≤ (q:ℕ) → (q:ℕ).Prime →
    ∀ u : Fin 9, ∀ j : Fin 9, ∀ z : Fin 16,
    let n := 56+(i:ℕ)
    let m := (q:ℕ)*(u:ℕ)
    let b := 100+(j:ℕ)
    feasible n q m b (b%q + (q:ℕ)*(z:ℕ)) → survivor n q m b := by
  decide +kernel

/-- Necessary integer profiles for a prime-order symmetry of a six-subset packing.
    Here m counts moved points, b all blocks, a fixed blocks and h mixed blocks.
    The incidence inequalities and orbit divisibilities are explicit hypotheses. -/
theorem prime_orbit_profile {n q m b a h : ℕ}
    (hn : 56 ≤ n ∧ n ≤ 59) (hq : q.Prime) (hlarge : 7 ≤ q)
    (hm : 0 < m ∧ m ≤ n) (hqm : q ∣ m)
    (hb : 100 ≤ b) (hdeg : 6*b ≤ 11*n)
    (ha : a ≤ b) (hqa : a % q = b % q)
    (hfixed : 6*a ≤ (n-m)*((n-m-1)/5))
    (hmixed : h ≤ b-a) (hone : h ≤ (n-m)*q*(11/q))
    (hcross : 5*h ≤ m*(n-m)) (hpoints : 6*(b-a) ≤ 11*m+h)
    (hpairs : 30*(b-a) ≤ m*(m-1)+10*h) :
    (n=58 ∨ n=59) ∧ q=7 ∧ m=56 ∧ b=105 := by
  have hqn := Nat.le_of_dvd hm.1 hqm
  have hq0 : 0 < q := by omega
  have hu : m/q < 9 := (Nat.div_lt_iff_lt_mul hq0).2 (by omega)
  have hz : a/q < 16 := (Nat.div_lt_iff_lt_mul hq0).2 (by omega)
  have hdiv : q*(m/q) = m := Nat.mul_div_cancel' hqm
  have hmod : b%q + q*(a/q) = a := by rw [← hqa, Nat.mod_add_div]
  have hlo : h ≤ min (b-a) (min ((n-m)*q*(11/q)) (m*(n-m)/5)) :=
    le_min hmixed (le_min hone (by omega))
  have hfeas : feasible n q m b a := by
    exact ⟨hm.1,hm.2,hdeg,ha,hfixed,by omega,by omega⟩
  have row := table ⟨n-56,by omega⟩ ⟨q,by omega⟩ hlarge hq
    ⟨m/q,hu⟩ ⟨b-100,by omega⟩ ⟨a/q,hz⟩
  dsimp only at row
  rw [show 56+(n-56)=n by omega, show 100+(b-100)=b by omega, hdiv, hmod] at row
  exact row hfeas

end SixPointPacking

#print axioms SixPointPacking.prime_orbit_profile
