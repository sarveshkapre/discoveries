import CombinedProduct

/- Balance in the ring of residues modulo p^(2r). An integer exponent
   is read inside this ring via the corresponding natural number. -/
namespace Companion
variable {R : Type*} [CommRing R]

def imbalance (a b c d : R) := b + d - a - c

/-- The linear coefficient from all five products, with H(k)-H(k-j)
    and H(j) written as j times elements of the local ring. -/
def correction (a b c d m H j x y : R) :=
  (b-a)*H + (d-c)*(H-j*x) + m*(j*y)

theorem split_correction (a b c d m H j x y : R) :
    correction a b c d m H j x y =
    imbalance a b c d * H + j*((c-d)*x + m*y) := by
  unfold correction imbalance
  ring

/-- The test at k=1,j=0 isolates the balance. -/
theorem balance_test (N a b c d : R) :
    (1 + N * correction a b c d 0 1 0 0 0 = 1) ↔
    N * imbalance a b c d = 0 := by
  rw [split_correction]
  simp

theorem unit_index (A N u : R) (m : ℕ) (hm : 2 ≤ m) (hN : N*N=0) :
    A*(N*u)^m=0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, ← mul_assoc, killed N A u hN, zero_mul]

theorem balanced_term (A N j J g a b c d H x y : R) (m : ℕ)
    (hm : 1 ≤ m) (hj : j*J=N*g) (hN : N*N=0)
    (hb : N * imbalance a b c d = 0) (xs : List R)
    (hx : xs.sum = correction a b c d (m:R) H j x y) :
    A*J^m * units N xs = A*J^m := by
  rw [linear_units N hN, hx, split_correction]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk, pow_add, pow_one]
  generalize (c-d)*x + (↑(1+k):R)*y = v
  calc
    _ = A*(J*J^k) + A*(J*J^k)*(N*imbalance a b c d)*H +
        A*J^k*N*(j*J)*v := by ring
    _ = A*(J*J^k) + A*J^k*(N*N)*g*v := by rw [hj,hb]; ring
    _ = _ := by rw [hN]; ring

#print axioms split_correction
#print axioms balance_test
#print axioms unit_index
#print axioms balanced_term

end Companion
