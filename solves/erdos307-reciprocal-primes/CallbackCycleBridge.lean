import CallbackProductDerivative
import SingleTailQuartic

/-!
# Genuine-cycle to concrete callback bridge

This module composes the mathematical single-tail partition-return theorem
with the source-shaped concrete `UInt64` callback theorem.  The remaining
premises identify the concrete selected/omitted streams with the mathematical
partition data.
-/

namespace Erdos307CallbackCycleBridge

open Erdos307CallbackFold

/-- Any genuine derivative-cycle partition represented by the two concrete
streams must pass the concrete fixed-width callback. -/
theorem genuine_cycle_implies_concrete_uint64_callback
    (selected omitted : List UInt64)
    {D m b mPrime bPrime q : ℕ}
    (selectedProduct :
      m = (selected.map UInt64.toNat).prod)
    (omittedProduct :
      b = (omitted.map UInt64.toNat).prod)
    (selectedDerivative :
      mPrime = listDerivative (selected.map UInt64.toNat))
    (omittedDerivative :
      bPrime = listDerivative (omitted.map UInt64.toNat))
    (D_factorization : D = m * b)
    (outgoing_cycle : b = m + q * mPrime)
    (return_cycle : bPrime = q * m) :
    uint64Accepts selected omitted := by
  have returnEquation :
      mPrime * bPrime + m ^ 2 = D :=
    Erdos307SingleTail.tail_partition_return_equation
      D_factorization outgoing_cycle return_cycle
  rw [D_factorization] at returnEquation
  apply exact_products_and_derivatives_imply_concrete_uint64_callback
  simpa [selectedProduct, omittedProduct, selectedDerivative,
    omittedDerivative, add_comm] using returnEquation

end Erdos307CallbackCycleBridge
