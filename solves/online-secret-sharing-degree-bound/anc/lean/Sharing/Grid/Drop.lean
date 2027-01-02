import Sharing.Grid.Step

/-! # Sum over a matching, then telescope over coordinates
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)
variable {i l : Fin r} {t : ZMod h} {D : FiniteScheme (Fin n)}

def leftOver (D : FiniteScheme (Fin n)) (i l : Fin r) (t : ZMod h) (m : ℕ)
    (a : Address k h) :=
  residual D (e (i,a)) (prior e i l a (window t m a))

def rightOver (D : FiniteScheme (Fin n)) (i l : Fin r) (t : ZMod h) (m : ℕ)
    (b : Address k h) :=
  residual D (e (l,b)) (background e i l (window t m b))

def amount (D : FiniteScheme (Fin n)) (i l : Fin r) (t : ZMod h) (m : ℕ) :=
  (∑ a, leftOver e D i l t m a) + ∑ b, rightOver e D i l t m b

def mass (D : FiniteScheme (Fin n)) (i : Fin r) :=
  ∑ a : Address k h, D.shareEntropy (e (i,a))

theorem through (ok : D.perfect (wins (grid e))) (il : i ≠ l)
    (t0 : (l.val:ZMod h) - (i.val:ZMod h) = t) (nz : t ≠ 0) (m : ℕ) (hm : m ≤ k) :
    amount e D i l t m + (m+1:ℝ)*h^(k+1)*D.secretEntropy ≤ mass e D i + mass e D l := by
  induction m with
  | zero =>
    have u := sum_le_sum (s:=univ) fun a _ ↦ first_step e ok il t0 nz a
    simpa only [sum_add_distrib,sum_const,card_univ,address_count,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_zero,zero_add,one_mul,amount,mass,leftOver,rightOver] using u
  | succ m ih =>
    let j : Fin k := ⟨m,hm⟩
    have move (s : ℕ) : (∑ a, rightOver e D i l t s (advance t j a)) =
        ∑ b, rightOver e D i l t s b :=
      Equiv.sum_comp (Equiv.addRight (shift (some (some j)) t)) (rightOver e D i l t s)
    have drop : amount e D i l t (m+1) + (h:ℝ)^(k+1)*D.secretEntropy ≤ amount e D i l t m := by
      unfold amount
      rw [← move (m+1),← move m]
      have u := sum_le_sum (s:=univ) fun a _ ↦ later_step e ok il t0 nz a j
      simpa only [sum_add_distrib,sum_const,card_univ,address_count,nsmul_eq_mul,
        Nat.cast_pow,leftOver,rightOver,j] using u
    rw [Nat.cast_succ]
    linarith only [drop,ih (by omega)]

theorem last_pair (ok : D.perfect (wins (grid e))) (il : i ≠ l)
    (t0 : (l.val:ZMod h) - (i.val:ZMod h) = t)
    (nz : t ≠ 0) (order : t+t ≠ 0) (a : Address k h) :
    D.secretEntropy + D.secretEntropy ≤ leftOver e D i l t k a + rightOver e D i l t k a := by
  let b := a + shift (some none) t
  apply add_le_add
  · have u := together e il b ((window t k a).erase a) (some none)
    rw [t0,show b - shift (some none) t = a from add_sub_cancel_right _ _] at u
    exact remains ok (subset_insert _ _) (alone e il t0 (final_cross t a nz order)) u
  · apply remains ok (Subset.refl _) (loses e _ _ _)
    exact (paired e il a _).mpr ⟨none,by simp [shift]⟩

/-- Any two parts, even after revealing every other part. -/
theorem two_parts (w : Wide r h) (ok : D.perfect (wins (grid e))) (il : i ≠ l) :
    (k+3:ℝ)*h^(k+1)*D.secretEntropy ≤ mass e D i + mass e D l := by
  obtain ⟨nz,q⟩ := w.distinct il
  have drop := through e ok il rfl nz k le_rfl
  have u := sum_le_sum (s:=univ) fun a _ ↦ last_pair e ok il rfl nz q a
  simp only [sum_const,card_univ,address_count,nsmul_eq_mul,Nat.cast_pow,sum_add_distrib] at u
  unfold amount at drop
  linarith only [drop,u]

end
end Layered
