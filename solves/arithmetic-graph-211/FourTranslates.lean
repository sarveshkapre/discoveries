import TilingProjection

/-! One missing position with four translates. The symmetry pairs
the translates. After ranking the first pair, projection produces
a bijection which still preserves every original additive relation. -/
namespace FourTranslates
variable {G : Type} [AddCommGroup G]

theorem pairs (t : Fin 4 → G) (b : G)
    (inj : Function.Injective t)
    (twice : Function.Injective (fun x : G => x+x))
    (sym : ∀ i, ∃ j, t i + t j = b) :
    (t 0 + t 1 = b ∧ t 2 + t 3 = b) ∨
    (t 0 + t 2 = b ∧ t 1 + t 3 = b) ∨
    (t 0 + t 3 = b ∧ t 1 + t 2 = b) := by
  let hit (i j : Fin 4) := t i + t j = b
  have fixed : ∀ i j, hit i i → hit j j → i = j := by
    intro i j hi hj
    exact inj (twice (hi.trans hj.symm))
  have unique : ∀ i j k, hit i j → hit i k → j = k := by
    intro i j k h g
    exact inj (add_left_cancel (h.trans g.symm))
  have swap : ∀ i j, hit i j → hit j i := by
    intro i j h
    exact (add_comm _ _).trans h
  have ex (i : Fin 4) : hit i 0 ∨ hit i 1 ∨ hit i 2 ∨ hit i 3 := by
    obtain ⟨j,hj⟩ := sym i
    fin_cases j <;> simp [hit] <;> tauto
  change (hit 0 1 ∧ hit 2 3) ∨ (hit 0 2 ∧ hit 1 3) ∨ (hit 0 3 ∧ hit 1 2)
  have e0 := ex 0
  have e1 := ex 1
  have e2 := ex 2
  have e3 := ex 3
  clear ex sym
  grind

theorem rectangle (a b c d : G) (h : a+b = c+d) :
    b = a + (c-a) + (d-a) := by
  calc
    _ = c+d-a := by rw [← h]; abel
    _ = _ := by abel

/-- A rank enumeration of A = S + {0,u}, with first coordinate
    reduced modulo the prime. Its additive law is only needed on A. -/
theorem compressed {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ 2)
    (s : Fin p → G) (e : Fin 2 → G) (zero : e 0 = 0)
    (base : ∃ i, s i = 0)
    (rank : G → ZMod p × Fin 2)
    (bij : Function.Bijective (fun z : Fin p × Fin 2 => rank (s z.1 + e z.2)))
    (add : ∀ i j k l m n, s i + e j + (s k + e l) = s m + e n →
      (rank (s i + e j)).1 + (rank (s k + e l)).1 = (rank (s m + e n)).1) :
    Function.Bijective (fun i => (rank (s i)).1) ∧
    (∀ i j k, s i + s j = s k → (rank (s i)).1 + (rank (s j)).1 = (rank (s k)).1) := by
  obtain ⟨h, hh⟩ := base
  constructor
  · refine TilingProjection.projects (fun i => (rank (s i)).1)
      (fun j => (rank (e j)).1) hp (Equiv.ofBijective _ bij) ?_
    rintro ⟨i,j⟩
    have rel := add i 0 h j i j (by simp [zero, hh])
    change (rank (s i + e j)).1 = (rank (s i)).1 + (rank (e j)).1
    simpa [zero,hh] using rel.symm
  · intro i j k rel
    simpa [zero] using add i 0 j 0 k 0 (by simpa [zero] using rel)

#print axioms FourTranslates.pairs
#print axioms FourTranslates.rectangle
#print axioms FourTranslates.compressed
end FourTranslates
