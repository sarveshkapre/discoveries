import Mathlib

/-! Packing constraints on a finite abelian quotient of the exponent lattice. -/
namespace RainbowPacking

variable {G : Type*} [AddCommGroup G]

def Rainbow (s : Fin 211 → G) (c : G → Fin 212) : Prop :=
  ∀ g, Function.Injective (fun i => c (g + s i))

theorem separates {s : Fin 211 → G} {c : G → Fin 212} (h : Rainbow s c) (d : Fin 212) :
    Function.Injective (fun z : Fin 211 × {x // c x = d} => s z.1 + z.2.val) := by
  rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ hxy
  change s i + x = s j + y at hxy
  have key : x - s j + s i = y := by
    calc
      _ = s i + x - s j := by abel
      _ = y := by rw [hxy]; abel
  have eq : i = j := by
    apply h (x - s j)
    simp only [key, sub_add_cancel, hx, hy]
  subst j
  have : x = y := add_left_cancel hxy
  exact Prod.ext rfl (Subtype.ext this)

theorem distinct {s : Fin 211 → G} {c : G → Fin 212} (h : Rainbow s c) :
    Function.Injective s := by
  intro x y e
  apply h 0
  simp only [e]

theorem forbidden {s : Fin 211 → G} {c : G → Fin 212} (h : Rainbow s c)
    {x y : G} (hcol : c x = c y) (hne : x ≠ y) (i j : Fin 211) :
    s i - s j ≠ y - x := by
  intro eq
  have a : s i + x = s j + y := by
    calc
      _ = s i - s j + x + s j := by abel
      _ = _ := by rw [eq]; abel
  let u : Fin 211 × {z // c z = c y} := (i,⟨x,hcol⟩)
  let v : Fin 211 × {z // c z = c y} := (j,⟨y,rfl⟩)
  have k : u = v := separates h (c y) a
  exact hne (congrArg (fun p => p.2.val) k)

theorem large_class [Fintype G] {s : Fin 211 → G} {c : G → Fin 212}
    (h : Rainbow s c) :
    ∃ d : Fin 212, 211 * Fintype.card {x // c x = d} ≤ Fintype.card G ∧
      Fintype.card G ≤ 212 * Fintype.card {x // c x = d} := by
  classical
  obtain ⟨d, _, top⟩ := Finset.exists_max_image Finset.univ
    (fun e : Fin 212 => Fintype.card {x // c x = e}) Finset.univ_nonempty
  refine ⟨d, ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective _ (separates h d)
  · calc
      _ = Fintype.card (Σ e : Fin 212, {x // c x = e}) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv c)).symm
      _ = ∑ e : Fin 212, Fintype.card {x // c x = e} := Fintype.card_sigma
      _ ≤ ∑ _e : Fin 212, Fintype.card {x // c x = d} :=
        Finset.sum_le_sum fun e he => top e he
      _ = _ := by simp

theorem short_list {q r : ℕ} (pos : 0 < q) (short : q < 846)
    (a : 211*r ≤ q) (b : q ≤ 212*r) :
    (r = 1 ∧ (q = 211 ∨ q = 212)) ∨
    (r = 2 ∧ (q = 422 ∨ q = 423 ∨ q = 424)) ∨
    (r = 3 ∧ (q = 633 ∨ q = 634 ∨ q = 635 ∨ q = 636)) ∨
    (r = 4 ∧ (q = 844 ∨ q = 845)) := by omega

#print axioms forbidden
#print axioms separates
#print axioms large_class
#print axioms short_list

end RainbowPacking
