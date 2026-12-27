import Rule

open Finset
namespace SignedGreedy

private theorem spacing {i j h : ℕ} (lt : i < j) (same : i % h = j % h) :
    i+h ≤ j := by
  have hi := Nat.mod_add_div i h
  have hj := Nat.mod_add_div j h
  have hd : i / h < j / h := by
    by_contra! rev
    have := Nat.mul_le_mul_left h rev
    omega
  have := Nat.mul_le_mul_left h (show i / h + 1 ≤ j / h from hd)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- Within one residue class mod h, the integer intervals of width w
starting at f i are disjoint. Count their points, keeping the class as a tag. -/
theorem pack (s : Finset ℕ) (f : ℕ → ℤ) (h : ℕ) (w l u : ℤ)
    (hp : 0 < h) (hw : 0 ≤ w) (lu : l ≤ u)
    (bounds : ∀ i ∈ s, l ≤ f i ∧ f i ≤ u)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i+h ≤ j → f i + w ≤ f j) :
    (s.card : ℤ)*w ≤ (h : ℤ) * (u+w-l) := by
  let tag : ℕ × ℤ → ℕ × ℤ := fun p => (p.1 % h, f p.1 + p.2)
  have cnt : (s ×ˢ Ico 0 w).card ≤ (range h ×ˢ Ico l (u+w)).card := by
    apply card_le_card_of_injOn tag
    · rintro ⟨i,z⟩ hz
      obtain ⟨hi, hz⟩ := mem_product.mp hz
      obtain ⟨_, _⟩ := mem_Ico.mp hz
      have := bounds i hi
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt i hp), mem_Ico.mpr (by dsimp [tag] at *; omega)⟩
    · rintro ⟨i,z⟩ hi ⟨j,y⟩ hj heq
      simp only [Finset.mem_coe, mem_product, mem_Ico, tag, Prod.mk.injEq] at hi hj heq
      rcases lt_trichotomy i j with lt | eq | gt
      · have := sep i hi.1 j hj.1 (spacing lt heq.1)
        omega
      · subst j
        have : z = y := by omega
        rw [this]
      · have := sep j hj.1 i hi.1 (spacing gt heq.1.symm)
        omega
  rw [card_product, card_product, card_range] at cnt
  have cnt' := Int.ofNat_le.mpr cnt
  rw [Int.natCast_mul, Int.natCast_mul, Int.card_Ico_of_le _ _ hw,
    Int.card_Ico_of_le _ _ (by omega : l ≤ u+w), sub_zero] at cnt'
  exact cnt'

/-- A consecutive run of skipped candidates requires at least that many blocks. -/
theorem cover (s : Finset ℕ) (f : ℕ → ℤ) (l u : ℤ)
    (hits : ∀ x : ℤ, l < x → x ≤ u → ∃ i ∈ s, f i = x) :
    u-l ≤ (s.card : ℤ) := by
  by_cases lu : l ≤ u
  · have sub : Ioc l u ⊆ s.image f := fun x hx =>
      mem_image.mpr (hits x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)
    have cnt := Int.ofNat_le.mpr ((card_le_card sub).trans card_image_le)
    rw [Int.card_Ioc_of_le _ _ lu] at cnt
    exact cnt
  · omega

end SignedGreedy
