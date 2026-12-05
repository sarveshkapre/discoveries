import UniformCollision

/-! A finite entropy bound for simultaneous principal extension by hashing
one coordinate of a joint type class. -/
namespace CsirmazAudit
open Real

theorem typeclass_hash_entropy
    {A B Q G : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype Q]
    [Fintype G] [DecidableEq G] [AddGroup G]
    {V : Q → Type} [∀ q, Fintype (V q)] [∀ q, DecidableEq (V q)]
    {n : ℕ} (word : Fin n → A) (coord : A → B) (view : (q : Q) → A → V q) :
    letI : Nonempty (TypeClass word) := ⟨⟨word, Equiv.refl _, rfl⟩⟩
    ∃ hash : TypeClass (coord ∘ word) → G, ∀ q,
      let joint := fun a ↦ (view q a, coord a);
      -log ((Fintype.card Q : ℝ) *
        (1 / Fintype.card (TypeClass (joint ∘ word)) +
         1 / ((Fintype.card (TypeClass (view q ∘ word)) : ℝ) * Fintype.card G))) ≤
      entropy (margin (fun x : TypeClass word ↦
        (TypeClass.project word (view q) x, hash (TypeClass.project word coord x)))
          (uniformLaw (TypeClass word)).prob) := by
  classical
  let T := TypeClass word
  have : Nonempty T := ⟨⟨word, Equiv.refl _, rfl⟩⟩
  let H := TypeClass (coord ∘ word) → G
  let p (q : Q) := TypeClass.project word (view q)
  let a := TypeClass.project word coord
  let c (q : Q) (h : H) := collisionPairs (fun x : T ↦ (p q x, h (a x)))
  let b (q : Q) := collisionPairs (fun x : T ↦ (p q x, a x))
  let target (q : Q) := b q + collisionPairs (p q) / Fintype.card G
  have positive_pairs {W : Type} [DecidableEq W] (g : T → W) : 0 < collisionPairs g := by
    unfold collisionPairs
    refine Finset.sum_pos (fun x _ ↦ ?_) Finset.univ_nonempty
    apply lt_of_lt_of_le zero_lt_one
    have point := Finset.single_le_sum
      (f := fun y : T ↦ if g x = g y then (1 : ℝ) else 0)
      (fun y _ ↦ by split <;> positivity) (Finset.mem_univ x)
    simpa using point
  have positive (q : Q) : 0 < target q :=
    add_pos_of_pos_of_nonneg (positive_pairs _) (div_nonneg (positive_pairs _).le (Nat.cast_nonneg _))
  have hnonneg (q : Q) (h : H) : 0 ≤ c q h := (positive_pairs _).le
  have hpos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have average (q : Q) : ∑ h, c q h ≤ (Fintype.card H : ℝ) * target q := by
    rw [mul_comm]
    exact (div_le_iff₀ hpos).1 (expected_extension_collision (p q) a)
  obtain ⟨hash,h⟩ := choose_hash c target hnonneg positive average
  refine ⟨hash, fun q ↦ ?_⟩
  dsimp only
  let joint (z : A) := (view q z, coord z)
  have eq_pairs : b q = collisionPairs (TypeClass.project word joint) := by
    unfold b collisionPairs
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have equiv : (p q x, a x) = (p q y, a y) ↔
        TypeClass.project word joint x = TypeClass.project word joint y := by
      constructor
      · intro eq
        have p_eq := congrArg Subtype.val (congrArg Prod.fst eq)
        have a_eq := congrArg Subtype.val (congrArg Prod.snd eq)
        apply Subtype.ext
        funext i
        exact Prod.ext (congrFun p_eq i) (congrFun a_eq i)
      · intro eq
        apply Prod.ext <;> apply Subtype.ext <;> funext i
        · exact congrArg Prod.fst (congrFun (congrArg Subtype.val eq) i)
        · exact congrArg Prod.snd (congrFun (congrArg Subtype.val eq) i)
    simp only [equiv]
  let N : ℝ := Fintype.card T
  have npos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have cle := h q
  have count (q : Q) : 0 < (Fintype.card (TypeClass (view q ∘ word)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨_, Equiv.refl _, rfl⟩⟩)
  have jpos : 0 < (Fintype.card (TypeClass (joint ∘ word)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨_, Equiv.refl _, rfl⟩⟩)
  have gpos : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have upper :
      c q hash / N^2 ≤ (Fintype.card Q : ℝ) *
        (1 / Fintype.card (TypeClass (joint ∘ word)) +
         1 / ((Fintype.card (TypeClass (view q ∘ word)) : ℝ) * Fintype.card G)) := by
    have norm := div_le_div_of_nonneg_right cle (sq_nonneg N)
    refine norm.trans_eq ?_
    unfold target p
    rw [eq_pairs, typeclass_collisionPairs, typeclass_collisionPairs]
    change (Fintype.card Q : ℝ) * (N^2 / _ + N^2 / _ / _) / N^2 = _
    field_simp [npos.ne', (count q).ne', jpos.ne', gpos.ne']
  have cpos : 0 < c q hash / N^2 := div_pos (positive_pairs _) (pow_pos npos 2)
  exact (neg_le_neg (Real.log_le_log cpos upper)).trans
    (entropy_from_uniform_collisions (fun x : T ↦ (p q x, hash (a x))))

#print axioms typeclass_hash_entropy
end CsirmazAudit
