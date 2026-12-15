import CrownBudget

/-! Local conditions for an irrevocable color. The external lists omit the
    hub, common to both sides. An extension preserves all previous moves. -/
namespace CrownGuard
variable {n k : ℕ}

structure Bank (n k : ℕ) where
  val : Fin n → Option (Fin k)
  ext : Fin n → Finset (Fin k)

def valid (x y : Bank n k) (b : Fin k) : Prop :=
  ∀ i c, x.val i = some c →
    c ≠ b ∧ c ∉ x.ext i ∧ ∀ j, i ≠ j → y.val j ≠ some c

def later (x z : Bank n k) : Prop :=
  (∀ i c, x.val i = some c → z.val i = some c) ∧ ∀ i, x.ext i ⊆ z.ext i

def excluded (y : Bank n k) (i : Fin n) (c : Fin k) : Prop :=
  c ∈ y.ext i ∨ ∃ a, y.val i = some a ∧ a ≠ c

def guard (x y : Bank n k) (c : Fin k) : Prop :=
  ∃ i, x.val i = some c ∧ excluded y i c

def available (x y : Bank n k) (b : Fin k) (i : Fin n) (c : Fin k) : Prop :=
  x.val i = none ∧ c ≠ b ∧ c ∉ x.ext i ∧ ∀ j, i ≠ j → y.val j ≠ some c

theorem persists {x y x' y' : Bank n k} {c : Fin k}
    (gx : guard x y c) (hx : later x x') (hy : later y y') : guard x' y' c := by
  obtain ⟨i,hi,h⟩ := gx
  refine ⟨i,hx.1 i c hi,?_⟩
  rcases h with he|⟨a,hv,ha⟩
  · exact Or.inl (hy.2 i he)
  · exact Or.inr ⟨a,hy.1 _ _ hv,ha⟩

theorem silent {x y : Bank n k} {c b : Fin k} (gx : guard x y c)
    (hx : valid x y b) (hy : valid y x b) :
    c ≠ b ∧ ∀ j, y.val j ≠ some c := by
  obtain ⟨i,hi,he⟩ := gx
  refine ⟨(hx _ _ hi).1,?_⟩
  intro j hj
  by_cases eq : i = j
  · subst j
    rcases he with h|⟨a,hv,ha⟩
    · exact (hy _ _ hj).2.1 h
    · exact ha (Option.some.inj (hv.symm.trans hj))
  · exact (hx _ _ hi).2.2 j eq hj

theorem always_playable {x y : Bank n k} {b : Fin k} (hx : valid x y b)
    (hy : valid y x b) {R : Finset (Fin k)} (guards : ∀ c ∈ R, guard x y c)
    (i : Fin n) (hv : x.val i = none) (room : (x.ext i).card < R.card) :
    ∃ c ∈ R, available x y b i c := by
  obtain ⟨c,mem,ne⟩ := CrownBudget.reserve R (x.ext i) room
  obtain ⟨nb,miss⟩ := silent (guards _ mem) hx hy
  exact ⟨c,mem,hv,nb,ne,fun j _ => miss j⟩

/-- If the mate is already colored differently, the new color is permanent. -/
theorem split_pair {x y : Bank n k} {a c : Fin k} {i : Fin n}
    (hx : x.val i = some c) (hy : y.val i = some a) (diff : a ≠ c) :
    guard x y c ∧ guard y x a :=
  ⟨⟨i,hx,Or.inr ⟨a,hy,diff⟩⟩,⟨i,hy,Or.inr ⟨c,hx,diff.symm⟩⟩⟩

theorem planted {x y : Bank n k} {c : Fin k} {i : Fin n}
    (hy : y.val i = some c) (obstruction : c ∈ x.ext i) : guard y x c :=
  ⟨i,hy,Or.inl obstruction⟩

/-- Classify the position after a probe color is put on a neighbor of
    x_i and Bob makes one move. A fresh color cannot equal the hub's. -/
theorem alternatives (x y : Bank n k) {c b : Fin k} {i : Fin n}
    (different : c ≠ b) (plantedHere : c ∈ x.ext i) :
    (x.val i ≠ none ∨ y.val i ≠ none) ∨
    (∃ j, j ≠ i ∧ x.val j = some c) ∨
    c ∈ y.ext i ∨ (available y x b i c ∧ excluded x i c) := by
  by_cases hx : x.val i = none
  · by_cases hy : y.val i = none
    · by_cases both : ∃ j, j ≠ i ∧ x.val j = some c
      · exact Or.inr (Or.inl both)
      · by_cases used : c ∈ y.ext i
        · exact Or.inr (Or.inr (Or.inl used))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨hy,different,used,
            fun j ne h => both ⟨j,ne.symm,h⟩⟩, Or.inl plantedHere⟩))
    · exact Or.inl (Or.inr hy)
  · exact Or.inl (Or.inl hx)

theorem repeated_probes {a : ℕ} (probes : Fin (a+1) → Fin k)
    (fresh : Function.Injective probes) (blocked : Finset (Fin k))
    (limit : blocked.card ≤ a) : ∃ i, probes i ∉ blocked := by
  by_contra! h
  have b := Finset.card_le_card (show Finset.univ.image probes ⊆ blocked by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact h i)
  rw [Finset.card_image_of_injective _ fresh, Finset.card_univ, Fintype.card_fin] at b
  omega

#print axioms persists
#print axioms silent
#print axioms always_playable
#print axioms split_pair
#print axioms planted
#print axioms alternatives
#print axioms repeated_probes
end CrownGuard
