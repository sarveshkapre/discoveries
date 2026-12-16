import Mathlib

/-! Arithmetic and local play for an untouched crown.
    The hub color is fixed. The side functions omit all vertices outside
    the crown. The hypotheses exclude additional colored neighbors of
    either member of an unplayed pair. -/
namespace CrownPairing
variable {n k : ℕ}
abbrev Side (n k : ℕ) := Fin n → Option (Fin k)

def proper (x y : Side n k) (b : Fin k) : Prop :=
  (∀ i, x i ≠ some b ∧ y i ≠ some b) ∧
  (∀ i j, i ≠ j → ∀ z, x i = some z → y j ≠ some z)

def legal (x y : Side n k) (b : Fin k) (i : Fin n) (c : Fin k) : Prop :=
  x i = none ∧ c ≠ b ∧ ∀ j, j ≠ i → y j ≠ some c

theorem mirror {x y : Side n k} {b c : Fin k} {i : Fin n}
    (matchup : x = y) (before : proper x y b) (play : legal x y b i c) :
    legal y (Function.update x i (some c)) b i c ∧
    Function.update x i (some c) = Function.update y i (some c) ∧
    proper (Function.update x i (some c)) (Function.update y i (some c)) b := by
  subst y
  refine ⟨⟨play.1,play.2.1,?_⟩,rfl,?_,?_⟩
  · intro j ne
    simpa [Function.update_of_ne ne] using play.2.2 j ne
  · intro j
    by_cases hj : j = i
    · subst j
      simp [play.2.1]
    · simpa [Function.update_of_ne hj] using before.1 j
  · intro j l h z hj
    by_cases hji : j = i
    · subst j
      have e : c = z := Option.some.inj (by simpa using hj : some c = some z)
      subst z
      simpa [Function.update_of_ne (Ne.symm h)] using play.2.2 l (Ne.symm h)
    rw [Function.update_of_ne hji] at hj
    by_cases hli : l = i
    · subst l
      rw [Function.update_self]
      intro bad
      exact play.2.2 j hji (hj.trans bad.symm)
    rw [Function.update_of_ne hli]
    exact before.2 j l h z hj

theorem completed {x : Side n k} {b : Fin k} (valid : proper x x b)
    (done : ∀ i, ∃ c, x i = some c) : n+1 ≤ k := by
  choose c hc using done
  have inj : Function.Injective c := by
    intro i j h
    by_contra e
    exact valid.2 i j e (c i) (hc i) ((hc j).trans (congrArg some h.symm))
  let f : Option (Fin n) → Fin k := fun a => a.elim b c
  have distinct : Function.Injective f := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        exact (valid.1 j).1 ((hc j).trans (congrArg some (show c j = b from h.symm))) |>.elim
    | some i =>
      cases j with
      | none =>
        exact (valid.1 i).1 ((hc i).trans (congrArg some (show c i = b from h))) |>.elim
      | some j => exact congrArg some (inj h)
  simpa using Fintype.card_le_of_injective f distinct

def extra (h : ℕ) := if h%2 = 1 then 1 else 2
def tailSize (h : ℕ) := 2*h + extra h * (h+1)

theorem even_tail (h : ℕ) : Even (tailSize h) := by
  unfold tailSize extra
  split
  · rw [one_mul]
    exact ⟨h + (h+1)/2, by omega⟩
  · exact ⟨2*h+1, by omega⟩

theorem even_rest (h m : ℕ) : Even (2*(h+1) + m*(2 + tailSize h)) := by
  obtain ⟨t,ht⟩ := even_tail h
  exact ⟨h+1 + m*(1+t), by rw [ht]; ring⟩

theorem nonempty_remainder {m p : ℕ} (even : Even m) (played : Even p)
    (first : p < m) : p+1 < m ∧ Even (p+2) := by
  obtain ⟨i,rfl⟩ := even
  obtain ⟨j,rfl⟩ := played
  exact ⟨by omega, j+1, by omega⟩

#print axioms mirror
#print axioms completed
#print axioms even_tail
#print axioms even_rest
#print axioms nonempty_remainder
end CrownPairing
