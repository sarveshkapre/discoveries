import Through40

/-! Tokushige, Section 3.2. All three shifts are applied to the *same* word w. -/
namespace Ternary.Quad
open Finset
noncomputable section
variable {J : Type} [Fintype J]

def hamming (u w : J → Color) : ℕ := (univ.filter fun x => u x ≠ w x).card

def f (u w : J → Color) : ℚ :=
  |2*(Fintype.card J : ℚ)/3 - (hamming u w : ℚ)|

def g (u w : J → Color) : ℚ :=
  max (f u w) (max (f u (fun x => w x + 1)) (f u (fun x => w x + 2)))

lemma agreement (u : Rows J) (w : J → Color) (i : ℕ) (c : Color) :
    f (u i) (fun x => w x + c) = |(countAt u w i c : ℚ) - avg J| := by
  have ht := card_filter_add_card_filter_not (s := (univ : Finset J))
    (fun x => w x + c = u i x)
  rw [card_univ] at ht
  have e : countAt u w i c + hamming (u i) (fun x => w x + c) = Fintype.card J := by
    unfold countAt hamming
    simpa only [ne_comm (a := u i _),Ne] using ht
  have t : (countAt u w i c : ℚ) + (hamming (u i) (fun x => w x + c) : ℚ) =
      (Fintype.card J : ℚ) := by exact_mod_cast e
  unfold f avg
  congr 1
  linarith

lemma all_shifts (u : Rows J) (w : J → Color) (i : ℕ) (r : ℚ) :
    g (u i) w < r ↔ ∀ c : Color, |(countAt u w i c : ℚ) - avg J| < r := by
  simp only [g,max_lt_iff,←agreement]
  constructor
  · rintro ⟨h0,h1,h2⟩ c
    fin_cases c
    · simpa using h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨by simpa using h 0,h 1,h 2⟩

theorem tokushige_except (k : ℕ) (u : Fin (3*k+1) → Fin (3*k+1) → Color) :
    ∃ w, ∀ j : Fin (3*k+1), j.val < 3 ∨ 39 ≤ j.val → g (u j) w < (j.val : ℚ) + 1 := by
  let a : Rows (Fin (3*k+1)) := fun i =>
    if h : i-1 < 3*k+1 then u ⟨i-1,h⟩ else fun _ => 0
  obtain ⟨w,hw⟩ := rows_40 (k := k) (Fintype.card_fin _) a
  refine ⟨w,fun j hj => ?_⟩
  have e := (all_shifts a w (j.val+1) _).mpr (hw (j.val+1) (by omega) (by omega))
  have h : a (j.val+1) = u j := by simp [a]; intro; omega
  rw [h] at e
  push_cast at e
  exact e

/-- Inserting 36 rows after row three gives a uniform additive bound for the whole list. -/
theorem tokushige_slack (k : ℕ) (u : Fin (3*k+1) → Fin (3*k+1) → Color) :
    ∃ w, ∀ j : Fin (3*k+1),
      g (u j) w < (j.val : ℚ) + 1 + (if j.val < 3 then 0 else 36) := by
  let a : Rows (Fin (3*k+1)) := fun i =>
    if h : (if i ≤ 3 then i-1 else i-37) < 3*k+1 then
      u ⟨if i ≤ 3 then i-1 else i-37,h⟩ else fun _ => 0
  obtain ⟨w,hw⟩ := rows_40 (k := k) (Fintype.card_fin _) a
  refine ⟨w,fun j => ?_⟩
  let i := j.val+1+(if j.val < 3 then 0 else 36)
  have h : (if i ≤ 3 then i-1 else i-37) = j.val := by unfold i; split_ifs <;> omega
  have hu : a i = u j := by simp [a,h]; intro; omega
  have e := (all_shifts a w i _).mpr (hw i (by unfold i; omega)
    (by unfold i; split_ifs <;> omega))
  rw [hu] at e
  unfold i at e
  split_ifs at * <;> push_cast at e <;> simpa using e

#print axioms tokushige_except
#print axioms tokushige_slack
end
end Ternary.Quad
