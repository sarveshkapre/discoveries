import Sharing.Lines.Code
import Sharing.Scalar.Code

/-! # Putting the costs together

There is no charge for a future anchor at the last arrival or at a
full arrival. Pairing the batch saves floor(d/2) symbols at full degree.
For an even cap above two, one extra line covers the possible fresh
anchor at d−1 completions. One saved symbol always fits without it.
-/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f p I : Edge n}
  {i j k v w : Fin n}

variable {h : ℕ}

theorem partners_bound (v : Fin n) : #(partners v) ≤ n-2 := by
  by_cases h : Early v
  · let u : Fin n := ⟨n-1,by have := NeZero.ne n; omega⟩
    have nlast : ¬Early u := by change ¬ (n-1)+1 < n; omega
    have ne : v ≠ u := fun eq ↦ nlast (eq ▸ h)
    have sub : partners v ⊆ (univ.erase u).erase v := by
      intro i hi
      obtain ⟨_,a,_,e⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨e,mem_erase.mpr ⟨fun q ↦ nlast (q ▸ a),mem_univ _⟩⟩
    have m : v ∈ univ.erase u := by simp [ne]
    apply (card_le_card sub).trans
    rw [card_erase_of_mem m,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  simp [partners,h]

/-- The only possible overrun is one slot. When it occurs, at least
one list is present, and that list is shorter than the number of lines. -/
theorem batch_budget {r : ℕ} (g : Valid T d) (hd : 2 ≤ d)
    (want : 2*r ≤ d) (extra : 2*r = d → 4 ≤ d → n-2 < h) (v : Fin n) :
    let b := (if Own T v d then 1 else 0) + #(events T v) + r
    b ≤ d ∨ (b ≤ d+1 ∧ 0 < count T d v ∧ n-2 < h) := by
  have le := g.split v
  dsimp only
  rw [event_count]
  by_cases own : Own T v d
  · rw [if_pos own]
    have lt := own.1
    have no : #(back T v) ≠ 1 := fun h ↦ own.2.1 ⟨h, own.2.2⟩
    by_cases ok : 1 + (#(back T v)+1) / 2 + r ≤ d
    · exact .inl ok
    unfold count
    exact .inr ⟨by omega,by omega,extra (by omega) (by omega)⟩
  rw [if_neg own]
  exact .inl (by omega)

theorem ordinary_size (T : Family n) (v : Fin n) (d h : ℕ) :
    #(Ordinary.positions T v d h) =
    ((if #(back T v) = 0 then 1 else 0) + (d-#(back T v)) + 2*#(back T v))*h := by
  have c : #((if (back T v).Nonempty then ∅ else univ) : Finset (Fin h)) =
      if #(back T v) = 0 then h else 0 := by
    by_cases m : (back T v).Nonempty
    · simp [m,(card_pos.mpr m).ne']
    · have a := Nat.eq_zero_of_not_pos (mt card_pos.mp m)
      simp [m,a]
  simp only [Ordinary.positions,card_disjSum,c,card_product,card_range,card_univ,
    Fintype.card_fin,Fintype.card_bool]
  split <;> ring

theorem saving {r : ℕ} (g : Valid T d) (hd : 2 ≤ d) (wh : n-2 ≤ h)
    (want : 2*r ≤ d) (extra : 2*r = d → 4 ≤ d → n-2 < h) (v : Fin n) :
    #(Ordinary.positions T v d h) + #(places T v d) + r ≤ d*(2*h+1) := by
  have k := g.split v
  have coeff :
      ((if #(back T v) = 0 then 1 else 0) + (d-#(back T v)) + 2*#(back T v)) +
       count T d v ≤ d*2 := by
    unfold count
    split <;> omega
  have c := Nat.mul_le_mul_right h coeff
  rw [Nat.add_mul,mul_assoc] at c
  have tabs := Nat.mul_le_mul_left (count T d v) ((partners_bound v).trans wh)
  have x : #((if Own T v d then {()} else ∅) : Finset Unit) = if Own T v d then 1 else 0 := by
    split <;> simp
  rw [ordinary_size,places,card_disjSum,card_disjSum,card_product,card_range,x,
    Nat.mul_add d,Nat.mul_one]
  rcases batch_budget g hd want extra v with ok|⟨one,positive,more⟩
  · omega
  have less := Nat.mul_lt_mul_of_pos_left ((partners_bound v).trans_lt more) positive
  omega

theorem combined (g : Valid T d) (hd : 2 ≤ d) (wh : n-2 ≤ h) (v : Fin n) :
    #(Ordinary.positions T v d h) + #(places T v d) + 1 ≤ d*(2*h+1) :=
  saving g hd wh (by omega) (by omega) v

end
end Extra
