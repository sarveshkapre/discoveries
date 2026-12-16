import Mathlib

namespace PrimeWalk

section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def single (A : Finset G) := A.filter (fun x => -x ∉ A)

@[simp] theorem in_single {A : Finset G} {x : G} :
    x ∈ single A ↔ x ∈ A ∧ -x ∉ A := Finset.mem_filter

theorem erase_single {A : Finset G} {u : G} (hu : u ∈ single A) :
    single (A.erase u) = (single A).erase u := by
  have h := (in_single.mp hu).2
  ext a
  simp only [in_single, Finset.mem_erase]
  have hr : a ∈ A → -a ≠ u := by
    intro ha e
    rw [← e, neg_neg] at h
    exact h ha
  tauto

theorem add_bound (A : Finset G) (y : G) :
    (single (insert y A)).card ≤ (single A).card + 1 := by
  apply le_trans _ (Finset.card_insert_le y (single A))
  apply Finset.card_le_card
  intro a ha
  simp only [in_single,Finset.mem_insert] at ha ⊢
  tauto

theorem new_step {A : Finset G} {u : G} (hu : u ∈ single A) (v : G) :
    (single (insert v (A.erase u))).card ≤ (single A).card := by
  refine le_trans (add_bound _ _) ?_
  rw [erase_single hu,Finset.card_erase_add_one hu]

theorem repair_pair {A : Finset G} {u v : G}
    (hu : u ∈ single A) (hv : v ∈ A) :
    (single (insert (-u) (A.erase (-v)))).card ≤ (single A).card := by
  have h := in_single.mp hu
  have hne : u ≠ -v := by
    intro e
    apply h.2
    rw [e,neg_neg]
    exact hv
  have hsub : single (insert (-u) (A.erase (-v))) ⊆ insert v ((single A).erase u) := by
    intro a ha
    obtain ⟨ha,hb⟩ := in_single.mp ha
    have ht : u ∈ insert (-u) (A.erase (-v)) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne,h.1⟩)
    rcases Finset.mem_insert.mp ha with e | ha
    · rw [e,neg_neg] at hb
      exact False.elim (hb ht)
    by_cases e : a = v
    · exact Finset.mem_insert.mpr (Or.inl e)
    apply Finset.mem_insert.mpr
    right
    refine Finset.mem_erase.mpr ⟨?_,in_single.mpr ⟨(Finset.mem_erase.mp ha).2,?_⟩⟩
    · rintro rfl
      exact hb (Finset.mem_insert_self ..)
    · intro hn
      exact hb (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨mt neg_inj.mp e,hn⟩))
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  rw [Finset.card_erase_add_one hu]

end

variable {p : ℕ} [Fact p.Prime]

theorem boundary {S : Finset (ZMod p)} {s : ZMod p}
    (hs : s ≠ 0) (h : S.Nonempty) (hg : ∃ b, b ∉ S) :
    ∃ x ∈ S, x+s ∉ S := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hg
  by_contra! hh
  have hall (n : ℕ) : a + n*s ∈ S := by
    induction n with
    | zero => simpa using ha
    | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul, ← add_assoc] using hh _ ih
  apply hb
  simpa [div_mul_cancel₀ _ hs, add_comm a] using hall ((b-a)/s).val

theorem nonempty_single (A : Finset (ZMod p)) (htwo : (2 : ZMod p) ≠ 0)
    (hs : ∑ x ∈ A, x ≠ 0) : (single A).Nonempty := by
  by_contra h
  have hn (a : ZMod p) (ha : a ∈ A) : -a ∈ A := by
    by_contra ho
    exact h ⟨a,in_single.mpr ⟨ha,ho⟩⟩
  apply hs
  refine Finset.sum_involution (fun x _ => -x) (by simp) ?_ hn (by simp)
  intro a _ ha he
  exact ha ((mul_eq_zero.mp (show (2 : ZMod p)*a = 0 by rw [two_mul]; simpa only [he] using neg_add_cancel a)).resolve_left htwo)

end PrimeWalk
#print axioms PrimeWalk.new_step
#print axioms PrimeWalk.repair_pair
#print axioms PrimeWalk.boundary
#print axioms PrimeWalk.nonempty_single
