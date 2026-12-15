import FirstTwo

/-! Preserving arbitrary objectives on an exactly balanced prefix buys one more row. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p : Point J} {k r : ℕ}

def PrefixObjective (r : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (k : ℕ) (u : Rows J) (p : Point J), Valid p →
    (∀ i, 0 < i → i ≤ r → ∀ c, massAt u p i c = center k) →
    ∀ a : Point J, ∃ w, Refines (test w) p ∧ stat a (test w) ≤ stat a p ∧
      ∀ i : ℕ, 0 < i → i ≤ r → ∀ c, |massAt u (test w) i c - center k| < (i : ℚ)

theorem prefix_one : PrefixObjective 1 := by
  intro J _ k u p hp he a
  obtain ⟨w,hw,ha,h⟩ := one_row hp u (he 1 (by decide) le_rfl) a
  refine ⟨w,hw,ha,?_⟩
  intro i hi hv c
  have : i = 1 := by omega
  simpa [this] using h c

theorem lift_row (hprev : PrefixObjective r) (hp : Valid p) (u : Rows J)
    (h : ∀ i, 0 < i → i ≤ r+1 → ∀ c, massAt u p i c = center k) :
    ∃ w, Refines (test w) p ∧ stat (loss p) (test w) ≤ stat (loss p) p + ↑(r+1 : ℕ) ∧
      ∀ i : ℕ, 0 < i → i ≤ r+1 → ∀ c, |massAt u (test w) i c - center k| < (i : ℚ) := by
  obtain ⟨q,hq,g,hf,ho,hs⟩ := optimize (loss p) hp (front u (r+1))
  simp only [Fintype.card_prod,Fintype.card_fin] at hs
  have he (i : ℕ) (l : 0 < i) (v : i ≤ r+1) (c : Color) : massAt u q i c = center k :=
    (first_two u hp hq hf i l v c).trans (h i l v c)
  obtain ⟨w,hw,ha,h1⟩ := hprev J k u q hq (fun i l v => he i l (by omega)) (loss q)
  have hcost := total_expense hq (show Budget q ((r+1)*2) from hs)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hcost
  refine ⟨w,hw.trans g,by linarith [triangle hp hq w],?_⟩
  intro i hi hv c
  by_cases hn : i ≤ r
  · exact h1 i hi hn c
  have eq : i = r+1 := by omega
  subst i
  apply lt_of_le_of_ne
  · have hd := distance hq (test_valid w) (query u (r+1) c)
    change |massAt u (test w) (r+1) c - massAt u q (r+1) c| ≤ _ at hd
    rw [he _ hi hv c] at hd
    linarith
  · rw [count_id]
    exact no_tie _ _ _

theorem prefix_and_tail (hprev : PrefixObjective r) (hr : r+1 ≤ 4010)
    (hJ : Fintype.card J = 3*k+1) (u : Rows J) :
    ∃ w, ∀ i : ℕ, 0 < i → (i ≤ r+1 ∨ 32080 + 3*(r+1) ≤ i) → ∀ c,
      |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  obtain ⟨p,h⟩ := shrink u (le_refl 4010)
  have hc : avg J = center k := by
    unfold avg center
    rw [hJ]
    push_cast
    ring
  obtain ⟨w,hw,ha,h1⟩ := lift_row hprev h.valid u (k := k)
    (fun i l v c => (h.exactRows i l (by omega) c).trans hc)
  refine ⟨w,?_⟩
  intro i hi h' c
  rcases h' with hl|hl
  · rw [← count_id,hc]
    exact h1 i hi hl c
  by_cases hb : 17*4010 < i
  · rw [← count_id]
    exact h.farRows _ (test_valid w) hw i hb c
  apply lt_of_le_of_ne
  · rw [← count_id]
    have hx := h.nearRows i (by omega) (by omega) c
    have he := total_expense h.valid h.size
    have hd := distance h.valid (test_valid w) (query u i c)
    change |massAt u (test w) i c - massAt u p i c| ≤ _ at hd
    have ht : 32080 + 3*(↑(r+1 : ℕ) : ℚ) ≤ i := by exact_mod_cast hl
    norm_num at hx he
    linarith [abs_sub_le (massAt u (test w) i c) (massAt u p i c) (avg J)]
  · rw [hc]
    exact no_tie _ _ i

theorem two_and_tail (hJ : Fintype.card J = 3*k+1) (u : Rows J) :
    ∃ w, ∀ i : ℕ, 0 < i → (i ≤ 2 ∨ 32086 ≤ i) → ∀ c,
      |(countAt u w i c : ℚ) - avg J| < (i : ℚ) :=
  prefix_and_tail prefix_one (by decide) hJ u

#print axioms prefix_and_tail
#print axioms two_and_tail
end
end Ternary
