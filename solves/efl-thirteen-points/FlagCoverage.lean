import BlockCount

/-! A completeness test for a collection of labeled designs, using
counts of incidences between consecutive layers. No canonical form is
needed in the statement. -/
namespace Thirteen

def Link (p q : ListOfBlocks) (t : ℕ) : Prop :=
  admissible p ∧ admissible q ∧ p.card = t ∧
  ∃ b ∈ q, (∀ e ∈ q, b.card ≤ e.card) ∧ p = q.erase b

theorem previous {q : ListOfBlocks} (h : admissible q) (t : ℕ) (hc : q.card=t+1) :
    ∃ p, Link p q t := by
  obtain ⟨b,hb,hm⟩ := Finset.exists_min_image q Finset.card
    (Finset.card_pos.mp (by omega))
  have hs : ((q.erase b : ListOfBlocks) : Family) ⊆ (q : Family) :=
    fun _ he => (Finset.mem_erase.mp he).2
  have ha : admissible (q.erase b : ListOfBlocks) :=
    ⟨h.1.restrict hs, fun e he => h.2 e (hs he)⟩
  exact ⟨q.erase b,ha,h,by rw [Finset.card_erase_of_mem hb,hc];omega,b,hb,hm,rfl⟩

abbrev Flag := ListOfBlocks × ListOfBlocks

noncomputable def flags (t : ℕ) : Finset Flag := by
  classical
  exact Finset.univ.filter fun e : Flag => Link e.1 e.2 t

theorem in_flags {t : ℕ} {e : Flag} : e ∈ flags t ↔ Link e.1 e.2 t := by
  classical
  simp [flags]

noncomputable def retained (t : ℕ) (K : Set ListOfBlocks) (side : Flag → ListOfBlocks) :
    Finset Flag := by
  classical
  exact (flags t).filter fun e => side e ∈ K

theorem in_retained {t : ℕ} {e : Flag} {K : Set ListOfBlocks} {side : Flag → ListOfBlocks} :
    e ∈ retained t K side ↔ Link e.1 e.2 t ∧ side e ∈ K := by
  classical
  simp [retained,in_flags]

def Balance (K : Set ListOfBlocks) :=
  ∀ t < 26, (retained t K Prod.fst).card = (retained t K Prod.snd).card

attribute [local irreducible] retained flags
theorem exhaustive {K : Set ListOfBlocks} (h₀ : ∅ ∈ K) (h : Balance K)
    {q : ListOfBlocks} (hq : admissible q) : q ∈ K := by
  have all (n : ℕ) (hle : n ≤ 26) (y : ListOfBlocks)
      (hy : admissible y) (hc : y.card = n) : y ∈ K := by
    induction n generalizing y with
    | zero => rwa [Finset.card_eq_zero.mp hc]
    | succ t ih =>
      have ht : t < 26 := hle
      have sub : retained t K Prod.snd ⊆ retained t K Prod.fst := by
        intro e he
        have hf := ((in_retained (t:=t) (K:=K) (side:=Prod.snd) (e:=e)).mp he).1
        exact (in_retained (t:=t) (K:=K) (side:=Prod.fst) (e:=e)).mpr ⟨hf,ih (Nat.le_of_succ_le hle) _ hf.1 hf.2.2.1⟩
      have eq := Finset.eq_of_subset_of_card_le sub (h t ht).le
      obtain ⟨x,hx⟩ := previous hy t hc
      have he : (x,y) ∈ retained t K Prod.fst :=
        (in_retained (t:=t) (K:=K) (side:=Prod.fst) (e:=(x,y))).mpr ⟨hx,ih (Nat.le_of_succ_le hle) _ hx.1 hx.2.2.1⟩
      rw [← eq] at he
      exact ((in_retained (t:=t) (K:=K) (side:=Prod.snd) (e:=(x,y))).mp he).2
  exact all q.card (at_most hq) q hq rfl

end Thirteen
#print axioms Thirteen.previous
#print axioms Thirteen.exhaustive
