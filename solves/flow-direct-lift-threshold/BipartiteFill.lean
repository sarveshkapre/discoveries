import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel

/-! Two columns that realize prescribed row sums in an abelian group.
The final two rows have target zero. More columns may be added in
opposite pairs by copying the first column and its negative. -/
namespace DirectLift
variable {G : Type*} [AddCommGroup G]

private lemma split_pair (a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (z : G) : ∃ u v : G, u ≠ 0 ∧ v ≠ 0 ∧ u + v = z := by
  by_cases h : z = a
  · exact ⟨b,z-b,hb,sub_ne_zero.mpr (h.symm ▸ hab : z ≠ b),by abel⟩
  · exact ⟨a,z-a,ha,sub_ne_zero.mpr h,by abel⟩

def legalRows (p : List (G × G)) : Prop := ∀ r ∈ p, r.1 ≠ 0 ∧ r.2 ≠ 0
def targets (p : List (G × G)) : List G := p.map fun r => r.1 + r.2

private lemma initial (a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (z : List G) : ∃ p : List (G × G), legalRows p ∧ targets p = z := by
  induction z with
  | nil => exact ⟨[], by simp [legalRows], rfl⟩
  | cons x z ih =>
    obtain ⟨u,v,l,r,e⟩ := split_pair a b ha hb hab x
    obtain ⟨p,hp,hz⟩ := ih
    refine ⟨(u,v)::p, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨l,r⟩
      · exact hp w hw
    · exact congrArg₂ List.cons e hz

lemma columns (a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (z : List G) (hz : z.sum = 0) :
    ∃ p : List (G × G), legalRows p ∧ targets p = z ++ [0,0] ∧
       (p.map Prod.fst).sum = 0 ∧ (p.map Prod.snd).sum = 0 := by
  obtain ⟨p,hp,e⟩ := initial a b ha hb hab z
  have zero : (p.map Prod.fst).sum + (p.map Prod.snd).sum = 0 := by
    rw [← List.sum_map_add]
    change (targets p).sum = 0
    rw [e,hz]
  obtain ⟨u,v,l,r,w⟩ := split_pair a b ha hb hab (-(p.map Prod.fst).sum)
  refine ⟨p ++ [(u,-u),(v,-v)], ?_, ?_, ?_, ?_⟩
  · intro x h
    rcases List.mem_append.mp h with h|h
    · exact hp x h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl
    · exact ⟨l,neg_ne_zero.mpr l⟩
    · exact ⟨r,neg_ne_zero.mpr r⟩
  · simp [targets] at e ⊢
    exact e
  · simp [w]
  · have h : (p.map Prod.snd).sum = -(p.map Prod.fst).sum := by
      rw [eq_neg_iff_add_eq_zero,add_comm]
      exact zero
    simp [h,← w]
    abel

#print axioms columns
end DirectLift
