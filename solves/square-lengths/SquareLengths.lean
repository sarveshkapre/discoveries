import SquareCount

/-! Length multiplicity. Each exception uses one basic interval, it cannot
use two basic intervals, and its basic interval determines the whole row. -/
namespace SquareTypes
set_option maxHeartbeats 950000

theorem unique_small {N : ℕ} {r : R} (h : Fits N r) :
    0 < r.k ∧ 4*r.k ≤ N ∧ N < 4*r.i ∧ -r.k < r.l ∧ r.l < r.k := by
  rw [characterization] at h
  rcases h with ⟨hd,t,ht,hn,rfl⟩|⟨hp,hd,h⟩
  · simp only [family]; omega
  · rcases h with rfl|rfl|rfl|rfl <;>
      simp only [One,Two,Three,Four,special] <;> omega

theorem uniquely_attached {N : ℕ} {r s : R} (hr : Fits N r) (hs : Fits N s)
    (hk : r.k = s.k) (hl : r.l = s.l) : r = s := by
  rw [characterization] at hr hs
  rcases hr with ⟨hd,t,ht,hn,rfl⟩|⟨hp,hd,h⟩
  · rcases hs with ⟨_,u,_,_,rfl⟩|⟨_,hd',h⟩
    · simp only [family] at hk
      rw [show t=u by omega]
    · rcases h with rfl|rfl|rfl|rfl <;>
        simp only [family,One,Two,Three,Four,special] at hk <;> omega
  · rcases hs with ⟨_,u,hu,hn,rfl⟩|⟨_,_,h'⟩
    · rcases h with rfl|rfl|rfl|rfl <;>
        simp only [family,One,Two,Three,Four,special] at hk <;> omega
    · rcases h with rfl|rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl|rfl
      all_goals first | rfl | (simp only [One,Two,Three,Four,special] at hk hl;omega)

theorem attached_count (N : ℕ) :
    ((extras N).image (fun r => (r.k,r.l))).card = (extras N).card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have e : (a.k,a.l) = (b.k,b.l) := hab
  exact uniquely_attached ((mem_extras N a).mp ha) ((mem_extras N b).mp hb)
    (Prod.mk.inj e).1 (Prod.mk.inj e).2

end SquareTypes
#print axioms SquareTypes.unique_small
#print axioms SquareTypes.attached_count
