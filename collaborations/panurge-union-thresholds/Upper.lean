import Generators
import Six
open Finset
namespace Panurge
variable {k t : ℕ}
noncomputable def Model.system (M : Model k 5) : System k where
  U := M.U
  D := M.D
  cl := M.cl
  empty := M.bot
  bot := M.fixed M.empty
  vertex := fun _ h => M.vertex h
  lower := fun h hb => M.lower h hb
  ext := fun ha => M.ext (M.gen.mp ha).1
  ground := fun ha => M.ground _ (M.gen.mp ha).2.1
  mono := fun hb h => M.least (M.gen.mp hb).2.1 h
  price := by
    intro W hw h
    rw [M.count]
    apply M.price hw
    rcases h with h|⟨A,ha,rfl⟩
    · exact .inl h
    · exact .inr (M.gen.mp ha).2.1

theorem force {N : ℕ} (h : ∀ M : Model k t, M.G.card ≤ N) :
    Works (t+1) k (N+1) := by
  intro F hf many
  let L := F.filter (fun A => k ≤ A.card)
  have closed : Closed L := by
    intro A ha B hb
    exact mem_filter.mpr ⟨hf _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,
      (mem_filter.mp ha).2.trans (card_le_card subset_union_left)⟩
  by_contra bad
  have safe : ∀ K : Finset ℕ, K.card = k → (L.filter fun A => K ⊆ A).card ≤ t := by
    intro K hk
    by_contra! ht
    obtain ⟨T,hs,hT⟩ := exists_subset_card_eq ht
    exact bad ⟨T,fun _ ha => (mem_filter.mp (mem_filter.mp (hs ha)).1).1,hT,
      K,hk.ge,fun _ ha => (mem_filter.mp (hs ha)).2⟩
  obtain ⟨M,eq⟩ := compress closed (card_pos.mp (Nat.zero_lt_of_lt many))
    (fun _ ha => (mem_filter.mp ha).2) safe
  exact (Nat.not_le_of_gt many) (eq ▸ h M : L.card ≤ N)

theorem six_works (k : ℕ) : Works 6 k (1 + (k+2) + (k+2).choose 2 + 1 + 1) := by
  apply force (t := 5)
  intro M
  rw [← M.card_eq]
  exact M.system.six_upper
#print axioms six_works
end Panurge
