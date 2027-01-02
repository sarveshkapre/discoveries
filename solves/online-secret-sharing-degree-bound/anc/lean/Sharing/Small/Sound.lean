import Sharing.Small.Evidence
import Sharing.Small.Price

/-! # From a checked menu to one perfect policy on every history
-/
namespace ShortTable
open Hyper Finset
noncomputable section

variable {n : ℕ} [NeZero n]

open OnlineLinear Module
variable {T : Family n} {k b : ℕ} {d : Menu n}

/-- Singleton groups receive the secret and are left out of the table. -/
theorem valid_menu (h : Valid T 2) (cost : k ≤ b) (ok : Verified k b d (trim T)) :
    (deal d k b).Works T b := by
  constructor
  · intro e he x z
    by_cases one : #e = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      have t := z i (by simp)
      rw [deal_at,if_pos he] at t
      exact plain_zero x cost t
    have m := card_pos.mpr (h.exists_mem _ he)
    apply ok.read (listOf e) (listed he (by omega)) x
    intro i hi
    have a := member.mp hi
    have no : ({i} : Edge n) ∉ T := by
      intro t
      have q := h.minimal _ t _ he (singleton_subset_iff.mpr a)
      exact one (by rw [←q,card_singleton])
    have t := z i a
    rwa [deal_at,if_neg no] at t
  · intro I no s
    obtain ⟨x,e,t⟩ := ok.private_team I (by
      intro g hg sub
      exact no ⟨_,of_decide_eq_true (List.mem_filter.mp hg).2,sub⟩) s
    refine ⟨x,e,fun i hi ↦ ?_⟩
    have a : ({i} : Edge n) ∉ T := fun q ↦ no ⟨_,q,singleton_subset_iff.mpr hi⟩
    rw [deal_at,if_neg a]
    exact t i hi
  intro i
  exact (Submodule.finrank_le _).trans (by simp)

theorem sufficient (hk : 0 < k) (cost : k ≤ b) (save : b = 2*k-1)
    (unique : ((catalog n).map List.toFinset).Nodup)
    (all : ∀ G ∈ casesOf (catalog n), Verified k b d G) :
    (deal d k b).Uniform 2 b ∧ SymbolBound (n:=n) (fun T ↦ Valid T 2) 2 3 k 1 := by
  have q : (deal d k b).Uniform 2 b := fun T h ↦
    valid_menu h cost (all _ (complete_aux h _ unique))
  refine ⟨q,?_⟩
  have e : Fintype.card (Key k) = Fintype.card F ^ k := by simp [Key]
  have g : 2 ≤ Fintype.card (Key k) := by
    rw [e]
    have m : Fintype.card F = 3 := ZMod.card _
    rw [m]
    exact Nat.succ_le_of_lt (one_lt_pow₀ (by decide : 1 < (3:ℕ)) hk.ne')
  simpa only [F,ZMod.card] using symbols (deal d k b) rfl q g e save

theorem exact_price (h : 2 ≤ n) (ok : SymbolBound (n:=n) (fun T ↦ Valid T 2) 2 3 (n-1) 1)
    (t : ℝ) : universal n 2 t ↔ 2 - 1 / ((n:ℝ)-1) ≤ t := by
  refine ⟨lower h,fun a ↦ ?_⟩
  obtain ⟨D,pos,w⟩ := ok.entropy (by decide) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,Nat.cast_ofNat] at w
  exact ⟨D,pos,fun T hT ↦ ⟨(w T hT).1,fun i ↦ ((w T hT).2 i).trans
    (mul_le_mul_of_nonneg_right a pos.le)⟩⟩

/-- An index for a table, used only in the small menu. The checks below
evaluate the returned packet, so even a collision would be harmless. -/
def index (G : Scene n) : ℕ :=
  (G.map fun e ↦ 2 ^ (e.map fun i ↦ 2 ^ i.val : List ℕ).sum).sum

def bundle (k b : ℕ) (d : Menu n) (rows : List (Scene n × Evidence n)) : Bool :=
  rows.all fun r ↦ certifies k b d r.1 r.2

omit [NeZero n] in
theorem bundle_append (u v : List (Scene n × Evidence n)) :
    bundle k b d (u ++ v) = (bundle k b d u && bundle k b d v) := by
  simp only [bundle,List.all_append]

omit [NeZero n] in
theorem from_bundle {rows : List (Scene n × Evidence n)} (h : bundle k b d rows = true)
    {G : Scene n} (m : G ∈ rows.map Prod.fst) : Verified k b d G := by
  obtain ⟨⟨a,w⟩,q,rfl⟩ := List.mem_map.mp m
  exact ⟨w,List.all_eq_true.mp h _ q⟩

end
end ShortTable
