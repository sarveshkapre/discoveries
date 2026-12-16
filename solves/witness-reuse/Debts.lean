import Echo
namespace Reused
open WitnessDescent WitnessDescent.Gate Finset
open Valley (outside localWalk U)
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {a t N : ℕ}

def needs (u : ℕ → ℤ) (a t : ℕ) := (outside u a t).image (key u)
def tax (u : ℕ → ℤ) (a t : ℕ) := L u (Rise u) a t + (needs u a t).card

lemma next_cost (h : UnitWalk u N) (at' : a ≤ t) (ht : t < N) :
    tax u a t ≤ tax u a (t+1) ∧
    (u (t+1) = u t+1 → tax u a t < tax u a (t+1) ∨ hit (u t) (history u a t) = true) := by
  have sub : needs u a t ⊆ needs u a (t+1) := by
    apply image_mono
    intro i hi
    obtain ⟨j,m⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨Ico_subset_Ico_right (Nat.le_succ _) j,m⟩
  have le := card_le_card sub
  unfold tax L
  rw [sum_Ico_succ_top at']
  constructor
  · unfold lossAt;split <;> omega
  intro up
  by_cases m : Rise u t
  · rw [show lossAt u (Rise u) t = 0 by simp [lossAt,m]]
    by_cases loc : ∃ s, a ≤ s ∧ Witness u s t
    · obtain ⟨s,ha,w⟩ := loc
      exact .inr (accepts h ha w.1 ht.le (.inl w))
    by_cases old : key u t ∈ needs u a t
    · obtain ⟨s,mem,eq⟩ := mem_image.mp old
      obtain ⟨ha,lt⟩ := mem_Ico.mp (mem_filter.mp mem).1
      exact .inr (accepts h ha lt ht.le (.inr eq))
    have ins : key u t ∈ needs u a (t+1) := by
      apply mem_image_of_mem
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨at',Nat.lt_succ_self _⟩,m,?_⟩
      exact fun s w => lt_of_not_ge (fun ha => loc ⟨s,ha,w⟩)
    have lt := card_lt_card (show needs u a t ⊂ needs u a (t+1) from
      ⟨sub,fun rev => old (rev ins)⟩)
    left;omega
  · rw [show lossAt u (Rise u) t = 1 by simp [lossAt,m,up]]
    left;omega

lemma nonneg (u : ℕ → ℤ) (a t : ℕ) : 0 ≤ tax u a t := by
  apply add_nonneg _ (by simp)
  apply sum_nonneg
  intro i _
  unfold lossAt
  split <;> omega

theorem play_from (h : UnitWalk u N) (at' : a ≤ t) (ht : t ≤ N) :
    Prefix (history u a t) (U (localWalk u a) (t-a)) (tax u a t).toNat := by
  induction t, at' using Nat.le_induction with
  | base =>
    have nil : history u a a = [] := by
      suffices ∀ i ≤ a, history u a i = [] from this a le_rfl
      intro i
      induction i with
      | zero => intro; rfl
      | succ i ih =>
        intro le
        rw [history,if_neg (by omega),ih (by omega)]
    intro m r p
    rw [nil] at p
    simpa [tax,L,needs,outside,U] using p
  | succ t le ih =>
    specialize ih (by omega)
    obtain ⟨mon,due⟩ := next_cost h le ht
    have nn := nonneg u a t
    have eq : U (localWalk u a) (t+1-a) = U (localWalk u a) (t-a) +
          (if u (t+1)=u t+1 then 1 else 0) := by
      rw [show t+1-a = t-a+1 by omega,(Valley.counts _ _).1]
      simp only [localWalk,← Nat.add_assoc,Nat.add_sub_of_le le]
    rw [eq,history]
    by_cases up : u (t+1) = u t+1
    · rw [if_pos ⟨le,up⟩,if_pos up]
      let e := (tax u a (t+1)).toNat - (tax u a t).toNat
      rw [show (tax u a (t+1)).toNat = (tax u a t).toNat + e by unfold e;omega]
      apply advance ih (valid h (by omega) le_rfl)
      exact (due up).imp_left (by unfold e;omega)
    · rw [if_neg (by omega), if_neg up,add_zero]
      intro m r p
      exact more (ih m r p) (by omega)

end
end Reused
#print axioms Reused.play_from
