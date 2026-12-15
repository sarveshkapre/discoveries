import Mathlib

/-! Bookkeeping for the ordinary game, measured at the end of Alice's
    turns. Count colors on the defended side, unmatched vertices on the
    opposite side, and designated permanent colors there. -/
namespace CrownBudget

structure Count where
  s : ℕ
  u : ℕ
  r : ℕ

def bounded (D : ℕ) (a : Count) := a.s + a.u ≤ D + a.r

/-- Cases for a Bob move and the associated reply. An end with no new
    defended color and no increase in the pending count is included. -/
inductive Round (a b : Count) : Prop
  | routine (hs : b.s ≤ a.s) (hu : b.u ≤ a.u) (hr : a.r ≤ b.r)
  | closes (hs : b.s ≤ a.s+1) (hu : b.u+1 ≤ a.u) (hr : a.r ≤ b.r)
  | earns (hs : b.s ≤ a.s+1) (hu : b.u ≤ a.u) (hr : a.r+1 ≤ b.r)

theorem step {a b : Count} {D : ℕ} (h : bounded D a) (move : Round a b) :
    bounded D b := by
  unfold bounded at *
  cases move <;> omega

theorem iterate {a b : Count} {D : ℕ} (initial : a.s + a.u ≤ D)
    (chain : Relation.ReflTransGen Round a b) : bounded D b := by
  induction chain with
  | refl => unfold bounded; omega
  | tail _ move ih => exact step ih move

theorem reserve {k : ℕ} (R F : Finset (Fin k)) (h : F.card < R.card) :
    ∃ c, c ∈ R ∧ c ∉ F := by
  by_contra! hyp
  exact (not_lt_of_ge (Finset.card_le_card (show R ⊆ F from fun i hi => hyp i hi))) h

theorem room {D d k : ℕ} {a : Count}
    (bound : bounded D a) (active : a.r ≤ d) (palette : D + 3*d + 3 ≤ k)
    (S R F : Finset (Fin k)) (hs : S.card ≤ a.s + 1)
    (hr : R.card ≤ a.r) (hf : F.card ≤ d+1) :
    ∃ c, c ∉ S ∧ c ∉ R ∧ c ∉ F := by
  have h₀ := Finset.card_union_le S R
  have h₁ := Finset.card_union_le (S ∪ R) F
  have h : ((S ∪ R) ∪ F).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    unfold bounded at bound
    omega
  obtain ⟨c,_,hc⟩ := reserve _ _ h
  exact ⟨c,fun he => hc (Finset.mem_union_left _ (Finset.mem_union_left _ he)),
    fun he => hc (Finset.mem_union_left _ (Finset.mem_union_right _ he)),
    fun he => hc (Finset.mem_union_right _ he)⟩

theorem sideChoice {h d a b : ℕ} (wins : h + d + 1 ≤ a+b) : d < a ∨ h < b := by
  omega

def attacks (d h : ℕ) := d + h + 1
def moves (d h : ℕ) := 2 + 2*attacks d h * (h+2)
def early (d h : ℕ) := 2*moves d h - 1
def palette (d h : ℕ) := early d h + 3*d + 3

theorem untouched {d h n : ℕ} (large : palette d h ≤ n)
    (touched : Finset (Fin n)) (played : touched.card ≤ early d h) :
    ∃ i, i ∉ touched := by
  have hne : touched.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    unfold palette at large
    omega
  obtain ⟨i,_,hi⟩ := reserve _ _ hne
  exact ⟨i,hi⟩

theorem instance61 : attacks 2 1 = 4 ∧ moves 2 1 = 26 ∧ early 2 1 = 51 ∧
    palette 2 1 = 60 ∧ 60 + 2 = 61 + 1 := by decide

#print axioms step
#print axioms iterate
#print axioms reserve
#print axioms room
#print axioms sideChoice
#print axioms untouched
#print axioms instance61

end CrownBudget
