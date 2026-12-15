import Cover
open WitnessDescent WitnessDescent.Gate Finset
namespace Reused.FourCase

/-- Heights of a first example with four indispensable starts. -/
def path (i : ℕ) : ℤ :=
  [0,1,2,3,4,3,2,1,0,-1,0,-1,-2,-3,-4,-3,-2,-1,0,1,2,3,4,5,4,3,2,3,2,3,4,5,6,7,6,5,4,3,2,3,2,3,4,5,6,7,8,9,8,7,6,5,4,5,4,5,6,7,8,9,10,11,10,9,8,7,6,5,4,5,4,5,6][i]?.getD 0

def single (s t : ℕ) : Bool :=
  decide (path (t+1) = path t+1 ∧ s < t) &&
  (List.range t).all (fun i =>
    ((decide (path t = path i+1) &&
      decide ((∑ j ∈ Ico i t, (path j-path i)) = -1)) == decide (i=s)))

lemma one {s t : ℕ} (h : single s t = true) :
    Rise path t ∧ ∀ i, Witness path i t ↔ i=s := by
  simp only [single,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨up,lt⟩,f⟩ := h
  have all : ∀ i, Witness path i t ↔ i=s := by
    intro i
    by_cases hi : i < t
    · have a := f i hi
      rw [Bool.eq_iff_iff] at a
      simp only [Bool.and_eq_true,decide_eq_true_eq] at a
      simpa only [Witness,hi,true_and] using a
    · unfold Witness;omega
  exact ⟨⟨up,s,(all s).mpr rfl⟩,all⟩

set_option maxHeartbeats 1000000 in
theorem data :
    (List.range 72).all (fun i => decide (path (i+1)=path i+1 ∨ path (i+1)=path i-1)) = true ∧
    single 0 19 = true ∧ single 1 28 = true ∧ single 2 41 = true ∧ single 3 54 = true ∧ single 4 71 = true := by
  decide +kernel

lemma walk : UnitWalk path 72 := by
  simpa [UnitWalk] using data.1

lemma essential {s t : ℕ} (h : single s t = true) (lo : s < 4) (m : 4 ≤ t) (hi : t < 71)
    {S : Finset ℕ} (c : Covers path 4 71 S) : s ∈ S := by
  classical
  obtain ⟨hit,only⟩ := one h
  have mem : t ∈ Valley.outside path 4 71 := by
    apply mem_filter.mpr
    exact ⟨mem_Ico.mpr ⟨m,hi⟩,hit,fun j w => by rw [(only j).mp w];exact lo⟩
  obtain ⟨j,hj,w⟩ := c.2 t mem
  rwa [← (only j).mp w]

theorem four : (needs path 4 71).card = 4 := by
  obtain ⟨S,c,e⟩ := minimum walk (t:=71) (by decide) 4
  obtain ⟨_,p,q,r,v,_⟩ := data
  have z := essential p (by decide) (by decide) (by decide) c
  have y := essential q (by decide) (by decide) (by decide) c
  have x := essential r (by decide) (by decide) (by decide) c
  have w := essential v (by decide) (by decide) (by decide) c
  have eq : S = range 4 := by
    refine Subset.antisymm c.1 ?_
    intro i hi
    rw [mem_range] at hi
    rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl|rfl <;> assumption
  rw [← e,eq,card_range]

theorem obstruction :
    UnitWalk path 72 ∧ Rise path 71 ∧
    ∀ a, Witness path a 71 → 39 ≤ 71-a ∧ (needs path a 71).card = 4 := by
  obtain ⟨rise,unique⟩ := one data.2.2.2.2.2
  refine ⟨walk,rise,fun a w => ?_⟩
  rw [(unique a).mp w]
  exact ⟨by decide,four⟩


def witnessed (t : ℕ) : Bool := decide (path (t+1) = path t+1) &&
    (List.range t).any (fun i =>
      decide (path t = path i+1) &&
      decide ((∑ j ∈ Ico i t, (path j-path i)) = -1))

lemma boolean (t : ℕ) : witnessed t = true ↔ Rise path t := by
  simp [witnessed,List.any_eq_true,Rise,Witness]

def score (t : ℕ) : ℤ := ((downs path 0 t).card:ℤ) -
    ((range t).filter (fun i => witnessed i = true)).card

lemma score_eq (t : ℕ) : balance path (Rise path) t = score t := by
  classical
  have e : selected (Rise path) t = ((range t).filter (fun i => witnessed i = true)) := by
    ext i; simp only [selected,mem_filter,boolean]
  rw [balance,e];rfl

set_option maxHeartbeats 4000000 in
theorem balances : balance path (Rise path) 4 = 0 ∧
    balance path (Rise path) 71 = 25 ∧ balance path (Rise path) 72 = 24 := by
  rw [score_eq,score_eq,score_eq]
  decide +kernel

end Reused.FourCase
#print axioms Reused.FourCase.obstruction

#print axioms Reused.FourCase.balances
