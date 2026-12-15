import Cover
import ReuseCheck
import Results
namespace Reused
open WitnessDescent WitnessDescent.Gate Finset
open Valley (U localWalk rise_count)
variable {u : ℕ → ℤ} {a t N k : ℕ}

theorem budget (h : UnitWalk u N) (at' : a ≤ t) (ht : t ≤ N)
    (le : tax u a t ≤ k) (small : k ≤ 9) :
    U (localWalk u a) (t-a) ≤ cap k := by
  have p : Play [] (tax u a t).toNat (U (localWalk u a) (t-a)) := by
    simpa using play_from h at' ht 0 0 (by trivial)
  by_contra! big
  exact all_caps checked k small (shorter (more p (by omega)) big)

theorem tax_floor (h : UnitWalk u N) (ht : t ≤ N) (w : Witness u a t)
    (long : 39 ≤ t-a) : (if t-a ≥ 51 then (10:ℤ) else if t-a ≥ 43 then 9 else 8)
       ≤ tax u a t := by
  have num := rise_count h ht w
  have len := (duration h ht w).1
  split
  · by_contra! bad
    have z : U (localWalk u a) (t-a) ≤ 25 := budget h w.1.le ht (k:=9) (by omega) (by decide)
    omega
  split
  · by_contra! bad
    have z : U (localWalk u a) (t-a) ≤ 21 := budget h w.1.le ht (k:=8) (by omega) (by decide)
    omega
  · by_contra! bad
    have z : U (localWalk u a) (t-a) ≤ 17 := budget h w.1.le ht (k:=7) (by omega) (by decide)
    omega

def Forced (u : ℕ → ℤ) (N : ℕ) : Prop :=
  ∃ n, n ≤ N ∧ balance u (Rise u) n = -1 ∧
    (∀ i < n, 0 ≤ balance u (Rise u) i) ∧
    ∃ t, t < n ∧ n < t+104 ∧ Rise u t ∧ balance u (Rise u) t ≤ 6 ∧
    ∀ a, Witness u a t →
      let q := balance u (Rise u) t
      39 ≤ t-a ∧ 3 + balance u (Rise u) a ≤ (needs u a t).card ∧
        (if q ≤ 3 then 7-q else if q ≤ 5 then 4 else 3) + balance u (Rise u) a ≤
          (needs u a t).card

theorem forced (h : UnitWalk u N)
    (bad : (downs u 0 N).card < (rises u N).card) : Forced u N := by
  obtain ⟨n,nn,deficit,before,t,tn,near,m,low,all⟩ := critical_window h bad
  refine ⟨n,nn,deficit,before,t,tn,near,m,low,?_⟩
  intro a w
  have ht := tn.trans_le nn
  obtain ⟨big,lg,_⟩ := all a w
  have cnt := tax_floor h ht.le w lg
  have ledger := window_loss h rise_mark ht w
  unfold tax at cnt
  dsimp only
  split_ifs at * <;> omega

/-- For the same rise t, every witness cut needs three or more distinct earlier starts. -/
theorem three_needed (h : UnitWalk u N) (bad : (downs u 0 N).card < (rises u N).card) :
    ∃ t < N, Rise u t ∧ balance u (Rise u) t ≤ 6 ∧ ∀ a, Witness u a t →
      39 ≤ t-a ∧ ∀ S, Covers u a t S → 3 ≤ S.card := by
  obtain ⟨n,nn,_,before,t,tn,_,m,low,all⟩ := forced h bad
  have ht := tn.trans_le nn
  refine ⟨t,ht,m,low,fun a w => ⟨(all a w).1,?_⟩⟩
  intro S c
  have e := (all a w).2.1
  have := before a (w.1.trans tn)
  have le := lower h ht.le c
  omega

theorem two_starts (h : UnitWalk u N)
    (ok : ∀ t < N, Rise u t → balance u (Rise u) t ≤ 6 →
      ∃ a, Witness u a t ∧ (t-a ≤ 38 ∨ ∃ S, Covers u a t S ∧ S.card ≤ 2)) :
    (rises u N).card ≤ (downs u 0 N).card := by
  by_contra! bad
  obtain ⟨t,ht,m,low,all⟩ := three_needed h bad
  obtain ⟨a,w,opt⟩ := ok t ht m low
  obtain ⟨long,many⟩ := all a w
  rcases opt with short|⟨S,c,small⟩
  · omega
  · have := many S c
    omega

end Reused
#print axioms Reused.budget
#print axioms Reused.three_needed
#print axioms Reused.two_starts
