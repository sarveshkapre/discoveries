import SourceBound
import Bridge

namespace Reused
open WitnessDescent WitnessDescent.Gate Finset
open Valley (U localWalk rise_count)
variable {u : ℕ → ℤ} {a t N : ℕ}

variable (cert10 : tenth = true)
include cert10
lemma no28 : ¬ Play [] 10 28 := by
  intro p
  rw [Play] at p
  obtain ⟨y,_,l,_,e,q⟩ := p
  have lt : l ≤ 9 := by
    rcases e with e|e
    · omega
    · exact False.elim (Bool.false_ne_true e)
  have q' : Play [0] 9 27 := by
    simpa only [List.map_cons,List.map_nil,sub_self] using shift (more q lt) y
  have root : Prefix [0] 1 1 := by
    intro m r p
    rw [Play]
    exact ⟨0,rfl,m,by omega,.inl (by omega),p⟩
  exact prove10 (all_caps checked) (k:=9) (n:=27) (r:=25) (lo:=0) (old:=0)
    (ys:=[]) (b:=[0]) rfl (by decide) root (by simp) rfl rfl (by simp)
    (all_caps checked 9 (by decide)) (by decide) cert10 q'

theorem ten (h : UnitWalk u N) (at' : a ≤ t) (ht : t ≤ N)
    (le : tax u a t ≤ 10) : U (localWalk u a) (t-a) ≤ 27 := by
  have p : Play [] (tax u a t).toNat (U (localWalk u a) (t-a)) := by
    simpa using play_from h at' ht 0 0 (by trivial)
  by_contra! big
  exact no28 cert10 (shorter (more p (by omega)) big)

/-- Every start of one particular witnessed rise forces at least four
distinct earlier sources, with an additional term for the initial balance. -/
theorem four_needed (h : UnitWalk u N)
    (bad : (downs u 0 N).card < (rises u N).card) :
    ∃ t < N, Rise u t ∧ 0 ≤ balance u (Rise u) t ∧ balance u (Rise u) t ≤ 6 ∧
    ∀ a, Witness u a t → 39 ≤ t-a ∧ 0 ≤ balance u (Rise u) a ∧
      4 + balance u (Rise u) a ≤ (needs u a t).card := by
  obtain ⟨n,nn,_,before,t,tn,_,m,low,all⟩ := critical_window h bad
  have ht := tn.trans_le nn
  refine ⟨t,ht,m,before t tn,low,?_⟩
  intro a w
  obtain ⟨big,lg,_⟩ := all a w
  refine ⟨lg,before a (w.1.trans tn),?_⟩
  have cnt := tax_floor h ht.le w lg
  have ledger := window_loss h rise_mark ht w
  have more' : 55 ≤ t-a → 11 ≤ tax u a t := by
    intro far
    by_contra! small
    have := ten cert10 h w.1.le ht.le (by omega)
    have num := rise_count h ht.le w
    have len := (duration h ht.le w).1
    omega
  unfold tax at cnt more'
  split_ifs at * <;> omega

theorem three_starts (h : UnitWalk u N)
    (ok : ∀ t < N, Rise u t → 0 ≤ balance u (Rise u) t → balance u (Rise u) t ≤ 6 →
      ∃ a, Witness u a t ∧ (t-a ≤ 38 ∨ ∃ S, Covers u a t S ∧
         (S.card : ℤ) ≤ 3 + balance u (Rise u) a)) :
    (rises u N).card ≤ (downs u 0 N).card := by
  by_contra! bad
  obtain ⟨t,ht,m,nn,low,all⟩ := four_needed cert10 h bad
  obtain ⟨a,w,opt⟩ := ok t ht m nn low
  obtain ⟨long,_,many⟩ := all a w
  rcases opt with short|⟨S,c,small⟩
  · omega
  · have := lower h ht.le c
    omega

theorem plain (h : UnitWalk u N)
    (ok : ∀ t < N, Rise u t → ∃ a, Witness u a t ∧
      (t-a ≤ 38 ∨ ∃ S, Covers u a t S ∧ S.card ≤ 3)) :
    (rises u N).card ≤ (downs u 0 N).card := by
  by_contra! bad
  obtain ⟨t,ht,m,_,_,all⟩ := four_needed cert10 h bad
  obtain ⟨a,w,opt⟩ := ok t ht m
  obtain ⟨long,nn,many⟩ := all a w
  rcases opt with short|⟨S,c,small⟩
  · omega
  · have := lower h ht.le c
    omega
end Reused
#print axioms Reused.no28
#print axioms Reused.ten
#print axioms Reused.four_needed
#print axioms Reused.three_starts
#print axioms Reused.plain
