import SoundJoint
import PlayTree

namespace WitnessDescent.Reverse.Joint
open Finset
open scoped Classical
noncomputable section

variable {u : ℕ → ℤ} {s a i j t N : ℕ} {q b z v g d : ℤ} {x y : Query}

/-- Chardine's rule only at heights at least two. -/
def Forced (u : ℕ → ℤ) (N : ℕ) :=
  ∀ t < N, 2 ≤ u t → (u (t+1) = u t+1 ↔ ∃ a, Witness u a t)

def Forbid (u : ℕ → ℤ) (N s : ℕ) (ds : List Query) :=
  ∀ x ∈ ds, ∃ t, s ≤ t ∧ t < N ∧ u (t+1) = u t-1 ∧
    x.z = u t-1-u s ∧ x.r = want u s t

variable {cs : List Cell} {ds : List Query}

lemma forbid_step (hd : Forbid u N (s+1) ds) :
    Forbid u N s (ds.map (step (u (s+1)-u s))) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨t,ht,hi,he,hz,hr⟩ := hd x hx
  refine ⟨t,by omega,hi,he,?_,?_⟩
  · simp only [step,hz]; omega
  · simp only [step,hz,hr]
    rw [want,want,front _ (show s < t+1 by omega)]
    omega

lemma forbid_ok (hd : Forbid u N s ds) (hf : Forced u N)
    (hh : ∀ j, s ≤ j → j < N → 2 ≤ u j) :
    ds.any (fun x => x.z == 0 && x.r == 0) = false := by
  by_contra! ha
  obtain ⟨x,hx,he⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false ha)
  obtain ⟨t,ht,hi,hdn,hz,hr⟩ := hd x hx
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  have hw := want_zero (u := u) (s := s) (t := t) (by
    by_contra! h
    have : s = t := by omega
    subst t; omega) (by omega) (by omega)
  have := (hf t hi (hh t ht hi)).mpr ⟨s,hw⟩
  omega

lemma need_all (hf : Forced u N) (hg : Good q u N s t cs) (hst : s ≤ t)
    (hh : ∀ j, s ≤ j → j < N → 2 ≤ u j) :
    ∀ x ∈ cs.filterMap Cell.live, Can u s s x := by
  induction hg with
  | nil => simp
  | @cons i c ds hi _ hfit _ ih =>
    intro x hx
    obtain ⟨k,hk,hkx⟩ := List.mem_filterMap.mp hx
    rcases List.mem_cons.mp hk with hkc | hkd
    · subst k
      rw [hkx] at hfit
      change Pending u s i x at hfit
      obtain ⟨a,ha⟩ := (hf i hi (hh i hst hi)).mp hfit.upstep
      have hl := (hfit.left a ha).le
      exact ⟨a,hl,by rw [hfit.offset,ha.2.1]; omega,hfit.area.trans (want_eq hl hst ha)⟩
    · exact ih (by omega) x (List.mem_filterMap.mpr ⟨k,hkd,hkx⟩)

end
end WitnessDescent.Reverse.Joint
