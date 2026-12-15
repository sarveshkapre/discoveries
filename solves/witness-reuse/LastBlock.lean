import Forced

namespace WitnessDescent.Gate.Tight
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {N a s t r : ℕ} {M : ℕ → Prop} {cs : List Cell} {w : List Bool}

theorem conclude (h : UnitWalk u N) (loc : Local u M N)
    (earlier : Sharp u r) (lt : r < N)
    (pos : ∀ i, r < i → i < N → L u M i N < credit u i N)
    (eq : L u M r N ≤ credit u r N)
    (hg : Good u N s s cs) (hs : r ≤ s) (hn : s ≤ N)
    (hw : Along u s w) (len : s+w.length = N) (fuel : ℕ)
    (cert : tree fuel (credit u s N) cs w = true) : Sharp u N := by
  induction fuel generalizing s cs w with
  | zero => simp [tree] at cert
  | succ d ih =>
    rw [tree,Bool.and_eq_true] at cert
    by_cases start : r = s
    · subst s
      have stop := terminal h loc (safe earlier) hg lt pos eq
      have blockOk := cert.1
      rw [stop] at blockOk
      rw [← len]
      exact .step earlier hw (by simpa using blockOk)
    obtain ⟨m,em,_⟩ := survives (edge:=false) h loc (by simp) hg le_rfl
      (fun i hi => pos i (by omega))
    have step := cert.2
    rw [em] at step
    simp only [Bool.and_eq_true] at step
    cases s with
    | zero => omega
    | succ s =>
      rcases h s hn with he|he
      · obtain ⟨hc,hu⟩ := prepend_up hg hn he
        exact ih hu (by omega) (by omega) (w:=true::w) (by rw [Along];exact ⟨he,hw⟩)
          (by simp;omega) (by rw [hc];exact step.1)
      · obtain ⟨hc,hd⟩ := prepend_down hg hn he
        exact ih hd (by omega) (by omega) (w:=false::w)
          (by rw [Along];exact ⟨by simp;omega,hw⟩) (by simp;omega) (by rw [hc];exact step.2)

lemma count_right (h : UnitWalk u N) (mark : Marks u M N) (hs : s ≤ N) :
    L u M s N + balance u M s = credit u s N + balance u M N := by
  have add : L u M 0 s + L u M s N = L u M 0 N :=
    sum_Ico_consecutive _ (Nat.zero_le s) hs
  rw [account h mark hs,account h mark le_rfl]
  unfold credit;omega

lemma at_zero {fuel : ℕ} (cert : tree fuel 0 [] [] = true)
    (h : UnitWalk u N) (mark : Marks u M N) (loc : Local u M N)
    (nn : ∀ i < N, 0 ≤ balance u M i) (eq : balance u M N = 0) :
    Sharp u N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases z : N = 0
    · subst N; exact .nil
    let zeros := (range N).filter (fun i => balance u M i = 0)
    have ne : zeros.Nonempty :=
      ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [balance,downs,selected]⟩⟩
    let r := zeros.max' ne
    obtain ⟨hr,er⟩ := mem_filter.mp (max'_mem zeros ne)
    have lr : r < N := mem_range.mp hr
    have prev := ih r lr (fun i hi => h i (hi.trans lr)) (fun i hi => mark i (hi.trans lr))
      (fun i hi => loc i (hi.trans lr)) (fun i hi => nn i (hi.trans lr)) er
    have pos : ∀ i, r < i → i < N → L u M i N < credit u i N := by
      intro i ri hi
      have ni : balance u M i ≠ 0 :=
        fun he => ri.not_ge (le_max' zeros i (mem_filter.mpr ⟨mem_range.mpr hi,he⟩))
      have nz := nn i hi
      have := count_right h mark hi.le
      omega
    have bound := count_right h mark lr.le
    change balance u M r = 0 at er
    exact conclude h loc prev lr pos (by omega) (.nil : Good u N N N [])
      lr.le le_rfl (w:=[]) (by trivial) rfl fuel (by simpa [credit] using cert)

end
end WitnessDescent.Gate.Tight
#print axioms WitnessDescent.Gate.Tight.at_zero
