import Pending

/-! Invariant for suffixes of an alleged counterexample. Rows are stored
chronologically and the scan visits them from latest to earliest. -/
namespace WitnessDescent.Gate
open scoped Classical
open Finset
noncomputable section

inductive Good (u : ℕ → ℤ) (N s : ℕ) : ℕ → List Cell → Prop where
  | nil : Good u N s N []
  | cons {t : ℕ} {c : Cell} {cs : List Cell} (ht : t < N)
      (hc : c.credit = credit u t N) (hf : Fits u s t c.live)
      (rest : Good u N s (t+1) cs) : Good u N s t (c::cs)

variable {w : Bool} {M : ℕ → Prop} {u : ℕ → ℤ} {s t N : ℕ} {cs : List Cell}

lemma shift_credit (b : ℤ) (c : Cell) : (shift b c).credit = c.credit := by
  unfold shift
  cases c.live with
  | none => rfl
  | some a => dsimp only; split <;> rfl

lemma move (hg : Good u N (s+1) t cs) (hst : s+1 ≤ t) :
    Good u N s t (cs.map (shift (u (s+1)-u s))) := by
  induction hg with
  | nil => exact .nil
  | @cons i c ds hi hc hf _ ih =>
    exact .cons hi ((shift_credit _ c).trans hc) (shift_fits hst c hf) (ih (by omega))

lemma prepend_up (h : Good u N (s+1) (s+1) cs) (hs : s < N) (he : u (s+1) = u s + 1) :
    credit u s N = credit u (s+1) N + 1 ∧
    Good u N s s (up (credit u s N) cs) := by
  have hm := move h le_rfl
  rw [show u (s+1)-u s = 1 by omega] at hm
  refine ⟨?_, .cons hs rfl ?_ hm⟩
  · unfold credit;omega
  · change Pending u s s ⟨-1,-1,0⟩
    exact ⟨he,fun _ hw => hw.1,by simp,by simp [want],by simp [D]⟩

lemma prepend_down (h : Good u N (s+1) (s+1) cs) (hs : s < N) (he : u (s+1) = u s - 1) :
    credit u s N = credit u (s+1) N - 1 ∧
    Good u N s s (down (credit u s N) cs) := by
  have hm := move h le_rfl
  rw [show u (s+1)-u s = -1 by omega] at hm
  refine ⟨?_, .cons hs rfl ?_ hm⟩
  · unfold credit;omega
  · trivial

lemma scan_bounds (h : UnitWalk u N) (leg : ∀ i, s ≤ i → i < N → Guard w u M i) (st : Strict u M N)
    (hg : Good u N s t cs) (hst : s ≤ t) :
    ∃ lo hi, scan w cs = some (lo,hi) ∧ lo ≤ L u M t N ∧ (s = 0 → hi ≤ L u M t N) := by
  induction hg with
  | nil => exact ⟨0,0,rfl, by simp [L],by simp [L]⟩
  | @cons i c ds hi hc hf _ ih =>
    obtain ⟨a,b,hs,ha,hb⟩ := ih (by omega)
    let p := match c.live with
      | none => (a,b)
      | some x => (if possible w (c.credit-a) x then a else a+1,
                   if free w ≤ c.credit-b then b else b+1)
    have hl : L u M i N = lossAt u M i + L u M (i+1) N := front _ hi
    have prop : p.1 ≤ L u M i N ∧ (s = 0 → p.2 ≤ L u M i N) := by
      unfold p
      rw [hl]
      cases he : c.live with
      | none =>
        have nneg : 0 ≤ lossAt u M i := by unfold lossAt;split <;> decide
        dsimp only
        exact ⟨by omega,fun eq => by have := hb eq;omega⟩
      | some x =>
        rw [he] at hf
        change Pending u s i x at hf
        dsimp only
        by_cases yes : M i
        · have yes1 := (necessary h (leg i hst hi) st hst hi hf yes ha).1
          rw [hc,if_pos yes1,show lossAt u M i = 0 by simp [lossAt,yes],zero_add]
          refine ⟨ha,?_⟩
          intro hz
          have yes2 := (necessary h (leg i hst hi) st hst hi hf yes (hb hz)).2 hz
          rw [if_pos yes2];exact hb hz
        · rw [show lossAt u M i = 1 by simp [lossAt,hf.upstep,yes]]
          constructor
          · split <;> omega
          · intro hz;have := hb hz;split <;> omega
    have guard : p.1 < c.credit := by
      rw [hc]
      have := st i hi
      omega
    refine ⟨p.1,p.2,?_,prop⟩
    rw [scan,hs]
    exact if_pos guard

theorem no_prune (h : UnitWalk u N) (st : Strict u M N)
    (hg : Good u N s s cs) (hs : s ≤ N) (hn : 0 < N) (fuel : ℕ)
    (leg : ∀ i, s < i + fuel → i < N → Guard w u M i) :
    closed w fuel (credit u s N) cs = false := by
  induction fuel generalizing s cs with
  | zero => rfl
  | succ n ih =>
    obtain ⟨lo,all,hv,_,ha⟩ := scan_bounds h (fun i si => leg i (by omega)) st hg le_rfl
    rw [closed,hv]
    dsimp only
    cases s with
    | zero =>
      have hh := st 0 hn
      have := ha rfl
      rw [decide_eq_false (show ¬credit u 0 N ≤ all by omega)]
      rfl
    | succ s =>
      rcases h s hs with he | he
      · obtain ⟨hc,hu⟩ := prepend_up hg hs he
        have hf := ih hu (by omega) (fun i si => leg i (by omega))
        rw [hc] at hf
        rw [hf]
        simp
      · obtain ⟨hc,hd⟩ := prepend_down hg hs he
        have hf := ih hd (by omega) (fun i si => leg i (by omega))
        rw [hc] at hf
        rw [hf]
        simp

theorem sound {fuel : ℕ} (cert : closed w fuel 0 [] = true)
    (h : UnitWalk u N) (leg : Legal w u M N) : (selected M N).card ≤ (downs u 0 N).card := by
  by_contra! bad
  obtain ⟨n,hn,hw,lg,st⟩ := first_bad h leg.1 (by unfold balance;omega)
  have hnN : n ≤ N := by
    by_contra! hh
    have := (st N hh).2
    unfold balance at this;omega
  have hx := no_prune (w:=w) hw st (.nil : Good u n n n []) le_rfl hn fuel
    (fun i _ lt => leg.2 i (lt.trans_le hnN))
  rw [show credit u n n = 0 by simp [credit],cert] at hx
  contradiction

#print axioms sound
end
end WitnessDescent.Gate
