import Trace

/-! Invariant for suffixes of an alleged counterexample. Rows are stored
chronologically and the scan visits them from latest to earliest. -/
namespace WitnessDescent.Reverse
open scoped Classical
open Finset
noncomputable section

inductive Good (q : ℤ) (u : ℕ → ℤ) (N s : ℕ) : ℕ → List Cell → Prop where
  | nil : Good q u N s N []
  | cons {t : ℕ} {c : Cell} {cs : List Cell} (ht : t < N)
      (hc : c.credit = credit q u t N) (hf : Fits u s t c.live)
      (rest : Good q u N s (t+1) cs) : Good q u N s t (c::cs)

variable {q : ℤ} {u : ℕ → ℤ} {s t N : ℕ} {cs : List Cell}

lemma shift_credit (b : ℤ) (c : Cell) : (shift b c).credit = c.credit := by
  unfold shift
  cases c.live with
  | none => rfl
  | some a => dsimp only; split <;> rfl

lemma move (hg : Good q u N (s+1) t cs) (hst : s+1 ≤ t) :
    Good q u N s t (cs.map (shift (u (s+1)-u s))) := by
  induction hg with
  | nil => exact .nil
  | @cons i c ds hi hc hf _ ih =>
    exact .cons hi ((shift_credit _ c).trans hc) (shift_fits hst c hf) (ih (by omega))

lemma prepend_up (h : Good q u N (s+1) (s+1) cs) (hs : s < N) (he : u (s+1) = u s + 1) :
    credit q u s N = credit q u (s+1) N + q ∧
    Good q u N s s (up (credit q u s N) cs) := by
  have hm := move h le_rfl
  rw [show u (s+1)-u s = 1 by omega] at hm
  refine ⟨?_, .cons hs rfl ?_ hm⟩
  · rw [credit_step hs,he,show dropAt u s = 0 by simp [dropAt,he]; omega]
    ring
  · change Pending u s s ⟨-1,-1⟩
    exact ⟨he,fun _ hw => hw.1,by simp,by simp [want]⟩

lemma prepend_down (h : Good q u N (s+1) (s+1) cs) (hs : s < N) (he : u (s+1) = u s - 1) :
    credit q u s N = credit q u (s+1) N - q - 1 ∧
    Good q u N s s (down (credit q u s N) cs) := by
  have hm := move h le_rfl
  rw [show u (s+1)-u s = -1 by omega] at hm
  refine ⟨?_, .cons hs rfl ?_ hm⟩
  · rw [credit_step hs,he,show dropAt u s = 1 by simp [dropAt,he]]
    ring
  · change lossAt u s = 0
    simp [lossAt,show u (s+1) ≠ u s + 1 by omega]

lemma scan_bounds (h : UnitWalk u N) (st : Strict q u N) (hq : 0 ≤ q)
    (hg : Good q u N s t cs) (hst : s ≤ t) :
    ∃ lo hi, scan q (credit q u s N) cs = some (lo,hi) ∧ lo ≤ L u t N ∧
      (s = 0 → hi = L u t N) := by
  induction hg with
  | nil => exact ⟨0,0,rfl, by simp [L],by simp [L]⟩
  | @cons i c ds hi hc hf _ ih =>
    obtain ⟨a,b,hs,ha,hb⟩ := ih (by omega)
    let p := match c.live with
      | none => (a,b)
      | some x => (if possible q (credit q u s N) a x then a else a+1,b+1)
    have hl : L u i N = lossAt u i + L u (i+1) N := front _ hi
    have prop : p.1 ≤ L u i N ∧ (s = 0 → p.2 = L u i N) := by
      unfold p
      rw [hl]
      cases he : c.live with
      | none =>
        rw [he] at hf
        change lossAt u i = 0 at hf
        rw [hf,zero_add]
        exact ⟨ha,hb⟩
      | some x =>
        rw [he] at hf
        change Pending u s i x at hf
        dsimp only
        constructor
        · by_cases hw : Rise u i
          · rw [if_pos (necessary h st hq hst hi hf ha hw)]
            simpa [lossAt,hw] using ha
          · have he1 : lossAt u i = 1 := by simp [lossAt,hf.upstep,hw]
            split <;> omega
        · intro hz
          have hw : ¬Rise u i := by
            rintro ⟨_,j,hj⟩
            have := hf.left j hj
            omega
          rw [hb hz,show lossAt u i = 1 by simp [lossAt,hf.upstep,hw],add_comm]
    have guard : q * p.1 < c.credit := by
      rw [hc]
      exact (mul_le_mul_of_nonneg_left prop.1 hq).trans_lt (st i hi)
    refine ⟨p.1,p.2,?_,prop⟩
    rw [scan,hs]
    exact if_pos guard

theorem no_prune (h : UnitWalk u N) (st : Strict q u N) (hq : 0 ≤ q)
    (hg : Good q u N s s cs) (hs : s ≤ N) (hn : 0 < N) (fuel : ℕ) :
    closed q fuel (credit q u s N) cs = false := by
  induction fuel generalizing s cs with
  | zero => rfl
  | succ n ih =>
    obtain ⟨lo,all,hv,_,ha⟩ := scan_bounds h st hq hg le_rfl
    rw [closed,hv]
    dsimp only
    cases s with
    | zero =>
      have hh := st 0 hn
      rw [ha rfl,decide_eq_false (not_le.mpr hh)]
      rfl
    | succ s =>
      rcases h s hs with he | he
      · obtain ⟨hc,hu⟩ := prepend_up hg hs he
        have hf := ih hu (by omega)
        rw [hc] at hf
        rw [hf]
        simp
      · obtain ⟨hc,hd⟩ := prepend_down hg hs he
        have hf := ih hd (by omega)
        rw [hc] at hf
        rw [hf]
        simp

/-- Any successful finite tree proves an inequality for all finite walks. -/
theorem sound (hq : 0 ≤ q) {fuel : ℕ} (cert : closed q fuel 0 [] = true)
    (h : UnitWalk u N) :
    q * ((rises u N).card : ℤ) ≤ (q+1) * ((downs u 0 N).card : ℤ) := by
  by_contra! hf
  obtain ⟨n,hn,hw,st⟩ := first_bad q h hf
  have hx := no_prune hw st hq (.nil : Good q u n n n []) le_rfl hn fuel
  rw [show credit q u n n = 0 by simp [credit,D],cert] at hx
  contradiction

#print axioms sound
end
end WitnessDescent.Reverse
