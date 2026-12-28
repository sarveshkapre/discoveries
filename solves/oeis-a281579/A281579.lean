import RunLengths

/-!
# Long constant runs in Sigrist's A281579

A281579 minus one is A380317. We use the earlier formal construction and
unboundedness theorem for the latter (RunLengths.lean). The argument here
uses long ascending intervals as *input* for the greedy difference process.
Indices start at zero. Heights are one less than the value in A380317.
-/

namespace Twos

open OMA.A380 OMA.S_oeis_a380317

/-- The next run will ascend with slope one. -/
def Ready (s : State) (k : ℕ) : Prop := s.1 < k ∧ s.2 = 0

private lemma step_small {s : State} {k : ℕ} (hk : 0 < k) :
    (step s k).1 < 2*k := by
  have := Nat.mod_lt s.1 hk
  unfold step
  split <;> simp only <;> omega

private lemma hold {x k : ℕ} (h : k ≤ x) (h' : x < 2*k) :
    step (x, -1) k = (x, 0) := by
  have e : x/k = 1 := (Nat.div_eq_iff (by omega)).mpr (by omega)
  have em := Nat.mod_add_div x k
  rw [e, mul_one] at em
  simp [step, OMA.A380.slope, e, show x%k + k = x from em]

/-- Starting low, either ascend immediately or stay flat for one step. -/
private lemma low (s : State) (k : ℕ) (h : s.1 < k) :
    Ready s k ∨ Ready (step s k) (k+1) := by
  obtain ⟨x, v⟩ := s
  change x < k at h
  by_cases e : v = 0
  · exact .inl ⟨h, e⟩
  · rw [flat_step h e]
    exact .inr ⟨Nat.lt_succ_of_lt h, rfl⟩

/-- At a height below twice the input, a down step can be forbidden
only once. Three more positions suffice to reach a ready state. -/
private lemma ready_soon (s : State) (k : ℕ) (h : s.1 < 2*k) :
    Ready s k ∨ Ready (step s k) (k+1) ∨
    Ready (step (step s k) (k+1)) (k+2) ∨
    Ready (step (step (step s k) (k+1)) (k+2)) (k+3) := by
  obtain ⟨x, v⟩ := s
  change x < 2*k at h
  by_cases h₀ : x < k
  · exact (low (x,v) k h₀).imp_right fun e => .inl e
  right
  by_cases hv : v = -1
  · subst v
    rw [hold (by omega) h]
    by_cases e : x < k+1
    · exact .inl ⟨e, rfl⟩
    right
    rw [down_step (by omega) (by omega) (by decide : (0 : ℤ) ≠ -1)]
    exact low _ _ (show x-(k+1) < k+2 by omega)
  · rw [down_step (by omega) h hv]
    exact (low (x-k,-1) (k+1) (show x-k < k+1 by omega)).imp_right fun e => .inl e

def Ascending (q p len : ℕ) := ∀ i ≤ len, seq (q+i) = p+i

private lemma ready_on {q p len : ℕ} (h : Ascending q p len) (hp : 0 < p) (hl : 3 ≤ len) :
    ∃ t, 1 ≤ t ∧ t ≤ 4 ∧ Ready (st (q+t)) (p+t) := by
  have hs (i : ℕ) (hi : i ≤ len) :
      st (q+(i+1)) = step (st (q+i)) (p+i) := by
    rw [← Nat.add_assoc, st_succ, h i hi]
  have h₁ : (st (q+1)).1 < 2*(p+1) := by
    rw [hs 0 (by omega), Nat.add_zero p]
    have t := step_small (s := st (q+0)) hp
    omega
  have h₂ := ready_soon (st (q+1)) (p+1) h₁
  rw [← hs 1 (by omega), ← hs 2 (by omega), ← hs 3 (by omega)] at h₂
  rcases h₂ with r | r | r | r
  · exact ⟨1, by decide, by decide, r⟩
  · exact ⟨2, by decide, by decide, r⟩
  · exact ⟨3, by decide, by decide, r⟩
  · exact ⟨4, by decide, by decide, r⟩

/-- On three successive input lengths k,k+1,k+2 the slopes are +1,-1,0.
A positive ready height drops by exactly one. -/
private lemma three {x k : ℕ} (hx : 0 < x) (hk : x < k) :
    step (step (step (x,0) k) (k+1)) (k+2) = (x-1,0) := by
  rw [up_step hk, down_step (by omega) (by omega) (by decide : (1 : ℤ) ≠ -1),
    flat_step (by omega) (by decide : (-1 : ℤ) ≠ 0)]
  congr 1
  omega

/-- Every cycle consumes three inputs but costs only one unit of height. -/
private lemma drain {q p len t : ℕ} (ha : Ascending q p len)
    (hn : ∀ i ≤ len, 0 < (st (q+i)).1) (r : Ready (st (q+t)) (p+t))
    (m : ℕ) (hm : t+3*m ≤ len) :
    Ready (st (q+(t+3*m))) (p+(t+3*m)) ∧
      (st (q+(t+3*m))).1 + m = (st (q+t)).1 := by
  have hs (i : ℕ) (hi : i ≤ len) :
      st (q+(i+1)) = step (st (q+i)) (p+i) := by
    rw [← Nat.add_assoc, st_succ, ha i hi]
  induction m with
  | zero => simpa
  | succ m ih =>
    obtain ⟨⟨l, v⟩, e⟩ := ih (by omega)
    let i := t+3*m
    let x := (st (q+i)).1
    have eq : st (q+i) = (x,0) := Prod.ext rfl v
    have hp := hn i (by unfold i; omega)
    have tr : st (q+(i+3)) = (x-1,0) := by
      rw [hs (i+2) (by unfold i; omega), hs (i+1) (by unfold i; omega),
        hs i (by unfold i; omega), eq, ← Nat.add_assoc p i, ← Nat.add_assoc p i]
      exact three hp l
    rw [show t+3*(m+1) = i+3 by unfold i; omega, tr]
    change x + m = _ at e
    change x < p+i at l
    change 0 < x at hp
    exact ⟨⟨show x-1 < p+(i+3) by omega, rfl⟩, show x-1+(m+1) = _ by omega⟩

private lemma from_up {j : ℕ} (r : Ready (st j) (seq j)) :
    Ascending (bnd j) (seq (bnd j)) (seq j) := by
  have hs : OMA.A380.slope (st j) (seq j) = 1 := by
    simp [OMA.A380.slope, Nat.div_eq_of_lt r.1, r.2]
  intro i hi
  have h := block j i hi
  rw [hs, mul_one] at h
  exact_mod_cast h

private lemma trim {q p len : ℕ} (h : Ascending q p len)
    (a b : ℕ) (hab : a+b ≤ len) : Ascending (q+a) (p+a) b := by
  intro i hi
  rw [Nat.add_assoc, h _ (by omega), Nat.add_assoc]

private lemma long_up (n : ℕ) :
    ∃ j, n ≤ seq j ∧ Ready (st j) (seq j) := by
  have large : ∃ i, 2*n+1 < seq i := by
    by_contra! h
    exact no_bound h
  obtain ⟨k, hk, small⟩ : ∃ k, 2*n+1 < seq k ∧ ∀ j < k, seq j ≤ 2*n+1 :=
    ⟨Nat.find large, Nat.find_spec large, fun _ h => le_of_not_gt (Nat.find_min large h)⟩
  cases k with
  | zero => rw [first] at hk; omega
  | succ i =>
    have h := small i (by omega)
    obtain ⟨j, hj, hi⟩ := cover i
    have ds := diff_in j i hj hi
    unfold firstDifference at ds
    have d : OMA.A380.slope (st j) (seq j) = 1 := by
      have := slope_le (st j) (seq j)
      omega
    have r : Ready (st j) (seq j) := slope_one (st j) (pos j) d
    refine ⟨j, ?_, r⟩
    have s := st_start j
    rw [bnd_succ] at hi
    have v := from_up r (i+1-bnd j) (by omega)
    rw [show bnd j+(i+1-bnd j) = i+1 by omega] at v
    have := r.1
    omega

/-- Zero heights occur at the starts of arbitrarily long difference runs.

Assume all heights at inputs ≥ M+2 are positive. An ascending interval
of length L starting at p ≥ M+2 generates another of length L with a
strictly smaller qualifying start. -/
theorem large_zero (M : ℕ) : ∃ j, M+2 ≤ seq j ∧ (st j).1 = 0 := by
  classical
  by_contra! avoid
  let C := M+6
  let L := 4+3*C
  have initial : ∃ p, M+2 ≤ p ∧ ∃ q, Ascending q p L := by
    obtain ⟨j, h, r⟩ := long_up (M+1+L)
    exact ⟨seq (bnd j)+(M+1), by have := pos (bnd j); omega, _, trim (from_up r) _ _ h⟩
  let p := Nat.find initial
  obtain ⟨hp, q, ha⟩ : M+2 ≤ p ∧ ∃ q, Ascending q p L := Nat.find_spec initial
  have hn (i : ℕ) (hi : i ≤ L) : 0 < (st (q+i)).1 := by
    apply Nat.pos_of_ne_zero
    apply avoid
    rw [ha i hi]
    omega
  obtain ⟨t, ht, ht', r⟩ := ready_on ha (by omega) (by unfold L; omega)
  have bound : t+3*C ≤ L := by unfold L; omega
  obtain ⟨r', e⟩ := drain ha hn r C bound
  let j := q+(t+3*C)
  have len : seq j = p+(t+3*C) := ha _ bound
  have v := r.1
  change (st j).1+C = (st (q+t)).1 at e
  have small : seq (bnd j)+(M+1) < p := by
    have := st_start j
    unfold C at e
    omega
  have long : M+1+L ≤ seq j := by
    unfold L
    have : M+6 = C := rfl
    omega
  have next : Ready (st j) (seq j) := by rw [len]; exact r'
  exact (Nat.find_min initial small)
    ⟨by have := pos (bnd j); omega, _, trim (from_up next) _ _ long⟩

theorem index_bound (j : ℕ) : seq j ≤ j+1 := by
  induction j with
  | zero => rw [first]
  | succ j ih => exact (rise j).trans (Nat.succ_le_succ ih)

private lemma flat_at_zero (M : ℕ) :
    ∃ k, M+1 ≤ seq k ∧ (st k).1 = 0 ∧ OMA.A380.slope (st k) (seq k) = 0 := by
  obtain ⟨j, len, hz⟩ := large_zero M
  by_cases hp : (st j).2 = 0
  · cases j with
    | zero => rw [first] at len; omega
    | succ i =>
      rw [st_succ] at hp hz
      change OMA.A380.slope (st i) (seq i) = 0 at hp
      have val := step_val (st i) (seq i)
      rw [hp, hz, mul_zero] at val
      exact ⟨i, by have := rise i; omega, by omega, hp⟩
  · refine ⟨j, by omega, hz, ?_⟩
    simp [OMA.A380.slope, hz, Ne.symm hp]

/-- A maximal constant block, with length counted in terms. -/
def ConstantRun (a : ℕ → ℕ) (v start len : ℕ) : Prop :=
  0 < len ∧ (start = 0 ∨ a (start-1) ≠ v) ∧
    (∀ i < len, a (start+i) = v) ∧ a (start+len) ≠ v

private lemma flat_run {k : ℕ} (z : (st k).1 = 0)
    (flat : OMA.A380.slope (st k) (seq k) = 0) :
    ConstantRun seq 1 (bnd k) (seq k + 1) := by
  have center : ∀ i ≤ seq k, seq (bnd k+i) = 1 := by
    intro i hi
    have b := block k i hi
    have v := st_start k
    rw [flat, mul_zero] at b
    omega
  have next_ne (n : ℕ) : OMA.A380.slope (st (n+1)) (seq (n+1)) ≠
      OMA.A380.slope (st n) (seq n) := by
    have := slope_ne (st (n+1)) (seq (n+1))
    rwa [show (st (n+1)).2 = OMA.A380.slope (st n) (seq n) by
      rw [st_succ]; rfl] at this
  refine ⟨Nat.succ_pos _, ?_, fun i hi => center i (by omega), ?_⟩
  · cases k with
    | zero => exact .inl rfl
    | succ n =>
      right
      have d := next_ne n
      rw [flat] at d
      have e := bnd_succ n
      have t := pos n
      have eq := diff_in n (bnd (n+1)-1) (by omega) (by omega)
      unfold firstDifference at eq
      rw [Nat.sub_add_cancel (by omega : 1 ≤ bnd (n+1))] at eq
      have c := center 0 (by omega)
      rw [Nat.add_zero] at c
      omega
  · have d := next_ne k
    rw [flat] at d
    have eq := diff_in (k+1) (bnd (k+1)) le_rfl
      (by rw [bnd_succ (k+1)]; exact Nat.lt_add_of_pos_right (pos _))
    unfold firstDifference at eq
    rw [bnd_succ k] at eq
    have c := center (seq k) le_rfl
    rw [← Nat.add_assoc]
    omega

theorem long_ones (M : ℕ) : ∃ i l, M ≤ i ∧ M ≤ l ∧ ConstantRun seq 1 i l := by
  obtain ⟨k, h, z, f⟩ := flat_at_zero M
  have := index_bound k
  have := index_le_bnd k
  exact ⟨_, _, by omega, by omega, flat_run z f⟩

/-- Overlapping arithmetic runs share a term. A run of a(i) terms uses
a(i)-1 consecutive first differences. -/
def Progressions (a : ℕ → ℕ) : Prop :=
  (∀ i, 2 ≤ a i) ∧ ∀ i,
    let b := runStart (fun j => a j - 1)
    (∀ j < a i - 1, firstDifference a (b i+j) = firstDifference a (b i)) ∧
    firstDifference a (b (i+1)) ≠ firstDifference a (b i)

def Earliest (a : ℕ → ℕ) : Prop :=
  Progressions a ∧ ∀ b, Progressions b →
    a = b ∨ ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

def sigrist (n : ℕ) := seq n + 1

private lemma translate (u : ℕ → ℕ) :
    Progressions (fun i => u i + 1) ↔ HasOwnRunLengths u := by
  have e : firstDifference (fun i => u i + 1) = firstDifference u := by
    funext i
    simp [firstDifference]
  simp only [Progressions, HasOwnRunLengths, Nat.add_sub_cancel, e]
  exact and_congr (forall_congr' fun i => by omega) Iff.rfl

theorem sigrist_earliest : Earliest sigrist := by
  refine ⟨(translate seq).mpr canonical.1, ?_⟩
  intro b hb
  let u := fun i => b i - 1
  have e (i : ℕ) : u i + 1 = b i := by
    unfold u
    have := hb.1 i
    omega
  have hu : HasOwnRunLengths u := (translate u).mp (by rwa [show (fun i => u i + 1) = b
      from funext e])
  rcases canonical.2 u hu with eq | ⟨i, h, l⟩
  · left
    funext i
    rw [sigrist, eq, e]
  · right
    refine ⟨i, fun j hj => ?_, ?_⟩
    · rw [sigrist, h j hj, e]
    · rw [sigrist, ← e i]
      omega

/-- Sigrist's fourth conjecture, with unbounded run lengths. -/
theorem long_twos (M : ℕ) :
    ∃ i l, M ≤ i ∧ M ≤ l ∧ ConstantRun sigrist 2 i l := by
  obtain ⟨i, l, hi, hl, pos, left, mid, right⟩ := long_ones M
  refine ⟨i, l, hi, hl, pos, ?_, ?_, ?_⟩
  · unfold sigrist
    omega
  · intro j hj
    rw [sigrist, mid j hj]
  · unfold sigrist
    omega

theorem repeated_twos {a : ℕ → ℕ} (ha : Earliest a) :
    Set.Infinite {i | ∃ l, ConstantRun a 2 i l} := by
  have e : a = sigrist := by
    rcases ha.2 sigrist sigrist_earliest.1 with eq | ⟨i, hi, li⟩
    · exact eq
    rcases sigrist_earliest.2 a ha.1 with eq | ⟨j, hj, lj⟩
    · exact eq.symm
    rcases lt_trichotomy i j with h | rfl | h
    · exact (li.ne (hj i h).symm).elim
    · omega
    · exact (lj.ne (hi j h).symm).elim
  subst a
  intro hf
  obtain ⟨n, hn⟩ := hf.bddAbove
  obtain ⟨i, l, hi, _, H⟩ := long_twos (n+1)
  exact Nat.not_lt_of_le (hn (show i ∈ {i | ∃ l, ConstantRun sigrist 2 i l} from ⟨l, H⟩)) hi

end Twos
