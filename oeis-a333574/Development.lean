module

public import ProblemData

@[expose] public section

-- Sarvesh Kapre, 2026. Licensed under the Apache License, Version 2.0.
-- Lean 4.36 module port of a separately authored proof. The proposition replaces the reference to the upstream placeholder.

namespace Hurt

open OMA.S_oeis_a333574
open scoped BigOperators

def cutSize (g : Mask) (i : ℕ) : ℕ := (g.left i).toNat + (g.right i).toNat

private lemma bit_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

lemma cut_le (g : Mask) (i : ℕ) : cutSize g i ≤ 2 :=
  Nat.add_le_add (bit_le _) (bit_le _)

lemma cut_nonzero {g : Mask} {n i : ℕ} (h : Connected g n) (hi : 0 < i) (hin : i < n) :
    0 < cutSize g i := by
  by_contra hzero
  have hzero : g.left i = false ∧ g.right i = false := by
    unfold cutSize at hzero
    cases hl : g.left i <;> cases hr : g.right i <;> simp [hl, hr] at *
  let f : ℕ → Bool → Bool := fun j _ => decide (j < i)
  have hg : Compatible g f := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    all_goals
      intro j hj
      have hne : j ≠ i := by
        intro he
        subst j
        simp [hzero] at hj
      have he : j-1 < i ↔ j < i := by omega
      simp [f, he]
  have he := h f hg 0 (by omega) i hin false false
  simp [f, hi] at he

def beforeEndpoint (p i : ℕ) : ℕ := if p < i then 1 else 0

private lemma beforeEndpoint_succ (p i : ℕ) :
    beforeEndpoint p (i+1) = beforeEndpoint p i + (if i = p then 1 else 0) := by
  unfold beforeEndpoint
  split_ifs <;> omega

lemma cut_parity {g : Mask} {n p q i : ℕ} (hs : Supported g n) (hd : Degrees g n p q)
    (hi : i ≤ n) : cutSize g i % 2 = (beforeEndpoint p i + beforeEndpoint q i) % 2 := by
  induction i with
  | zero =>
    obtain ⟨hl, hr⟩ := hs.1 0 (.inl rfl)
    simp [cutSize, beforeEndpoint, hl, hr]
  | succ i ih =>
    specialize ih (by omega)
    obtain ⟨hl, hr⟩ := hd i (by omega)
    rw [beforeEndpoint_succ, beforeEndpoint_succ]
    unfold cutSize at *
    split_ifs at * <;> omega

lemma cut_value {g : Mask} {n p q i : ℕ} (hs : Supported g n) (hd : Degrees g n p q)
    (hc : Connected g n) (hi : 0 < i) (hin : i < n) (hpq : p ≤ q) :
    cutSize g i = if p < i ∧ i ≤ q then 1 else 2 := by
  have h₁ := cut_nonzero hc hi hin
  have h₂ := cut_le g i
  have h₃ := cut_parity hs hd hin.le
  unfold beforeEndpoint at h₃
  split_ifs at * <;> omega

lemma double_cut {g : Mask} {i : ℕ} (h : cutSize g i = 2) :
    g.left i = true ∧ g.right i = true := by
  unfold cutSize at h
  cases hl : g.left i <;> cases hr : g.right i <;> simp [hl, hr] at *

lemma single_cut {g : Mask} {i : ℕ} (h : cutSize g i = 1) :
    g.left i = !(g.right i) := by
  unfold cutSize at h
  cases hl : g.left i <;> cases hr : g.right i <;> simp [hl, hr] at *

lemma rail_determines_rung {g h : Mask} {n p q : ℕ} (hg : Supported g n) (hh : Supported h n)
    (dg : Degrees g n p q) (dh : Degrees h n p q)
    (hl : g.left = h.left) (hr : g.right = h.right) : g = h := by
  have e : g.rung = h.rung := by
    funext i
    by_cases hi : i < n
    · have d₁ := (dg i hi).1
      have d₂ := (dh i hi).1
      rw [hl] at d₁
      cases h₁ : g.rung i <;> cases h₂ : h.rung i <;> simp [h₁, h₂] at * <;> omega
    · rw [hg.2 i (by omega), hh.2 i (by omega)]
  cases g
  cases h
  simp_all

def mirror (g : Mask) : Mask := ⟨g.right, g.left, g.rung⟩

private lemma mirror_supported {g : Mask} (h : Supported g n) : Supported (mirror g) n :=
  ⟨fun i hi => (h.1 i hi).symm, h.2⟩

private lemma mirror_degrees {g : Mask} (h : Degrees g n p q) : Degrees (mirror g) n q p :=
  fun i hi => (h i hi).symm

private lemma mirror_connected {g : Mask} (h : Connected g n) : Connected (mirror g) n := by
  intro f hf i hi j hj b c
  have hm : Compatible g (fun i b => f i (!b)) :=
    ⟨fun i h' => (hf.1 i h').symm, hf.2.2, hf.2.1⟩
  simpa using h (fun i b => f i (!b)) hm i hi j hj (!b) (!c)

lemma card_symm {n : ℕ} (p q : Fin n) : Nat.card (Paths n p q) = Nat.card (Paths n q p) := by
  let e : Paths n p q ≃ Paths n q p :=
    { toFun := fun x => ⟨mirror x.val, mirror_supported x.prop.1,
        mirror_degrees x.prop.2.1, mirror_connected x.prop.2.2⟩
      invFun := fun x => ⟨mirror x.val, mirror_supported x.prop.1,
        mirror_degrees x.prop.2.1, mirror_connected x.prop.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

lemma before_succ (n : ℕ) : before (n+1) = before n + n/2 := by
  exact Finset.sum_range_succ _ _

lemma before_even (m : ℕ) : before (2*m+2) = m*(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)+2 = (2*m+2)+1+1 by omega, before_succ, before_succ, ih]
    rw [show (2*m+2)/2 = m+1 by omega, show (2*m+2+1)/2 = m+1 by omega]
    ring

lemma before_odd (m : ℕ) : before (2*m+3) = (m+1)^2 := by
  rw [show 2*m+3 = (2*m+2)+1 by omega, before_succ, before_even]
  rw [show (2*m+2)/2 = m+1 by omega]
  ring

lemma block_cases (n : ℕ) (hn : 2 ≤ n) : ∃ m : ℕ, n = 2*m+2 ∨ n = 2*m+3 := by
  exact ⟨(n-2)/2, by omega⟩

lemma lower_square (n : ℕ) (hn : 2 ≤ n) : (n-1)^2 ≤ 4*before n+1 := by
  obtain ⟨m, hm | hm⟩ := block_cases n hn
  · subst n
    rw [before_even, show 2*m+2-1=2*m+1 by omega]
    nlinarith
  · subst n
    rw [before_odd, show 2*m+3-1=2*m+2 by omega]
    nlinarith

lemma upper_square (n : ℕ) (hn : 2 ≤ n) : 4*before n+3 < n^2 := by
  obtain ⟨m, hm | hm⟩ := block_cases n hn
  · subst n
    rw [before_even]
    nlinarith
  · subst n
    rw [before_odd]
    nlinarith

lemma root_second (n : ℕ) (hn : 2 ≤ n) :
    Nat.sqrt (2*(2*before n+2)-1) = n-1 := by
  rw [show 2*(2*before n+2)-1 = 4*before n+3 by omega]
  have lower : n-1 ≤ Nat.sqrt (4*before n+3) :=
    Nat.le_sqrt'.mpr ((lower_square n hn).trans (by omega))
  have upper : Nat.sqrt (4*before n+3) < n := Nat.sqrt_lt'.mpr (upper_square n hn)
  omega

/-- Closed form for the exact positions where A339399 agrees with A103128. -/
theorem equality_positions (k : ℕ) :
    partitionEntry k (Nat.sqrt (2*k-1)) ↔
      k = 1 ∨ ∃ n : ℕ, 2 ≤ n ∧ k = 2*before n+2 := by
  constructor
  · rintro ⟨n, s, hn, hs, hsn, h⟩
    have hk : 2*before n+1 ≤ k := by rcases h with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
    have lower : n-1 ≤ Nat.sqrt (2*k-1) := Nat.le_sqrt'.mpr ((lower_square n hn).trans (by omega))
    rcases h with ⟨hk, hv⟩ | ⟨hk, hv⟩
    · have hn' : n = 2 := by omega
      have hs' : s = 1 := by omega
      subst n s
      left
      have hb : before 2 = 0 := before_even 0
      omega
    · have hs' : s = 1 := by omega
      exact .inr ⟨n, hn, by omega⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · refine ⟨2, 1, by decide, by decide, by decide, .inl ?_⟩
      decide
    · refine ⟨n, 1, hn, by decide, hn, .inr ⟨rfl, root_second n hn⟩⟩

private lemma right_first {g : Mask} {n p q : ℕ} (hq : q < n) (hpq : p < q)
    (hs : Supported g n) (hd : Degrees g n p q) (hc : Connected g n) : g.right (p+1) = true := by
  have hnext := cut_value hs hd hc (i := p+1) (by omega) (by omega) hpq.le
  simp only [Nat.lt_succ_self, Nat.succ_le_iff, hpq, and_self, if_true] at hnext
  have hnext' : cutSize g (p+1) = 1 := by simpa [show p+1 ≤ q by omega] using hnext
  have hdegree := hd p (by omega)
  by_cases hp : p = 0
  · have h := (hs.1 p (.inl hp)).2
    have h₂ := hdegree.2
    rw [h, if_neg hpq.ne] at h₂
    have capped : (g.rung p).toNat ≤ 1 := by cases g.rung p <;> decide
    cases hr : g.right (p+1)
    · rw [hr] at h₂
      change 0 + 0 + (g.rung p).toNat = 2 at h₂
      omega
    · rfl
  · have hprev := cut_value hs hd hc (i := p) (by omega) (by omega) hpq.le
    simp at hprev
    have hl := (double_cut hprev).1
    have h₁ := hdegree.1
    rw [hl, if_pos rfl] at h₁
    unfold cutSize at hnext'
    cases h' : g.left (p+1) <;> cases hr : g.right (p+1) <;> (simp_all <;> omega)

private lemma right_last {g : Mask} {n p q : ℕ} (hq : q < n) (hpq : p < q)
    (hs : Supported g n) (hd : Degrees g n p q) (hc : Connected g n) : g.right q = false := by
  have hprev := cut_value hs hd hc (i := q) (by omega) hq hpq.le
  simp [hpq] at hprev
  have deg := hd q hq
  by_cases hqn : q+1 = n
  · obtain ⟨hL,_⟩ := hs.1 (q+1) (.inr (by omega))
    have h₁ := deg.1
    rw [hL, if_neg hpq.ne.symm] at h₁
    unfold cutSize at hprev
    cases hl : g.left q <;> cases hr : g.right q <;> simp_all
  · have hnext := cut_value hs hd hc (i := q+1) (by omega) (by omega) hpq.le
    simp at hnext
    have hR := (double_cut hnext).2
    have h₂ := deg.2
    rw [hR, if_pos rfl] at h₂
    cases hr : g.right q
    · rfl
    · simp_all
      omega

private lemma right_alternates {g : Mask} {n p q i : ℕ} (hq : q < n) (hpi : p < i) (hiq : i < q)
    (hs : Supported g n) (hd : Degrees g n p q) (hc : Connected g n) :
    g.right (i+1) = !(g.right i) := by
  have hpq : p ≤ q := by omega
  have h₀ := cut_value hs hd hc (i := i) (by omega) (by omega) hpq
  have h₁ := cut_value hs hd hc (i := i+1) (by omega) (by omega) hpq
  simp only [if_pos (show p < i ∧ i ≤ q by omega)] at h₀
  simp only [if_pos (show p < i+1 ∧ i+1 ≤ q by omega)] at h₁
  obtain ⟨hL, hR⟩ := hd i (by omega)
  rw [if_neg (show i ≠ p by omega)] at hL
  rw [if_neg (show i ≠ q by omega)] at hR
  unfold cutSize at h₀ h₁
  have hrung : (g.rung i).toNat = 1 := by omega
  cases r₀ : g.right i <;> cases r₁ : g.right (i+1) <;> simp_all

lemma right_inside {g : Mask} {n p q : ℕ} (hq : q < n) (hpq : p < q)
    (hs : Supported g n) (hd : Degrees g n p q) (hc : Connected g n) {i : ℕ}
    (hpi : p < i) (hiq : i ≤ q) : g.right i = decide ((i-p)%2 = 1) := by
  have step (d : ℕ) (hd₀ : 0 < d) (hbound : p+d ≤ q) :
      g.right (p+d) = decide (d%2 = 1) := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd' : d = 0
      · subst d
        simpa using right_first hq hpq hs hd hc
      · have heq : g.right (p+d+1) = !(g.right (p+d)) :=
          right_alternates hq (by omega) (by omega) hs hd hc
        rw [Nat.add_succ, heq, ih (by omega) (by omega)]
        by_cases he : d%2 = 1
        · simp [he, show (d+1)%2 ≠ 1 by omega]
        · simp [he, show (d+1)%2 = 1 by omega]
  simpa [show p+(i-p) = i by omega] using (step (i-p) (by omega) (by omega))

lemma even_gap {g : Mask} {n p q : ℕ} (hq : q < n) (hpq : p < q)
    (hs : Supported g n) (hd : Degrees g n p q) (hc : Connected g n) : (q-p)%2 = 0 := by
  have h₁ := right_inside hq hpq hs hd hc hpq (le_refl q)
  rw [right_last hq hpq hs hd hc] at h₁
  have he : ¬ (q-p)%2 = 1 := by simpa using h₁.symm
  omega

lemma diagonal_at_end {g : Mask} {n p : ℕ} (hp : p < n)
    (hs : Supported g n) (hd : Degrees g n p p) (hc : Connected g n) : p = 0 ∨ p+1 = n := by
  by_contra h
  push Not at h
  have h₀ := cut_value hs hd hc (i := p) (by omega) hp (le_refl p)
  have h₁ := cut_value hs hd hc (i := p+1) (by omega) (by omega) (le_refl p)
  simp at h₀ h₁
  have he := (hd p hp).1
  rw [if_pos rfl, (double_cut h₀).1, (double_cut h₁).1] at he
  simp at he
  omega

lemma unique_mask {g h : Mask} {n p q : ℕ} (hq : q < n) (hpq : p ≤ q)
    (gs : Supported g n) (gd : Degrees g n p q) (gc : Connected g n)
    (hs : Supported h n) (hd : Degrees h n p q) (hc : Connected h n) : g = h := by
  have hrail (i : ℕ) : g.left i = h.left i ∧ g.right i = h.right i := by
    by_cases hi : i = 0 ∨ n ≤ i
    · obtain ⟨gl, gr⟩ := gs.1 i hi
      obtain ⟨hl, hr⟩ := hs.1 i hi
      exact ⟨gl.trans hl.symm, gr.trans hr.symm⟩
    · push Not at hi
      have gg := cut_value gs gd gc (i := i) (by omega) (by omega) hpq
      have hh := cut_value hs hd hc (i := i) (by omega) (by omega) hpq
      by_cases hmid : p < i ∧ i ≤ q
      · simp [hmid] at gg hh
        have hr₁ := right_inside hq (by omega) gs gd gc hmid.1 hmid.2
        have hr₂ := right_inside hq (by omega) hs hd hc hmid.1 hmid.2
        exact ⟨by rw [single_cut gg, single_cut hh, hr₁, hr₂], hr₁.trans hr₂.symm⟩
      · simp [hmid] at gg hh
        obtain ⟨gl, gr⟩ := double_cut gg
        obtain ⟨hl, hr⟩ := double_cut hh
        exact ⟨gl.trans hl.symm, gr.trans hr.symm⟩
  exact rail_determines_rung gs hs gd hd (funext fun i => (hrail i).1) (funext fun i => (hrail i).2)

def interiorCut (n i : ℕ) : Prop := 0 < i ∧ i < n

instance (n i : ℕ) : Decidable (interiorCut n i) := by unfold interiorCut; infer_instance

def betweenEndpoints (p q i : ℕ) : Prop := p < i ∧ i ≤ q

instance (p q i : ℕ) : Decidable (betweenEndpoints p q i) := by
  unfold betweenEndpoints
  infer_instance

def compareRail (n p q i : ℕ) (right : Bool) : Bool :=
  decide (interiorCut n i ∧ (betweenEndpoints p q i → (i-p)%2 = right.toNat))

def middleWitness (n p q : ℕ) : Mask :=
  ⟨fun i => compareRail n p q i false, fun i => compareRail n p q i true,
    fun i => decide (i < n ∧ (i = 0 ∨ i+1 = n ∨ (p < i ∧ i < q)))⟩

def capWitness (n p : ℕ) : Mask :=
  ⟨fun i => decide (interiorCut n i), fun i => decide (interiorCut n i),
    fun i => decide (i < n ∧ ((i = 0 ∧ p+1 = n) ∨ (i+1 = n ∧ p = 0)))⟩

private lemma middle_supported (n p q : ℕ) : Supported (middleWitness n p q) n := by
  have side (i : ℕ) (hi : i=0 ∨ n ≤ i) : ¬interiorCut n i := by
    unfold interiorCut
    omega
  exact ⟨fun i hi => by simp [middleWitness, compareRail, side i hi],
    fun i hi => by simp [middleWitness, not_lt_of_ge hi]⟩

private lemma cap_supported (n p : ℕ) : Supported (capWitness n p) n := by
  have side (i : ℕ) (hi : i=0 ∨ n ≤ i) : ¬interiorCut n i := by
    unfold interiorCut
    omega
  exact ⟨fun i hi => by simp [capWitness, side i hi],
    fun i hi => by simp [capWitness, not_lt_of_ge hi]⟩

private lemma at_double {n p q i : ℕ} (hi : 0 < i) (hin : i < n) (h : ¬(p < i ∧ i ≤ q)) :
    (middleWitness n p q).left i = true ∧ (middleWitness n p q).right i = true := by
  simp [middleWitness, compareRail, interiorCut, betweenEndpoints, hi, hin]
  omega

private lemma at_single {n p q i : ℕ} (hi : 0 < i) (hin : i < n) (h : p < i ∧ i ≤ q) :
    (middleWitness n p q).left i = decide ((i-p)%2=0) ∧
    (middleWitness n p q).right i = decide ((i-p)%2=1) := by
  simp [middleWitness, compareRail, interiorCut, betweenEndpoints, hi, hin, h]

private lemma together_left {g : Mask} {f : ℕ → Bool → Bool} (hf : Compatible g f) {i : ℕ}
    (hl : g.left (i+1) = true) (hr : g.right (i+1) = true)
    (h : f (i+1) false = f (i+1) true) : f i false = f i true :=
  (hf.2.1 (i+1) hl).trans (h.trans (hf.2.2 (i+1) hr).symm)

private lemma together_right {g : Mask} {f : ℕ → Bool → Bool} (hf : Compatible g f) {i : ℕ}
    (hl : g.left (i+1) = true) (hr : g.right (i+1) = true)
    (h : f i false = f i true) : f (i+1) false = f (i+1) true :=
  (hf.2.1 (i+1) hl).symm.trans (h.trans (hf.2.2 (i+1) hr))

private lemma together_of_left {g : Mask} {f : ℕ → Bool → Bool} (hf : Compatible g f) {i : ℕ}
    (hl : ∀ j, 0 < j → j ≤ i → g.left j = true ∧ g.right j = true)
    (h₀ : f 0 false = f 0 true) : f i false = f i true := by
  induction i with
  | zero => exact h₀
  | succ i ih =>
    obtain ⟨gl, gr⟩ := hl (i+1) (by omega) (by omega)
    exact together_right hf gl gr (ih (fun j h₁ h₂ => hl j h₁ (by omega)))

private lemma together_of_right {g : Mask} {f : ℕ → Bool → Bool} (hf : Compatible g f) {i last : ℕ}
    (hi : i ≤ last) (hd : ∀ j, i < j → j ≤ last → g.left j = true ∧ g.right j = true)
    (h₀ : f last false = f last true) : f i false = f i true := by
  have propagate (k : ℕ) (hk : k ≤ last) :
      (∀ j, last-k < j → j ≤ last → g.left j = true ∧ g.right j = true) →
      f (last-k) false = f (last-k) true := by
    induction k with
    | zero => simpa using fun _ => h₀
    | succ k ih =>
      intro h
      have he : last-(k+1)+1 = last-k := by omega
      have hl := h (last-k) (by omega) (by omega)
      have hp := ih (by omega) (fun j h₁ h₂ => h j (by omega) h₂)
      rw [← he] at hl hp
      exact together_left hf hl.1 hl.2 hp
  have he : last - (last-i) = i := by omega
  simpa only [he] using propagate (last-i) (by omega) (by simpa only [he] using hd)

private lemma connected_of_together {g : Mask} {n : ℕ}
    (cuts : ∀ i, 0 < i → i < n → g.left i = true ∨ g.right i = true)
    (cols : ∀ f, Compatible g f → ∀ i < n, f i false = f i true) : Connected g n := by
  intro f hf i hi j hj b c
  have hd := cols f hf
  have join0 (k : ℕ) (hk : k < n) : f k false = f 0 false := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases cuts (k+1) (by omega) hk with h | h
      · exact (hf.2.1 (k+1) h).symm.trans (ih (by omega))
      · exact (hd _ hk).trans ((hf.2.2 (k+1) h).symm.trans
          ((hd k (by omega)).symm.trans (ih (by omega))))
  have hbase (k : ℕ) (hk : k < n) (t : Bool) : f k t = f 0 false := by
    cases t
    · exact join0 k hk
    · exact (hd k hk).symm.trans (join0 k hk)
  exact (hbase i hi b).trans (hbase j hj c).symm

private lemma middle_connected {n p q : ℕ} (hpq : p < q) (hqn : q < n) :
    Connected (middleWitness n p q) n := by
  refine connected_of_together ?_ ?_
  · intro i hi hin
    by_cases h : p < i ∧ i ≤ q
    · obtain ⟨hl,hr⟩ := at_single hi hin h
      by_cases he : (i-p)%2=0
      · left
        simp [hl, he]
      · right
        simp [hr, show (i-p)%2=1 by omega]
    · exact .inl (at_double hi hin h).1
  · intro f hf i hin
    by_cases hleft : i ≤ p
    · refine together_of_left hf (fun j hj hji => at_double hj (by omega) (by omega)) (hf.1 0 ?_)
      simp [middleWitness, show 0 < n by omega]
    · by_cases hright : q ≤ i
      · refine together_of_right hf (last := n-1) (by omega)
          (fun j hj hjn => at_double (by omega) (by omega) (by omega)) (hf.1 (n-1) ?_)
        simp [middleWitness, show n-1 < n by omega, show n-1+1=n by omega]
      · apply hf.1
        simp [middleWitness, hin, show p < i ∧ i < q by omega]

private lemma cap_connected {n p : ℕ} (_hp : p < n) (he : p=0 ∨ p+1=n) :
    Connected (capWitness n p) n := by
  refine connected_of_together ?_ ?_
  · intro i hi hin
    exact .inl (by simp [capWitness, interiorCut, hi, hin])
  · intro f hf i hin
    rcases he with he | he
    · refine together_of_right hf (last := n-1) (by omega) (fun j hj hlo => ?_) (hf.1 (n-1) ?_)
      · simp [capWitness, interiorCut, show 0 < j by omega, show j < n by omega]
      · simp [capWitness, he, show n-1 < n by omega, show n-1+1=n by omega]
    · refine together_of_left hf (fun j hj hji => ?_) (hf.1 0 ?_)
      · simp [capWitness, interiorCut, hj, show j < n by omega]
      · simp [capWitness, he, show 0 < n by omega]

private lemma middle_degrees {n p q : ℕ} (hpq : p < q) (hqn : q < n) (he : (q-p)%2=0) :
    Degrees (middleWitness n p q) n p q := by
  intro i hin
  let g := middleWitness n p q
  change (g.left i).toNat + (g.left (i+1)).toNat + (g.rung i).toNat = (if i=p then 1 else 2) ∧
    (g.right i).toNat + (g.right (i+1)).toNat + (g.rung i).toNat = (if i=q then 1 else 2)
  have rung : g.rung i = decide (i=0 ∨ i+1=n ∨ (p < i ∧ i < q)) := by simp [g, middleWitness, hin]
  dsimp only [g] at rung ⊢
  rcases lt_trichotomy i p with hp | hep | hp
  · have out := at_double (n:=n) (p:=p) (q:=q) (i:=i+1) (by omega) (by omega) (by omega)
    by_cases hi : i=0
    · have inn := (middle_supported n p q).1 i (.inl hi)
      rw [inn.1, inn.2, out.1, out.2, rung]
      simp [hi, show (0 : ℕ) ≠ p by omega, show (0 : ℕ) ≠ q by omega]
    · have inn := at_double (n:=n) (p:=p) (q:=q) (i:=i) (by omega) hin (by omega)
      rw [inn.1, inn.2, out.1, out.2, rung]
      simp [hi, show i+1 ≠ n by omega,
        show ¬(p < i ∧ i < q) by omega, show i ≠ p by omega, show i ≠ q by omega]
  · subst i
    have out := at_single (n:=n) (p:=p) (q:=q) (i:=p+1) (by omega) (by omega) (by omega)
    by_cases hi : p=0
    · have inn := (middle_supported n p q).1 p (.inl hi)
      rw [inn.1, inn.2, out.1, out.2, rung]
      simp [hi, show (0 : ℕ) ≠ q by omega]
    · have inn := at_double (n:=n) (p:=p) (q:=q) (i:=p) (by omega) hin (by omega)
      rw [inn.1, inn.2, out.1, out.2, rung]
      simp [hi, show p+1 ≠ n by omega, show p ≠ q by omega]
  · rcases lt_trichotomy i q with hq | heq | hq
    · have inn := at_single (n:=n) (p:=p) (q:=q) (i:=i) (by omega) hin (by omega)
      have out := at_single (n:=n) (p:=p) (q:=q) (i:=i+1) (by omega) (by omega) (by omega)
      by_cases he' : (i-p)%2=0
      · have ho : (i+1-p)%2=1 := by omega
        rw [inn.1, inn.2, out.1, out.2, rung]
        simp [hp, hq, he', ho,
          show i ≠ p by omega, show i ≠ q by omega]
      · have ho : (i-p)%2=1 := by omega
        have he'' : (i+1-p)%2=0 := by omega
        rw [inn.1, inn.2, out.1, out.2, rung]
        simp [hp, hq, ho, he'',
          show i ≠ p by omega, show i ≠ q by omega]
    · subst i
      have inn := at_single (n:=n) (p:=p) (q:=q) (i:=q) (by omega) hin (by omega)
      by_cases hlast : q+1=n
      · have out := (middle_supported n p q).1 (q+1) (.inr (by omega))
        rw [inn.1, inn.2, out.1, out.2, rung]
        simp [he, hlast, show q ≠ p by omega]
      · have out := at_double (n:=n) (p:=p) (q:=q) (i:=q+1) (by omega) (by omega) (by omega)
        rw [inn.1, inn.2, out.1, out.2, rung]
        simp [he, hlast, show q ≠ 0 by omega, show q ≠ p by omega]
    · have inn := at_double (n:=n) (p:=p) (q:=q) (i:=i) (by omega) hin (by omega)
      by_cases hlast : i+1=n
      · have out := (middle_supported n p q).1 (i+1) (.inr (by omega))
        rw [inn.1, inn.2, out.1, out.2, rung]
        simp [hlast, show i ≠ p by omega, show i ≠ q by omega]
      · have out := at_double (n:=n) (p:=p) (q:=q) (i:=i+1) (by omega) (by omega) (by omega)
        rw [inn.1, inn.2, out.1, out.2, rung]
        simp [hlast, show i ≠ 0 by omega,
          show ¬(p < i ∧ i < q) by omega, show i ≠ p by omega, show i ≠ q by omega]

private lemma cap_degrees {n p : ℕ} (hp : p < n) (he : p=0 ∨ p+1=n) :
    Degrees (capWitness n p) n p p := by
  intro i hi
  rcases he with hp0 | hpn
  · subst p
    by_cases h0 : i=0
    · subst i
      by_cases hn : n=1
      · subst n
        decide
      · simp [capWitness, interiorCut, show 1 < n by omega, show 1≠n by omega]
    · have hip : 0 < i := by omega
      by_cases hlast : i+1=n
      · simp [capWitness, interiorCut, h0, hip, hi, hlast]
      · simp [capWitness, interiorCut, h0, hip, hi, hlast, show i+1 < n by omega]
  · by_cases h0 : i=0
    · subst i
      by_cases hn : n=1
      · have hp0 : p=0 := by omega
        subst n p
        decide
      · simp [capWitness, interiorCut, hi, show 1 < n by omega, hpn, show p ≠ 0 by omega, show 0 ≠ p by omega]
    · have hip : 0 < i := by omega
      by_cases hlast : i+1=n
      · have hpi : i=p := by omega
        subst i
        simp [capWitness, interiorCut, hip, hp, hpn, show p ≠ 0 by omega]
      · simp [capWitness, interiorCut, h0, hip, hi, hlast,
           show i ≠ p by omega, show i+1 < n by omega]

private lemma finite_card_one {α : Type*} (x : α) (h : ∀ y, x=y) : Nat.card α = 1 := by
  let e : α ≃ Unit :=
    { toFun := fun _ => Unit.unit
      invFun := fun _ => x
      left_inv := h
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp

def validEnds (n : ℕ) (p q : Fin n) : Prop :=
  (p=q ∧ (p.val=0 ∨ p.val+1=n)) ∨ (p ≠ q ∧ p.val%2=q.val%2)

instance (n : ℕ) (p q : Fin n) : Decidable (validEnds n p q) := by unfold validEnds; infer_instance

private lemma endpoints_possible {n : ℕ} {p q : Fin n} (hpq : p ≤ q) (g : Paths n p q) : validEnds n p q := by
  obtain ⟨hs, hd, hc⟩ := g.prop
  rcases lt_or_eq_of_le hpq with h | rfl
  · have hg := even_gap q.isLt (show p.val < q.val from h) hs hd hc
    exact .inr ⟨h.ne, by omega⟩
  · exact .inl ⟨rfl, diagonal_at_end p.isLt hs hd hc⟩

private lemma witness_exists {n : ℕ} {p q : Fin n} (hpq : p ≤ q) (h : validEnds n p q) :
    Nonempty (Paths n p q) := by
  rcases h with ⟨rfl, he⟩ | ⟨hn, he⟩
  · exact ⟨⟨capWitness n p.val, cap_supported n p.val, cap_degrees p.isLt he, cap_connected p.isLt he⟩⟩
  · have hfin : p < q := lt_of_le_of_ne hpq hn
    have hpq' : p.val < q.val := hfin
    have hg : (q.val-p.val)%2=0 := by omega
    exact ⟨⟨middleWitness n p.val q.val, middle_supported n p.val q.val,
      middle_degrees hpq' q.isLt hg, middle_connected hpq' q.isLt⟩⟩

private lemma card_ordered {n : ℕ} (p q : Fin n) (hpq : p ≤ q) :
    Nat.card (Paths n p q) = if validEnds n p q then 1 else 0 := by
  by_cases h : validEnds n p q
  · rw [if_pos h]
    obtain ⟨g⟩ := witness_exists hpq h
    apply finite_card_one g
    intro d
    apply Subtype.ext
    exact unique_mask q.isLt hpq g.prop.1 g.prop.2.1 g.prop.2.2 d.prop.1 d.prop.2.1 d.prop.2.2
  · rw [if_neg h]
    exact Nat.card_eq_zero.mpr (.inl ⟨fun g => h (endpoints_possible hpq g)⟩)

lemma endpoint_count {n : ℕ} (p q : Fin n) :
    Nat.card (Paths n p q) = if validEnds n p q then 1 else 0 := by
  rcases le_total p q with h | h
  · exact card_ordered p q h
  · rw [card_symm, card_ordered q p h]
    have he : validEnds n p q ↔ validEnds n q p := by
      unfold validEnds
      by_cases q=p
      · simp_all
      · have hp : p ≠ q := Ne.symm ‹q ≠ p›
        simp [‹q ≠ p›, hp, eq_comm]
    simp [he]

open scoped BigOperators

private lemma count_filter {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    Nat.card {x : α // p x} = (Finset.univ.filter p).card := by
  let e : {x : α // p x} ≃ (Finset.univ.filter p : Finset α) :=
    Equiv.subtypeEquivRight (by intro i; simp)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma parity_size (n b : ℕ) (hb : b < 2) :
    (∑ i : Fin n, if i.val%2=b then 1 else 0) = (n+1-b)/2 := by
  rw [← Finset.card_filter, ← count_filter]
  let e : {i : Fin n // i.val%2=b} ≃ Fin ((n+1-b)/2) :=
    { toFun := fun x => ⟨x.val.val/2, by have h := x.prop; have h' := x.val.isLt; omega⟩
      invFun := fun x => ⟨⟨2*x.val+b, by have h := x.isLt; omega⟩,
        by change (2*x.val+b)%2=b; omega⟩
      left_inv := fun x => Subtype.ext (Fin.ext (by have h := x.prop; change 2*(x.val.val/2)+b=x.val.val; omega))
      right_inv := fun x => Fin.ext (by change (2*x.val+b)/2=x.val; omega) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma parity_even (n : ℕ) :
    (∑ i : Fin n, if i.val%2=0 then 1 else 0) = (n+1)/2 := by
  simpa using parity_size n 0 (by decide)

private lemma parity_odd (n : ℕ) :
    (∑ i : Fin n, if i.val%2=1 then 1 else 0) = n/2 := by
  simpa using parity_size n 1 (by decide)

private lemma equal_parity_total (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val%2=j.val%2 then 1 else 0) =
      ((n+1)/2)^2+(n/2)^2 := by
  let e := (n+1)/2
  let o := n/2
  have base : (∑ i : Fin n, ∑ j : Fin n, if i.val%2=j.val%2 then 1 else 0) =
      ∑ i : Fin n, ((if i.val%2=0 then 1 else 0) * e + (if i.val%2=1 then 1 else 0) * o) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val%2=0
    · simpa [h, e, eq_comm] using parity_even n
    · have h' : i.val%2=1 := by omega
      simpa [h', o, eq_comm] using parity_odd n
  rw [base, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, parity_even, parity_odd]
  simp [e, o, pow_two]

def endRow {n : ℕ} (p : Fin n) : Prop := p.val=0 ∨ p.val+1=n

instance {n : ℕ} (p : Fin n) : Decidable (endRow p) := by unfold endRow; infer_instance

private lemma cap_count (n : ℕ) (hn : 0 < n) :
    (∑ i : Fin n, ∑ j : Fin n, if i=j ∧ endRow i then 1 else 0) =
      if n=1 then 1 else 2 := by
  have unfoldInner : (∑ i : Fin n, ∑ j : Fin n, if i=j ∧ endRow i then 1 else 0) =
      ∑ i : Fin n, if endRow i then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : endRow i
    · simp [h]
    · simp [h]
  rw [unfoldInner]
  by_cases he : n=1
  · subst n
    decide
  · rw [if_neg he, ← Finset.card_filter]
    let a : Fin n := ⟨0, hn⟩
    let b : Fin n := ⟨n-1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have eq : a.val=b.val := congrArg Fin.val h
      simp only [a,b] at eq
      omega
    have together : (Finset.univ.filter endRow : Finset (Fin n)) = {a,b} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      unfold endRow
      rw [Fin.ext_iff, Fin.ext_iff]
      change p.val = 0 ∨ p.val+1=n ↔ p.val=0 ∨ p.val = n-1
      omega
    rw [together]
    simp [hab]

private lemma all_diagonal (n : ℕ) : (∑ i : Fin n, ∑ j : Fin n, if i=j then 1 else 0) = n := by
  simp

private lemma endpoint_decomposition {n : ℕ} (i j : Fin n) :
    Nat.card (Paths n i j) + (if i=j then 1 else 0) =
      (if i.val%2=j.val%2 then 1 else 0) + (if i=j ∧ endRow i then 1 else 0) := by
  rw [endpoint_count]
  by_cases h : i=j
  · subst j
    by_cases h' : endRow i <;> simp_all [validEnds, endRow]
  · simp [h, validEnds]

lemma ladder_sum (n : ℕ) (hn : 0 < n) :
    ladderCount n + n = ((n+1)/2)^2 + (n/2)^2 + (if n=1 then 1 else 2) := by
  calc
    ladderCount n+n = ∑ i : Fin n, ∑ j : Fin n,
      (Nat.card (Paths n i j) + (if i=j then 1 else 0)) := by
      simp only [Finset.sum_add_distrib, all_diagonal, ladderCount]
    _ = _ := by
      simp only [endpoint_decomposition, Finset.sum_add_distrib, equal_parity_total, cap_count n hn]

lemma count_one : ladderCount 1 = 1 := by
  have h := ladder_sum 1 (by decide)
  norm_num at h
  omega

lemma count_general (n : ℕ) (hn : 2 ≤ n) : ladderCount n = 2*before n+2 := by
  have h := ladder_sum n (by omega)
  rw [if_neg (show n ≠ 1 by omega)] at h
  obtain ⟨m, hm | hm⟩ := block_cases n hn
  · subst n
    rw [before_even]
    rw [show (2*m+2+1)/2=m+1 by omega, show (2*m+2)/2=m+1 by omega] at h
    nlinarith
  · subst n
    rw [before_odd]
    rw [show (2*m+3+1)/2=m+2 by omega, show (2*m+3)/2=m+1 by omega] at h
    nlinarith

lemma ladder_increasing : StrictMono (fun j : ℕ => ladderCount (j+1)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  change ladderCount (j+1) < ladderCount ((j+1)+1)
  cases j with
  | zero =>
    rw [show 0+1=1 by rfl, count_one, count_general 2 (by decide), show before 2=0 by exact before_even 0]
    decide
  | succ j =>
    rw [count_general (j+1+1) (by omega), count_general (j+1+1+1) (by omega), before_succ (j+1+1)]
    omega

/-- The set of values in the source ladder count is precisely the equality positions. -/
theorem main (k : ℕ) : (∃ n : ℕ, 0 < n ∧ ladderCount n = k) ↔
    partitionEntry k (Nat.sqrt (2*k-1)) := by
  rw [equality_positions]
  constructor
  · rintro ⟨n, hn, rfl⟩
    by_cases h : n=1
    · subst n
      exact .inl count_one
    · exact .inr ⟨n, by omega, count_general n (by omega)⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨1, by decide, count_one⟩
    · exact ⟨n, by omega, count_general n hn⟩

end Hurt

theorem OMA.solution : OMA.S_oeis_a333574.RegistryClaim := Hurt.main
