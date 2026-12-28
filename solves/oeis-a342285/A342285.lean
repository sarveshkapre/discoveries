import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Push

/-! # Goldberg sectors and the staircase numbers

We work from the six starts of Rémy Sigrist's A342285 sector graph,
at distance two from the center. Every undirected edge below is generated
once. Sector labels and column numbers follow the source program.
-/

open Set

namespace Goldberg

abbrev Sector := Fin 12
abbrev Point := Sector × ℕ × ℕ

def next (t : Sector) : Sector := ⟨(t.val + 1) % 12, by omega⟩
def prev (t : Sector) : Sector := ⟨(t.val + 11) % 12, by omega⟩

private lemma next_prev (t : Sector) : next (prev t) = t := by
  apply Fin.ext
  simp only [next, prev]
  omega

private lemma parity (t : Sector) : (next t).val % 2 ≠ t.val % 2 := by
  unfold next
  simp only
  omega

inductive Link : Point → Point → Prop
  | east (t : Sector) (x y : ℕ) (h : y < x) : Link (t, x, y) (t, x + 1, y)
  | north (t : Sector) (x y : ℕ) (h : y + 1 < x) : Link (t, x, y) (t, x, y + 1)
  | short (t : Sector) (x : ℕ) (h : 0 < x) :
      Link (t, x, x - 1) (next t, 2 * x - 1, 0)
  | long (t : Sector) (x : ℕ) (h : 0 < x) :
      Link (t, x, x - 1) (next t, 2 * x + 1, 0)

def Adj (p q : Point) := Link p q ∨ Link q p

inductive Walk : ℕ → Point → Prop
  | start (t : Sector) (h : t.val % 2 = 1) : Walk 0 (t, 1, 0)
  | step {d : ℕ} {p q : Point} (w : Walk d p) (l : Adj p q) : Walk (d + 1) q

def layer (m : ℕ) := {p : Point | IsLeast {d | Walk d p} m}

def s (x : ℕ) := Nat.log 2 (x + 1)
def g (x : ℕ) := x - s x

/-- The two parities swap their roles at the beginning of each dyadic block. -/
def bias (t : Sector) (x : ℕ) := if t.val % 2 = s x % 2 then 0 else 1

def rank (p : Point) := g p.2.1 + bias p.1 p.2.1 + p.2.2

private lemma s_le (x : ℕ) : s x ≤ x :=
  Nat.le_of_lt_succ (Nat.log_lt_self 2 (by omega))

private lemma double_log (x : ℕ) : s (2 * x + 1) = s x + 1 := by
  unfold s
  rw [show 2 * x + 1 + 1 = (x + 1) * 2 by omega, Nat.log_mul_base (by decide) (by omega)]

private lemma even_log (x : ℕ) (h : 0 < x) : s (2 * x) = s (2 * x - 1) := by
  unfold s
  rw [show 2 * x - 1 + 1 = 2 * x by omega, Nat.log_of_one_lt_of_le (by decide) (by omega),
    Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ 2 * x by omega),
    show (2 * x + 1) / 2 = (2 * x) / 2 by omega]

private lemma inc (x : ℕ) : s x ≤ s (x + 1) ∧ s (x + 1) ≤ s x + 1 := by
  refine ⟨Nat.log_mono_right (by omega), ?_⟩
  rw [← double_log x]
  exact Nat.log_mono_right (by omega)

private lemma endpoint (x : ℕ) : g (2 * x + 1) = g x + x := by
  unfold g
  rw [double_log]
  have := s_le x
  omega

private lemma lip {p q : Point} (l : Link p q) :
    rank q ≤ rank p + 1 ∧ rank p ≤ rank q + 1 := by
  cases l with
  | north => simp only [rank]; omega
  | east t x y h =>
    have := inc x
    have := s_le x
    simp only [rank, g, bias]
    split_ifs <;> omega
  | long t x h =>
    have := parity t
    simp only [rank, endpoint, bias, double_log]
    split_ifs <;> omega
  | short t x h =>
    have hlog : s (2 * x - 1) = s (x - 1) + 1 := by
      rw [← double_log, show 2 * (x - 1) + 1 = 2 * x - 1 by omega]
    have e := inc (x - 1)
    rw [Nat.sub_add_cancel h] at e
    have := parity t
    have := s_le x
    simp only [rank, g, bias, hlog]
    split_ifs <;> omega

private lemma valid {p q : Point} (l : Link p q) :
    p.2.2 < p.2.1 ∧ q.2.2 < q.2.1 := by
  cases l <;> simp only <;> omega

private lemma tip (t : Sector) : rank (t, 1, 0) = if t.val % 2 = 1 then 0 else 1 := by
  simp [rank, g, bias, show s 1 = 1 by decide]

private lemma lower {d : ℕ} {p : Point} (w : Walk d p) :
    p.2.2 < p.2.1 ∧ rank p ≤ d := by
  induction w with
  | start t h => simp [tip, h]
  | step w l ih =>
    rcases l with l | l
    · exact ⟨(valid l).2, (lip l).1.trans (Nat.succ_le_succ ih.2)⟩
    · exact ⟨(valid l).1, (lip l).2.trans (Nat.succ_le_succ ih.2)⟩

private lemma even_step (u : ℕ) (h : 0 < u) :
    g (2 * u) = g (2 * u - 1) + 1 := by
  unfold g
  rw [even_log u h]
  have := s_le (2 * u - 1)
  omega

/-- Odd columns enter across a sector seam, even ones from the west. -/
private lemma build (t : Sector) (x y : ℕ) (h : y < x) : Walk (rank (t, x, y)) (t, x, y) := by
  induction x using Nat.strong_induction_on generalizing t y with
  | h x ih =>
    induction y with
    | succ y hy =>
      exact .step (hy (by omega)) (.inl (.north t x y h))
    | zero =>
      have flip := parity (prev t)
      rw [next_prev] at flip
      by_cases ht : x = 1
      · subst x
        rw [tip]
        split
        · exact .start t (by assumption)
        · have edge := Link.short (prev t) 1 (by decide)
          rw [next_prev] at edge
          exact .step (.start (prev t) (by omega)) (.inl edge)
      by_cases he : x % 2 = 0
      · obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
        have hu : 0 < u := by omega
        have e : rank (t, 2 * u, 0) = rank (t, 2 * u - 1, 0) + 1 := by
          simp only [rank, even_step u hu, bias, even_log u hu]
          omega
        rw [e]
        have edge := Link.east t (2 * u - 1) 0 (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * u)] at edge
        exact .step (ih _ (by omega) t 0 (by omega)) (.inl edge)
      · obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u + 1 := ⟨x / 2, by omega⟩
        have e : rank (t, 2 * u + 1, 0) = rank (prev t, u, u - 1) + 1 := by
          simp only [rank, endpoint, bias, double_log]
          split_ifs <;> omega
        rw [e]
        have edge := Link.long (prev t) u (by omega)
        rw [next_prev] at edge
        exact .step (ih _ (by omega) (prev t) (u - 1) (by omega)) (.inl edge)

theorem mem_layer {m x y : ℕ} {t : Sector} :
    (t, x, y) ∈ layer m ↔ y < x ∧ rank (t, x, y) = m := by
  constructor
  · intro h
    obtain ⟨validity, le⟩ := lower h.1
    exact ⟨validity, le.antisymm (h.2 (build t x y validity))⟩
  · rintro ⟨h, rfl⟩
    exact ⟨build t x y h, fun _ w => (lower w).2⟩

/-- A138591, in its equivalent non-power-of-two formulation (with 1 kept). -/
def Stair (v : ℕ) : Prop := 0 < v ∧ ∀ e : ℕ, 0 < e → v ≠ 2^e

private lemma many : (Set.ofPred Stair).Infinite := by
  refine (Set.infinite_range_of_injective
    (show Function.Injective (fun k : ℕ => 2 * k + 1) by intro a b e; dsimp at e; omega)).mono ?_
  rintro _ ⟨k, rfl⟩
  change Stair (2 * k + 1)
  refine ⟨by omega, ?_⟩
  rintro (_|e) h eq
  · omega
  · rw [pow_succ] at eq
    omega

open scoped Classical in
private lemma count_stair (v : ℕ) : Nat.count Stair (v + 1) = v - Nat.log 2 v := by
  induction v with
  | zero => simp [Nat.count_succ, Stair]
  | succ v ih =>
    rw [Nat.count_succ, ih]
    by_cases hv : v = 0
    · subst v
      have h : Stair 1 := by
        refine ⟨by decide, fun e he h' => ?_⟩
        have := Nat.one_lt_two_pow (show e ≠ 0 by omega)
        omega
      simp [h]
    have l := Nat.log_lt_self 2 hv
    split
    · rename_i h
      have e : Nat.log 2 (v + 1) = Nat.log 2 v := by
        apply le_antisymm _ (Nat.log_mono_right (by omega))
        apply Nat.le_log_of_pow_le (by decide)
        have u := Nat.pow_log_le_self 2 (show v + 1 ≠ 0 by omega)
        have p := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ v + 1 by omega)
        have ne := h.2 _ p
        omega
      rw [e]
      omega
    · rename_i h
      have hh : ¬∀ e : ℕ, 0 < e → v + 1 ≠ 2^e := fun h' => h ⟨by omega, h'⟩
      push Not at hh
      obtain ⟨e, _, he⟩ := hh
      have b := Nat.log_lt_of_lt_pow hv (show v < 2^e by omega)
      have u := (inc (v - 1)).2
      unfold s at u
      rw [Nat.sub_add_cancel (by omega : 1 ≤ v), he, Nat.log_pow (by decide)] at u
      rw [he, Nat.log_pow (by decide)]
      omega

/-- These are cumulative column counts. The fictitious column zero belongs
to both sets at positive time, so it contributes nothing to their difference. -/
def starts (m : ℕ) := {x : ℕ | g x < m}
def ends (m : ℕ) := {x : ℕ | g (2 * x + 1) < m}
def band (m : ℕ) := starts m \ ends m

private lemma starts_eq (m : ℕ) :
    starts m = ↑(Finset.range (Nat.nth Stair m - 1)) := by
  classical
  ext x
  simp only [starts, mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
  have h := Nat.count_le_iff_le_nth many (a := x + 1 + 1) (b := m)
  rw [count_stair] at h
  have l := s_le x
  unfold s at l
  unfold g s
  omega

private lemma fs (m : ℕ) : (starts m).Finite := by
  rw [starts_eq]
  exact Finset.finite_toSet _

private lemma sub (m : ℕ) : ends m ⊆ starts m := by
  intro x h
  change g (2 * x + 1) < m at h
  rw [endpoint] at h
  exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) h

private lemma fb (m : ℕ) : (band m).Finite := (fs m).sdiff

private lemma mem_band {m x : ℕ} :
    x ∈ band m ↔ g x < m ∧ m ≤ g x + x := by
  simp [band, starts, ends, endpoint]

/-- The odd columns starting by time m are precisely the exit thresholds.
The next even column starts one step later. -/
private lemma split_starts (m : ℕ) :
    starts (m + 1) = insert 0 (((fun x => 2 * x + 1) '' ends (m + 1)) ∪
      ((fun x => 2 * x + 2) '' ends m)) := by
  have e (x : ℕ) : g (2 * x + 2) = g (2 * x + 1) + 1 := by
    simpa only [show 2 * (x + 1) = 2 * x + 2 by omega,
      show 2 * x + 2 - 1 = 2 * x + 1 by omega] using even_step (x + 1) (by omega)
  ext x
  simp only [starts, ends, mem_ofPred_eq, mem_insert_iff, mem_union, mem_image]
  constructor
  · intro h
    by_cases hz : x = 0
    · exact Or.inl hz
    right
    by_cases he : x % 2 = 0
    · obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u + 2 := ⟨x / 2 - 1, by omega⟩
      rw [e] at h
      exact Or.inr ⟨u, by omega, rfl⟩
    · obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u + 1 := ⟨x / 2, by omega⟩
      exact Or.inl ⟨u, h, rfl⟩
  · rintro (rfl | ⟨u, h, rfl⟩ | ⟨u, h, rfl⟩)
    · simp [g]
    · exact h
    · rw [e]
      omega

private lemma telescope (m : ℕ) :
    (band (m + 1)).ncard + (band m).ncard = Nat.nth Stair m := by
  have fe (n : ℕ) : (ends n).Finite := (fs n).subset (sub n)
  have le (n : ℕ) := Set.ncard_le_ncard (sub n) (fs n)
  have h : (starts (m + 1)).ncard = (ends (m + 1)).ncard + (ends m).ncard + 1 := by
    rw [split_starts, ncard_insert_of_notMem _ (((fe _).image _).union ((fe _).image _)),
      ncard_union_eq _ ((fe _).image _) ((fe _).image _),
      ncard_image_of_injective, ncard_image_of_injective]
    · intro a b eq; dsimp at eq; omega
    · intro a b eq; dsimp at eq; omega
    · rw [Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨b, _, eq⟩
      dsimp at eq
      omega
    · simp
  have k : (starts m).ncard = Nat.nth Stair m - 1 := by
    rw [starts_eq, ncard_coe_finset, Finset.card_range]
  have pos := (Nat.nth_mem_of_infinite many m).1
  have := le m
  have := le (m + 1)
  unfold band
  rw [ncard_sdiff (sub _) (fe _), ncard_sdiff (sub _) (fe _)]
  omega

/-- Six sectors contribute each bias. The column determines the remaining height. -/
private def code (b m : ℕ) (z : Fin 6 × ℕ) : Point :=
  (⟨2 * z.1.val + (s z.2 + b) % 2, by omega⟩, z.2, m - (g z.2 + b))

private lemma injective (b m : ℕ) : Function.Injective (code b m) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ eq
  have h := congrArg (fun p : Point => p.1.val) eq
  have k := congrArg (fun p : Point => p.2.1) eq
  simp only [code] at h k
  subst y
  exact Prod.ext (Fin.ext (by change i.val = j.val; omega)) rfl

private lemma cover (m : ℕ) :
    layer m = code 0 m '' (univ ×ˢ band (m + 1)) ∪ code 1 m '' (univ ×ˢ band m) := by
  ext ⟨t, x, y⟩
  rw [mem_layer]
  constructor
  · rintro ⟨h, r⟩
    let i : Fin 6 := ⟨t.val / 2, by omega⟩
    simp only [rank, bias] at r
    split at r
    · refine Or.inl ⟨(i, x), ⟨mem_univ _, mem_band.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · dsimp; omega
      · dsimp; omega
      · refine Prod.ext (Fin.ext ?_) (Prod.ext rfl ?_) <;> simp only [code, i] <;> omega
    · refine Or.inr ⟨(i, x), ⟨mem_univ _, mem_band.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · dsimp; omega
      · dsimp; omega
      · refine Prod.ext (Fin.ext ?_) (Prod.ext rfl ?_) <;> simp only [code, i] <;> omega
  · rintro (⟨⟨i, u⟩, ⟨_, h⟩, eq⟩ | ⟨⟨i, u⟩, ⟨_, h⟩, eq⟩) <;>
      have b := mem_band.mp h <;>
      simp only [code, Prod.mk.injEq, Fin.ext_iff] at eq b <;>
      simp only [rank, bias] <;> obtain ⟨_, rfl, _⟩ := eq <;> split_ifs <;> omega

/-- With `m` measured from the six starts (radius `m + 2` in A342285),
`Nat.nth Stair m` is the entry of A138591 at index `m + 1`. -/
theorem formula (m : ℕ) : (layer m).ncard = 6 * Nat.nth Stair m := by
  have dis : Disjoint (code 0 m '' (univ ×ˢ band (m + 1))) (code 1 m '' (univ ×ˢ band m)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨i, x⟩, _, rfl⟩ ⟨⟨j, y⟩, _, eq⟩
    have h := congrArg (fun p : Point => p.1.val) eq
    have k := congrArg (fun p : Point => p.2.1) eq
    simp only [code] at h k
    subst y
    omega
  rw [cover, ncard_union_eq dis ((finite_univ.prod (fb _)).image _)
    ((finite_univ.prod (fb _)).image _), ncard_image_of_injective _ (injective _ _),
    ncard_image_of_injective _ (injective _ _), ncard_prod, ncard_prod, ← Nat.mul_add,
    telescope, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Goldberg
