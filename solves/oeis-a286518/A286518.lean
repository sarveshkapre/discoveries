import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected divisor sets dominate starter sets

A286518 and A318670 use divisors greater than one when n > 1.
One layer of the subset lattice contains n and is entirely connected.
Only its singleton can be a starter. In the other layer we can
subtract every subset that fails to have lcm n.
-/

namespace ConnectedDivisors

open Finset Relation

/-- The vertices are the members of s. Join distinct vertices with gcd greater than one. -/
def Edge (s : Finset ℕ) (x y : ℕ) : Prop :=
  x ∈ s ∧ y ∈ s ∧ x ≠ y ∧ 1 < x.gcd y

def Linked (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, ReflTransGen (Edge s) x y

def vertices (n : ℕ) : Finset ℕ := n.divisors.filter (1 < ·)

def spanning (n : ℕ) : Finset (Finset ℕ) :=
  (vertices n).powerset.filter fun s => s.lcm id = n

def starters (n : ℕ) := (spanning n).filter fun s => ∑ x ∈ s, x ≤ n

open scoped Classical in
noncomputable def connected (n : ℕ) := (spanning n).filter Linked

def proper (n : ℕ) := (vertices n).erase n
def withTop (n : ℕ) := (proper n).powerset.image (insert n)
def withoutTop (n : ℕ) := (proper n).powerset.filter fun s => s.lcm id = n
def misses (n : ℕ) := (proper n).powerset.filter fun s => s.lcm id ≠ n

variable {n x : ℕ} {s : Finset ℕ}

lemma vertex (h : x ∈ vertices n) : 1 < x ∧ x ∣ n :=
  ⟨(mem_filter.mp h).2, (Nat.mem_divisors.mp (mem_filter.mp h).1).1⟩

lemma self_mem (hn : 1 < n) : n ∈ vertices n :=
  mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩, hn⟩

lemma top_spans (hn : 1 < n) (hs : s ⊆ proper n) : insert n s ∈ spanning n := by
  have sub : insert n s ⊆ vertices n :=
    insert_subset (self_mem hn) (Subset.trans hs (erase_subset _ _))
  refine mem_filter.mpr ⟨mem_powerset.mpr sub, Nat.dvd_antisymm ?_ ?_⟩
  · exact lcm_dvd fun x hx => (vertex (sub hx)).2
  · exact dvd_lcm (mem_insert_self n s)

/-- For a set containing n, the path through n has at most two edges. -/
lemma hub (hs : s ⊆ vertices n) (h : n ∈ s) : Linked s := by
  refine ⟨⟨n, h⟩, ?_⟩
  intro x hx y hy
  obtain ⟨px, dx⟩ := vertex (hs hx)
  obtain ⟨py, dy⟩ := vertex (hs hy)
  apply ReflTransGen.trans (b := n)
  · rcases eq_or_ne x n with rfl | ne
    · exact .refl
    · exact .single ⟨hx, h, ne, by rwa [Nat.gcd_eq_left dx]⟩
  · rcases eq_or_ne n y with rfl | ne
    · exact .refl
    · exact .single ⟨h, hy, ne, by rwa [Nat.gcd_eq_right dy]⟩

lemma top_connected (hn : 1 < n) : withTop n ⊆ connected n := by
  classical
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  have e := top_spans hn (mem_powerset.mp hs)
  exact mem_filter.mpr ⟨e, hub (mem_powerset.mp (mem_filter.mp e).1) (mem_insert_self n s)⟩

lemma layer (n : ℕ) : (withTop n).card = 2 ^ (proper n).card := by
  unfold withTop
  rw [card_image_of_injOn, card_powerset]
  intro s hs t ht e
  have ns : n ∉ s := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
  have nt : n ∉ t := fun h => (mem_erase.mp (mem_powerset.mp ht h)).1 rfl
  simpa [ns, nt] using congrArg (fun z : Finset ℕ => z.erase n) e

lemma split (hn : 1 < n) : spanning n = withTop n ∪ withoutTop n := by
  ext s
  rw [mem_union]
  constructor
  · intro h
    obtain ⟨sub, e⟩ := mem_filter.mp h
    by_cases top : n ∈ s
    · exact Or.inl (mem_image.mpr ⟨s.erase n, mem_powerset.mpr
        (erase_subset_erase n (mem_powerset.mp sub)), insert_erase top⟩)
    · refine Or.inr (mem_filter.mpr ⟨mem_powerset.mpr ?_, e⟩)
      intro x hx
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, mem_powerset.mp sub hx⟩
  · rintro (h | h)
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      exact top_spans hn (mem_powerset.mp ht)
    · obtain ⟨ht, e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp ht).trans (erase_subset _ _)), e⟩

lemma disjoint (n : ℕ) : Disjoint (withTop n) (withoutTop n) := by
  apply disjoint_left.mpr
  intro s hs h
  obtain ⟨t, _, rfl⟩ := mem_image.mp hs
  exact (mem_erase.mp (mem_powerset.mp (mem_filter.mp h).1 (mem_insert_self n t))).1 rfl

lemma starter_top (hs : s ∈ starters n) (hn : n ∈ s) : s = {n} := by
  obtain ⟨sp, bound⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp (mem_filter.mp sp).1
  have eq := sum_erase_add s (fun x => x) hn
  apply Subset.antisymm _ (singleton_subset_iff.mpr hn)
  intro x hx
  rw [mem_singleton]
  by_contra ne
  have h := single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne, hx⟩)
  have := (vertex (sub hx)).1
  omega


lemma layers (n : ℕ) : (withoutTop n).card + (misses n).card = 2 ^ (proper n).card := by
  rw [← card_powerset]
  exact card_filter_add_card_filter_not (s := (proper n).powerset)
    (fun t => t.lcm id = n)

theorem budget (hn : 1 < n) :
    (starters n).card + (misses n).card ≤ 2 ^ (proper n).card + 1 := by
  have sub : starters n ⊆ insert {n} (withoutTop n) := by
    intro s hs
    have h := (mem_filter.mp hs).1
    rw [split hn, mem_union] at h
    rcases h with top | other
    · obtain ⟨t, _, rfl⟩ := mem_image.mp top
      exact mem_insert.mpr (Or.inl (starter_top hs (mem_insert_self _ _)))
    · exact mem_insert_of_mem other
  have h := (card_le_card sub).trans (card_insert_le _ _)
  have := layers n
  omega

theorem lower (hn : 1 < n) : 2 ^ (proper n).card ≤ (connected n).card :=
  (layer n).symm.le.trans (card_le_card (top_connected hn))

lemma empty_misses (hn : 1 < n) : ∅ ∈ misses n := by
  simp [misses, show 1 ≠ n by omega]

/-- The proposed inequality between A318670 and A286518 for all n > 1. -/
theorem karttunen (hn : 1 < n) : (starters n).card ≤ (connected n).card := by
  have a : 1 ≤ (misses n).card := one_le_card.mpr ⟨_, empty_misses hn⟩
  have := budget hn
  exact le_trans (by omega) (lower hn)

theorem strict (hn : 1 < n) (composite : ¬n.Prime) :
    (starters n).card < (connected n).card := by
  obtain ⟨d, hd, pd, lt⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp composite
  have e : d ∈ proper n :=
    mem_erase.mpr ⟨lt.ne, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, pd⟩⟩
  have h : {d} ∈ misses n := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr e), ?_⟩
    simpa using lt.ne
  have a : 1 < (misses n).card :=
    one_lt_card.mpr ⟨_, empty_misses hn, _, h, by simp⟩
  have := budget hn
  exact lt_of_lt_of_le (by omega) (lower hn)

theorem equality (hn : 1 < n) :
    (starters n).card = (connected n).card ↔ n.Prime := by
  classical
  constructor
  · exact fun e => Classical.byContradiction fun h => (strict hn h).ne e
  · intro prime
    refine le_antisymm (karttunen hn) (card_le_card ?_)
    intro s hs
    have h := (mem_filter.mp hs).1
    refine mem_filter.mpr ⟨h, ?_⟩
    have sub : s ⊆ {n} := by
      intro d hd
      obtain ⟨pos, dv⟩ := vertex (mem_powerset.mp (mem_filter.mp h).1 hd)
      exact mem_singleton.mpr ((prime.eq_one_or_self_of_dvd d dv).resolve_left (by omega))
    simpa using sum_le_sum_of_subset (f := fun i : ℕ => i) sub

noncomputable def disconnected (n : ℕ) := spanning n \ connected n

theorem balance (hn : 1 < n) :
    (disconnected n).card + (connected n).card + (misses n).card =
      2 * 2 ^ (proper n).card := by
  unfold disconnected
  have h : connected n ⊆ spanning n := by classical exact filter_subset _ _
  rw [card_sdiff_add_card_eq_card h, split hn, card_union_of_disjoint (disjoint _),
    layer, add_assoc, layers, two_mul]



lemma divisor_count (hn : 1 < n) : (proper n).card + 2 = n.divisors.card := by
  have one : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  have e : vertices n = n.divisors.erase 1 := by
    ext d
    simp only [vertices, mem_filter, mem_erase]
    constructor
    · rintro ⟨hd, pos⟩
      exact ⟨by omega, hd⟩
    · rintro ⟨ne, hd⟩
      have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega : 0 < n)
      exact ⟨hd, by omega⟩
  have c := card_erase_of_mem (self_mem hn)
  have v := card_pos.mpr (show (vertices n).Nonempty from ⟨_, self_mem hn⟩)
  rw [e, card_erase_of_mem one] at c v
  unfold proper
  rw [e]
  omega

private lemma decay {m : ℕ} (hm : 28 ≤ m) :
    2 * 536789597 * m < 826 * 2 ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [show m + 1 - 2 = m - 2 + 1 by omega, pow_succ]
    omega

/-- Arithmetic of the sharp comparison for large divisor counts. The bound on
the number of disconnected sets is the bipartition argument in the README. -/
theorem large (hn : 1 < n) (hd : 56 ≤ n.divisors.card)
    (cuts : (disconnected n).card ≤ (n.divisors.card / 2 - 1) * 2 ^ (n.divisors.card / 2)) :
    1073578368 * (starters n).card < 536789597 * (connected n).card := by
  let m := n.divisors.card / 2
  have hm : 28 ≤ m := by unfold m; omega
  have h₁ : (disconnected n).card + 1 ≤ m * 2 ^ m := by
    change (disconnected n).card ≤ (m - 1) * 2 ^ m at cuts
    rw [Nat.sub_mul, one_mul] at cuts
    have p := Nat.two_pow_pos m
    have l := Nat.mul_le_mul_right (2 ^ m) (show 1 ≤ m by omega)
    rw [one_mul] at l
    omega
  have h₂ : 2 * 536789597 * ((disconnected n).card + 1) < 826 * 2 ^ (proper n).card := by
    calc
      _ ≤ 2 * 536789597 * (m * 2 ^ m) := Nat.mul_le_mul_left _ h₁
      _ < 826 * 2 ^ (m - 2) * 2 ^ m := by
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (decay hm) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← pow_add]
        have d := divisor_count hn
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold m; omega))
  have a : 1 ≤ (misses n).card := one_le_card.mpr ⟨_, empty_misses hn⟩
  have b := balance hn
  have l := lower hn
  have u := budget hn
  omega

/-- The extremal integer ratio is strictly below two. -/
theorem extremal_ratio :
    1073578368 * 1073579194 = (536789597 * 2147156736 : ℕ) ∧
    2147156736 < (2 * 1073579194 : ℕ) := by decide


end ConnectedDivisors
