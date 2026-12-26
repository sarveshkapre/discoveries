module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Disjoint
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
Finite support characterization for AICR 0075. The two secrets are Boolean.
A row contains one share for each of n participants. Each allowed coin outcome
has positive real probability; coins may have different weights and different
outcomes may produce the same row.
-/

@[expose] public section

namespace WeakPrivacy

open scoped BigOperators Classical

universe u v
variable {n : ℕ} {Share : Fin n → Type u}

abbrev Row (Share : Fin n → Type u) := (i : Fin n) → Share i
abbrev View (Share : Fin n → Type u) (A : Finset (Fin n)) := (i : A) → Share i

def project (A : Finset (Fin n)) (r : Row Share) : View Share A := fun i => r i

def forget {A B : Finset (Fin n)} (h : A ⊆ B) (x : View Share B) : View Share A :=
  fun i => x ⟨i.val, h i.property⟩

def projected (T : Set (Row Share)) (A : Finset (Fin n)) : Set (View Share A) :=
  project A '' T

private theorem projected_subset_of_larger_eq {T U : Set (Row Share)}
    {A B : Finset (Fin n)} (h : A ⊆ B) (heq : projected T B = projected U B) :
    projected T A = projected U A := by
  have restrict (R : Set (Row Share)) : forget (Share := Share) h '' projected R B = projected R A := by
    rw [projected, Set.image_image]
    rfl
  rw [← restrict T, heq, restrict U]

/-- Distinct tables for secrets false and true, tested only at the two boundary sizes. -/
def Boundary (T : Bool → Set (Row Share)) (k : ℕ) : Prop :=
  (∀ A : Finset (Fin n), A.card = k → Disjoint (projected (T false) A) (projected (T true) A)) ∧
  (∀ A : Finset (Fin n), A.card = k - 1 → projected (T false) A = projected (T true) A)

structure Dealer (Share : Fin n → Type u) (Coin : Bool → Type v) [∀ b, Fintype (Coin b)] where
  deal : (b : Bool) → Coin b → Row Share
  weight : (b : Bool) → Coin b → ℝ
  positive : ∀ b c, 0 < weight b c
  normalized : ∀ b, ∑ c, weight b c = 1

namespace Dealer
variable {Coin : Bool → Type v} [∀ b, Fintype (Coin b)]
variable (D : Dealer Share Coin)

def table (b : Bool) : Set (Row Share) := Set.range (D.deal b)

private theorem mem_projected_table (A : Finset (Fin n)) (b : Bool) (x : View Share A) :
    x ∈ projected (D.table b) A ↔ ∃ c, project A (D.deal b c) = x := by
  constructor
  · rintro ⟨r, ⟨c, rfl⟩, hx⟩
    exact ⟨c, hx⟩
  · rintro ⟨c, rfl⟩
    exact ⟨D.deal b c, ⟨c, rfl⟩, rfl⟩

/-- Probability of seeing exactly x when only the participants in A reveal shares. -/
noncomputable def mass (A : Finset (Fin n)) (b : Bool) (x : View Share A) : ℝ :=
  ∑ c, if project A (D.deal b c) = x then D.weight b c else 0

private theorem mass_nonneg (A : Finset (Fin n)) (b : Bool) (x : View Share A) :
    0 ≤ D.mass A b x := by
  unfold mass
  exact Finset.sum_nonneg fun c _ => by split_ifs <;> simp [le_of_lt (D.positive b c)]

private theorem mass_le_one (A : Finset (Fin n)) (b : Bool) (x : View Share A) :
    D.mass A b x ≤ 1 := by
  rw [← D.normalized b]
  unfold mass
  exact Finset.sum_le_sum fun c _ => by split_ifs <;> simp [le_of_lt (D.positive b c)]

private theorem weight_le_mass (A : Finset (Fin n)) (b : Bool) (c : Coin b) :
    D.weight b c ≤ D.mass A b (project A (D.deal b c)) := by
  unfold mass
  let f (d : Coin b) := if project A (D.deal b d) = project A (D.deal b c) then D.weight b d else 0
  have h : ∀ d ∈ (Finset.univ : Finset (Coin b)), 0 ≤ f d :=
    fun d _ => by dsimp [f]; split_ifs <;> simp [le_of_lt (D.positive b d)]
  simpa [f] using Finset.single_le_sum h (Finset.mem_univ c)

private theorem mass_pos_iff (A : Finset (Fin n)) (b : Bool) (x : View Share A) :
    0 < D.mass A b x ↔ x ∈ projected (D.table b) A := by
  rw [D.mem_projected_table]
  constructor
  · contrapose!
    intro h
    simp [mass, h]
  · rintro ⟨c, rfl⟩
    exact (D.positive b c).trans_le (D.weight_le_mass A b c)

/-- Perfect correctness quantifies over every dealer outcome, as in Definition 2.2. -/
def Decodes (A : Finset (Fin n)) : Prop :=
  ∃ read : View Share A → Bool, ∀ b c, read (project A (D.deal b c)) = b

private theorem decodes_iff (A : Finset (Fin n)) :
    D.Decodes A ↔ Disjoint (projected (D.table false) A) (projected (D.table true) A) := by
  rw [Set.disjoint_left]
  constructor
  · rintro ⟨read, correct⟩ x hx hy
    obtain ⟨c, hc⟩ := (D.mem_projected_table A false x).mp hx
    obtain ⟨d, hd⟩ := (D.mem_projected_table A true x).mp hy
    have hf := correct false c
    have ht := correct true d
    rw [hc] at hf
    rw [hd] at ht
    exact Bool.noConfusion (hf.symm.trans ht)
  · intro disj
    refine ⟨fun x => decide (x ∈ projected (D.table true) A), ?_⟩
    intro b c
    have hm := (D.mem_projected_table A b _).mpr ⟨c, rfl⟩
    cases b
    · simpa using disj hm
    · simpa using hm

private theorem decodes_mono {A B : Finset (Fin n)} (h : A ⊆ B) (hA : D.Decodes A) :
    D.Decodes B := by
  obtain ⟨read, correct⟩ := hA
  exact ⟨fun x => read (forget h x), correct⟩

/-- The likelihood-ratio inequality, for every view and ordered pair of secrets. -/
def PrivateAt (k : ℕ) (p : ℝ) : Prop :=
  ∀ (A : Finset (Fin n)), A.card < k →
    ∀ (a b : Bool) (x : View Share A), p * D.mass A b x ≤ D.mass A a x

/-- The paper's two requirements with one p for the entire scheme. -/
def WeakThreshold (k : ℕ) : Prop :=
  (∀ A : Finset (Fin n), k ≤ A.card → D.Decodes A) ∧
  ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ D.PrivateAt k p

private theorem exists_atom_floor :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ b c, p ≤ D.weight b c := by
  classical
  let W := insert (1 : ℝ)
    (Finset.univ.image (D.weight false) ∪ Finset.univ.image (D.weight true))
  have one_mem : 1 ∈ W := Finset.mem_insert_self ..
  have hW : W.Nonempty := ⟨1, one_mem⟩
  refine ⟨W.min' hW, ?_, W.min'_le 1 one_mem, ?_⟩
  · have hm := W.min'_mem hW
    simp only [W, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hm
    rcases hm with h | ⟨c, h⟩ | ⟨c, h⟩
    · rw [h]; norm_num
    · rw [← h]; exact D.positive false c
    · rw [← h]; exact D.positive true c
  · intro b c
    apply W.min'_le
    cases b <;> simp [W]

/-- Any positive lower bound on individual outcome weights suffices for all coalitions. -/
theorem privateAt_of_floor {k : ℕ} (hkn : k ≤ n) {p : ℝ} (hp : 0 < p)
    (low : ∀ b c, p ≤ D.weight b c)
    (eq : ∀ A : Finset (Fin n), A.card = k - 1 →
      projected (D.table false) A = projected (D.table true) A) : D.PrivateAt k p := by
  intro A ha a b x
  obtain ⟨B, hAB, _, hB⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ A) (show A.card ≤ k - 1 by omega)
    (show k - 1 ≤ (Finset.univ : Finset (Fin n)).card by simpa using (show k - 1 ≤ n by omega))
  have same := projected_subset_of_larger_eq hAB (eq B hB)
  by_cases hx : x ∈ projected (D.table b) A
  · have hy : x ∈ projected (D.table a) A := by
      cases a <;> cases b <;> simp_all
    obtain ⟨c, hc⟩ := (D.mem_projected_table A a x).mp hy
    calc
      p * D.mass A b x ≤ p * 1 := mul_le_mul_of_nonneg_left (D.mass_le_one A b x) hp.le
      _ = p := mul_one p
      _ ≤ D.weight a c := low a c
      _ ≤ D.mass A a x := hc ▸ D.weight_le_mass A a c
  · have hz := not_lt.mp (fun hpos => hx ((D.mass_pos_iff A b x).mp hpos))
    rw [le_antisymm hz (D.mass_nonneg A b x), mul_zero]
    exact D.mass_nonneg A a x

/-- Boundary characterization for arbitrary k between 1 and n. -/
theorem threshold_iff_boundary {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    D.WeakThreshold k ↔ Boundary D.table k := by
  constructor
  · rintro ⟨dec, p, hp, _, priv⟩
    refine ⟨fun A ha => (D.decodes_iff A).mp (dec A ha.ge), ?_⟩
    intro A ha
    have hAk : A.card < k := by omega
    have transfer (a b : Bool) (x : View Share A) (hx : x ∈ projected (D.table b) A) :
        x ∈ projected (D.table a) A :=
      (D.mass_pos_iff A a x).mp ((mul_pos hp ((D.mass_pos_iff A b x).mpr hx)).trans_le
        (priv A hAk a b x))
    exact Set.ext fun x => ⟨transfer true false x, transfer false true x⟩
  · rintro ⟨sep, eq⟩
    refine ⟨?_, ?_⟩
    · intro A ha
      obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq ha
      exact D.decodes_mono hBA ((D.decodes_iff B).mpr (sep B hB))
    · obtain ⟨p, hp, hp1, low⟩ := D.exists_atom_floor
      exact ⟨p, hp, hp1, D.privateAt_of_floor hkn hp low eq⟩

/-- The boundary projection tests for the (n−1)-out-of-n threshold. -/
theorem aicr0075_iff (hn : 2 ≤ n) :
    D.WeakThreshold (n - 1) ↔
      (∀ A : Finset (Fin n), A.card = n - 1 →
        Disjoint (projected (D.table false) A) (projected (D.table true) A)) ∧
      (∀ A : Finset (Fin n), A.card = n - 2 →
        projected (D.table false) A = projected (D.table true) A) := by
  simpa [Boundary, Nat.sub_sub] using
    (D.threshold_iff_boundary (k := n - 1) (by omega) (by omega))

end Dealer

/-- Sample uniformly from the rows of each nonempty table, keeping the original share alphabets. -/
noncomputable def uniformDealer (T : Bool → Finset (Row Share)) (hne : ∀ b, (T b).Nonempty) :
    Dealer Share (fun b => ↥(T b)) where
  deal _ c := c.val
  weight b _ := ((T b).card : ℝ)⁻¹
  positive b _ := inv_pos.mpr (by exact_mod_cast (Finset.card_pos.mpr (hne b)))
  normalized b := by
    have hc : ((T b).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr (hne b))
    simp [nsmul_eq_mul, hc]

theorem uniformDealer_table (T : Bool → Finset (Row Share)) (hne : ∀ b, (T b).Nonempty)
    (b : Bool) : (uniformDealer T hne).table b = (T b : Set (Row Share)) := by
  ext r
  change (∃ c : ↥(T b), c.val = r) ↔ r ∈ T b
  exact ⟨fun ⟨c, h⟩ => h ▸ c.property, fun h => ⟨⟨r, h⟩, rfl⟩⟩

/-- Finite tables satisfying the boundary tests actually give a randomized scheme. -/
theorem tables_realize_threshold_iff (T : Bool → Finset (Row Share)) (hne : ∀ b, (T b).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∃ D : Dealer Share (fun b => ↥(T b)),
      (∀ b, D.table b = (T b : Set (Row Share))) ∧ D.WeakThreshold k) ↔
      Boundary (fun b => (T b : Set (Row Share))) k := by
  constructor
  · rintro ⟨D, hT, hw⟩
    rw [← funext hT]
    exact (D.threshold_iff_boundary hk hkn).mp hw
  · intro hb
    refine ⟨uniformDealer T hne, uniformDealer_table T hne, ?_⟩
    apply ((uniformDealer T hne).threshold_iff_boundary hk hkn).mpr
    rwa [funext (uniformDealer_table T hne)]

/-- With uniform rows, one explicit p for every unauthorized view is 1 / (larger table size). -/
theorem uniform_privacy_parameter (T : Bool → Finset (Row Share)) (hne : ∀ b, (T b).Nonempty)
    {k : ℕ} (hkn : k ≤ n) (hb : Boundary (fun b => (T b : Set (Row Share))) k) :
    let p := ((max (T false).card (T true).card : ℕ) : ℝ)⁻¹
    0 < p ∧ p ≤ 1 ∧ (uniformDealer T hne).PrivateAt k p := by
  dsimp only
  have hm (b : Bool) : (T b).card ≤ max (T false).card (T true).card := by
    cases b <;> simp
  have hcard (b : Bool) : (0 : ℝ) < (T b).card := by exact_mod_cast (Finset.card_pos.mpr (hne b))
  have hone : (1 : ℝ) ≤ (max (T false).card (T true).card : ℕ) := by
    exact_mod_cast (Finset.card_pos.mpr (hne false)).trans_le (hm false)
  have hp := inv_pos.mpr (zero_lt_one.trans_le hone)
  refine ⟨hp, (inv_le_one₀ (zero_lt_one.trans_le hone)).mpr hone, ?_⟩
  apply (uniformDealer T hne).privateAt_of_floor hkn hp
  · intro b c
    exact inv_anti₀ (hcard b) (by exact_mod_cast hm b)
  · simpa only [uniformDealer_table] using hb.2

#print axioms Dealer.aicr0075_iff
#print axioms tables_realize_threshold_iff
#print axioms uniform_privacy_parameter

end WeakPrivacy
