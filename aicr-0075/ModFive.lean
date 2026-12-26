module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import WeakPrivacy
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
A constant-alphabet construction for AICR 0075.
The first moment is fixed at zero. The bit is a function of the second moment.
-/

@[expose] public section

namespace WeakPrivacy.ModFive

open scoped BigOperators Classical
open Filter

abbrev Symbol := ZMod 5
abbrev Word (n : ℕ) := Row (fun _ : Fin n => Symbol)

def bit (q : Symbol) : Bool := decide (q = 0 ∨ q = 1)

def firstMoment (r : Word n) : Symbol := ∑ i, r i
def secondMoment (r : Word n) : Symbol := ∑ i, r i ^ 2

def words (n : ℕ) (b : Bool) : Set (Word n) :=
  {r | firstMoment r = 0 ∧ bit (secondMoment r) = b}

/-- Whatever the visible second moment and the required sum of the missing entries,
the missing pair can realize either bit. This is a complete finite residue check. -/
theorem two_symbols : ∀ (required visible : Symbol) (b : Bool),
    ∃ a : Symbol, bit (visible + (a ^ 2 + (required - a) ^ 2)) = b := by
  decide +kernel

private theorem complement_card (A : Finset (Fin n)) :
    Aᶜ.card = n - A.card := by
  simp [Finset.card_compl]

private theorem firstMoment_eq_of_same_view {A : Finset (Fin n)} {r t : Word n}
    (h : project A r = project A t) :
    ∑ i ∈ A, r i = ∑ i ∈ A, t i := by
  apply Finset.sum_congr rfl
  intro i hi
  exact congrFun h ⟨i, hi⟩

private theorem row_eq_of_one_missing {A : Finset (Fin n)} {r t : Word n} {i : Fin n}
    (hi : Aᶜ = {i}) (view : project A r = project A t)
    (hs : firstMoment r = firstMoment t) : r = t := by
  have hri : (∑ j ∈ A, r j) + r i = firstMoment r := by
    simpa [hi, firstMoment] using A.sum_add_sum_compl r
  have hti : (∑ j ∈ A, t j) + t i = firstMoment t := by
    simpa [hi, firstMoment] using A.sum_add_sum_compl t
  have hsum := firstMoment_eq_of_same_view view
  have heq : r i = t i := add_left_cancel (by rw [hri, hs, ← hti, hsum])
  funext j
  by_cases hj : j ∈ A
  · exact congrFun view ⟨j, hj⟩
  · have hj' : j = i := by
      have hm : j ∈ Aᶜ := Finset.mem_compl.mpr hj
      simpa [hi] using hm
    subst j
    exact heq

private def fill (A : Finset (Fin n)) (x : View (fun _ => Symbol) A)
    (i : Fin n) (a b : Symbol) : Word n :=
  fun j => if h : j ∈ A then x ⟨j,h⟩ else if j = i then a else b

private theorem fill_moment {A : Finset (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (ho : Aᶜ = {i, j}) (x : View (fun _ => Symbol) A) (a b : Symbol)
    (f : Symbol → Symbol) :
    (∑ u, f (fill A x i a b u)) = (∑ u : A, f (x u)) + (f a + f b) := by
  have hi : i ∉ A := by
    apply Finset.mem_compl.mp
    simp [ho]
  have hj : j ∉ A := by
    apply Finset.mem_compl.mp
    simp [ho]
  rw [← A.sum_add_sum_compl (fun u => f (fill A x i a b u)), ho]
  congr 1
  · rw [Finset.sum_coe_sort_eq_attach, ← Finset.sum_attach A (fun u => f (fill A x i a b u))]
    apply Finset.sum_congr rfl
    intro u hu
    simp [fill]
  · simp [fill, hi, hj, Ne.symm hij, Finset.sum_insert, hij]

private theorem full_view_of_two_missing {A : Finset (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (ho : Aᶜ = {i, j}) (b : Bool) :
    projected (words n b) A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let s : Symbol := ∑ u : A, x u
  let q : Symbol := ∑ u : A, x u ^ 2
  obtain ⟨a, ha⟩ := two_symbols (-s) q b
  let r := fill A x i a (-s - a)
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · change (∑ u, id (fill A x i a (-s - a) u)) = 0
    rw [fill_moment hij ho x a (-s - a) id]
    change s + (a + (-s - a)) = 0
    abel
  · unfold secondMoment r
    rw [fill_moment hij ho x a (-s - a) (fun c => c ^ 2)]
    exact ha
  · funext u
    simp [project, r, fill, u.property]

theorem projected_full (hn : 2 ≤ n) (A : Finset (Fin n)) (hA : A.card = n - 2)
    (b : Bool) : projected (words n b) A = Set.univ := by
  have hc : Aᶜ.card = 2 := by rw [complement_card, hA]; omega
  obtain ⟨i,j,hij,ho⟩ := Finset.card_eq_two.mp hc
  exact full_view_of_two_missing hij ho b

theorem boundary (hn : 2 ≤ n) : Boundary (words n) (n - 1) := by
  constructor
  · intro A hA
    have hc : Aᶜ.card = 1 := by rw [complement_card, hA]; omega
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
    rw [Set.disjoint_left]
    rintro x ⟨r, hr, hrx⟩ ⟨t, ht, htx⟩
    change firstMoment r = 0 ∧ bit (secondMoment r) = false at hr
    change firstMoment t = 0 ∧ bit (secondMoment t) = true at ht
    have hrt := row_eq_of_one_missing hi (hrx.trans htx.symm) (hr.1.trans ht.1.symm)
    subst t
    exact Bool.noConfusion (hr.2.symm.trans ht.2)
  · intro A hA
    have hc : A.card = n - 2 := by omega
    rw [projected_full hn A hc, projected_full hn A hc]

noncomputable def table (n : ℕ) (b : Bool) : Finset (Word n) :=
  Finset.univ.filter fun r => firstMoment r = 0 ∧ bit (secondMoment r) = b

theorem table_eq (n : ℕ) (b : Bool) : (table n b : Set (Word n)) = words n b := by
  ext r
  simp [table, words]

theorem table_nonempty (hn : 2 ≤ n) (b : Bool) : (table n b).Nonempty := by
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n - 2) (by simp)
  have hx : (fun _ : A => (0 : Symbol)) ∈ projected (words n b) A := by
    rw [projected_full hn A hA]
    trivial
  obtain ⟨r, hr, _⟩ := hx
  exact ⟨r, by change r ∈ (table n b : Set (Word n)); rwa [table_eq]⟩

noncomputable def scheme (hn : 2 ≤ n) :
    Dealer (fun _ : Fin n => Symbol) (fun b => ↥(table n b)) :=
  uniformDealer (table n) (table_nonempty hn)

theorem scheme_weakThreshold (hn : 2 ≤ n) : (scheme hn).WeakThreshold (n - 1) := by
  apply ((scheme hn).threshold_iff_boundary (by omega) (by omega)).mpr
  have h : (scheme hn).table = words n :=
    funext fun b => (uniformDealer_table _ _ b).trans (table_eq n b)
  rw [h]
  exact boundary hn

/-- An explicit positive parameter for the uniform dealer, valid at each n. -/
theorem scheme_privacy (hn : 2 ≤ n) :
    let p := ((max (table n false).card (table n true).card : ℕ) : ℝ)⁻¹
    0 < p ∧ p ≤ 1 ∧ (scheme hn).PrivateAt (n - 1) p := by
  apply uniform_privacy_parameter _ _ (Nat.sub_le n 1)
  have h : (fun b => (table n b : Set (Word n))) = words n := funext (table_eq n)
  rw [h]
  exact boundary hn

/-- Every participant uses the same five-symbol alphabet. -/
theorem alphabet_size : Fintype.card Symbol = 5 := ZMod.card 5

/-- The maximum log-base-2 alphabet size divided by log-base-2 n tends to zero. -/
theorem share_size_sublogarithmic :
    Tendsto (fun n : ℕ =>
      Real.logb 2 (Fintype.card Symbol : ℝ) / Real.logb 2 (n : ℝ)) atTop (nhds 0) := by
  apply Tendsto.div_atTop (a := Real.logb 2 (Fintype.card Symbol : ℝ)) tendsto_const_nhds
  exact (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- The construction realizes the AICR threshold for all n with sublogarithmic share size. -/
theorem aicr0075 :
    (∀ n : ℕ, ∀ hn : 2 ≤ n, (scheme hn).WeakThreshold (n - 1)) ∧
      Tendsto (fun n : ℕ =>
        Real.logb 2 (Fintype.card Symbol : ℝ) / Real.logb 2 (n : ℝ)) atTop (nhds 0) :=
  ⟨fun _ => scheme_weakThreshold, share_size_sublogarithmic⟩

#print axioms two_symbols
#print axioms aicr0075
#print axioms scheme_privacy

end WeakPrivacy.ModFive
