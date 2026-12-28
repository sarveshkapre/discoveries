import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Counting by integral shifts and boundary faces

For each admissible direction, subtraction in the interior cancels the earlier
slice. Project the remaining points to a boundary, retaining the original points
as labels so the projection need not be injective. The projected coordinates are
rational. A strict inequality is resolved first in a tie.

The application to six-letter words uses twelve coordinates, one for each
lower and upper bound. The counting lemma is independent of the alphabet.
-/

noncomputable section

namespace AdditiveSquares

open Finset

/-- Composition of forward differences. -/
def diff : List ℕ → (ℕ → ℤ) → ℕ → ℤ
  | [], f, n => f n
  | d :: ds, f, n => diff ds f (n + d) - diff ds f n

lemma diff_perm {ds es : List ℕ} (h : ds.Perm es) (f : ℕ → ℤ) (n : ℕ) :
    diff ds f n = diff es f n := by
  induction h generalizing n with
  | nil => rfl
  | cons _ _ ih => simp only [diff, ih]
  | swap a b ds =>
    simp only [diff]
    rw [Nat.add_right_comm n b a]
    omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

lemma diff_sub (ds : List ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    diff ds (fun k => f k - g k) n = diff ds f n - diff ds g n := by
  induction ds generalizing n with
  | nil => rfl
  | cons a ds ih => simp only [diff, ih]; omega

lemma diff_step (ds : List ℕ) (f : ℕ → ℤ) (d n : ℕ) :
    diff ds (fun k => f (k + d) - f k) n = diff (d :: ds) f n := by
  induction ds generalizing n with
  | nil => rfl
  | cons a ds ih =>
    rw [diff, ih, ih]
    simp only [diff]
    rw [Nat.add_right_comm n d a]
    omega

lemma diff_sum {ι : Type} (s : Finset ι) (ds : List ℕ) (f : ι → ℕ → ℤ) (n : ℕ) :
    diff ds (fun k => ∑ i ∈ s, f i k) n = ∑ i ∈ s, diff ds (f i) n := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih => simp only [diff, ih, sum_sub_distrib]

/-- The constant term at grade zero can be treated separately. -/
def Vanishes (ds : List ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 0 < n → diff ds f n = 0

variable {I : Type}

abbrev Point (I : Type) := I → ℚ

def slide (x u : Point I) (t : ℚ) : Point I := fun i => x i - t * u i

structure Grading (I : Type) where
  height : Point I → ℚ
  slide_eq : ∀ x u t, height (slide x u t) = height x - t * height u

/-- Nonnegative integral direction with the indicated height. -/
def Ray (g : Grading I) (d : ℕ) (u : Point I) : Prop :=
  g.height u = d ∧ (∀ i, ∃ k : ℕ, u i = k) ∧ ∃ i, 0 < u i

lemma Ray.nonneg {g : Grading I} {d : ℕ} {u : Point I}
    (h : Ray g d u) (i : I) : 0 ≤ u i := by
  obtain ⟨k, hk⟩ := h.2.1 i
  rw [hk]
  positivity

/-- A substitution closed under sliding. -/
def Closed (P : Point I → Prop) : Prop :=
  ∀ x u, P x → P u → ∀ t, P (slide x u t)

def face (P : Point I → Prop) (i : I) (x : Point I) : Prop := P x ∧ x i = 0

lemma Closed.face {P : Point I → Prop} (h : Closed P) (i : I) :
    Closed (AdditiveSquares.face P i) := by
  rintro x u ⟨hx, hx'⟩ ⟨hu, hu'⟩ t
  exact ⟨h x u hx hu t, by simp [slide, hx', hu']⟩

/-- One integral direction per split. Only the faces attained by sliding
back along this direction need evidence at the next level. -/
inductive Plan (g : Grading I) : (Point I → Prop) → List ℕ → Prop
  | empty {P ds} (h : ∀ x, P x → (∀ i, 0 ≤ x i) → 0 < g.height x → False) :
      Plan g P ds
  | split {P ds d u} (hd : d ∈ ds) (hu : Ray g d u) (hp : P u)
      (children : ∀ i, 0 < u i → Plan g (face P i) (ds.erase d)) :
      Plan g P ds

/-- Coordinates labelled true are open at zero. -/
def Meets (s : I → Bool) (x : Point I) : Prop :=
  ∀ i, 0 ≤ x i ∧ (s i = true → 0 < x i)

lemma Meets.add {s : I → Bool} {x v : Point I} (h : Meets s x)
    (hv : ∀ i, 0 ≤ v i) : Meets s (x + v) := by
  intro i
  exact ⟨add_nonneg (h i).1 (hv i), fun hi => add_pos_of_pos_of_nonneg ((h i).2 hi) (hv i)⟩

section Boundaries

variable [LinearOrder I]

private def orderKey (s : I → Bool) (i : I) : ℕ ×ₗ I :=
  toLex (if s i then 0 else 1, i)

omit [LinearOrder I] in
private lemma key_injective (s : I → Bool) : Function.Injective (orderKey s) :=
  fun _ _ h => congrArg (fun x => (ofLex x).2) h

private lemma strict_before {s : I → Bool} {j i : I} (hj : s j = true) (hi : s i = false) :
    orderKey s j < orderKey s i := by
  simp [orderKey, Prod.Lex.lt_iff, hj, hi]

/-- After projecting to i, earlier tied indices are excluded. -/
private def openAt (s : I → Bool) (u : Point I) (i j : I) : Bool :=
  if 0 < u j then decide (orderKey s j < orderKey s i) else s j

private def timeAt (u : Point I) (i : I) (x : Point I) : ℚ := x i / u i

private def project (u : Point I) (i : I) (x : Point I) : Point I :=
  slide x u (timeAt u i x)

/-- A strict pivot owns the upper end of its interval instead of the lower end. -/
private def Window (b : Bool) (t : ℚ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ (b = true → 0 < t) ∧ (b = false → t < 1)

private def Piece (s : I → Bool) (u : Point I) (i : I) (x : Point I) : Prop :=
  Window (s i) (timeAt u i x) ∧ Meets (openAt s u i) (project u i x)

private lemma Piece.le {s : I → Bool} {u x : Point I} {i : I} (h : Piece s u i x)
    {j : I} (hj : 0 < u j) : timeAt u i x ≤ timeAt u j x := by
  change timeAt u i x ≤ x j / u j
  rw [le_div_iff₀ hj]
  exact sub_nonneg.mp (h.2 j).1

private lemma Piece.lt {s : I → Bool} {u x : Point I} {i : I} (h : Piece s u i x)
    {j : I} (hj : 0 < u j) (hji : orderKey s j < orderKey s i) :
    timeAt u i x < timeAt u j x := by
  change timeAt u i x < x j / u j
  rw [lt_div_iff₀ hj]
  exact sub_pos.mp ((h.2 j).2 (by simp [openAt, hj, hji]))

private lemma Piece.unique {s : I → Bool} {u x : Point I} {i j : I}
    (hi : 0 < u i) (hj : 0 < u j) (h : Piece s u i x) (k : Piece s u j x) : i = j := by
  apply key_injective s
  exact le_antisymm (not_lt.mp fun e => (h.lt hj e).not_ge (k.le hi))
    (not_lt.mp fun e => (k.lt hi e).not_ge (h.le hj))

private lemma Piece.no_step {s : I → Bool} {u x : Point I} {i : I}
    (hi : 0 < u i) (p : Piece s u i x) : ¬Meets s (x - u) := by
  intro step
  have e := (step i).1
  rw [Pi.sub_apply] at e
  have lim := p.1
  simp only [Window, timeAt, div_le_iff₀ hi, div_lt_iff₀ hi, one_mul] at lim
  cases hs : s i with
  | false => exact (lim.2.2.2 hs).not_ge (sub_nonneg.mp e)
  | true => exact (lim.2.1).not_gt (sub_pos.mp ((step i).2 hs))


private lemma Piece.shift {s : I → Bool} {u x v : Point I} {i : I}
    (h : Piece s u i x) (hn : ∀ j, 0 ≤ v j) (hv : v i = 0) :
    Piece s u i (x + v) ∧ project u i (x + v) = project u i x + v := by
  have t : timeAt u i (x + v) = timeAt u i x := by simp [timeAt, hv]
  have e : project u i (x + v) = project u i x + v := by
    ext j
    simp only [project, t, slide, Pi.add_apply]
    ring
  exact ⟨⟨t.symm ▸ h.1, e.symm ▸ (h.2.add hn)⟩, e⟩

private lemma lift_meets {s : I → Bool} {u x : Point I} {i : I}
    (hn : ∀ j, 0 ≤ u j) (h : Window (s i) (timeAt u i x))
    (hz : Meets (openAt s u i) (project u i x)) : Meets s x := by
  intro j
  have z := hz j
  simp only [project, slide] at z
  by_cases hj : 0 < u j
  · refine ⟨le_trans (mul_nonneg h.1 hj.le) (sub_nonneg.mp z.1), fun hs => ?_⟩
    cases hi : s i with
    | true => exact (mul_pos (h.2.2.1 hi) hj).trans_le (sub_nonneg.mp z.1)
    | false =>
      have ht := z.2 (by simp [openAt, hj, strict_before hs hi])
      exact lt_of_le_of_lt (mul_nonneg h.1 hj.le) (sub_pos.mp ht)
  · have hj' := le_antisymm (not_lt.mp hj) (hn j)
    simpa [openAt, hj'] using z

omit [LinearOrder I] in
private lemma shift_back (u x v : Point I) (i : I) (hi : v i = 0) :
    timeAt u i (x - v) = timeAt u i x ∧
    project u i (x - v) = project u i x - v := by
  have t : timeAt u i (x - v) = timeAt u i x := by simp [timeAt, hi]
  refine ⟨t, ?_⟩
  ext j
  simp only [project, t, slide, Pi.sub_apply]
  ring


variable [Fintype I]

private lemma find_piece {s : I → Bool} {u x : Point I}
    (hn : ∀ j, 0 ≤ u j) (hpos : ∃ i, 0 < u i)
    (hx : Meets s x) (h : ¬Meets s (x - u)) : ∃ i, 0 < u i ∧ Piece s u i x := by
  let a := univ.filter fun j => 0 < u j
  have ha : ∀ j, j ∈ a ↔ 0 < u j := by simp [a]
  have ane : a.Nonempty := hpos.imp fun i => (ha i).mpr
  obtain ⟨i, hi, mi⟩ := a.exists_min_image (fun j => timeAt u j x) ane
  let b := a.filter fun j => timeAt u j x = timeAt u i x
  have bne : b.Nonempty := ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
  obtain ⟨k, hk, mk⟩ := b.exists_min_image (orderKey s) bne
  obtain ⟨hk', ek⟩ := mem_filter.mp hk
  have pk := (ha k).mp hk'
  have le (j : I) (hj : 0 < u j) : timeAt u k x ≤ timeAt u j x :=
    ek.le.trans (mi j ((ha j).mpr hj))
  have lt (j : I) (hj : 0 < u j) (pe : orderKey s j < orderKey s k) :
      timeAt u k x < timeAt u j x := by
    refine lt_of_le_of_ne (le j hj) fun e => pe.not_ge ?_
    exact mk j (mem_filter.mpr ⟨(ha j).mpr hj, e.symm.trans ek⟩)
  have bound : ∀ j, timeAt u k x * u j ≤ x j := by
    intro j
    by_cases hj : 0 < u j
    · exact (le_div_iff₀ hj).mp (le j hj)
    · rw [le_antisymm (not_lt.mp hj) (hn j), mul_zero]
      exact (hx j).1
  have top : timeAt u k x ≤ 1 := by
    by_contra! e
    apply h
    intro j
    by_cases hj : 0 < u j
    · have hh := (mul_lt_mul_of_pos_right e hj).trans_le (bound j)
      rw [one_mul] at hh
      exact ⟨(sub_pos.mpr hh).le, fun _ => sub_pos.mpr hh⟩
    · simpa [le_antisymm (not_lt.mp hj) (hn j)] using hx j
  refine ⟨k, pk, ⟨div_nonneg (hx k).1 pk.le, top, fun h' =>
    div_pos ((hx k).2 h') pk, ?_⟩, ?_⟩
  · intro e
    refine lt_of_le_of_ne top fun he => h ?_
    intro j
    simp only [he, one_mul] at bound
    refine ⟨sub_nonneg.mpr (bound j), ?_⟩
    intro hj
    by_cases p : 0 < u j
    · have hh := (lt_div_iff₀ p).mp (lt j p (strict_before hj e))
      rw [he, one_mul] at hh
      exact sub_pos.mpr hh
    · simpa [le_antisymm (not_lt.mp p) (hn j)] using (hx j).2 hj
  · intro j
    refine ⟨sub_nonneg.mpr (bound j), ?_⟩
    by_cases hj : 0 < u j
    · intro hjk
      exact sub_pos.mpr ((lt_div_iff₀ hj).mp (lt j hj (by simpa [openAt, hj] using hjk)))
    · simpa [project, slide, openAt, le_antisymm (not_lt.mp hj) (hn j)] using (hx j).2


end Boundaries

/-- An integral step preserves the finite sets whenever their slacks permit it.
The slacks can be rational, even though a step has to be integral. -/
structure Slices (g : Grading I) (P : Point I → Prop) where
  pts : ℕ → Finset (Point I)
  slack : Point I → Point I
  strict : I → Bool
  inside : ∀ {n x}, x ∈ pts n → P (slack x)
  bound : ∀ {n x}, x ∈ pts n → (n : ℚ) ≤ g.height (slack x)
  valid : ∀ {n x}, x ∈ pts n → Meets strict (slack x)
  forward : ∀ {n x d v}, Ray g d v → P v → x ∈ pts n →
    x + v ∈ pts (n + d) ∧ slack (x + v) = slack x + v
  back : ∀ {n x d v}, Ray g d v → P v → x ∈ pts (n + d) →
    Meets strict (slack x - v) → x - v ∈ pts n ∧ slack (x - v) = slack x - v

def Slices.count {g : Grading I} {P : Point I → Prop} (S : Slices g P) (n : ℕ) : ℤ :=
  (S.pts n).card

namespace Slices

variable {g : Grading I} {P : Point I → Prop} (S : Slices g P)
  {u : Point I} {d : ℕ} [LinearOrder I]

open scoped Classical in
private def part (d : ℕ) (u : Point I) (i : I) (n : ℕ) : Finset (Point I) :=
  (S.pts (n + d)).filter fun x => Piece S.strict u i (S.slack x)

private lemma mem_part {n : ℕ} {i : I} {x : Point I} :
    x ∈ S.part d u i n ↔ x ∈ S.pts (n + d) ∧ Piece S.strict u i (S.slack x) := by
  classical
  exact mem_filter

/-- Keep the original labels. Only coordinates measuring the distance from
the faces have changed. All later directions have zero i-th coordinate. -/
private def boundary (hc : Closed P) (hu : Ray g d u) (hp : P u) (i : I) (hi : 0 < u i) :
    Slices g (face P i) where
  pts := S.part d u i
  slack x := project u i (S.slack x)
  strict := openAt S.strict u i
  inside := by
    intro n x hx
    obtain ⟨h, _⟩ := S.mem_part.mp hx
    refine ⟨hc _ _ (S.inside h) hp _, ?_⟩
    simp [project, slide, timeAt, hi.ne']
  bound := by
    intro n x hx
    obtain ⟨h, p⟩ := S.mem_part.mp hx
    have l := S.bound h
    rw [Nat.cast_add] at l
    rw [project, g.slide_eq, hu.1]
    have t := mul_le_mul_of_nonneg_right p.1.2.1 (Nat.cast_nonneg (α := ℚ) d)
    linarith
  valid := fun hx => (S.mem_part.mp hx).2.2
  forward := by
    intro n x b v hv hfv hx
    obtain ⟨h, p⟩ := S.mem_part.mp hx
    obtain ⟨h', e⟩ := S.forward hv hfv.1 h
    obtain ⟨ha, he⟩ := p.shift hv.nonneg hfv.2
    rw [Nat.add_right_comm n d b] at h'
    exact ⟨S.mem_part.mpr ⟨h', e.symm ▸ ha⟩, by rw [e, he]⟩
  back := by
    intro n x b v hv hfv hx hz
    obtain ⟨h, p⟩ := S.mem_part.mp hx
    rw [Nat.add_right_comm n b d] at h
    obtain ⟨t, q⟩ := shift_back u (S.slack x) v i hfv.2
    have pk : Piece S.strict u i (S.slack x - v) := ⟨by rw [t]; exact p.1, by rw [q]; exact hz⟩
    obtain ⟨h', e⟩ := S.back hv hfv.1 h (lift_meets hu.nonneg pk.1 pk.2)
    exact ⟨S.mem_part.mpr ⟨h', e.symm ▸ pk⟩, by rw [e, q]⟩


/-- The complement of the translate splits without multiplicities. -/
private lemma step_count [Fintype I] (hu : Ray g d u) (hp : P u) (n : ℕ) :
    S.count (n + d) - S.count n =
      ∑ i ∈ univ.filter (fun j => 0 < u j), ((S.part d u i n).card : ℤ) := by
  classical
  let live := univ.filter fun j => 0 < u j
  let moved := (S.pts n).image fun x => x + u
  have sub : moved ⊆ S.pts (n + d) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (S.forward hu hp hy).1
  have step {x : Point I} (hx : x ∈ S.pts (n + d)) :
      x ∈ moved ↔ Meets S.strict (S.slack x - u) := by
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rw [(S.forward hu hp hy).2, add_sub_cancel_right]
      exact S.valid hy
    · intro h
      exact mem_image.mpr ⟨x - u, (S.back hu hp hx h).1, sub_add_cancel x u⟩
  have pieces : S.pts (n + d) \ moved = live.biUnion (fun i => S.part d u i n) := by
    ext x
    rw [mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨hx, he⟩
      obtain ⟨i, hi, p⟩ := find_piece hu.nonneg hu.2.2 (S.valid hx) (mt (step hx).mpr he)
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, S.mem_part.mpr ⟨hx, p⟩⟩
    · rintro ⟨i, hi, h⟩
      obtain ⟨hx, p⟩ := S.mem_part.mp h
      exact ⟨hx, mt (step hx).mp (p.no_step (mem_filter.mp hi).2)⟩
  have disj : (↑live : Set I).PairwiseDisjoint (fun i => S.part d u i n) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hxi hxj
    exact ne ((S.mem_part.mp hxi).2.unique (mem_filter.mp hi).2
      (mem_filter.mp hj).2 (S.mem_part.mp hxj).2)
  have card : moved.card = (S.pts n).card :=
    card_image_of_injective _ fun _ _ e => add_right_cancel e
  have h := congrArg Finset.card pieces
  rw [card_sdiff_of_subset sub, card_biUnion disj] at h
  have e := congrArg Nat.cast (α := ℕ) (β := ℤ) h
  rw [Int.natCast_sub (card_le_card sub), card, Nat.cast_sum] at e
  exact e


end Slices

theorem diff_congr {f g : ℕ → ℤ} (ds : List ℕ) (e : ∀ k, 0 < k → f k = g k)
    (n : ℕ) (hn : 0 < n) : diff ds f n = diff ds g n := by
  induction ds generalizing n with
  | nil => exact e n hn
  | cons d ds ih => rw [diff, diff, ih (n+d) (by omega), ih n hn]

/-- A finite direction tree gives a recurrence valid at every positive grade. -/
theorem Plan.vanishes [LinearOrder I] [Fintype I] {g : Grading I} {P : Point I → Prop}
    {ds : List ℕ} (h : Plan g P ds) (hc : Closed P) (S : Slices g P) :
    Vanishes ds S.count := by
  classical
  induction h with
  | @empty P ds he =>
    have e : ∀ m, 0 < m → S.count m = 0 := by
      intro m hm
      have hem : S.pts m = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact he (S.slack x) (S.inside hx) (fun i => (S.valid hx i).1)
          (lt_of_lt_of_le (by exact_mod_cast hm) (S.bound hx))
      simp [Slices.count, hem]
    intro n hn
    rw [diff_congr ds e _ hn]
    clear e he
    induction ds generalizing n with
    | nil => rfl
    | cons d ds ih => rw [diff, ih (n+d) (by omega), ih n hn, sub_zero]
  | @split P ds d u hd hu hp _ ih =>
    intro n hn
    rw [diff_perm (List.perm_cons_erase hd), ← diff_step]
    rw [show (fun k => S.count (k + d) - S.count k) = _ from
      funext (S.step_count hu hp)]
    rw [diff_sum _ _ (fun i m => ((S.part d u i m).card : ℤ))]
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact ih i hi' (hc.face i) (S.boundary hc hu hp i hi') n hn


end AdditiveSquares
