module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push

@[expose] public section

noncomputable section
namespace PA
open Real Finset

variable {α β : Type}

def S (xs : List α) (f : α → ℝ) : ℝ := (xs.map f).sum

@[simp] lemma Snil (f : α → ℝ) : S [] f = 0 := rfl

@[simp] lemma Scons (x : α) (xs : List α) (f : α → ℝ) :
    S (x :: xs) f = f x + S xs f := by simp [S]

@[simp] lemma Sappend (xs ys : List α) (f : α → ℝ) :
    S (xs ++ ys) f = S xs f + S ys f := by simp [S]

lemma Smap (xs : List α) (u : α → β) (f : β → ℝ) :
    S (xs.map u) f = S xs (fun x => f (u x)) := by simp [S, Function.comp_def]

lemma Splus (xs : List α) (f g : α → ℝ) :
    S xs (fun x => f x + g x) = S xs f + S xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [Scons, Scons, Scons, ih]; ring

lemma Sminus (xs : List α) (f g : α → ℝ) :
    S xs (fun x => f x - g x) = S xs f - S xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [Scons, Scons, Scons, ih]; ring

lemma Smul (xs : List α) (c : ℝ) (f : α → ℝ) :
    S xs (fun x => c * f x) = c * S xs f := List.sum_map_mul_left xs f c

lemma Smul' (xs : List α) (c : ℝ) (f : α → ℝ) :
    S xs (fun x => f x * c) = S xs f * c := List.sum_map_mul_right xs f c

lemma Sdiv (xs : List α) (c : ℝ) (f : α → ℝ) :
    S xs (fun x => f x / c) = S xs f / c := by simp_rw [div_eq_mul_inv, Smul']

lemma Sconst (xs : List α) (c : ℝ) : S xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [Scons, ih, List.length_cons]; push_cast; ring

lemma Smono {xs : List α} {f g : α → ℝ} (h : ∀ x ∈ xs, f x ≤ g x) : S xs f ≤ S xs g :=
  List.sum_le_sum h

lemma Scongr {xs : List α} {f g : α → ℝ} (h : ∀ x ∈ xs, f x = g x) : S xs f = S xs g :=
  le_antisymm (Smono fun x hx => (h x hx).le) (Smono fun x hx => (h x hx).ge)

lemma Snn {xs : List α} {f : α → ℝ} (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ S xs f := by
  simpa only [Sconst, mul_zero] using (Smono (xs := xs) (f := fun _ => 0) h)

lemma Sto {xs : List α} {f : α → ℝ} {a : α} (ha : a ∈ xs)
    (h : ∀ x ∈ xs, 0 ≤ f x) : f a ≤ S xs f := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  rw [Sappend,Scons]
  have hl : 0 ≤ S l f := Snn (fun x hx => h x (by simp [hx]))
  have hr : 0 ≤ S r f := Snn (fun x hx => h x (by simp [hx]))
  linarith

lemma Scomm (xs : List α) (ys : List β) (f : α → β → ℝ) :
    S xs (fun x => S ys (f x)) = S ys (fun y => S xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [Sconst]
  | cons a xs ih => simp only [Scons, Splus, ih]

/-- Left factor is the first child and right factor keeps the original root. -/
inductive Tree where
  | tip
  | fork (s t : Tree)
  deriving DecidableEq

open PA.Tree

@[simp] def kids : Tree → List Tree
  | tip => []
  | fork s t => s :: kids t

def proper : Tree → List Tree
  | tip => []
  | fork s t => (s :: proper s) ++ proper t

@[simp] def sz : Tree → ℕ
  | tip => 1
  | fork s t => sz s + sz t

def w (t : Tree) : ℝ := sz t

@[simp] lemma wtip : w tip = 1 := by simp [w]
@[simp] lemma wfork (s t : Tree) : w (fork s t) = w s + w t := by simp [w]

lemma sz_pos (t : Tree) : 0 < sz t := by
  induction t <;> simp
  omega

lemma w_one (t : Tree) : 1 ≤ w t := by
  unfold w
  exact_mod_cast (show 1 ≤ sz t from sz_pos t)
lemma wp (t : Tree) : 0 < w t := lt_of_lt_of_le zero_lt_one (w_one t)

lemma child_size (t : Tree) : S (kids t) w = w t - 1 := by
  induction t with
  | tip => simp
  | fork s t _ ih => rw [kids, Scons, wfork, ih]; ring

lemma smaller {s t : Tree} (h : s ∈ kids t) : w s < w t := by
  have e := Sto (f := w) h (fun x _ => (wp x).le)
  rw [child_size] at e
  linarith

/-- Pick one of the incident half-edges, including the stem to the parent.
Repeated outcomes are kept with their multiplicity. -/
@[simp] def slots : Tree → List Tree
  | tip => [fork tip tip]
  | fork s t => fork tip (fork s t) ::
       ((slots s).map (fun u => fork u t) ++ (slots t).map (fun v => fork s v))

lemma slots_length (t : Tree) : ((slots t).length : ℝ) = 2 * w t - 1 := by
  induction t with
  | tip => simp; norm_num
  | fork s t ih ig =>
    simp only [slots, List.length_cons, List.length_append, List.length_map, Nat.cast_add,
      Nat.cast_one, wfork, ih, ig]
    ring

lemma slots_size {x t : Tree} (hx : x ∈ slots t) : sz x = sz t + 1 := by
  induction t generalizing x with
  | tip => simp at hx; simp [hx]
  | fork s t ih ig =>
    simp only [slots, List.mem_cons, List.mem_append, List.mem_map] at hx
    rcases hx with rfl | ⟨u,hu,rfl⟩ | ⟨v,hv,rfl⟩
    · simp; omega
    · simp [ih hu]; omega
    · simp [ig hv]; omega
end PA
