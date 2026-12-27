import Ranked.Forest

/-!
# Split trees as finite sets of occupied addresses

A particle samples an infinite ray in advance and stops at the first
empty site. Its unused suffix is still available for the analysis.
This section is deterministic. It makes no distributional assumption
on the rays.
-/

noncomputable section
open Finset
namespace Ranked

abbrev Ray := ℕ → ℕ

def prefixAt (f : Ray) (k : ℕ) : Address := List.ofFn fun i : Fin k => f i

theorem prefix_length (f : Ray) (k : ℕ) : (prefixAt f k).length = k :=
  List.length_ofFn

theorem earlier (f : Ray) {j k : ℕ} (h : j ≤ k) : prefixAt f j <+: prefixAt f k := by
  apply List.prefix_iff_getElem.mpr
  exact ⟨by simpa only [prefix_length] using h, fun i _ => by simp [prefixAt]⟩

def visits (f : Ray) (v : Address) : Prop := prefixAt f v.length = v

instance (f : Ray) (v : Address) : Decidable (visits f v) :=
  inferInstanceAs (Decidable (prefixAt f v.length = v))

theorem visits_start (f : Ray) (k : ℕ) : visits f (prefixAt f k) := by
  rw [visits, prefix_length]

theorem visits_of_prefix {f : Ray} {u v : Address} (h : visits f v) (e : u <+: v) :
    visits f u := by
  have g := earlier f e.length_le
  rw [show prefixAt f v.length = v from h] at g
  have l := prefix_length f u.length
  rcases List.prefix_or_prefix_of_prefix g e with t | t
  · exact t.eq_of_length_le l.ge
  · exact (t.eq_of_length_le l.le).symm

theorem gap (S : Finset Address) (f : Ray) : ∃ k, prefixAt f k ∉ S := by
  refine ⟨S.sup List.length + 1, fun h => ?_⟩
  have e := le_sup (f := List.length) h
  rw [prefix_length] at e
  omega

def stop (S : Finset Address) (f : Ray) := Nat.find (gap S f)

def arrive (S : Finset Address) (f : Ray) := prefixAt f (stop S f)

theorem new_site (S : Finset Address) (f : Ray) : arrive S f ∉ S :=
  Nat.find_spec (gap S f)

theorem full_before {S : Finset Address} {f : Ray} {k : ℕ} (h : k < stop S f) :
    prefixAt f k ∈ S := by
  by_contra e
  exact Nat.find_min (gap S f) h e

/-- After n insertions the first n rays have been used. -/
def tree (f : ℕ → Ray) : ℕ → Finset Address
  | 0 => ∅
  | n+1 => insert (arrive (tree f n) (f n)) (tree f n)

theorem tree_size (f : ℕ → Ray) (n : ℕ) : (tree f n).card = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tree, card_insert_of_notMem (new_site _ _), ih]

def ClosedUp (S : Finset Address) := ∀ ⦃u v⦄, u <+: v → v ∈ S → u ∈ S

theorem tree_closed (f : ℕ → Ray) (n : ℕ) : ClosedUp (tree f n) := by
  induction n with
  | zero => intro u v _ h; exact False.elim (notMem_empty v h)
  | succ n ih =>
    intro u v h g
    rw [tree, mem_insert] at g ⊢
    rcases g with rfl | g
    · rcases le_or_gt (stop (tree f n) (f n)) u.length with e | e
      · exact Or.inl (h.eq_of_length_le (by simpa [arrive, prefix_length] using e))
      · have p := visits_of_prefix (visits_start _ _) h
        have q := full_before e
        rw [show prefixAt (f n) u.length = u from p] at q
        exact Or.inr q
    · exact Or.inr (ih h g)

def hits (f : ℕ → Ray) (v : Address) : ℕ → ℕ
  | 0 => 0
  | n+1 => hits f v n + if visits (f n) v then 1 else 0

theorem hits_prefix (f : ℕ → Ray) {u v : Address} (h : u <+: v) (n : ℕ) :
    hits f v n ≤ hits f u n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [hits, hits]
    refine Nat.add_le_add ih ?_
    by_cases e : visits (f n) v
    · rw [if_pos e, if_pos (visits_of_prefix e h)]
    · rw [if_neg e]
      exact Nat.zero_le _

/-- A missed ray can be absorbed only at a proper ancestor. -/
theorem occupied (f : ℕ → Ray) (n : ℕ) (v : Address)
    (h : v.length < hits f v n) : v ∈ tree f n := by
  induction n generalizing v with
  | zero => simp [hits] at h
  | succ n ih =>
    rw [hits] at h
    rw [tree, mem_insert]
    by_cases old : v.length < hits f v n
    · exact Or.inr (ih v old)
    by_cases e : visits (f n) v
    · rw [if_pos e] at h
      have enough : v.length ≤ hits f v n := by omega
      let k := stop (tree f n) (f n)
      rcases lt_trichotomy k v.length with b | b | b
      · have p := earlier (f n) b.le
        rw [show prefixAt (f n) v.length = v from e] at p
        have c := enough.trans (hits_prefix f p n)
        have l : (prefixAt (f n) k).length < hits f (prefixAt (f n) k) n := by
          rw [prefix_length]
          exact b.trans_le c
        exact False.elim (new_site _ _ (ih _ l))
      · left
        change v = prefixAt (f n) k
        rw [b]
        exact Eq.symm e
      · right
        have hv := full_before b
        rwa [show prefixAt (f n) v.length = v from e] at hv
    · rw [if_neg e] at h
      omega

end Ranked
