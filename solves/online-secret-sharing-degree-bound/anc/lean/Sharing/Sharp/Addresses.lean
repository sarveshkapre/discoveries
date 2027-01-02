import Sharing.Sharp.Adjustment

/-! # A private reserve when an incidence needs a second direction
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

abbrev Seeds (F : Type) (n : ℕ) := (Fin n → Plane F) × (Fin n → Fin n → F)

def mark (T : Family n) (v : Fin n) :=
  if Early v then v else if a : (sinks T).Nonempty then a.choose else v

/-- A person can spend a slot at a nonfinal completion that has just
appeared. Their partner then keeps the two halves separate. -/
def Held (T : Family n) (i j : Fin n) := ∃ e ∈ back T j, Uses T i e
def Borrow (T : Family n) (i j : Fin n) := j < i ∧ Live T j ∧ ¬Held T j i
def Spent (T : Family n) (i j : Fin n) := ∃ e ∈ T, Uses T i e ∧ mark T (last e) = j

def slot (T : Family n) (r : Seeds F n) (i j : Fin n) :=
  if Borrow T i j then r.2 j i else r.2 i j

theorem Live.nonsink (b : Live T i) : ¬Sink T i := b.2.ne

theorem earlier_sink (a : ¬Early v) (b : ¬Short T v) :
    Early (mark T v) ∧ Sink T (mark T v) := by
  have t : (sinks T).Nonempty := by_contradiction fun k ↦ b ⟨a,k⟩
  rw [mark,if_neg a,dif_pos t]
  exact (mem_filter.mp t.choose_spec).2

theorem Uses.address (h : Valid T 2) (he : e ∈ T) (m : Uses T i e) :
    Early (mark T (last e)) ∧ mark T (last e) ≠ i := by
  by_cases u : Early (last e)
  · rw [mark,if_pos u]
    exact ⟨u,(in_prev.mp m.1).2.ne'⟩
  obtain ⟨a,b⟩ := earlier_sink u m.2.2
  exact ⟨a,fun eq ↦ (live_before h he m.1).nonsink (eq ▸ b)⟩

theorem Spent.at_live (a : Spent T i j) (bj : Live T j) : i < j ∧ Held T i j := by
  obtain ⟨e,he,m,rfl⟩ := a
  by_cases b : Early (last e)
  · rw [mark,if_pos b]
    exact ⟨(in_prev.mp m.1).2,_,back_mem he,m⟩
  exact (bj.nonsink (earlier_sink b m.2.2).2).elim

theorem Borrow.free (b : Borrow T i j) : ¬Spent T i j :=
  fun m ↦ b.1.not_gt (m.at_live b.2.1).1

theorem Borrow.other (b : Borrow T i j) (bi : Live T i) : ¬Spent T j i :=
  fun m ↦ b.2.2 (m.at_live bi).2

omit [Field F] in
theorem Spent.private_slot (m : Spent T i j) (r : Seeds F n) : slot T r i j = r.2 i j :=
  if_neg fun b ↦ Borrow.free b m

theorem available (h : Valid T 2) (he : e ∈ T) (hi : i ∈ prev e) (t : j < last e) :
    ¬Held T i j := by
  rintro ⟨g,hg,u⟩
  have lt := (advancing hg).trans_lt t
  exact no_old h (in_back.mp hg).1 he (fun q ↦ lt.ne (congrArg last q)) (in_prev.mp u.1).1
    (in_prev.mp hi).1 lt.le u.2.1

theorem unspent (h : Valid T 2) (he : e ∈ T) (hi : i ∈ prev e)
    (bj : Live T j) (t : j < last e) : ¬Spent T i j :=
  fun m ↦ available h he hi t (m.at_live bj).2

def Future (T : Family n) (v i : Fin n) := ∃ e ∈ back T v, i ∈ prev e

theorem Future.live (h : Valid T 2) (f : Future T v i) : Live T i := by
  obtain ⟨e,he,hi⟩ := f
  exact live_before h (in_back.mp he).1 hi

theorem Future.lt (f : Future T v i) : i < v := by
  obtain ⟨e,he,hi⟩ := f
  exact (in_prev.mp hi).2.trans_eq (advancing he)

theorem Future.borrow (h : Valid T 2) (a : Future T v i) (b : Future T v j) (lt : j < i) :
    Borrow T i j := by
  have m := a.lt
  refine ⟨lt,b.live h,?_⟩
  obtain ⟨e,he,hj⟩ := b
  exact available h (in_back.mp he).1 hj (m.trans_eq (advancing he).symm)

omit [Field F] in
theorem shared (h : Valid T 2) (a : Future T v i) (b : Future T v j) (ne : i ≠ j)
    (r : Seeds F n) : slot T r i j = slot T r j i := by
  rcases lt_or_gt_of_ne ne with t|t
  · rw [slot,if_neg (fun u ↦ t.not_gt u.1),slot,if_pos (b.borrow h a t)]
  rw [slot,if_pos (a.borrow h b t),slot,if_neg (fun u ↦ t.not_gt u.1)]

end
end Incidence
