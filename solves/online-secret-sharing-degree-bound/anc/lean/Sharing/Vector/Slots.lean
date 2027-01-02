import Sharing.Vector.Dates

/-! # The only possible repeated date

Truncate the zero-based common index at d−2. Two occurrences with that
same index can only be the final two of d. Every holder must consequently
have exactly the same full calendar.
-/

namespace VectorSharing
open Hyper Finset
open Extra (Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {p : Edge n}
  {i j k v w : Fin n}

def orderKey (e : Day n) := toLex (time e, (Fintype.equivFin (Day n)) e)
theorem orderKey_inj : Function.Injective (orderKey (n:=n)) := by
  intro e f h
  exact (Fintype.equivFin (Day n)).injective (congrArg (fun x ↦ (ofLex x).2) h)

def common (T : Family n) (p : Edge n) : Finset (Day n) :=
  univ.filter fun e ↦ ∀ i ∈ p, e ∈ dates T i

@[simp] theorem mem_common : e ∈ common T p ↔ ∀ i ∈ p, e ∈ dates T i := by simp [common]

def index (T : Family n) (p : Edge n) (e : Day n) := position orderKey (common T p) e
def slot (T : Family n) (d : ℕ) (p : Edge n) (e : Day n) := min (index T p e) (d-2)
def count (T : Family n) (d : ℕ) (i : Fin n) := min (d - #(back T i)) (d-1)

theorem common_sub (a : i ∈ p) : common T p ⊆ dates T i :=
  fun _ h ↦ mem_common.mp h _ a

theorem fits (g : Valid T d) (hd : 2 ≤ d) (a : e ∈ common T p) (u : i ∈ p) :
    slot T d p e < count T d i := by
  have b : index T p e < #(dates T i) :=
    (position_lt orderKey _ a).trans_le (card_le_card (common_sub u))
  unfold slot count
  by_cases h : Links T i
  · have := h.1
    omega
  have := (max_dates g _).2 h
  omega

theorem seen_slot (T : Family n) (l : time e ≤ v) :
    slot (past T v) d p e = slot T d p e := by
  have eq : (common (past T v) p).filter (fun f ↦ orderKey f < orderKey e) =
      (common T p).filter (fun f ↦ orderKey f < orderKey e) := by
    ext f
    rw [mem_filter,mem_filter]
    refine and_congr_left fun b ↦ ?_
    have fv : time f ≤ v := by
      rcases Prod.Lex.toLex_lt_toLex.mp b with a|⟨a,_⟩
      · exact (show time f < time e from a).le.trans l
      · exact (show time f = time e from a).le.trans l
    simp only [mem_common,seen_date T fv]
  simp only [slot,index,position,eq]

theorem collision (g : Valid T d) (hd : 2 ≤ d) (a : e ∈ common T p) (b : f ∈ common T p)
    (ne : e ≠ f) (eq : slot T d p e = slot T d p f) (u : i ∈ p) :
    common T p = dates T i ∧ #(dates T i) = d ∧
    (index T p e = d-2 ∧ index T p f = d-1 ∨
     index T p e = d-1 ∧ index T p f = d-2) :=
  repeated_address orderKey _ hd orderKey_inj (common_sub u) (max_dates g i).1 a b ne eq

end
end VectorSharing
