import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn

/-! A binary word uses false for a and true for b.
The marked blocks have a long final run, with fewer than seven
a's in the part preceding that run. Exceptional outputs are known. -/
namespace BinaryMode
abbrev Word := List Bool

def lead : Word → Nat
  | [] => 0
  | true :: _ => 0
  | false :: w => lead w + 1

def Marked (x : Word) : Prop :=
  lead x = 0 ∧ ∃ u : Word, ∃ r : Nat,
    u.count false < 7 ∧ 7 ≤ r ∧ x = u ++ List.replicate r false

lemma pre {u v : Word} (e : lead u = lead v) (p : Word) :
    lead (p ++ u) = lead (p ++ v) := by
  induction p with
  | nil => exact e
  | cons b x ih => cases b <;> simp [lead, ih]

lemma long {u : Word} (h : Marked u) : 7 ≤ u.count false := by
  obtain ⟨_, u, r, _, hr, rfl⟩ := h
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ite_true]
  omega

lemma suffix {x y z : Word} (hx : Marked x) (hy : Marked y)
    (e : y = x ++ z) : z.count false = z.length := by
  have h := long hx
  obtain ⟨_, u, r, hu, _, hy⟩ := hy
  rw [e] at hy
  rcases List.append_eq_append_iff.mp hy with ⟨w, rfl, _⟩ | ⟨w, _, hw⟩
  · rw [List.count_append] at hu
    omega
  · have a := congrArg (List.count false) hw
    have b := congrArg List.length hw
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ite_true] at a
    simp only [List.length_replicate, List.length_append] at b
    have c : w.count false ≤ w.length := List.count_le_length
    have d : z.count false ≤ z.length := List.count_le_length
    omega

lemma shift {z : Word} (hz : z.count false = z.length) (s : Word) :
    lead (z ++ s) = z.length + lead s := by
  have h := List.replicate_count_eq_of_count_eq_length hz
  rw [hz] at h
  suffices ∀ i : Nat, lead (List.replicate i false ++ s) = i + lead s by
    simpa only [h] using this z.length
  intro i
  induction i with
  | zero => simp
  | succ i ih => simp only [List.replicate_succ, List.cons_append, lead, ih]; omega

theorem separate {x y u v : Word} (hx : Marked x) (hy : Marked y)
    (e : x ++ u = y ++ v) (h : lead u = lead v) : x = y := by
  rcases List.append_eq_append_iff.mp e with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · rw [shift (suffix hx hy hz)] at h
    have he : z.length = 0 := by omega
    simp [hz, List.length_eq_zero_iff.mp he]
  · rw [shift (suffix hy hx hz)] at h
    have he : z.length = 0 := by omega
    simp [hz, List.length_eq_zero_iff.mp he]

variable {ι β : Type} (out : ι → Word) (mark : ι → β)
  (same : ∀ i j, mark i = mark j →
    out i = out j ∨ (Marked (out i) ∧ Marked (out j)))

def joined {n : Nat} (f : Fin n → ι) : Word :=
  (List.ofFn (out ∘ f)).flatten

include mark same in
theorem decode {n : Nat} (f g : Fin n → ι) (e : ∀ i, mark (f i) = mark (g i)) :
    lead (joined out f) = lead (joined out g) ∧
    (joined out f = joined out g → ∀ i, out (f i) = out (g i)) := by
  induction n with
  | zero => simp [joined]
  | succ n ih =>
    let f' (i : Fin n) := f i.succ
    let g' (i : Fin n) := g i.succ
    obtain ⟨h, t⟩ := ih f' g' (fun i => e i.succ)
    have lf : joined out f = out (f 0) ++ joined out f' := by
      simp [joined, List.ofFn_succ, f', Function.comp_def]
    have lg : joined out g = out (g 0) ++ joined out g' := by
      simp [joined, List.ofFn_succ, g', Function.comp_def]
    rw [lf, lg]
    have a := same _ _ (e 0)
    constructor
    · rcases a with a | ⟨hf, hg⟩
      · rw [a]
        exact pre h _
      · have leadZero (x y : Word) (hz : lead x = 0) (hn : 7 ≤ x.count false) :
            lead (x ++ y) = 0 := by
          cases x with
          | nil => simp at hn
          | cons b x => cases b <;> simp [lead] at hz ⊢
        rw [leadZero _ _ hf.1 (long hf), leadZero _ _ hg.1 (long hg)]
    · intro eq
      have hh : out (f 0) = out (g 0) := a.elim id (fun p => separate p.1 p.2 eq h)
      rw [hh] at eq
      intro i
      refine Fin.cases hh ?_ i
      exact t (List.append_cancel_left eq)

#print axioms BinaryMode.separate
#print axioms BinaryMode.decode
end BinaryMode
