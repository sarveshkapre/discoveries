import Ranked.Twenty
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.HasLaw

/-!
# Two independent arrays of split vectors

An address lists child ranks from the root downward. The split used
to enter a vertex belongs to its parent. A match ending at a vertex
therefore reveals nothing about the next split at that vertex.
-/

noncomputable section
open ProbabilityTheory MeasureTheory Real Set
namespace Ranked

abbrev Address := List ℕ
abbrev Host := Fin 2
abbrev Key := Host × Address
abbrev Array (Ω : Type*) := Key → Ω → Row
abbrev Word (r : ℕ) := Fin r → Width

def word {r : ℕ} (w : Word r) : Address := List.ofFn fun i => (w i : ℕ)

theorem word_len {r : ℕ} (w : Word r) : (word w).length = r := List.length_ofFn

theorem word_inj {r : ℕ} : Function.Injective (word (r := r)) := by
  intro v w h
  exact funext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)

variable {Ω : Type*} {Z : Array Ω}

/-- All coordinates at or below an address, in either tree. -/
def cone (v : Address) : Set Key := {a | v <+: a.2}

/-- Only the splits strictly before the end of the next r levels. -/
def block (v : Address) (r : ℕ) : Set Key := {a | v <+: a.2 ∧ a.2.length < v.length+r}

theorem cone_mono (u v : Address) : cone (u++v) ⊆ cone u :=
  fun _ h => (List.prefix_append u v).trans h

theorem cones_disjoint {u v : Address} (len : u.length = v.length) (hne : u ≠ v) :
    Disjoint (cone u) (cone v) := by
  apply Set.disjoint_left.mpr
  intro a hu hv
  rcases List.prefix_or_prefix_of_prefix hu hv with h | h
  · exact hne (h.eq_of_length_le len.ge)
  · exact hne (h.eq_of_length_le len.le).symm

theorem block_disjoint (u v : Address) : Disjoint (block u v.length) (cone (u++v)) := by
  apply Set.disjoint_left.mpr
  intro a ha h
  have l := List.IsPrefix.length_le h
  rw [List.length_append] at l
  exact (not_lt.mpr l) ha.2

/-- The information in any chosen set of coordinates. -/
abbrev field (Z : Array Ω) (S : Set Key) : MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (Z i) inferInstance

theorem field_mono {S T : Set Key} (hst : S ⊆ T) : field Z S ≤ field Z T :=
  iSup₂_mono' fun i hi => ⟨i, hst hi, le_rfl⟩

theorem read {S : Set Key} {a : Key} (ha : a ∈ S) :
    Measurable[field Z S] (Z a) :=
  Measurable.of_comap_le (le_iSup₂_of_le a ha le_rfl)

/-- Mass of the path w, measured relative to its start v. -/
def mass (Z : Array Ω) (a : Host) (v : Address) : Address → Ω → ℝ
  | [], _ => 1
  | j :: w, ω => Z (a,v) ω j * mass Z a (v ++ [j]) w ω

theorem mass_append (Z : Array Ω) (a : Host) (v w b : Address) (ω : Ω) :
    mass Z a v (w++b) ω = mass Z a v w ω * mass Z a (v++w) b ω := by
  induction w generalizing v with
  | nil => simp [mass]
  | cons j w ih => simp only [List.cons_append, mass, ih, List.append_assoc,
      List.nil_append, mul_assoc]

theorem local_mass (a : Host) (v w : Address) {S : Set Key}
    (h : ∀ b, v <+: b → b.length < v.length+w.length → (a,b) ∈ S) :
    Measurable[field Z S] (mass Z a v w) := by
  induction w generalizing v with
  | nil => exact measurable_const
  | cons j w ih =>
    have me : Measurable[field Z S] (Z (a,v)) :=
      read (h v (by simp) (by simp))
    have sub : ∀ b, v++[j] <+: b → b.length < (v++[j]).length+w.length → (a,b) ∈ S := by
      intro b hp hl
      apply h _ ((List.prefix_append _ _).trans hp)
      simp only [List.length_append, List.length_nil, List.length_cons] at *
      omega
    exact ((measurable_pi_apply j).comp me).mul (ih _ sub)

theorem in_block (a : Host) (v w : Address) :
    Measurable[field Z (block v w.length)] (mass Z a v w) :=
  local_mass _ _ _ fun _ p l => ⟨p,l⟩

theorem in_cone (a : Host) (v w : Address) :
    Measurable[field Z (cone v)] (mass Z a v w) :=
  local_mass _ _ _ fun _ p _ => p

variable [m : MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Row}

/-- Both processes use the same row law and independent rows even
between ancestors and descendants. -/
structure Splits (μ : Measure Ω) (ν : Measure Row) (Z : Array Ω) : Prop where
  law : ∀ a, HasLaw (Z a) ν μ
  meas : ∀ a, Measurable (Z a)
  independent : iIndepFun Z μ
  deletion : Deletion ν

namespace Splits
variable (A : Splits μ ν Z)
include A

theorem available (S : Set Key) : field Z S ≤ m :=
  iSup₂_le fun a _ => measurable_iff_comap_le.mp (A.meas a)

theorem separate {X Y : Ω → ℝ} {S T : Set Key}
    (hx : Measurable[field Z S] X) (hy : Measurable[field Z T] Y)
    (h : Disjoint S T) : IndepFun X Y μ := by
  have sep := indep_iSup_of_disjoint (fun a => measurable_iff_comap_le.mp (A.meas a))
    ((iIndepFun_iff_iIndep (fun _ => inferInstance) Z μ).mp A.independent) h
  exact indep_of_indep_of_le sep (measurable_iff_comap_le.mp hx) (measurable_iff_comap_le.mp hy)

theorem measurable_mass (a : Host) (v w : Address) : Measurable (mass Z a v w) :=
  (in_cone a v w).mono (A.available _) le_rfl

theorem support : ∀ᵐ ω ∂μ, ∀ a j, 0 < Z a ω j ∧ Z a ω j ≤ 1 := by
  apply ae_all_iff.mpr
  intro a
  have h := A.deletion.support
  rw [← (A.law a).map_eq] at h
  exact ae_of_ae_map (A.meas _).aemeasurable h

theorem bounds : ∀ᵐ ω ∂μ, ∀ a v w,
    0 < mass Z a v w ω ∧ mass Z a v w ω ≤ 1 := by
  filter_upwards [A.support] with ω H
  intro a v w
  induction w generalizing v with
  | nil => exact ⟨one_pos, le_refl _⟩
  | cons j w ih =>
    obtain ⟨p, q⟩ := ih (v++[j])
    exact ⟨mul_pos (H (a,v) j).1 p,
      mul_le_one₀ (H (a,v) j).2 p.le q⟩

end Splits
end Ranked
