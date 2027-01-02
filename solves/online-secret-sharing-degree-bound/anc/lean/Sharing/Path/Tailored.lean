import Sharing.Path.Uniform

/-! # What is prior knowledge of the family worth?

A universal policy works on all labelled families of a given size and degree
cap. A tailored policy can depend on the isomorphism class, and must still work
under every relabelling. We compare the two *uniform savings*, not the costs on
any particular family.
-/

namespace OnlineSharing
open Finset PairBridge
open scoped Classical
noncomputable section

variable {n d : ℕ} [NeZero n]

/-- Arrival labels in T can be put in bijection with the hidden positions of A. -/
def SameShape (A T : Hyper.Family n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ I : Hyper.Edge n,
    Hyper.wins T I ↔ Hyper.wins A (I.map σ.toEmbedding)

/-- One policy per family, chosen before the hidden arrival order. -/
def Tailored (n d : ℕ) [NeZero n] (t : ℝ) : Prop :=
  ∀ A : Hyper.Family n, Hyper.Valid A d →
    ∃ D : Hyper.Policy n, 0 < D.secretEntropy ∧
      ∀ T : Hyper.Family n, Hyper.Valid T d → SameShape A T →
        (Hyper.run D T).perfect (Hyper.wins T) ∧
          ∀ v, (Hyper.run D T).shareEntropy v ≤ t * D.secretEntropy

/-- The saving is required across all choices of the degree cap. -/
def Informed (n : ℕ) [NeZero n] (δ : ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → Tailored n d (d - δ)

theorem informed_of_uniform {δ : ℝ} (h : uniform n δ) : Informed n δ := by
  intro d hd _ _
  obtain ⟨D, hD, cap⟩ := h d hd
  exact ⟨D, hD, fun T hT _ ↦ cap T hT⟩

omit [NeZero n] in
private theorem edge_win (G : Arrival.Graph) (I : Hyper.Edge n) :
    Hyper.wins (edges n G) I ↔ ∃ i ∈ I, ∃ j ∈ I, G i j := by
  constructor
  · rintro ⟨e, he, sub⟩
    obtain ⟨i, j, h, rfl⟩ := is_edge.mp he
    exact ⟨i, sub (by simp), j, sub (by simp), h⟩
  · rintro ⟨i, hi, j, hj, h⟩
    exact ⟨{i, j}, is_edge.mpr ⟨i, j, h, rfl⟩, insert_subset hi (singleton_subset_iff.mpr hj)⟩

omit [NeZero n] in
private theorem pull_shape (G : Arrival.Graph) (f : ℕ → ℕ)
    (bf : ∀ i, i < n → f i < n)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    SameShape (edges n G) (edges n (Arrival.pull G f)) := by
  let g (i : Fin n) : Fin n := ⟨f i, bf _ i.isLt⟩
  have hg : Function.Injective g := fun i j h ↦
    Fin.ext (inj i j i.isLt j.isLt (congrArg Fin.val h))
  let σ := Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
  refine ⟨σ, fun I ↦ ?_⟩
  rw [edge_win, edge_win]
  constructor
  · rintro ⟨i, hi, j, hj, hit⟩
    exact ⟨σ i, mem_map.mpr ⟨i, hi, rfl⟩, σ j, mem_map.mpr ⟨j, hj, rfl⟩, hit⟩
  · rintro ⟨i, hi, j, hj, hit⟩
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hj
    exact ⟨u, hu, v, hv, hit⟩

/-- A policy for a known graph still faces all graph continuations. -/
theorem graph_feasible {G : Arrival.Graph} {a : ℕ} {t : ℝ}
    (fr : Network.Frame G n d a) (h : Tailored n d t) : Arrival.feasible G n t := by
  obtain ⟨D, pos, works⟩ := h _ (valid fr)
  refine ⟨lower D, pos, ?_⟩
  intro f bf inj
  obtain ⟨ok, cap⟩ := works _ (valid (fr.pullback f bf inj)) (pull_shape G f bf inj)
  refine ⟨same_law D ok, ?_⟩
  intro i hi
  change D.shareEntropy (pack n (Arrival.report (Arrival.pull G f) i)) ≤ t * D.secretEntropy
  rw [commutes _ hi]
  exact cap _

/-- Degree two alone imposes the ceiling, even with prior knowledge. -/
theorem informed_cap (m : ℕ) {δ : ℝ} (h : Informed (m + 4) δ) :
    δ ≤ 1 / (2 * (m : ℝ) + 2) := by
  obtain ⟨D, ok⟩ := graph_feasible (block_frame m) (h 2 le_rfl)
  have self : Arrival.Fits (Arrival.block m) (m + 4) (Arrival.block m) (m + 4) :=
    ⟨id, fun _ hi ↦ hi, fun _ _ _ _ eq ↦ eq, fun _ _ _ _ ↦ Iff.rfl⟩
  have lower := Arrival.price ok self
  unfold Arrival.barrier at lower
  norm_num only [Nat.cast_ofNat] at lower
  linarith

end
end OnlineSharing
