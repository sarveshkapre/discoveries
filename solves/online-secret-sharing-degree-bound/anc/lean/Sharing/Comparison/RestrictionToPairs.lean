import Sharing.Path.Tailored

/-! # Restrict a known family to an induced graph

Only the first k labels are used. Any order on these labels extends to a
permutation, and all the shares of the prefix keep their full joint law.
-/
namespace OnlineSharing
open Hyper Finset PairBridge
open scoped Classical
noncomputable section
variable {n k d : ℕ} {T A : Family n} {G : Arrival.Graph}

/-- All minimal sets contained in the prefix are precisely the graph edges. -/
def Induces (A : Family n) (G : Arrival.Graph) (k : ℕ) : Prop :=
  ∀ e : Edge n, (∀ i ∈ e, i.val < k) → (e ∈ A ↔ e ∈ edges n G)

/-- Pull back the minimal sets under the order which sends i to σ i. -/
def permute (σ : Equiv.Perm (Fin n)) (A : Family n) : Family n :=
  A.image (Finset.map σ.symm.toEmbedding)

/-- A cap for one specified family in every order. -/
def OnFamily (A : Family n) [NeZero n] (t : ℝ) : Prop :=
  ∃ D : Policy n, 0 < D.secretEntropy ∧ ∀ σ : Equiv.Perm (Fin n),
    (run D (permute σ A)).perfect (wins (permute σ A)) ∧
      ∀ v, (run D (permute σ A)).shareEntropy v ≤ t * D.secretEntropy

/-- Renaming the family changes no degree bound. -/
theorem permute_valid (σ : Equiv.Perm (Fin n)) (v : Valid A d) :
    Valid (permute σ A) d := by
  constructor
  · intro e he
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    exact (v.exists_mem b hb).map
  · intro e he b hb sub
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    rw [v.minimal a ha c hc (map_subset_map.mp sub)]
  intro i
  have sub : incident (permute σ A) i ⊆
      (incident A (σ i)).image (Finset.map σ.symm.toEmbedding) := by
    intro e he
    obtain ⟨h, hi⟩ := mem_filter.mp he
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
    rw [mem_map_equiv] at hi
    simpa using hi
  exact (card_le_card sub).trans (card_image_le.trans (v.degree _))

private theorem permute_mem (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    e ∈ permute σ A ↔ e.map σ.toEmbedding ∈ A := by
  constructor
  · intro he
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    have eq : (b.map σ.symm.toEmbedding).map σ.toEmbedding = b := by
      ext i
      rw [mem_map_equiv, mem_map_equiv]
      simp
    rwa [eq]
  intro h
  refine mem_image.mpr ⟨_, h, ?_⟩
  ext i
  rw [mem_map_equiv, mem_map_equiv]
  simp

private theorem permute_edges (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ)
    (agree : ∀ i : Fin n, i.val < k → (σ i).val = f i)
    {e : Edge n} (early : ∀ i ∈ e, i.val < k) :
    e.map σ.toEmbedding ∈ edges n G ↔ e ∈ edges n (Arrival.pull G f) := by
  rw [is_edge, is_edge]
  constructor
  · rintro ⟨i, j, h, eq⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp (show i ∈ e.map σ.toEmbedding by rw [eq]; simp)
    obtain ⟨y, hy, rfl⟩ := mem_map.mp (show j ∈ e.map σ.toEmbedding by rw [eq]; simp)
    refine ⟨x, y, ?_, map_injective σ.toEmbedding ?_⟩
    · unfold Arrival.pull
      rw [← agree x (early x hx), ← agree y (early y hy)]
      exact h
    · simpa only [map_insert, map_singleton] using eq
  · rintro ⟨x, y, h, rfl⟩
    refine ⟨σ x, σ y, ?_, ?_⟩
    · rw [agree x (early x (by simp)), agree y (early y (by simp))]
      exact h
    · simp only [map_insert, map_singleton, Equiv.coe_toEmbedding]

private theorem extend_order (hk : k ≤ n) (ind : Induces A G k) (f : ℕ → ℕ)
    (bf : ∀ i, i < k → f i < k)
    (inj : ∀ i j, i < k → j < k → f i = f j → i = j) :
    ∃ σ, Induces (permute σ A) (Arrival.pull G f) k := by
  obtain ⟨g, bg, gi, eq⟩ := Arrival.complete f hk (fun i hi ↦ (bf i hi).trans_le hk) inj
  let h (i : Fin n) : Fin n := ⟨g i, bg _ i.isLt⟩
  have hh : Function.Injective h := fun i j e ↦
    Fin.ext (gi i j i.isLt j.isLt (congrArg Fin.val e))
  let σ := Equiv.ofBijective h ⟨hh, Finite.surjective_of_injective hh⟩
  have agree : ∀ i : Fin n, i.val < k → (σ i).val = f i := fun i hi ↦ eq i hi
  refine ⟨σ, fun e early ↦ ?_⟩
  rw [permute_mem, ind, permute_edges σ f agree early]
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
  exact (agree i (early i hi)).trans_lt (bf _ (early i hi))

variable [NeZero n]

private theorem same_report (ind : Induces T G k) (hk : k ≤ n)
    {i : ℕ} (hi : i < k) :
    pack n (Arrival.report G i) = report T (index n i) := by
  rw [commutes G (hi.trans_le hk)]
  refine Prod.ext ?_ rfl
  change past (edges n G) (index n i) = past T (index n i)
  ext e
  rw [in_past, in_past]
  by_cases he : last e ≤ index n i
  · have early : ∀ u ∈ e, u.val < k := by
      intro u hu
      have l : u.val ≤ (index n i).val := (le_last hu).trans he
      rw [idx i (hi.trans_le hk)] at l
      exact l.trans_lt hi
    rw [ind e early]
  · simp [he]

/-- Recovery and joint secrecy restrict to the prefix without extending the team. -/
theorem prefix_law (D : Policy n) (ind : Induces T G k) (hk : k ≤ n)
    (ok : (run D T).perfect (wins T)) :
    Arrival.correct (Arrival.run (lower D) G) G k := by
  intro S sub
  have sub' := sub.trans (range_mono hk)
  have same : wins T (castTeam n S) ↔ Arrival.wins G S := by
    rw [← same_win sub']
    have early : ∀ e ⊆ castTeam n S, e ∈ T ↔ e ∈ edges n G :=
      fun e he ↦ ind e fun i hi ↦ mem_range.mp (sub ((member sub' i).mp (he hi)))
    exact ⟨fun ⟨e, h, he⟩ ↦ ⟨e, (early e he).mp h, he⟩,
      fun ⟨e, h, he⟩ ↦ ⟨e, (early e he).mpr h, he⟩⟩
  have whole : good D (fun i : castTeam n S ↦ report T i.val) (wins T (castTeam n S)) :=
    ⟨ok.2.1 _, ok.2.2 _⟩
  rw [same] at whole
  apply transport D (teamEquiv sub') _ whole
  intro i
  change report T i.val = pack n (Arrival.report G i.val.val)
  have h : i.val.val < k := mem_range.mp (sub ((member sub' _).mp i.property))
  rw [same_report ind hk h, idx_fin]

/-- An online policy on the entire family gives one on the induced graph
with the same cap, including every order of that graph. -/
theorem restrict_graph (hk : k ≤ n) (ind : Induces A G k) {t : ℝ}
    (h : OnFamily A t) : Arrival.feasible G k t := by
  obtain ⟨D, pos, works⟩ := h
  refine ⟨lower D, pos, fun f bf inj ↦ ?_⟩
  obtain ⟨σ, pre⟩ := extend_order hk ind f bf inj
  obtain ⟨ok, cap⟩ := works σ
  refine ⟨prefix_law D pre hk ok, fun i hi ↦ ?_⟩
  change D.shareEntropy (pack n (Arrival.report (Arrival.pull G f) i)) ≤ t * D.secretEntropy
  rw [same_report pre hk hi]
  exact cap _

end
end OnlineSharing
