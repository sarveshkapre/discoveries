import Columns
open Finset
namespace Panurge.Model
variable {k t : ℕ} (M : Model k t) {A B W : Finset ℕ} {x y : ℕ}

def cl (A : Finset ℕ) := M.U.filter (fun i => ∀ B ∈ M.G, A ⊆ B → i ∈ B)

lemma ext (h : A ⊆ M.U) : A ⊆ M.cl A := fun _ hi =>
  mem_filter.mpr ⟨h hi,fun _ _ hs => hs hi⟩

lemma least (hb : B ∈ M.G) (h : A ⊆ B) : M.cl A ⊆ B :=
  fun _ hi => (mem_filter.mp hi).2 B hb h

lemma fixed (ha : A ∈ M.G) : M.cl A = A :=
  Subset.antisymm (M.least ha Subset.rfl) (M.ext (M.ground _ ha))

lemma actual (hb : B ∈ M.G) (h : A ⊆ B) : M.cl A ∈ M.G := by
  obtain ⟨C,hc,hm⟩ := exists_min_image (M.G.filter (A ⊆ ·)) card
    ⟨B,mem_filter.mpr ⟨hb,h⟩⟩
  obtain ⟨hC,hAC⟩ := mem_filter.mp hc
  have e : M.cl A = C := by
    refine Subset.antisymm (M.least hC hAC) ?_
    intro i hi
    refine mem_filter.mpr ⟨M.ground _ hC hi,?_⟩
    intro D hd had
    have hle := hm (C ∩ D) (mem_filter.mpr ⟨M.meet _ hC _ hd,subset_inter hAC had⟩)
    have eq : C ∩ D = C := eq_of_subset_of_card_le inter_subset_left hle
    exact (mem_inter.mp (show i ∈ C ∩ D by rw [eq]; exact hi)).2
  rwa [e]

lemma point (hx : x ∈ M.U) : M.cl {x} ∈ M.G := by
  obtain ⟨B,hb,hxB⟩ := M.live x hx
  exact M.actual hb (singleton_subset_iff.mpr hxB)

lemma self (hx : x ∈ M.U) : x ∈ M.cl {x} :=
  M.ext (singleton_subset_iff.mpr hx) (mem_singleton_self _)

lemma unique (hx : x ∈ M.U) (hy : y ∈ M.U) (e : M.cl {x} = M.cl {y}) : x = y := by
  apply M.sep _ hx _ hy
  intro A ha
  constructor
  · intro ix
    exact M.least ha (singleton_subset_iff.mpr ix) (e.symm ▸ M.self hy : y ∈ M.cl {x})
  · intro iy
    exact M.least ha (singleton_subset_iff.mpr iy) (e ▸ M.self hx : x ∈ M.cl {y})

lemma step (hw : W ⊆ M.U) (hl : W.card < M.U.card) :
    ∃ x ∈ M.U, x ∉ W ∧ M.cl {x} ⊆ insert x W := by
  obtain ⟨x,hx,hm⟩ := exists_min_image (M.U \ W) (fun i => (M.cl {i}).card)
    (card_pos.mp (by rw [card_sdiff_of_subset hw]; omega))
  obtain ⟨xu,xw⟩ := mem_sdiff.mp hx
  refine ⟨x,xu,xw,?_⟩
  intro y hy
  by_cases hyw : y ∈ W
  · exact mem_insert_of_mem hyw
  have yu := M.ground _ (M.point xu) hy
  have h := hm y (mem_sdiff.mpr ⟨yu,hyw⟩)
  have e := eq_of_subset_of_card_le (M.least (M.point xu) (singleton_subset_iff.mpr hy)) h
  exact mem_insert.mpr (.inl (M.unique yu xu e))

lemma price {W : Finset ℕ} (hw : W ⊆ M.U) (good : W.card + k ≤ M.U.card ∨ W ∈ M.G) :
    (M.G.filter (· ⊆ W)).card + (M.U.card - (k + W.card)) ≤ t := by
  by_cases h : k + W.card < M.U.card
  · obtain ⟨x,hx,hnot,hs⟩ := M.step hw (by omega)
    have hc := card_insert_of_notMem hnot
    have hnew := price (W := insert x W) (insert_subset hx hw) (.inl (by omega))
    have sub : insert (M.cl {x}) (M.G.filter (· ⊆ W)) ⊆ M.G.filter (· ⊆ insert x W) := by
      intro A ha
      rcases mem_insert.mp ha with rfl|ha'
      · exact mem_filter.mpr ⟨M.point hx,hs⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp ha').1, (mem_filter.mp ha').2.trans (subset_insert _ _)⟩
    have hn : M.cl {x} ∉ M.G.filter (· ⊆ W) := fun hmem =>
      hnot ((mem_filter.mp hmem).2 (M.self hx))
    have hl := card_le_card sub
    rw [card_insert_of_notMem hn] at hl
    omega
  · have := M.cap _ hw good
    omega
termination_by M.U.card - W.card
decreasing_by omega
end Panurge.Model
