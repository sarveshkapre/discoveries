import ExactDictionary
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators

namespace RiffleProjection

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem select_basis [DecidableEq ι] (v : ι → V) (pool : Finset ι)
    (spans : Submodule.span K (v '' (pool : Set ι)) = ⊤) :
    ∃ s : Finset ι, s ⊆ pool ∧ s.card ≤ Module.finrank K V ∧
      Submodule.span K (v '' (s : Set ι)) = ⊤ := by
  classical
  obtain ⟨t, subset, card, sp, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (v '' (pool : Set ι))
  have pre (y : t) : ∃ i ∈ pool, v i = y := subset y.property
  choose lift member value using pre
  let s := Finset.univ.image lift
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hi
    exact member y
  · calc
      s.card ≤ Finset.univ.card := Finset.card_image_le
      _ = Module.finrank K V := by
        rw [spans] at card
        simpa using card
  · apply top_unique
    rw [← spans, ← sp]
    apply Submodule.span_mono
    intro y hy
    exact ⟨lift ⟨y,hy⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), value ⟨y,hy⟩⟩

/-- If any k remaining columns span a projected input space, width
k+(n-1)*dim supplies n disjoint bases for the projected decoders. -/
theorem pack_projected [DecidableEq ι] (v : ι → V) (k : ℕ)
    (span_pool : ∀ p : Finset ι, k ≤ p.card → Submodule.span K (v '' (p : Set ι)) = ⊤)
    (n : ℕ) (pool : Finset ι) (enough : k + n * Module.finrank K V ≤ pool.card) :
    ∃ bases : List (Finset ι), bases.length = n+1 ∧ bases.Pairwise Disjoint ∧
      ∀ b ∈ bases, b ⊆ pool ∧ Submodule.span K (v '' (b : Set ι)) = ⊤ := by
  classical
  obtain ⟨s, hs, card, spans⟩ := select_basis v pool (span_pool pool (by omega))
  induction n generalizing pool s with
  | zero => exact ⟨[s], by simp, by simp, by simpa using And.intro hs spans⟩
  | succ n ih =>
    have remain : k + n * Module.finrank K V ≤ (pool \ s).card := by
      rw [Finset.card_sdiff_of_subset hs]
      rw [Nat.succ_mul] at enough
      omega
    obtain ⟨t, ht, tc, ts⟩ := select_basis v (pool \ s) (span_pool _ (by omega))
    obtain ⟨bs, length, pairwise, good⟩ := ih (pool \ s) remain t ht tc ts
    refine ⟨s :: bs, by simp [length], List.pairwise_cons.mpr ⟨?_, pairwise⟩, ?_⟩
    · intro b hb
      apply Finset.disjoint_left.mpr
      intro i hi hib
      exact (Finset.mem_sdiff.mp ((good b hb).1 hib)).2 hi
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact ⟨hs,spans⟩
      · exact ⟨(good b h).1.trans Finset.sdiff_subset, (good b h).2⟩

#print axioms pack_projected

/-- A decoder detecting the constant moment and killing the next s-1 moments
needs s copies of the full output space. Evaluation nodes may repeat. -/
theorem moment_width {F : Type*} [Field F] {n r s : ℕ}
    (t : Fin r → F) (nonzero : ∀ i, t i ≠ 0)
    (C : (Fin r → F) →ₗ[F] (Fin n → F)) (D : (Fin n → F) →ₗ[F] (Fin r → F))
    (detect : ∀ u, C (D u) = u)
    (kill : ∀ j, 0 < j → j < s → ∀ u, C (fun i => t i ^ j * D u i) = 0) :
    s * n ≤ r := by
  classical
  let T : (Fin r → F) →ₗ[F] (Fin r → F) := LinearMap.pi fun i => t i • LinearMap.proj i
  let B (j : ℕ) : (Fin n → F) →ₗ[F] (Fin r → F) :=
    LinearMap.pi fun i => t i ^ j • ((LinearMap.proj i).comp D)
  have step (j : ℕ) (u : Fin n → F) : T (B j u) = B (j+1) u := by
    ext i
    change t i * (t i ^ j * D u i) = t i ^ (j+1) * D u i
    rw [pow_succ']; ring
  have hinj : Function.Injective T := by
    intro x y h
    funext i
    exact mul_left_cancel₀ (nonzero i) (congrFun h i)
  have read (u : Fin n → F) : C (B 0 u) = u := by
    convert detect u using 2
    ext i
    change t i ^ 0 * D u i = D u i
    simp
  have detect' : Function.Injective (C.comp (B 0)) := by
    intro x y h
    simpa only [LinearMap.comp_apply, read] using h
  let A : (Fin s → Fin n → F) →ₗ[F] (Fin r → F) :=
    ∑ j : Fin s, (B j).comp (LinearMap.proj j)
  have inject : Function.Injective A := by
    intro x y h
    have hz : A (x-y) = 0 := by rw [map_sub, h, sub_self]
    have sm : ∑ j : Fin s, B j ((x-y) j) = 0 := by
      simpa only [A, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply] using hz
    have each := RiffleDictionary.blocks_injective T C B step hinj detect' s kill (x-y) sm
    exact sub_eq_zero.mp (funext each)
  simpa [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective inject

#print axioms moment_width

/-- A unit multiplier carrying both a killed space and its decodable
translate into the same product space forces twice its dimension there. -/
theorem multiplier_doubles {K E Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup Y] [Module K Y]
    (X W : Submodule K E) (M Z : E →ₗ[K] E) (C : E →ₗ[K] Y)
    (unit : Function.Injective M) (kill : ∀ x : X, C x = 0)
    (read : Function.Injective ((C.comp Z).comp X.subtype))
    (left : ∀ x : X, M x ∈ W) (right : ∀ x : X, M (Z x) ∈ W) :
    2 * Module.finrank K X ≤ Module.finrank K W := by
  let A := ((M.comp X.subtype).codRestrict W left).coprod
    (((M.comp Z).comp X.subtype).codRestrict W right)
  have inject : Function.Injective A := by
    intro x y eq
    have h : M x.1 + M (Z x.2) = M y.1 + M (Z y.2) := congrArg Subtype.val eq
    rw [← map_add, ← map_add] at h
    have e := unit h
    have r := congrArg C e
    simp only [map_add, kill, zero_add] at r
    have hy : x.2 = y.2 := read r
    rw [hy] at e
    exact Prod.ext (Subtype.ext (add_right_cancel e)) hy
  simpa only [Module.finrank_prod, two_mul] using
    LinearMap.finrank_le_finrank_of_injective inject

#print axioms multiplier_doubles

/-- The two tests share their detected input and the same two linear maps.
The hypotheses are the reduced equations after the 29 common zeros are erased. -/
theorem incompatible_32 {r : ℕ} (hr : r < 96) (t : Fin r → ℚ)
    (nonzero : ∀ i, t i ≠ 0)
    (C : (Fin r → ℚ) →ₗ[ℚ] (Fin 32 → ℚ)) (D : (Fin 32 → ℚ) →ₗ[ℚ] (Fin r → ℚ))
    (detect : ∀ u, C (D u) = u)
    (linear : ∀ u, C (fun i => t i * D u i) = 0)
    (quadratic : ∀ u, C (fun i => t i ^ 2 * D u i) = 0) : False := by
  have impossible := moment_width (s := 3) t nonzero C D detect (by
    intro j hj hjs u
    have cases : j = 1 ∨ j = 2 := by omega
    rcases cases with rfl | rfl
    · simpa only [pow_one] using linear u
    · exact quadratic u)
  omega

#print axioms incompatible_32
end RiffleProjection
