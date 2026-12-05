import CircleCopiedProfile
import CircleFourSampleChain

namespace CircleFiniteProbability

open CircleInformation

universe u
variable {Ω : Type*} {ι : Type u} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  [DecidableEq ι] {V : ι → Type u} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem enlarging_right {κ : Type*} [DecidableEq κ] (h : Finset κ → ℝ)
    (hh : IsShannon h) (u s t v : Finset κ) (hst : s ⊆ t) :
    cmi h u s v ≤ cmi h u t v := by
  have hsum := mutual_chain h u s t v
  rw [Finset.union_eq_right.mpr hst] at hsum
  have hn := mutual_nonneg h hh u t (s ∪ v)
  linarith

set_option maxHeartbeats 2000000 in
private theorem copy_alpha (p : Law Ω) (x : ∀ i, Ω → V i) (a b c d e t : Finset ι)
    (r : Finset (Fin 3)) :
    let h := copiedProfile p x (a ∪ d ∪ t) b
    let w := sampleLabels b (r.map someSlot)
    cmi h w (oldLabels c ∪ oldLabels e ∪ oldLabels b) (oldLabels a ∪ oldLabels t) ≤
      (r.card : ℝ) * cmi h (oldLabels b) (oldLabels d) (oldLabels a ∪ oldLabels t) := by
  let ctx := a ∪ d ∪ t
  let h := copiedProfile p x ctx b
  let w := sampleLabels b (r.map someSlot)
  let high := ctx ∪ c ∪ e ∪ b
  have lowCtx : a ∪ t ⊆ ctx := by
    intro i hi
    simp only [ctx, Finset.mem_union] at *
    tauto
  have ctxHigh : ctx ⊆ high := by
    intro i hi
    simp only [high, Finset.mem_union]
    tauto
  have hsub : oldLabels c ∪ oldLabels e ∪ oldLabels b ⊆ oldLabels high := by
    intro i hi
    cases i <;> simp only [Finset.mem_union, mem_oldLabels_left, mem_oldLabels_right, high] at * <;> tauto
  have big := copy_old_mutual_le p x ctx b (a ∪ t) high lowCtx ctxHigh r
  have first := enlarging_right h (copiedProfile_shannon p x ctx b) w
    (oldLabels c ∪ oldLabels e ∪ oldLabels b) (oldLabels high)
    (oldLabels a ∪ oldLabels t) hsub
  change cmi h w (oldLabels c ∪ oldLabels e ∪ oldLabels b) (oldLabels a ∪ oldLabels t) ≤ _
  rw [mutual_cond h (oldLabels b) (oldLabels d) (oldLabels a ∪ oldLabels t)]
  have eq : oldLabels d ∪ (oldLabels a ∪ oldLabels t) = oldLabels ctx := by
    simp only [ctx, oldLabels_union, Finset.union_left_comm, Finset.union_comm, Finset.union_assoc]
  rw [eq]
  rw [oldLabels_union a t] at big
  exact first.trans big

set_option maxHeartbeats 2000000 in
private theorem copy_beta (p : Law Ω) (x : ∀ i, Ω → V i) (a b c d e t : Finset ι)
    (r : Finset (Fin 3)) :
    let h := copiedProfile p x (a ∪ d ∪ t) b
    let w := sampleLabels b (r.map someSlot)
    cmi h w (oldLabels a) (oldLabels d ∪ (oldLabels c ∪ (oldLabels e ∪ oldLabels t))) ≤
      (r.card : ℝ) * cmi h (oldLabels b) (oldLabels a) (oldLabels d ∪ oldLabels t) := by
  let ctx := a ∪ d ∪ t
  let h := copiedProfile p x ctx b
  let w := sampleLabels b (r.map someSlot)
  let high := ctx ∪ c ∪ e
  have lowCtx : d ∪ t ⊆ ctx := by
    intro i hi
    simp only [ctx, Finset.mem_union] at *
    tauto
  have ctxHigh : ctx ⊆ high := by
    intro i hi
    simp only [high, Finset.mem_union]
    tauto
  have hsub : oldLabels c ∪ oldLabels e ∪ oldLabels a ⊆ oldLabels high := by
    intro i hi
    cases i <;> simp only [Finset.mem_union, mem_oldLabels_left, mem_oldLabels_right, high, ctx] at * <;> tauto
  have hs := copiedProfile_shannon p x ctx b
  have chain := mutual_chain h w (oldLabels c ∪ oldLabels e) (oldLabels a) (oldLabels d ∪ oldLabels t)
  have pos := mutual_nonneg h hs w (oldLabels c ∪ oldLabels e) (oldLabels d ∪ oldLabels t)
  have first : cmi h w (oldLabels a) (oldLabels d ∪ (oldLabels c ∪ (oldLabels e ∪ oldLabels t))) ≤
      cmi h w (oldLabels c ∪ oldLabels e ∪ oldLabels a) (oldLabels d ∪ oldLabels t) := by
    simp only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] at chain ⊢
    linarith
  have second := enlarging_right h hs w (oldLabels c ∪ oldLabels e ∪ oldLabels a) (oldLabels high)
    (oldLabels d ∪ oldLabels t) hsub
  have third := copy_old_mutual_le p x ctx b (d ∪ t) high lowCtx ctxHigh r
  change cmi h w (oldLabels a) _ ≤ _
  rw [mutual_cond h (oldLabels b) (oldLabels a) (oldLabels d ∪ oldLabels t)]
  have eq : oldLabels a ∪ (oldLabels d ∪ oldLabels t) = oldLabels ctx := by
    simp only [ctx, oldLabels_union, Finset.union_assoc]
  rw [eq]
  rw [oldLabels_union d t] at third
  exact (first.trans second).trans third

/-- The new inequality is valid for every finite joint law, with arbitrary
overlap among the six observed groups. -/
theorem fourSamples_valid (p : Law Ω) (x : ∀ i, Ω → V i) (a b c d e t : Finset ι) :
    let g := profile p x
    4 * cmi g a b t ≤
      cmi g a d t + 3 * (cmi g a c t + cmi g b e (c ∪ t) +
        cmi g a d (c ∪ (e ∪ t))) + 6 * cmi g b d (a ∪ t) + 10 * cmi g b a (d ∪ t) := by
  let ctx := a ∪ d ∪ t
  let h := copiedProfile p x ctx b
  let x₁ : Finset (ι ⊕ Fin 3) := {Sum.inr 0}
  let x₂ : Finset (ι ⊕ Fin 3) := {Sum.inr 1}
  let x₃ : Finset (ι ⊕ Fin 3) := {Sum.inr 2}
  have tSmall : t ⊆ ctx := by
    intro i hi
    simp [ctx, Finset.mem_union, hi]
  have aSmall : a ∪ t ⊆ ctx := by
    intro i hi
    simp only [ctx, Finset.mem_union] at *
    tauto
  have dSmall : d ∪ t ⊆ ctx := by
    intro i hi
    simp only [ctx, Finset.mem_union] at *
    tauto
  have marginal (s : Finset ι) (hs : s ⊆ ctx) (i : Fin 3) :
      CircleInformation.cond h {Sum.inr i} (oldLabels s) = CircleInformation.cond h (oldLabels b) (oldLabels s) := by
    simpa only [h, sampleLabels_some, sampleLabels_none] using
      selected_cond_eq p x ctx b s hs {some i} {none} (by simp)
  have joint :
      CircleInformation.cond h (oldLabels b ∪ x₁ ∪ x₂ ∪ x₃) (oldLabels ctx) =
        4 * CircleInformation.cond h (oldLabels b) (oldLabels ctx) := by
    have hj := copy_all_entropy p x ctx b
    have all : (Finset.univ : Finset (Option (Fin 3))) =
        {none} ∪ {some 0} ∪ {some 1} ∪ {some 2} := by decide
    rw [all] at hj
    simp only [sampleLabels_union, sampleLabels_none, sampleLabels_some] at hj
    simp only [CircleInformation.cond, h]
    rw [← oldLabels_union]
    simp only [copiedProfile_old]
    change h ((oldLabels b ∪ x₁ ∪ x₂ ∪ x₃) ∪ oldLabels ctx) - profile p x ctx =
      4 * (profile p x (b ∪ ctx) - profile p x ctx)
    rw [Finset.union_comm (oldLabels b ∪ x₁ ∪ x₂ ∪ x₃)]
    change h (oldLabels ctx ∪ (oldLabels b ∪ x₁ ∪ x₂ ∪ x₃)) = _ at hj
    unfold CircleInformation.cond at hj
    linarith
  have ex2 :
      cmi h x₂ (oldLabels b ∪ x₁) (oldLabels t) = cmi h (x₁ ∪ x₂) (oldLabels b) (oldLabels t) := by
    have same := selected_cmi_eq p x ctx b t tSmall {some 1} ({none} ∪ {some 0})
      {none} ({some 0} ∪ {some 1}) (by decide) (by decide) (by decide)
    rw [mutual_symm h (x₁ ∪ x₂) (oldLabels b)]
    simpa only [h, x₁, x₂, sampleLabels_union, sampleLabels_some, sampleLabels_none] using same
  have ex3 :
      cmi h x₃ (oldLabels b ∪ x₁ ∪ x₂) (oldLabels t) =
        cmi h (x₁ ∪ x₂ ∪ x₃) (oldLabels b) (oldLabels t) := by
    have same := selected_cmi_eq p x ctx b t tSmall {some 2} ({none} ∪ {some 0} ∪ {some 1})
      {none} ({some 0} ∪ {some 1} ∪ {some 2}) (by decide) (by decide) (by decide)
    rw [mutual_symm h (x₁ ∪ x₂ ∪ x₃) (oldLabels b)]
    simpa only [h, x₁, x₂, x₃, sampleLabels_union, sampleLabels_some, sampleLabels_none] using same
  have sup1 : sampleLabels b (({0} : Finset (Fin 3)).map someSlot) = x₁ := by
    rw [show ({0} : Finset (Fin 3)).map someSlot = {some 0} from by decide]
    rfl
  have sup2 : sampleLabels b (({0,1} : Finset (Fin 3)).map someSlot) = x₁ ∪ x₂ := by
    rw [show ({0,1} : Finset (Fin 3)).map someSlot = {some 0} ∪ {some 1} from by decide,
      sampleLabels_union, sampleLabels_some, sampleLabels_some]
  have sup3 : sampleLabels b (({0,1,2} : Finset (Fin 3)).map someSlot) = x₁ ∪ x₂ ∪ x₃ := by
    rw [show ({0,1,2} : Finset (Fin 3)).map someSlot = {some 0} ∪ {some 1} ∪ {some 2} from by decide,
      sampleLabels_union, sampleLabels_union, sampleLabels_some, sampleLabels_some, sampleLabels_some]
  have n1 : ({0} : Finset (Fin 3)).card = 1 := by decide
  have n2 : ({0,1} : Finset (Fin 3)).card = 2 := by decide
  have n3 : ({0,1,2} : Finset (Fin 3)).card = 3 := by decide
  have a1 := copy_alpha p x a b c d e t {0}
  have a2 := copy_alpha p x a b c d e t {0,1}
  have a3 := copy_alpha p x a b c d e t {0,1,2}
  have b1 := copy_beta p x a b c d e t {0}
  have b2 := copy_beta p x a b c d e t {0,1}
  have b3 := copy_beta p x a b c d e t {0,1,2}
  dsimp only at a1 a2 a3 b1 b2 b3
  rw [sup1, n1, Nat.cast_one, one_mul] at a1 b1
  rw [sup2, n2, Nat.cast_ofNat] at a2 b2
  rw [sup3, n3, Nat.cast_ofNat] at a3 b3
  have ma (i : Fin 3) := marginal (a ∪ t) aSmall i
  have md (i : Fin 3) := marginal (d ∪ t) dSmall i
  simp only [oldLabels_union] at ma md
  simp only [ctx, oldLabels_union] at joint
  have facts : FourSampleFacts h (oldLabels a) (oldLabels b) (oldLabels c) (oldLabels d)
      (oldLabels e) (oldLabels t) x₁ x₂ x₃ :=
    ⟨marginal t tSmall 0, marginal t tSmall 1, marginal t tSmall 2,
      ma 0, ma 1, ma 2, md 0, md 1, md 2, joint, ex2, ex3,
      a1, a2, a3, b1, b2, b3⟩
  have result := fourSamples h (copiedProfile_shannon p x ctx b)
    (oldLabels a) (oldLabels b) (oldLabels c) (oldLabels d) (oldLabels e) (oldLabels t) x₁ x₂ x₃ facts
  simpa only [h, cmi, ← oldLabels_union, copiedProfile_old] using result

#print axioms fourSamples_valid

end CircleFiniteProbability
