import Cost
/-! Add a binary slack column for each two-sided error bound. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J K I : Type} [Fintype J] [Fintype K] [Fintype I]

def tight (p q : Point J) (T : I → Point J) (b : ℚ) :=
  univ.filter (fun i => |stat (T i) q - stat (T i) p| = b)

def mid : Color → ℚ := fun c => if c = 2 then 0 else 1/2
def aux (i : I) (b : ℚ) : Point I := fun j c => if j = i ∧ c = 0 then 2*b else 0

lemma aux_stat (i : I) (b : ℚ) (x : Point I) : stat (aux i b) x = 2*b*x i 0 := by
  simp [stat,aux,ite_and]

lemma split_stat (a : Point J) (v : Point I) (x : Point (J ⊕ I)) :
    stat (Sum.elim a v) x = stat a (x ∘ Sum.inl) + stat v (x ∘ Sum.inr) := by
  simp [stat,Fintype.sum_sum_type]

omit [Fintype I] in
lemma slack_width {x : Point I} (hx : Valid x) (i : I)
    {b z : ℚ} (hb : 0 < b) (e : z + 2*b*x i 0 = b) :
    2 ≤ width x i + if |z| = b then 1 else 0 := by
  by_cases g : width x i = 1
  · obtain ⟨c,hc,_,f⟩ := fixed hx (fun _ _ => id) hx i g
    have ht : |z| = b := by
      by_cases eq : (0 : Color) = c
      · have a : x i 0 = 1 := eq.symm ▸ hc
        rw [a] at e
        rw [show z = -b by linarith, abs_neg]
        exact abs_of_pos hb
      · rw [f 0 eq] at e
        rw [show z = b by linarith]
        exact abs_of_pos hb
    rw [if_pos ht, g]
  · have := width_pos hx i
    omega

lemma bands {p : Point J} (hp : Valid p) (A : K → Point J) (T : I → Point J)
    (b : ℚ) (hb : 0 < b) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (A k) q = stat (A k) p) ∧
      (∀ i, |stat (T i) q - stat (T i) p| ≤ b) ∧
      Budget q (Fintype.card K + (tight p q T b).card) := by
  let y : Point (J ⊕ I) := Sum.elim p (fun _ => mid)
  have hy : Valid y := by
    constructor
    · rintro (j|i) c
      · exact hp.nonneg j c
      · change 0 ≤ mid c
        unfold mid
        split <;> norm_num
    · rintro (j|i)
      · exact hp.mass j
      · change ∑ c, mid c = 1
        norm_num [mid, Color, Fin.sum_univ_succ]
        decide +kernel
  let B : K ⊕ I → Point (J ⊕ I) := Sum.elim (fun k => Sum.elim (A k) 0)
    (fun i => Sum.elim (T i) (aux i b))
  obtain ⟨x,hx,hr,hf,hd⟩ := float hy B
  let q : Point J := x ∘ Sum.inl
  let z : Point I := x ∘ Sum.inr
  have hz : Valid z := ⟨fun i => hx.nonneg (.inr i), fun i => hx.mass (.inr i)⟩
  have he (i : I) : stat (T i) q - stat (T i) p + 2*b*z i 0 = b := by
    have h := hf (.inr i)
    change stat (Sum.elim (T i) (aux i b)) x = stat (Sum.elim (T i) (aux i b)) y at h
    rw [split_stat, split_stat, aux_stat, aux_stat] at h
    change stat (T i) q + 2*b*z i 0 = stat (T i) p + 2*b*(1/2) at h
    linarith
  refine ⟨q, ⟨fun j => hx.nonneg (.inl j),fun j => hx.mass (.inl j)⟩,
    fun j => hr (.inl j), ?_, ?_, ?_⟩
  · intro k
    have h := hf (.inl k)
    change stat (Sum.elim (A k) (0 : Point I)) x = stat (Sum.elim (A k) (0 : Point I)) y at h
    rw [split_stat, split_stat] at h
    have e (v : Point I) : stat 0 v = 0 := by simp [stat]
    rw [e,e,add_zero,add_zero] at h
    exact h
  · intro i
    rw [abs_le]
    constructor <;> nlinarith [he i, hz.nonneg i 0, hz.le i 0]
  · have hs := sum_le_sum (s := univ) (fun i _ => slack_width hz i hb (he i))
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, total_width] at hs
    have ht : Fintype.card I * 2 ≤ (live z).card + (tight p q T b).card := by
      rw [tight,card_filter]
      exact hs
    have hw : (live x).card = (live q).card + (live z).card := by
      rw [← total_width, Fintype.sum_sum_type, ← total_width, ← total_width]
      rfl
    rw [Fintype.card_sum,Fintype.card_sum,hw] at hd
    unfold Budget
    omega

#print axioms bands
end
end Ternary
