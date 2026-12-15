import LowEnergy
/-! A bounded affine statistic is encoded by two nonnegative slack cells.
The potential pays for newly tight tests out of remaining variation. -/
namespace Ternary.Quad
open Finset
open scoped Classical
noncomputable section
variable {J K I : Type} [Fintype J] [Fintype K] [Fintype I]
variable {p q v : Point J} {T : I → Point J} {a : I → ℚ}

def err (T : I → Point J) (a : I → ℚ) (p : Point J) (i : I) :=
  stat (T i) p - a i

def risk (T : I → Point J) (a : I → ℚ) (p : Point J) :=
  ∑ i, (err T a p i)^2

def active (T : I → Point J) (a : I → ℚ) (p : Point J) :=
  univ.filter (fun i => |err T a p i| = 1)

lemma active_le (T : I → Point J) (a : I → ℚ) (p : Point J) :
    ((active T a p).card : ℚ) ≤ risk T a p := by
  calc
    _ = ∑ _i ∈ active T a p, (1:ℚ) := by simp
    _ = ∑ i ∈ active T a p, (err T a p i)^2 := by
      apply sum_congr rfl
      intro i hi
      rw [←sq_abs,(mem_filter.mp hi).2,one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact sq_nonneg _)

def tilt (T : I → Point J) (a : I → ℚ) (p : Point J) (b : ℚ) (v : Point J) :=
  (∑ i, err T a p i * stat (T i) v) - b * stat p v

lemma tilt_neg (T : I → Point J) (a : I → ℚ) (p : Point J) (b : ℚ) (v : Point J) :
    tilt T a p b (-v) = -tilt T a p b v := by
  simp only [tilt,stat,Pi.neg_apply,mul_neg,sum_neg_distrib]
  ring

def bank (T : I → Point J) (a : I → ℚ) (p : Point J) (b : ℚ) :=
  risk T a p + b * stat (loss p) p

lemma expand (T : I → Point J) (a : I → ℚ) (p v : Point J) (t : ℚ) :
    risk T a (p - t • v) = risk T a p - 2*t*(∑ i, err T a p i * stat (T i) v) + t^2*load T v := by
  unfold risk load
  rw [mul_sum, mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [err,stat_comm,stat_proj,stat_comm p,stat_comm v]
  unfold err
  ring

lemma spends {t b : ℚ} (hp : Valid p) (hq : Valid (p - t • v))
    (ht : 0 ≤ t) (hs : 0 ≤ tilt T a p b v) (hc : load T v ≤ b*normSq v) :
    bank T a (p - t • v) b ≤ bank T a p b := by
  unfold bank
  rw [expand,loss_id _ hq,loss_id _ hp]
  change _ + b * (_ - normSq (p - t • v)) ≤ _ + b * (_ - normSq p)
  rw [normSq_proj]
  unfold tilt at hs
  linarith only [mul_nonneg ht hs,mul_le_mul_of_nonneg_left hc (sq_nonneg t)]

def pair (x : ℚ) : Color → ℚ := ![(1-x)/2,(1+x)/2,0]
def inc (x : ℚ) : Color → ℚ := ![-x/2,x/2,0]

def pad (T : I → Point J) (a : I → ℚ) (p : Point J) : Point (J ⊕ I) :=
  Sum.elim p (fun i => pair (err T a p i))
def vel (T : I → Point J) (v : Point J) : Point (J ⊕ I) :=
  Sum.elim v (fun i => inc (stat (T i) v))

omit [Fintype I] in
lemma pad_valid : Valid (pad T a p) ↔ Valid p ∧ ∀ i, |err T a p i| ≤ 1 := by
  constructor
  · intro h
    refine ⟨⟨fun j c => h.nonneg (.inl j) c,fun j => h.mass (.inl j)⟩,?_⟩
    intro i
    have h₀ : 0 ≤ (1-err T a p i)/2 := h.nonneg (.inr i) 0
    have h₁ : 0 ≤ (1+err T a p i)/2 := h.nonneg (.inr i) 1
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨hp,hg⟩
    constructor
    · rintro (j|i) c
      · exact hp.nonneg _ _
      · have h := abs_le.mp (hg i)
        change 0 ≤ pair (err T a p i) c
        fin_cases c <;> norm_num [pair] <;> linarith
    · rintro (j|i)
      · exact hp.mass _
      · change ∑ c, pair (err T a p i) c = 1
        rw [Fin.sum_univ_three]
        change (1-err T a p i)/2+(1+err T a p i)/2+0=1
        ring

omit [Fintype I] in
lemma pad_vel (T : I → Point J) (a : I → ℚ) (p v : Point J) (t : ℚ) :
    pad T a (p - t • v) = pad T a p - t • vel T v := by
  funext j c
  rcases j with j|i
  · rfl
  · change pair (err T a (p - t • v) i) c = pair (err T a p i) c - t * inc (stat (T i) v) c
    rw [err,stat_comm,stat_proj,stat_comm p,stat_comm v]
    fin_cases c <;> norm_num [pair,inc,err] <;> ring

lemma vel_refines (hr : Refines v p) (he : ∀ i ∈ active T a p, stat (T i) v = 0) :
    Refines (vel T v) (pad T a p) := by
  rintro (j|i) c h
  · exact hr j c h
  · change pair (err T a p i) c = 0 at h
    change inc (stat (T i) v) c = 0
    by_cases hi : i ∈ active T a p
    · rw [he _ hi]; fin_cases c <;> norm_num [inc]
    have hne : |err T a p i| ≠ 1 := fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
    fin_cases c
    · change (1-err T a p i)/2 = 0 at h
      exact False.elim (hne (by rw [show err T a p i = 1 by linarith,abs_one]))
    · change (1+err T a p i)/2 = 0 at h
      exact False.elim (hne (by rw [show err T a p i = -1 by linarith,abs_neg,abs_one]))
    · rfl

omit [Fintype I] in
lemma vel_mass (T : I → Point J) (hm : ∀ j, ∑ c, v j c = 0) :
    ∀ j, ∑ c, vel T v j c = 0 := by
  rintro (j|i)
  · exact hm _
  · change ∑ c, inc (stat (T i) v) c = 0
    rw [Fin.sum_univ_three]
    change -(stat (T i) v)/2+(stat (T i) v)/2+0=0
    ring

lemma move_line (hp : Valid p) (hv : Refines v p) (hm : ∀ j, ∑ c, v j c = 0)
    (pos : ∃ j c, 0 < v j c) :
    ∃ t : ℚ, 0 ≤ t ∧ Valid (p-t • v) ∧ (live (p-t • v)).card < (live p).card := by
  obtain ⟨j,c,hl⟩ := pos
  let s := univ.filter (fun x : J × Color => 0 < v x.1 x.2)
  have mem (a : J) (b : Color) (e : 0 < v a b) : (a,b) ∈ s :=
    mem_filter.mpr ⟨mem_univ _,e⟩
  obtain ⟨⟨u,z⟩, hu, hmin⟩ := exists_min_image s
    (fun x => p x.1 x.2 / v x.1 x.2) ⟨_,mem j c hl⟩
  have hz : 0 < v u z := (mem_filter.mp hu).2
  let t := p u z / v u z
  have ht : 0 ≤ t := div_nonneg (hp.nonneg u z) hz.le
  let q : Point J := fun a b => p a b - t * v a b
  have hq : Refines q p := by
    intro a b e
    simp [q, e, hv a b e]
  refine ⟨t,ht,⟨?_,?_⟩,card_lt_card ⟨?_,?_⟩⟩
  · intro a b
    apply sub_nonneg.mpr
    by_cases e : 0 < v a b
    · exact (le_div_iff₀ e).mp (hmin _ (mem a b e))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp e)).trans (hp.nonneg _ _)
  · intro a
    simp [sum_sub_distrib, ← mul_sum, hm, hp.mass]
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, fun e => (mem_filter.mp hx).2 (hq _ _ e)⟩
  · intro hsub
    have hu' : (u,z) ∈ live p := mem_filter.mpr ⟨mem_univ _, fun e => hz.ne' (hv u z e)⟩
    have hzero : q u z = 0 := by simp [q, t, div_mul_cancel₀ _ hz.ne']
    exact (mem_filter.mp (hsub hu')).2 hzero


#print axioms move_line
end
end Ternary.Quad
