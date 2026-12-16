import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Floating on a product of rational triangles, preserving linear statistics. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section

abbrev Color := Fin 3
abbrev Point (J : Type) := J → Color → ℚ
variable {J K : Type} [Fintype J] [Fintype K]

structure Valid (p : Point J) : Prop where
  nonneg : ∀ j c, 0 ≤ p j c
  mass : ∀ j, ∑ c, p j c = 1

def stat (a p : Point J) : ℚ := ∑ j, ∑ c, a j c * p j c

def live (p : Point J) := univ.filter (fun x : J × Color => p x.1 x.2 ≠ 0)

def Refines (q p : Point J) := ∀ j c, p j c = 0 → q j c = 0

omit [Fintype J] in
lemma Refines.trans {p q r : Point J} (h : Refines r q) (g : Refines q p) :
    Refines r p := fun j c e => h j c (g j c e)

lemma direction (p : Point J) (A : K → Point J)
    (h : Fintype.card J + Fintype.card K < (live p).card) :
    ∃ v : Point J, Refines v p ∧ (∀ j, ∑ c, v j c = 0) ∧
      (∀ k, stat (A k) v = 0) ∧ ∃ j c, 0 < v j c := by
  let dead := univ.filter (fun x : J × Color => p x.1 x.2 = 0)
  let f : Point J →ₗ[ℚ] ((J → ℚ) × (K → ℚ) × (↥dead → ℚ)) :=
    { toFun := fun x => (fun j => ∑ c, x j c, fun k => stat (A k) x,
          fun d => x d.val.1 d.val.2)
      map_add' := by
        intro x y
        simp [stat, mul_add, sum_add_distrib, Pi.add_def]
      map_smul' := by
        intro a x
        simp [stat, Pi.smul_def, mul_sum, mul_left_comm] }
  have hn : ¬ Function.Injective f := by
    intro he
    have hd := LinearMap.finrank_le_finrank_of_injective he
    have ht : dead.card + (live p).card = Fintype.card J * 3 := by
      unfold dead live
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_prod, Fintype.card_fin]
    simp [Point, Color, Module.finrank_pi_fintype,
      Module.finrank_prod] at hd
    omega
  obtain ⟨x,y,e,ne⟩ := Function.not_injective_iff.mp hn
  have hg : ∃ v : Point J, f v = 0 ∧ ∃ j c, 0 < v j c := by
    have hne : ¬ ∀ j c, x j c = y j c := fun hh => ne (funext fun j => funext (hh j))
    push Not at hne
    obtain ⟨j,c,hc⟩ := hne
    rcases lt_or_gt_of_ne hc with lt | gt
    · exact ⟨y - x, by rw [map_sub, e, sub_self], j, c, sub_pos.mpr lt⟩
    · exact ⟨x - y, by rw [map_sub, e, sub_self], j, c, sub_pos.mpr gt⟩
  obtain ⟨v,hv,pos⟩ := hg
  refine ⟨v, ?_, congrFun (congrArg Prod.fst hv), congrFun (congrArg Prod.fst
    (congrArg Prod.snd hv)), pos⟩
  intro j c hd
  exact congrFun (congrArg Prod.snd (congrArg Prod.snd hv))
    ⟨(j,c), mem_filter.mpr ⟨mem_univ _,hd⟩⟩

omit [Fintype K] in
lemma move {p : Point J} (hp : Valid p) (A : K → Point J) (a v : Point J)
    (hv : Refines v p) (hm : ∀ j, ∑ c, v j c = 0)
    (hs : ∀ k, stat (A k) v = 0) (pos : ∃ j c, 0 < v j c) (ha : 0 ≤ stat a v) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (A k) q = stat (A k) p) ∧
      stat a q ≤ stat a p ∧ (live q).card < (live p).card := by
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
  refine ⟨q, ⟨?_,?_⟩, hq, ?_, ?_, card_lt_card ⟨?_,?_⟩⟩
  · intro a b
    apply sub_nonneg.mpr
    by_cases e : 0 < v a b
    · exact (le_div_iff₀ e).mp (hmin _ (mem a b e))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp e)).trans (hp.nonneg _ _)
  · intro a
    simp [q, sum_sub_distrib, ← mul_sum, hm, hp.mass]
  · intro k
    have iden : stat (A k) q = stat (A k) p - t * stat (A k) v := by
      unfold stat q
      simp only [mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]
    rw [iden, hs, mul_zero, sub_zero]
  · have iden : stat a q = stat a p - t * stat a v := by
      unfold stat q
      simp only [mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]
    rw [iden]
    exact sub_le_self _ (mul_nonneg ht ha)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, fun e => (mem_filter.mp hx).2 (hq _ _ e)⟩
  · intro hsub
    have hu' : (u,z) ∈ live p := mem_filter.mpr ⟨mem_univ _, fun e => hz.ne' (hv u z e)⟩
    have hzero : q u z = 0 := by simp [q, t, div_mul_cancel₀ _ hz.ne']
    exact (mem_filter.mp (hsub hu')).2 hzero

lemma step (a : Point J) {p : Point J} (hp : Valid p) (A : K → Point J)
    (h : Fintype.card J + Fintype.card K < (live p).card) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (A k) q = stat (A k) p) ∧
      stat a q ≤ stat a p ∧ (live q).card < (live p).card := by
  obtain ⟨v,hv,hm,hs,j,c,hl⟩ := direction p A h
  by_cases ha : 0 ≤ stat a v
  · exact move hp A a v hv hm hs ⟨j,c,hl⟩ ha
  have hn : ∃ b, v j b < 0 := by
    by_contra! h
    have h' := single_le_sum (s := univ) (fun b _ => h b) (mem_univ c)
    rw [hm] at h'
    exact hl.not_ge h'
  obtain ⟨b,hb⟩ := hn
  apply move hp A a (-v)
  · intro i z e
    simp [hv i z e]
  · intro i
    simp [sum_neg_distrib,hm]
  · intro k
    simpa [stat,sum_neg_distrib] using congrArg Neg.neg (hs k)
  · exact ⟨j,b,neg_pos.mpr hb⟩
  · have e : stat a (-v) = -stat a v := by simp [stat,sum_neg_distrib]
    rw [e]
    exact neg_nonneg.mpr (not_le.mp ha).le

theorem optimize (a : Point J) {p : Point J} (hp : Valid p) (A : K → Point J) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (A k) q = stat (A k) p) ∧
      stat a q ≤ stat a p ∧ (live q).card ≤ Fintype.card J + Fintype.card K := by
  by_cases h : (live p).card ≤ Fintype.card J + Fintype.card K
  · exact ⟨p,hp,fun _ _ => id,fun _ => rfl,le_rfl,h⟩
  obtain ⟨r,hr,g,e,o,hlt⟩ := step a hp A (not_le.mp h)
  obtain ⟨q,hq,f,d,b,hl⟩ := optimize a hr A
  exact ⟨q,hq,f.trans g,fun k => (d k).trans (e k),b.trans o,hl⟩
termination_by (live p).card

theorem float {p : Point J} (hp : Valid p) (A : K → Point J) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (A k) q = stat (A k) p) ∧
      (live q).card ≤ Fintype.card J + Fintype.card K := by
  obtain ⟨q,hq,g,e,_,b⟩ := optimize 0 hp A
  exact ⟨q,hq,g,e,b⟩

#print axioms optimize
#print axioms float
end
end Ternary
