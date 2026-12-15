import Residual
/-! An integral rounding lemma for one signed row, with a linear objective. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p q : Point J}

structure Signed (J : Type) where
  perm : J → Equiv.Perm Color
  sign : J → Bool

def coeff (s : Signed J) (j : J) : ℚ := if s.sign j then 1 else -1

def weight (s : Signed J) (c : Color) : Point J :=
  fun j b => if b = s.perm j c then coeff s j else 0

def cells (p : Point J) (s : Signed J) (c : Color) :=
  univ.filter fun j => loose p j ∧ p j (s.perm j c) ≠ 0

def active (p : Point J) (s : Signed J) := univ.filter fun c => (cells p s c).Nonempty

lemma weight_stat (s : Signed J) (c : Color) (p : Point J) :
    stat (weight s c) p = ∑ j, coeff s j * p j (s.perm j c) := by
  simp [stat,weight]

lemma weight_sum (s : Signed J) (hp : Valid p) :
    ∑ c, stat (weight s c) p = ∑ j, coeff s j := by
  simp only [weight_stat]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,Fintype.sum_equiv (s.perm j) _ (p j) (fun _ => rfl),hp.mass,mul_one]

omit [Fintype J] in
lemma unit_width (hp : Valid p) (j : J) (c : Color) (e : p j c = 1) :
    width p j = 1 := by
  apply card_eq_one.mpr
  refine ⟨c,?_⟩
  ext b
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro ne
    by_contra he
    have hpair := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({b,c} : Finset Color)) (fun t _ _ => hp.nonneg j t)
    rw [sum_pair he,hp.mass,e] at hpair
    exact ne (by linarith [hp.nonneg j b])
  · intro he
    rw [he,e]
    norm_num

lemma not_single (hp : Valid p) (s : Signed J) (c : Color)
    (h : ∃ n : ℤ, stat (weight s c) p = n) : (cells p s c).card ≠ 1 := by
  intro eq
  obtain ⟨j,hj⟩ := card_eq_one.mp eq
  obtain ⟨n,hn⟩ := h
  rw [weight_stat,← sum_erase_add _ _ (mem_univ j)] at hn
  let z (i : J) : ℤ := if p i (s.perm i c) = 0 then 0 else if s.sign i then 1 else -1
  have he : ∑ i ∈ univ.erase j, coeff s i * p i (s.perm i c) =
      ((∑ i ∈ univ.erase j, z i : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro i hi
    by_cases g : p i (s.perm i c) = 0
    · simp [z,g]
    have ew : width p i = 1 := by
      by_contra hh
      have he' : i ∈ cells p s c := mem_filter.mpr ⟨mem_univ _,hh,g⟩
      rw [hj,mem_singleton] at he'
      exact (mem_erase.mp hi).1 he'
    obtain ⟨a,ha,_,f⟩ := fixed hp (fun _ _ => id) hp i ew
    have hu : s.perm i c = a := by by_contra ne; exact g (f _ ne)
    simp [coeff,z,hu,ha]
  rw [he] at hn
  have hmem : j ∈ cells p s c := by simp [hj]
  obtain ⟨hw,hne⟩ := (mem_filter.mp hmem).2
  have hp0 := lt_of_le_of_ne (hp.nonneg _ _) (Ne.symm hne)
  have hp1 := lt_of_le_of_ne (hp.le j (s.perm j c)) (fun e => hw (unit_width hp _ _ e))
  let m : ℤ := n - ∑ i ∈ univ.erase j, z i
  have hg : coeff s j * p j (s.perm j c) = (m : ℚ) := by
    unfold m
    rw [Int.cast_sub]
    linarith
  have himp (l : ℤ) (e : p j (s.perm j c) = (l : ℚ)) : False := by
    rw [e] at hp0 hp1
    have h0 : 0 < l := by exact_mod_cast hp0
    have h1 : l < 1 := by exact_mod_cast hp1
    omega
  unfold coeff at hg
  split at hg
  · exact himp m (by linarith)
  · exact himp (-m) (by push_cast; linarith)

lemma active_bound (hp : Valid p) (s : Signed J)
    (h : ∀ c, ∃ n : ℤ, stat (weight s c) p = n) :
    (active p s).card + Fintype.card J ≤ (live p).card := by
  have h1 (c : Color) :
      2 * (if (cells p s c).Nonempty then 1 else 0) ≤ (cells p s c).card := by
    have hn := not_single hp s c (h c)
    simp only [← card_pos]
    split <;> omega
  have h2 (j : J) :
      (∑ c, if loose p j ∧ p j (s.perm j c) ≠ 0 then 1 else 0) + 2 ≤
      2 * width p j := by
    by_cases e : loose p j
    · simp only [e,true_and]
      rw [Fintype.sum_equiv (s.perm j) _ (fun b => if p j b ≠ 0 then 1 else 0)
        (fun _ => rfl),← card_filter]
      change width p j + 2 ≤ _
      unfold loose at e
      have := width_pos hp j
      omega
    · have he := not_not.mp e
      simp [e, he]
  have a := sum_le_sum (s := univ) (fun c _ => h1 c)
  rw [← mul_sum,← card_filter] at a
  change 2 * (active p s).card ≤ _ at a
  simp only [cells,card_filter] at a
  rw [sum_comm] at a
  have b := sum_le_sum (s := univ) (fun j _ => h2 j)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,total_width] at b
  omega

lemma inactive (hp : Valid p) (hq : Valid q) (hr : Refines q p)
    (s : Signed J) (c : Color) (hc : c ∉ active p s) :
    stat (weight s c) q = stat (weight s c) p := by
  rw [weight_stat,weight_stat]
  apply sum_congr rfl
  intro j _
  by_cases e : width p j = 1
  · rw [frozen hp hq hr j e]
  · have h : p j (s.perm j c) = 0 := by
      by_contra he
      exact hc (mem_filter.mpr ⟨mem_univ c, j, mem_filter.mpr ⟨mem_univ j, e, he⟩⟩)
    rw [hr _ _ h,h]

theorem signed_round {p : Point J} (hp : Valid p) (s : Signed J)
    (h : ∀ c, ∃ n : ℤ, stat (weight s c) p = n) (a : Point J) :
    ∃ w, Refines (test w) p ∧ stat a (test w) ≤ stat a p ∧
        ∀ c, stat (weight s c) (test w) = stat (weight s c) p := by
  by_cases hn : (active p s).Nonempty
  · obtain ⟨c,hc⟩ := hn
    let K := (active p s).erase c
    obtain ⟨q,hq,hr,he,ho,hl⟩ := optimize a hp (fun b : ↥K => weight s b.val)
    have hg (b : Color) (ne : b ≠ c) : stat (weight s b) q = stat (weight s b) p := by
      by_cases hb : b ∈ active p s
      · exact he ⟨b,mem_erase.mpr ⟨ne,hb⟩⟩
      · exact inactive hp hq hr s b hb
    have hf (b : Color) : stat (weight s b) q = stat (weight s b) p := by
      by_cases ne : b ≠ c
      · exact hg b ne
      have e := (weight_sum s hq).trans (weight_sum s hp).symm
      have g : ∑ z ∈ univ.erase c, stat (weight s z) q =
          ∑ z ∈ univ.erase c, stat (weight s z) p :=
        sum_congr rfl (fun z hz => hg z (mem_erase.mp hz).1)
      rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),e] at g
      rw [not_not.mp ne]
      linarith
    have ht : (live q).card < (live p).card := by
      rw [Fintype.card_coe] at hl
      unfold K at hl
      rw [card_erase_of_mem hc] at hl
      have := active_bound hp s h
      have : 0 < (active p s).card := card_pos.mpr ⟨c,hc⟩
      omega
    obtain ⟨w,hw,ha,hm⟩ := signed_round hq s (fun b => by rw [hf]; exact h b) a
    exact ⟨w,hw.trans hr,ha.trans ho,fun b => (hm b).trans (hf b)⟩
  · obtain ⟨q,hq,hr,_,ho,hl⟩ := optimize a hp (fun _ : Fin 0 => a)
    rw [Fintype.card_fin] at hl
    obtain ⟨w,rfl⟩ := integral hq hl
    exact ⟨w,hr,ho,fun c => inactive hp hq hr s c (fun hc => hn ⟨c,hc⟩)⟩
termination_by (live p).card

#print axioms signed_round
end
end Ternary
