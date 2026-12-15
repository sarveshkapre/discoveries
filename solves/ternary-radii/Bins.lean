import Integral

/-! Round signed column choices with integral totals in any finite set of bins. -/
namespace Ternary.Bins
open Finset
open scoped Classical
noncomputable section
variable {J V : Type} [Fintype J] [Fintype V] [DecidableEq V] {p q : Point J}

structure Map (J V : Type) where
  dst : J → Color → V
  sign : J → Bool

def coeff (s : Map J V) (j : J) : ℚ := if s.sign j then 1 else -1

def weight (s : Map J V) (c : V) : Point J :=
  fun j b => if s.dst j b = c then coeff s j else 0

def cells (p : Point J) (s : Map J V) (c : V) :=
  univ.filter fun x : J × Color => s.dst x.1 x.2 = c ∧ loose p x.1 ∧ p x.1 x.2 ≠ 0

def active (p : Point J) (s : Map J V) := univ.filter fun c => (cells p s c).Nonempty

omit [Fintype V] in
lemma weight_stat (s : Map J V) (c : V) (p : Point J) :
    stat (weight s c) p = ∑ x : J × Color, weight s c x.1 x.2 * p x.1 x.2 := by
  rw [Fintype.sum_prod_type]
  rfl

lemma weight_sum (s : Map J V) (hp : Valid p) :
    ∑ c, stat (weight s c) p = ∑ j, coeff s j := by
  unfold stat
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp [weight,← mul_sum,hp.mass]

omit [Fintype V] in
lemma not_single (hp : Valid p) (s : Map J V) (c : V)
    (h : ∃ n : ℤ, stat (weight s c) p = n) : (cells p s c).card ≠ 1 := by
  intro eq
  obtain ⟨⟨j,b⟩,hj⟩ := card_eq_one.mp eq
  obtain ⟨n,hn⟩ := h
  rw [weight_stat,← sum_erase_add _ _ (mem_univ (j,b))] at hn
  let z (x : J × Color) : ℤ :=
    if s.dst x.1 x.2 = c ∧ p x.1 x.2 ≠ 0 then if s.sign x.1 then 1 else -1 else 0
  have he : ∑ x ∈ univ.erase (j,b), weight s c x.1 x.2 * p x.1 x.2 =
      ((∑ x ∈ univ.erase (j,b), z x : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    apply sum_congr rfl
    rintro ⟨i,y⟩ hi
    by_cases e : s.dst i y = c
    · by_cases g : p i y = 0
      · simp [z,g]
      have ew : width p i = 1 := by
        by_contra hh
        have he' : (i,y) ∈ cells p s c := mem_filter.mpr ⟨mem_univ _,e,hh,g⟩
        rw [hj,mem_singleton] at he'
        exact (mem_erase.mp hi).1 he'
      obtain ⟨a,ha,_,f⟩ := fixed hp (fun _ _ => id) hp i ew
      have hu : y = a := by by_contra ne; exact g (f _ ne)
      subst y
      simp [weight,e,coeff,z,ha]
    · simp [weight,z,e]
  rw [he] at hn
  have hmem : (j,b) ∈ cells p s c := by simp [hj]
  have hd : s.dst j b = c := (mem_filter.mp hmem).2.1
  have hw : loose p j := (mem_filter.mp hmem).2.2.1
  have hne : p j b ≠ 0 := (mem_filter.mp hmem).2.2.2
  have hp0 := lt_of_le_of_ne (hp.nonneg _ _) (Ne.symm hne)
  have hp1 := lt_of_le_of_ne (hp.le j b) (fun e => hw (unit_width hp _ _ e))
  let m : ℤ := n - ∑ i ∈ univ.erase (j,b), z i
  have hg : coeff s j * p j b = (m : ℚ) := by
    unfold m
    rw [Int.cast_sub]
    simp only [weight,hd,if_true] at hn
    linarith
  have himp (l : ℤ) (e : p j b = (l : ℚ)) : False := by
    rw [e] at hp0 hp1
    have h0 : 0 < l := by exact_mod_cast hp0
    have h1 : l < 1 := by exact_mod_cast hp1
    omega
  unfold coeff at hg
  split at hg
  · exact himp m (by linarith)
  · exact himp (-m) (by push_cast; linarith)

lemma active_bound (hp : Valid p) (s : Map J V)
    (h : ∀ c, ∃ n : ℤ, stat (weight s c) p = n) :
    (active p s).card + Fintype.card J ≤ (live p).card := by
  have h1 (c : V) :
      2 * (if (cells p s c).Nonempty then 1 else 0) ≤ (cells p s c).card := by
    have hn := not_single hp s c (h c)
    simp only [← card_pos]
    split <;> omega
  have h2 (j : J) :
      (∑ b : Color, ∑ c : V, if s.dst j b = c ∧ loose p j ∧ p j b ≠ 0 then 1 else 0) + 2 ≤
      2 * width p j := by
    simp only [ite_and, sum_ite_eq,mem_univ,if_true]
    by_cases e : loose p j
    · simp only [e,if_true]
      rw [← card_filter]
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
  rw [sum_comm, Fintype.sum_prod_type] at a
  have b := sum_le_sum (s := univ) (fun j _ => h2 j)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,total_width] at b
  have ht := (Nat.add_le_add_right a (Fintype.card J * 2)).trans b
  omega

lemma inactive (hp : Valid p) (hq : Valid q) (hr : Refines q p)
    (s : Map J V) (c : V) (hc : c ∉ active p s) :
    stat (weight s c) q = stat (weight s c) p := by
  rw [weight_stat,weight_stat]
  apply sum_congr rfl
  rintro ⟨j,b⟩ _
  by_cases e : width p j = 1
  · simp [frozen hp hq hr j e]
  · by_cases g : s.dst j b = c
    · have h : p j b = 0 := by
        by_contra he
        exact hc (mem_filter.mpr ⟨mem_univ c, (j,b), mem_filter.mpr ⟨mem_univ _, g,e,he⟩⟩)
      simp [hr _ _ h,h]
    · simp [weight,g]

theorem signed_round {p : Point J} (hp : Valid p) (s : Map J V)
    (h : ∀ c, ∃ n : ℤ, stat (weight s c) p = n) (a : Point J) :
    ∃ w, Refines (test w) p ∧ stat a (test w) ≤ stat a p ∧
        ∀ c, stat (weight s c) (test w) = stat (weight s c) p := by
  by_cases hn : (active p s).Nonempty
  · obtain ⟨c,hc⟩ := hn
    let K := (active p s).erase c
    obtain ⟨q,hq,hr,he,ho,hl⟩ := optimize a hp (fun b : ↥K => weight s b.val)
    have hg (b : V) (ne : b ≠ c) : stat (weight s b) q = stat (weight s b) p := by
      by_cases hb : b ∈ active p s
      · exact he ⟨b,mem_erase.mpr ⟨ne,hb⟩⟩
      · exact inactive hp hq hr s b hb
    have hf (b : V) : stat (weight s b) q = stat (weight s b) p := by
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
end Ternary.Bins
