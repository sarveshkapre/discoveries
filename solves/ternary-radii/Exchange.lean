import Table

/-! Exchange two nonintegral colors inside every relative shift class. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p q : Point J} {k : ℕ}

def delta {X : Type} [DecidableEq X] (a b : X) : ℚ := if a = b then 1 else 0
def cell (u : Rows J) (j : J) (a : Color) : Point J :=
  fun i z => if j = i then delta (pick u j a) z else 0

lemma tab_cell (u : Rows J) (j : J) (a t b : Color) :
    tab u (cell u j a) t b = delta (grp u j) t * delta a b := by
  have ei : Function.Injective (pick u j) := Function.LeftInverse.injective (label_pick u j)
  unfold tab
  rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ ne => by simp [cell, Ne.symm ne])]
  by_cases h : a = b <;> simp [cell,delta,ei.eq_iff,h]

lemma tab_sub (u : Rows J) (p q : Point J) (t b : Color) :
    tab u (p-q) t b = tab u p t b - tab u q t b := by
  simp [tab,← sum_sub_distrib,ite_sub_ite]

structure Route (u : Rows J) (p : Point J) (t a b : Color) (v : Point J) : Prop where
  live : Refines v p
  zero : ∀ j, ∑ c, v j c = 0
  eqn : ∀ s c, tab u v s c = delta t s * (delta a c - delta b c)

lemma direct (u : Rows J) {j : J} {t a b : Color} (g : grp u j = t)
    (ha : p j (pick u j a) ≠ 0) (hb : p j (pick u j b) ≠ 0) :
    Route u p t a b (cell u j a - cell u j b) := by
  constructor
  · intro i z e
    by_cases hi : j = i
    · subst i
      have na : pick u j a ≠ z := fun h => ha (h.symm ▸ e)
      have nb : pick u j b ≠ z := fun h => hb (h.symm ▸ e)
      simp [cell,delta,na,nb]
    · simp [cell,hi]
  · intro i
    by_cases hi : j = i
    · simp [cell,delta,hi,sum_sub_distrib]
    · simp [cell,hi]
  · intro s c
    rw [tab_sub,tab_cell,tab_cell,g,mul_sub]

lemma route (u : Rows J) (hp : Valid p) (t a b : Color) (ne : a ≠ b)
    (ha : ¬ ∃ n : ℤ, tab u p t a = n) (hb : ¬ ∃ n : ℤ, tab u p t b = n) :
    ∃ v, Route u p t a b v := by
  obtain ⟨j,x,g,n,h1,h2⟩ := shared u hp t a ha
  obtain ⟨i,y,f,m,h3,h4⟩ := shared u hp t b hb
  by_cases ex : x = b
  · subst x
    exact ⟨_,direct u g h1 h2⟩
  by_cases ey : y = a
  · subst y
    exact ⟨_,direct u f h4 h3⟩
  have eq : x = y := by
    have tern : ∀ x y a b : Color, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
      decide +kernel
    exact tern _ _ _ _ ne n ex ey m
  subst y
  have v := direct u g h1 h2
  have w := direct u f h3 h4
  refine ⟨(cell u j a - cell u j x) - (cell u i b - cell u i x),⟨?_,?_,?_⟩⟩
  · intro l c e
    simp only [Pi.sub_apply] at *
    exact sub_eq_zero.mpr ((v.live l c e).trans (w.live l c e).symm)
  · intro l
    change ∑ z, ((cell u j a - cell u j x) l z - (cell u i b - cell u i x) l z) = 0
    rw [sum_sub_distrib, v.zero, w.zero, sub_self]
  · intro s c
    rw [tab_sub,v.eqn,w.eqn]
    ring

lemma exchange (u : Rows J) (hp : Valid p) (he : ExactPair u p k)
    (bad : ¬ Grid u p) :
    ∃ v : Point J, Refines v p ∧ (∀ j, ∑ c, v j c = 0) ∧
      (∀ x, stat (front u 2 x) v = 0) ∧ ∃ j c, 0 < v j c := by
  obtain ⟨a,b,ne,ha,hb⟩ := two_free u hp he bad
  choose w hw using fun t => route u hp t a b ne (ha t) (hb t)
  let v : Point J := fun j c => ∑ t, w t j c
  have ht (s c : Color) : tab u v s c = delta a c - delta b c := by
    have eq : tab u v s c = ∑ t, tab u (w t) s c := by
      unfold tab v
      rw [sum_comm (f := fun t j => if grp u j = s then w t j (pick u j c) else 0)]
      apply sum_congr rfl
      intro j _
      by_cases h : grp u j = s <;> simp [h]
    rw [eq]
    simp [(fun t => (hw t).eqn),delta]
  refine ⟨v,?_,?_,?_,?_⟩
  · intro j c e
    exact sum_eq_zero fun t _ => (hw t).live j c e
  · intro j
    unfold v
    rw [sum_comm]
    exact sum_eq_zero fun t _ => (hw t).zero j
  · rintro ⟨i,z⟩
    have ed (e : Equiv.Perm Color) : ∑ t, tab u v t (e t) = 0 := by
      simp only [ht]
      rw [Fintype.sum_equiv e _ (fun c => delta a c - delta b c) (fun _ => rfl)]
      simp [delta,sum_sub_distrib]
    fin_cases i
    · change massAt u v 1 z.castSucc = 0
      rw [tab_first]
      exact ed (Equiv.subLeft z.castSucc)
    · change massAt u v 2 z.castSucc = 0
      rw [tab_second]
      exact ed (Equiv.addLeft z.castSucc)
  · by_contra! hh
    have h : tab u v 0 a ≤ 0 := by
      apply sum_nonpos
      intro j _
      split
      · exact hh _ _
      · exact le_rfl
    norm_num [ht,delta,Ne.symm ne] at h

lemma grid_step (u : Rows J) (a : Point J) (hp : Valid p)
    (he : ExactPair u p k) (h : ¬ Grid u p) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ x, stat (front u 2 x) q = stat (front u 2 x) p) ∧
      stat a q ≤ stat a p ∧ (live q).card < (live p).card := by
  obtain ⟨v,hv,hm,hs,j,c,hl⟩ := exchange u hp he h
  by_cases ha : 0 ≤ stat a v
  · exact move hp (front u 2) a v hv hm hs ⟨j,c,hl⟩ ha
  have hn : ∃ b, v j b < 0 := by
    by_contra! h
    have h' := single_le_sum (s := univ) (fun b _ => h b) (mem_univ c)
    rw [hm] at h'
    exact hl.not_ge h'
  obtain ⟨b,hb⟩ := hn
  apply move hp (front u 2) a (-v)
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

theorem make_grid {p : Point J} (u : Rows J) (a : Point J) (hp : Valid p)
    (he : ExactPair u p k) :
    ∃ q, Valid q ∧ Refines q p ∧ ExactPair u q k ∧ stat a q ≤ stat a p ∧ Grid u q := by
  by_cases h : Grid u p
  · exact ⟨p,hp,fun _ _ => id,he,le_rfl,h⟩
  obtain ⟨q,hq,hr,hf,ho,hs⟩ := grid_step u a hp he h
  have hg : ExactPair u q k := by
    constructor
    · exact fun c => (first_two u hp hq hf 1 (by decide) (by decide) c).trans (he.1 c)
    · exact fun c => (first_two u hp hq hf 2 (by decide) le_rfl c).trans (he.2 c)
  obtain ⟨r,h1,h2,h3,h4,h5⟩ := make_grid u a hq hg
  exact ⟨r,h1,h2.trans hr,h3,h4.trans ho,h5⟩
termination_by (live p).card

#print axioms make_grid
end
end Ternary
