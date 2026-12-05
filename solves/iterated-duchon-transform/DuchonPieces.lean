import DuchonRotation
import DuchonCounts

namespace DuchonPieces

open DuchonRotation Finset
open OMA.S_oeis_a060941 (east north duchon)

theorem height_ofFn {n : ℕ} (w : Fin n → Bool) (i : ℕ) :
    height (List.ofFn w) i = 2*(east w i : ℤ)-3*(north w i : ℤ) := by
  rw [height, List.map_take, List.map_ofFn, List.sum_take_ofFn]
  unfold east north
  simp only [natCast_card_filter, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : (j : ℕ) < i <;> cases h : w j <;> simp [hj,h,step]

private def wordEquiv (n : ℕ) : (Fin n → Bool) ≃ {w : List Bool // w.length=n} where
  toFun f := ⟨List.ofFn f,List.length_ofFn⟩
  invFun w j := w.1.get (Fin.cast w.2.symm j)
  left_inv f := by
    funext j
    simp
  right_inv := by
    rintro ⟨q,h⟩
    subst n
    apply Subtype.ext
    simp

theorem balanced_length {w : List Bool} (hw : balanced w) : 5 ∣ w.length := by
  obtain ⟨f,hf⟩ := (wordEquiv w.length).surjective ⟨w,rfl⟩
  have hw' := congrArg Subtype.val hf
  change List.ofFn f = w at hw'
  unfold balanced at hw
  rw [← hw', List.length_ofFn, height_ofFn] at hw
  have htotal := DuchonCounts.full_total f
  omega

private theorem primitive_append {u v : List Bool} (hu : primitive u) (hv : excursion v) :
    excursion (u++v) := by
  obtain ⟨hu0,hub,hup⟩ := hu
  obtain ⟨hvb,hvp⟩ := hv
  unfold balanced at hub hvb
  refine ⟨?_,?_⟩
  · unfold balanced
    rw [List.length_append,height_append,height_bound _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,hub,hvb,add_zero]
  · intro k hk
    rw [List.length_append] at hk
    rw [height_append]
    by_cases h : k < u.length
    · rw [Nat.sub_eq_zero_of_le h.le,height_zero,add_zero]
      by_cases h0 : k=0
      · simp [h0]
      · exact (hup k (by omega) h).le
    · rw [height_bound _ (by omega),hub,zero_add]
      exact hvp _ (by omega)

private theorem mark_primitive_append {u v : List Bool} (hu : primitive u) (q : ℕ) :
    mark (u++v) q ↔ q < u.length := by
  obtain ⟨hpos,hbal,hprim⟩ := hu
  constructor
  · intro h
    by_contra! h'
    have hh := h.2 u.length hpos h'
    unfold balanced at hbal
    simp [height_append,hbal] at hh
  · intro h
    refine ⟨by simp [List.length_append]; omega, ?_⟩
    intro i hi hiq
    rw [height_append,show i-u.length=0 by omega,height_zero,add_zero]
    exact hprim i hi (by omega)

private theorem first_return {w : List Bool} (hw : excursion w) (hlen : 0 < w.length) :
    ∃ k, k ≤ w.length ∧ primitive (w.take k) ∧ excursion (w.drop k) := by
  have hex : ∃ k, 0 < k ∧ k ≤ w.length ∧ height w k = 0 :=
    ⟨w.length,hlen,le_rfl,hw.1⟩
  let k := Nat.find hex
  obtain ⟨hk0,hklen,hz⟩ := Nat.find_spec hex
  have hl : (w.take k).length = k := List.length_take_of_le hklen
  refine ⟨k,hklen,⟨by rwa [hl], ?_,?_⟩, ⟨?_,?_⟩⟩
  · unfold balanced
    rwa [hl,height_take w le_rfl]
  · intro i hi hik
    rw [hl] at hik
    rw [height_take w hik.le]
    apply lt_of_le_of_ne (hw.2 i (by omega))
    intro he
    exact Nat.find_min hex hik ⟨hi,by omega,he.symm⟩
  · unfold balanced
    rw [List.length_drop,height_drop,hz,sub_zero,show k+(w.length-k)=w.length by omega]
    exact hw.1
  · intro i hi
    rw [List.length_drop] at hi
    rw [height_drop,hz,sub_zero]
    exact hw.2 _ (by omega)

abbrev Excursion (n : ℕ) :=
  { w : List Bool // w.length=5*n ∧ excursion w }

abbrev Primitive (n : ℕ) :=
  { w : List Bool // w.length=5*n ∧ primitive w }

abbrev Piece (n : ℕ) :=
  Σ k : Fin (n+1), Primitive k.val × Excursion (n-k.val)

noncomputable instance (n : ℕ) : Fintype {w : List Bool // w.length=n} :=
  Fintype.ofEquiv (Fin n → Bool) (wordEquiv n)

private theorem fixed_length_finite {n : ℕ} {P : List Bool → Prop} :
    Finite { w : List Bool // w.length=n ∧ P w } :=
  Finite.of_injective
    (fun w => (⟨w.1,w.2.1⟩ : { w : List Bool // w.length=n }))
    (fun _ _ h => Subtype.ext (congrArg (fun z : { w : List Bool // w.length=n } => z.1) h))

noncomputable instance (n : ℕ) : Fintype (Excursion n) :=
  let _ := fixed_length_finite (n := 5*n) (P := excursion)
  Fintype.ofFinite _

noncomputable instance (n : ℕ) : Fintype (Primitive n) :=
  let _ := fixed_length_finite (n := 5*n) (P := primitive)
  Fintype.ofFinite _

noncomputable instance (n : ℕ) : Fintype (Bridge n) :=
  let _ := fixed_length_finite (n := n) (P := balanced)
  Fintype.ofFinite _

private def join_piece (n : ℕ) (v : Piece n) : Excursion n :=
  ⟨v.2.1.1 ++ v.2.2.1,
    by rw [List.length_append,v.2.1.2.1,v.2.2.2.1]; omega,
    primitive_append v.2.1.2.2 v.2.2.2.2⟩

noncomputable def pieceEquiv {n : ℕ} (hn : 0 < n) : Piece n ≃ Excursion n :=
  Equiv.ofBijective (join_piece n) (by
    refine ⟨?_,?_⟩
    · rintro ⟨i,u,v⟩ ⟨j,U,V⟩ h
      have hlist := congrArg Subtype.val h
      change u.1++v.1 = U.1++V.1 at hlist
      have hzero (a b : List Bool) (h : primitive a) :
          height (a++b) a.length = 0 := by
        rw [height_append,Nat.sub_self,height_zero,add_zero]
        exact h.2.1
      have hu := hzero u.1 v.1 u.2.2
      have hU := hzero U.1 V.1 U.2.2
      have lenEq : u.1.length = U.1.length := by
        rcases lt_trichotomy u.1.length U.1.length with hlt | heq | hgt
        · rw [hlist,height_append,show u.1.length-U.1.length=0 by omega,
            height_zero,add_zero] at hu
          have := U.2.2.2.2 _ u.2.2.1 hlt
          omega
        · exact heq
        · rw [← hlist,height_append,show U.1.length-u.1.length=0 by omega,
            height_zero,add_zero] at hU
          have := u.2.2.2.2 _ U.2.2.1 hgt
          omega
      have hgrade : i=j := by
        apply Fin.ext
        have huLen := u.2.1
        have hULen := U.2.1
        omega
      subst j
      have hpref := congrArg (List.take u.1.length) hlist
      rw [List.take_append_length,lenEq,List.take_append_length] at hpref
      have hsuf := congrArg (List.drop u.1.length) hlist
      rw [List.drop_left,lenEq,List.drop_left] at hsuf
      have huU : u=U := Subtype.ext hpref
      have hvV : v=V := Subtype.ext hsuf
      subst U
      subst V
      rfl
    · intro w
      obtain ⟨m,hm,hu,hv⟩ := first_return w.2.2 (by rw [w.2.1]; omega)
      have htake : (w.1.take m).length=m := List.length_take_of_le hm
      have hmul := balanced_length hu.2.1
      rw [htake] at hmul
      obtain ⟨k,hk⟩ := hmul
      have hkn : k ≤ n := by have hw := w.2.1; omega
      refine ⟨⟨⟨k,by omega⟩, ⟨_,htake.trans hk,hu⟩,⟨_,?_,hv⟩⟩,?_⟩
      · rw [List.length_drop,w.2.1]
        change 5*n-m=5*(n-k)
        rw [hk,Nat.mul_sub]
      · apply Subtype.ext
        exact List.take_append_drop _ _)

private abbrev MarkedPiece (n : ℕ) :=
  Σ w : Piece n, Fin (5*w.1.val)

noncomputable instance (n : ℕ) : Fintype (Marked n) := by
  let encode (u : Marked n) : { w : List Bool // w.length=n } × Fin n :=
    (⟨u.1.1,u.2.1⟩,⟨u.1.2,by simpa only [u.2.1] using u.2.2.2.1⟩)
  have h : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z => z.1.1) h
    · exact congrArg (fun z => z.2.val) h
  exact Fintype.ofInjective encode h

private def join_marked (n : ℕ) (v : MarkedPiece n) : Marked (5*n) :=
  ⟨((join_piece n v.1).1,v.2.val), (join_piece n v.1).2.1, (join_piece n v.1).2.2,
    (mark_primitive_append v.1.2.1.2.2 v.2.val).2
      (by rw [v.1.2.1.2.1]; exact v.2.isLt)⟩

private noncomputable def markedPieceEquiv {n : ℕ} (hn : 0<n) :
    MarkedPiece n ≃ Marked (5*n) :=
  Equiv.ofBijective (join_marked n) (by
    refine ⟨?_,?_⟩
    · rintro ⟨x,i⟩ ⟨y,j⟩ h
      have hw : (join_piece n x).1 = (join_piece n y).1 :=
        congrArg (fun u : Marked (5*n) => u.1.1) h
      have hxy : x=y := (pieceEquiv hn).injective (Subtype.ext hw)
      subst y
      have hij : i=j := Fin.ext (congrArg (fun u : Marked (5*n) => u.1.2) h)
      subst j
      rfl
    · intro u
      let w : Excursion n := ⟨u.1.1,u.2.1,u.2.2.1⟩
      obtain ⟨v,hv⟩ := (pieceEquiv hn).surjective w
      change join_piece n v = w at hv
      have hm : mark (join_piece n v).1 u.1.2 := by
        rw [hv]
        exact u.2.2.2
      have hi : u.1.2 < 5*v.1.val := by
        rw [← v.2.1.2.1]
        exact (mark_primitive_append v.2.1.2.2 u.1.2).1 hm
      refine ⟨⟨v,⟨u.1.2,hi⟩⟩,Subtype.ext ?_⟩
      exact Prod.ext (congrArg Subtype.val hv) rfl)

private def trueSet (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun f := univ.filter (fun i => f i=true)
  invFun s i := decide (i∈s)
  left_inv f := by
    funext i
    cases h : f i <;> simp [h]
  right_inv s := by
    ext i
    simp

private theorem balanced_ofFn_iff (n : ℕ) (f : Fin (5*n) → Bool) :
    balanced (List.ofFn f) ↔ east f (5*n)=3*n := by
  unfold balanced
  rw [List.length_ofFn,height_ofFn]
  have htotal := DuchonCounts.full_total f
  omega

theorem bridge_card (n : ℕ) :
    Fintype.card (Bridge (5*n)) = (5*n).choose (3*n) := by
  classical
  let B := {f : Fin (5*n) → Bool // east f (5*n)=3*n}
  let e₁ : B ≃ {f : {w : List Bool // w.length=5*n} // balanced f.1} :=
    (wordEquiv (5*n)).subtypeEquiv (fun f => (balanced_ofFn_iff n f).symm)
  let e₂ : {f : {w : List Bool // w.length=5*n} // balanced f.1} ≃ Bridge (5*n) := {
    toFun := fun w => ⟨w.1.1,w.1.2,w.2⟩
    invFun := fun w => ⟨⟨w.1,w.2.1⟩,w.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let e₃ : B ≃ (univ : Finset (Fin (5*n))).powersetCard (3*n) :=
    (trueSet (5*n)).subtypeEquiv (fun f => by
      rw [Finset.mem_powersetCard_univ]
      have he : east f (5*n) = ((trueSet (5*n)) f).card := by
        unfold east trueSet
        simp [Fin.is_lt]
      rw [he])
  rw [Fintype.card_congr (e₁.trans e₂).symm, Fintype.card_congr e₃,
    Fintype.card_coe, Finset.card_powersetCard, card_univ, Fintype.card_fin]

theorem excursion_card (n : ℕ) : Fintype.card (Excursion n) = duchon n := by
  classical
  let G := {f : Fin (5*n) → Bool // east f (5*n)=3*n ∧
             ∀ k ≤ 5*n, 3*north f k ≤ 2*east f k}
  let e₁ : G ≃ {f : {w : List Bool // w.length=5*n} // excursion f.1} :=
    (wordEquiv (5*n)).subtypeEquiv (fun f => by
      change (_ ∧ _) ↔ excursion (List.ofFn f)
      unfold excursion
      rw [List.length_ofFn,balanced_ofFn_iff]
      constructor
      · rintro ⟨he,h⟩
        refine ⟨he,fun k hk => ?_⟩
        rw [height_ofFn]
        have hh := h k hk
        omega
      · rintro ⟨he,h⟩
        refine ⟨he,fun k hk => ?_⟩
        have hh := h k hk
        rw [height_ofFn] at hh
        omega)
  let e₂ : {f : {w : List Bool // w.length=5*n} // excursion f.1} ≃ Excursion n := {
    toFun := fun w => ⟨w.1.1,w.1.2,w.2⟩
    invFun := fun w => ⟨⟨w.1,w.2.1⟩,w.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr (e₁.trans e₂).symm]
  exact Fintype.card_subtype _

noncomputable def primitiveCount (n : ℕ) : ℕ :=
  Fintype.card (Primitive n)

theorem primitiveCount_zero : primitiveCount 0 = 0 := by
  let _ : IsEmpty (Primitive 0) := ⟨fun w => by
    have h := w.2.2.1
    rw [w.2.1] at h
    omega⟩
  exact Fintype.card_eq_zero

theorem unweighted_first_return {n : ℕ} (hn : 0<n) :
    duchon n = ∑ k ∈ range (n+1), primitiveCount k * duchon (n-k) := by
  rw [← excursion_card, Fintype.card_congr (pieceEquiv hn).symm]
  simp only [Fintype.card_sigma, Fintype.card_prod, excursion_card]
  exact Fin.sum_univ_eq_sum_range (fun k => primitiveCount k * duchon (n-k)) (n+1)

theorem weighted_first_return {n : ℕ} (hn : 0<n) :
    (5*n).choose (3*n) =
      5 * ∑ k ∈ range (n+1), k * primitiveCount k * duchon (n-k) := by
  rw [← bridge_card n, Fintype.card_congr (bridge_marked_equiv (show 0<5*n by omega)).symm,
    Fintype.card_congr (markedPieceEquiv hn).symm]
  simp only [Fintype.card_sigma, Fintype.card_fin]
  change (∑ p : Piece n, 5 * p.1.val) = _
  rw [Fintype.sum_sigma]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, excursion_card,
    primitiveCount]
  change (∑ x : Fin (n+1), Fintype.card (Primitive x.val) * duchon (n-x.val) * (5*x.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => Fintype.card (Primitive k) * duchon (n-k) * (5*k)) (n+1),
    Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  ring

#print axioms weighted_first_return

end DuchonPieces
