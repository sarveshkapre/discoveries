import QuintStart

/-! Only one mark in the reset can reach behind the first large gap.
The launch condition records a missing point for exactly that mark. -/
namespace SignedGreedy.Quint
variable {r n : ℕ} {X G : ℤ} {a : ℕ → ℤ}

theorem value_reset (r : ℕ) :
    (restartPlan.val r).m=coef r ∧ (restartPlan.val r).last=resetEnd r ∧
    (restartPlan.val r).hole=resetHole r ∧ (restartPlan.val r).extra=2*coef r+2 ∧
    (restartPlan.val r).floor=1-initialG r ∧ (restartPlan.val r).exception=ex r := by
  change (Q.mk 134442 279936 0).val r=coef r ∧
    (Q.mk 806654 1679616 0).val r=resetEnd r ∧
    (Q.mk 291290 606528 0).val r=resetHole r ∧
    (Q.mk 268886 559872 0).val r=2*coef r+2 ∧
    (Q.mk (-1773512762) (-7385672562) (-7689282048)).val r=1-initialG r ∧
    (Q.mk (-3010649401) (-12541319424) (-13060694016)).val r=ex r
  simp only [Q.val,coef,resetEnd,resetHole,initialG,ex,quad]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem Launch.enter (w : Launch r a n X G) (g : Greedy (rule (coef r)) a) :
    (restartPlan.val r).Entry a (n+3) X (seed (coef r) X G) := by
  obtain ⟨m,l,_,e,f,v⟩ := value_reset r
  have big := w.big
  refine ⟨?_,?_,?_⟩
  · rw [m]
    exact seed_frame w.jump g (size r) (le_trans (sizeG r) big) w.ratio
  · intro z _ hz
    rw [l] at hz
    rw [e]
    unfold seed
    have cf := carry_facts big X
    omega
  · intro z hz low
    rw [f,v] at low
    rcases low with h|h
    · have u := w.jump
      unfold Jump at u
      exact u.hole g (by omega) (by omega)
    · rw [h]
      exact w.spare

theorem reset_rest (r : ℕ) (X G z : ℤ) (hz : X+resetEnd r<z) :
    (restartPlan.val r).rest X (seed (coef r) X G) z ↔
    band (fun y => y=X+extra r) (carry (coef r) X G) (X+resetEnd r) z := by
  change (seed (coef r) X G z ∨ z-X ∈ (([⟨806656,1679616,0⟩,⟨806659,1679616,0⟩,
    ⟨3011254336,12542579136,13060694016⟩] : List Q).map (fun p => p.val r))) ↔ _
  simp only [band,seed,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false,Q.val,extra,quad,resetEnd,coef,carry]
  unfold resetEnd at hz
  ring_nf
  omega

theorem Launch.reset (w : Launch r a n X G) (g : Greedy (rule (coef r)) a) :
    ∃ k : ℕ, (k:ℤ)=n+500416+1041984*r ∧
      Pair (coef r) a k (fun y => y=X+extra r) (carry (coef r) X G) (X+resetEnd r) ∧
      Column a (X+resetHole r) (X+resetEnd r) := by
  obtain ⟨m,l,h,_⟩ := value_reset r
  have g' : Greedy (rule (restartPlan.val r).m) a := by rwa [m]
  have ok := Plan.sound restart_verified r
  obtain ⟨k,lo,u,c⟩ := Table.realize g' ok (w.enter g)
  have rank := Table.count g' ok (w.enter g) (length_reset r) lo u.h3
  rw [m,l] at u
  rw [h,l] at c
  exact ⟨k,by omega,u.replace (reset_rest r X G),c⟩

theorem Launch.good (w : Launch r a n X G) :
    Good (fun y => y=X+extra r) (carry (coef r) X G) := by
  rintro _ rfl
  have h := carry_facts w.big X
  exact ⟨h.2.1,h.2.2.1⟩

theorem Launch.advance (w : Launch r a n X G) (g : Greedy (rule (coef r)) a) :
    ∃ u : ℕ, (u:ℤ)=n+4*nextG r G+more r ∧ Launch r a u (nextX r X G) (nextG r G) := by
  obtain ⟨k,ki,p,c⟩ := w.reset g
  have big := w.big
  have := sizeG r
  obtain ⟨ratio,bound,spare⟩ := advances big
  obtain ⟨b,e,_,ph,eq,x⟩ := carry_facts big X
  obtain ⟨j,h,_,v⟩ := traverse g (by have := size r;omega) (divides r)
    p w.good c (by omega) ph eq (by omega)
  rw [x] at v
  refine ⟨_,?_,v,by omega,?_,?_⟩
  · unfold more
    unfold resetEnd at h
    unfold coef resetHole at eq
    unfold coef at h
    omega
  · have := w.ratio
    unfold nextX;omega
  · unfold Jump at v
    have neg : ex r<0 := by unfold ex quad;have := sq_nonneg (r:ℤ);omega
    exact v.hole g (by omega) (by omega)

end SignedGreedy.Quint
