import QuintParameters

/-! The prescribed initial run, the distant mark, and the first large gap. -/
namespace SignedGreedy.Quint
variable {r n : ℕ} {m : ℤ} {a : ℕ → ℤ}


theorem short (g : Greedy (rule m) a) {k : ℕ} (l : k < 3) : a (k+1)=a k+1 := by
  have gt := g.step k
  apply le_antisymm _ (by omega)
  exact g.least _ _ (by omega) ⟨fun i hi => by change i+4 ≤ k at hi;omega,
    fun h => by change 4 ≤ k+1 at h;omega⟩

theorem from_one (g : Greedy (rule (coef r)) a) : (startPlan.val r).Entry a 0 0 empty := by
  have p := short g (k:=0) (by decide)
  have q := short g (k:=1) (by decide)
  have r' := short g (k:=2) (by decide)
  norm_num at p q r'
  have h := g.start
  refine ⟨⟨by omega,by norm_num;omega,by norm_num;omega,by norm_num;omega,?_⟩,?_,?_⟩
  · simp [empty]
  · intro z hz _
    change False ↔ z=(Q.const (-1)).val r
    rw [Q.fixed]
    exact iff_of_false id (by omega)
  · intro z hz _
    exact negative g (by omega)


theorem value_initial (r : ℕ) :
    (startPlan.val r).m=coef r ∧ (startPlan.val r).last=firstEnd r ∧
    (startPlan.val r).hole=firstHole r := by
  change (Q.mk 134442 279936 0).val r=coef r ∧
    (Q.mk 2151072 4478976 0).val r=firstEnd r ∧
    (Q.mk 1387203 2888316 0).val r=firstHole r
  simp [Q.val,coef,firstEnd,firstHole]

theorem start_rest (r : ℕ) (z : ℤ) :
    (startPlan.val r).rest 0 empty z ↔ band (early r) (firstMark r) (firstEnd r) z := by
  change (False ∨ z-0 ∈ (([⟨2151074,4478976,0⟩,⟨2151077,4478976,0⟩,⟨2510991983,10455508512,10883911680⟩,
    ⟨2732173124,11375844948,11841292800⟩,⟨3011926595,12543978816,13060694016⟩,
    ⟨3013808783,12547897920,13060694016⟩,⟨9122248904,37986220080,39544879104⟩,
    ⟨10642732642,44317483560,46135692288⟩] : List Q).map (fun p => p.val r))) ↔ _
  simp only [band,early,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false,false_or,Q.val,quad,firstMark,firstEnd]
  ring_nf
  omega

theorem base (g : Greedy (rule (coef r)) a) :
    ∃ n, Launch r a n (initialX r) (initialG r) ∧ (n:ℤ)+4=initialC r := by
  obtain ⟨mval,e,h⟩ := value_initial r
  have g' : Greedy (rule (startPlan.val r).m) a := by rwa [mval]
  have ok := Plan.sound start_verified r
  obtain ⟨k,lo,w,c⟩ := Table.realize g' ok (from_one g)
  have count := Table.count g' ok (from_one g) (length_initial r) lo w.h3
  rw [mval,e,zero_add] at w
  rw [e,h,zero_add,zero_add] at c
  have p : Pair (coef r) a k (early r) (firstMark r) (firstEnd r) :=
    w.replace (fun z _ => start_rest r z)
  obtain ⟨lt,ph,eq,x,ratio,low,hi,miss⟩ := initial_facts r
  have hh := sizeG r
  obtain ⟨j,steps,t,b⟩ := traverse g (by have := size r; omega) (divides r)
    p (early_good r) c lt ph eq (by omega)
  rw [x] at b
  refine ⟨_,⟨b,le_rfl,ratio,?_⟩,?_⟩
  · rw [t _ low.le (by omega)]
    omega
  · unfold initialC quad
    unfold firstEnd firstMark quad at steps
    omega

end SignedGreedy.Quint
