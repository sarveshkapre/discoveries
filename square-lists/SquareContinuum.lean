module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Sequences
public import SquareFive
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A criterion for arbitrarily many real squares

A square is specified by its side and its lower-left corner. The sides
are positive and nonincreasing. There is no bound on the list length.
We pass to finer grids, round down and use compactness of the corner box.
-/

namespace SquareLists
namespace ContinuousPacking
noncomputable section
open Filter Topology Finset

variable {l : ℕ}

abbrev Corners (l : ℕ) := Fin l → ℝ × ℝ

def placed (s : Fin l → ℝ) (p : Corners l) : Prop :=
  (∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2 ∧ (p i).1+s i ≤ 1 ∧ (p i).2+s i ≤ 1) ∧
  ∀ ⦃i j⦄, i < j →
    (p i).1+s i ≤ (p j).1 ∨ (p j).1+s j ≤ (p i).1 ∨
    (p i).2+s i ≤ (p j).2 ∨ (p j).2+s j ≤ (p i).2

def fitsUnit (s : Fin l → ℝ) := ∃ p : Corners l, placed s p

def test (xs : List ℝ) : Prop :=
  (∀ a x ys, xs = a :: x :: ys → a+x ≤ 1) ∧
  (∀ a x b y c zs, xs = a :: x :: b :: y :: c :: zs → b+y+c ≤ 1)

private lemma closed_placement :
    IsClosed {v : (Fin l → ℝ) × Corners l | placed v.1 v.2} := by
  simp only [placed, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro i
    repeat' first | apply IsClosed.inter | (apply isClosed_le <;> fun_prop)
  · apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro _
    repeat' first | apply IsClosed.union | (apply isClosed_le <;> fun_prop)

private lemma limits {s : Fin l → ℝ} {g : ℕ → Fin l → ℝ}
    (ht : Tendsto g atTop (𝓝 s))
    (h : ∀ᶠ m in atTop, (∀ i, 0 ≤ g m i) ∧ fitsUnit (g m)) :
    fitsUnit s := by
  obtain ⟨M,hM⟩ := h.exists_forall_of_atTop
  choose p hp using
    (show ∀ m : ℕ, ∃ p, placed (g (m+M)) p from fun m =>
      (hM _ (Nat.le_add_left M m)).2)
  let S := {p : Corners l | ∀ i, p i ∈ (Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1)}
  have hS : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc.prod isCompact_Icc
  have hs : ∀ m, p m ∈ S := by
    intro m i
    obtain ⟨hx,hy,hu,hv⟩ := (hp m).1 i
    have hh := (hM _ (Nat.le_add_left M m)).1 i
    exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩
  obtain ⟨q,_,φ,hφ,hq⟩ := hS.tendsto_subseq hs
  have hv : Tendsto (fun m => φ m + M) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ M) hφ.tendsto_atTop
  refine ⟨q,?_⟩
  exact closed_placement.mem_of_tendsto ((ht.comp hv).prodMk_nhds hq)
    (Eventually.of_forall fun m => hp (φ m))

def down (m : ℕ) (x : ℝ) : ℕ := ⌊m*x⌋₊

lemma lower {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : (down m x:ℝ) ≤ m*x :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hx)

lemma converge {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m : ℕ => (down m x:ℝ)/m) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (1/ε))]
    with m hm he
  have hp : (0:ℝ) < m := by positivity
  have hs : (m:ℝ)*x < down m x + 1 := Nat.lt_floor_add_one _
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
    nlinarith [(div_lt_iff₀ hε).mp he]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
    nlinarith [lower hx m]

lemma test_down {xs : List ℝ} (hp : ∀ x ∈ xs, 0 ≤ x) :
    test xs ↔ ∀ᶠ m in atTop, shortPair (m+1) (xs.map (down m)) ∧
      shortFive (m+1) (xs.map (down m)) := by
  constructor
  · intro ht
    apply Eventually.of_forall
    intro m
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
    constructor
    · intro a x ys he
      obtain ⟨p,ts,rfl,rfl,he₁⟩ := List.map_eq_cons_iff.mp he
      obtain ⟨q,us,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp he₁
      have hs := ht.1 p q us rfl
      have h : (down m p:ℝ) + down m q ≤ m := by
        nlinarith only [lower (hp p (by simp)) m, lower (hp q (by simp)) m,
          mul_le_mul_of_nonneg_left hs hm]
      exact Nat.lt_succ_of_le (by exact_mod_cast h)
    · intro a x b y c zs he
      obtain ⟨p,ts,rfl,rfl,he₁⟩ := List.map_eq_cons_iff.mp he
      obtain ⟨q,us,rfl,rfl,he₂⟩ := List.map_eq_cons_iff.mp he₁
      obtain ⟨r,vs,rfl,rfl,he₃⟩ := List.map_eq_cons_iff.mp he₂
      obtain ⟨s,ws,rfl,rfl,he₄⟩ := List.map_eq_cons_iff.mp he₃
      obtain ⟨t,xs,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp he₄
      have hs := ht.2 p q r s t xs rfl
      have h : (down m r:ℝ) + down m s + down m t ≤ m := by
        nlinarith only [lower (hp r (by simp)) m,lower (hp s (by simp)) m,
          lower (hp t (by simp)) m,mul_le_mul_of_nonneg_left hs hm]
      exact Nat.lt_succ_of_le (by exact_mod_cast h)
  intro ht
  constructor
  · rintro a x ys rfl
    apply le_of_tendsto ((converge (hp a (by simp))).add (converge (hp x (by simp))))
    filter_upwards [ht,eventually_gt_atTop 0] with m hm hmp
    have ht := hm.1 (down m a) (down m x) (ys.map (down m)) rfl
    rw [← add_div,div_le_iff₀ (by positivity : (0:ℝ)<m),one_mul]
    exact_mod_cast Nat.le_of_lt_succ ht
  · rintro a x b y c zs rfl
    apply le_of_tendsto (((converge (hp b (by simp))).add
      (converge (hp y (by simp)))).add (converge (hp c (by simp))))
    filter_upwards [ht,eventually_gt_atTop 0] with m hm hmp
    have ht := hm.2 (down m a) (down m x) (down m b) (down m y) (down m c)
      (zs.map (down m)) rfl
    rw [← add_div,← add_div,div_le_iff₀ (by positivity : (0:ℝ)<m),one_mul]
    exact_mod_cast Nat.le_of_lt_succ ht

private lemma plus_down {x y z : ℝ} (m : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ z) :
    down m x + down m y ≤ down m z := by
  apply (Nat.le_floor_iff (show (0:ℝ) ≤ m*z from mul_nonneg (Nat.cast_nonneg _) (by linarith))).mpr
  rw [Nat.cast_add]
  linarith only [lower hx m,lower hy m,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma pack_down {s : Fin l → ℝ} (hs : ∀ i, 0 ≤ s i) (h : fitsUnit s) (m : ℕ) :
    fits m m ((List.ofFn s).map (down m)) := by
  obtain ⟨p,hi,hp⟩ := h
  let t : Fin l → Tile := fun i => ⟨down m (s i),down m (p i).1,down m (p i).2⟩
  have he : down m 1 = m := by simp [down]
  refine ⟨List.ofFn t,?_,?_,?_⟩
  · rw [List.map_ofFn,List.map_ofFn]; rfl
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    obtain ⟨hx,hy,hx',hy'⟩ := hi i
    exact ⟨(plus_down m hx (hs i) hx').trans_eq he,(plus_down m hy (hs i) hy').trans_eq he⟩
  · rw [List.pairwise_ofFn]
    intro i j hij
    rcases hp hij with h'|h'|h'|h'
    · exact .inl (plus_down m (hi i).1 (hs i) h')
    · exact .inr (.inl (plus_down m (hi j).1 (hs j) h'))
    · exact .inr (.inr (.inl (plus_down m (hi i).2.1 (hs i) h')))
    · exact .inr (.inr (.inr (plus_down m (hi j).2.1 (hs j) h')))

private lemma on_grid {m : ℕ} (hm : 0 < m) {d : Fin l → ℕ}
    (h : fits m m (List.ofFn d)) : fitsUnit (fun i => (d i:ℝ)/m) := by
  obtain ⟨ts,he,hi,hp⟩ := h
  have ht : ts.length = l := by simpa using congrArg List.length he
  obtain ⟨t,rfl⟩ : ∃ t : Fin l → Tile, List.ofFn t = ts :=
    ⟨_,(List.ofFn_congr ht ts.get).symm.trans (List.ofFn_get ts)⟩
  rw [List.map_ofFn] at he
  have hh : ∀ i, (t i).side = d i := fun i => congrFun (List.ofFn_injective he) i
  rw [List.pairwise_ofFn] at hp
  have mp : (0:ℝ) < m := by positivity
  refine ⟨fun i => ((t i).x/(m:ℝ), (t i).y/(m:ℝ)),?_,?_⟩
  · intro i
    have h₁ := hi (t i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    dsimp only
    refine ⟨by positivity,by positivity,?_,?_⟩
    · rw [← hh i,← add_div,div_le_iff₀ mp,one_mul]
      exact_mod_cast h₁.1
    · rw [← hh i,← add_div,div_le_iff₀ mp,one_mul]
      exact_mod_cast h₁.2
  intro i j hij
  simp only [← hh, ← add_div,div_le_div_iff_of_pos_right mp]
  have hs := hp hij
  unfold separate at hs
  exact_mod_cast hs

lemma recover {s : Fin l → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : ∀ᶠ m in atTop, fits m m ((List.ofFn s).map (down m))) : fitsUnit s := by
  let g := fun m (i : Fin l) => (down m (s i):ℝ)/m
  apply limits (g:=g) (tendsto_pi_nhds.mpr fun i => converge (hs i))
  filter_upwards [h,eventually_gt_atTop 0] with m h₁ h₂
  rw [List.map_ofFn] at h₁
  exact ⟨fun i => by unfold g; positivity,on_grid h₂ h₁⟩

private lemma scaled_sum (s : Fin l → ℝ) (hp : ∀ i, 0 ≤ s i) (m : ℕ) :
    (deficit ((List.ofFn s).map (down m)) : ℝ) ≤ (m:ℝ)^2 * ∑ i, (s i)^2 := by
  induction l with
  | zero => simp [deficit]
  | succ l ih =>
    have hz := ih (fun i => s i.succ) (fun i => hp i.succ)
    rw [List.ofFn_succ,List.map_cons,deficit,Fin.sum_univ_succ, mul_add,
      Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_pow,Int.cast_natCast]
    have hd := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ) ≤ down m (s 0)) (lower (hp 0) m) 2
    rw [mul_pow] at hd
    linarith

private lemma under_band (s : Fin l → ℝ) (hp : ∀ i, 0 ≤ s i)
    (ha : 25 * (∑ i, s i^2) ≤ 14) {m : ℕ} (hm : 239 ≤ m) :
    broad (m+1) (deficit ((List.ofFn s).map (down m))) := by
  refine ⟨by omega,?_⟩
  have h₁ := scaled_sum s hp m
  have h₂ := mul_le_mul_of_nonneg_left ha (sq_nonneg (m:ℝ))
  have h₃ : (239:ℝ) ≤ m := by exact_mod_cast hm
  have he : 75*((deficit ((List.ofFn s).map (down m)):ℝ)+6)+50*(m+1:ℕ) <
      42*((m+1:ℕ):ℝ)^2 := by
    push_cast
    linarith only [h₁,h₂,h₃]
  exact_mod_cast he

/-- For any finite number of positive, sorted real sides of total area
at most 14/25, the pair and the three following sides decide the packing.
A test on a missing prefix is vacuous. -/
theorem criterion {s : Fin l → ℝ} (hs : Antitone s)
    (hp : ∀ i, 0 < s i) (ha : 25*(∑ i, s i^2) ≤ 14) :
    fitsUnit s ↔ test (List.ofFn s) := by
  have h₀ : ∀ i, 0 ≤ s i := fun i => (hp i).le
  have hu : ∀ x ∈ List.ofFn s, 0 ≤ x := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h₀ i
  have hsmall : ∀ᶠ m in atTop, ∀ x ∈ (List.ofFn s).map (down m), 2 ≤ x := by
    have hl : ∀ᶠ m in atTop, ∀ i, 2 ≤ down m (s i) := by
      rw [Filter.eventually_all]
      intro i
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop (2 / s i))] with m hm
      exact (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) (h₀ i))).mpr
        (by simpa using (div_le_iff₀ (hp i)).mp hm)
    filter_upwards [hl] with m hm x hx
    rw [List.map_ofFn,List.mem_ofFn] at hx
    obtain ⟨i,rfl⟩ := hx
    exact hm i
  have hord (m : ℕ) : ((List.ofFn s).map (down m)).Pairwise (· ≥ ·) := by
    rw [List.map_ofFn,List.pairwise_ofFn]
    intro i j hij
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (hs hij.le) (Nat.cast_nonneg m))
  rw [test_down hu]
  constructor
  · intro h
    filter_upwards [hsmall,eventually_ge_atTop 239] with m hm hm'
    apply (five_test (hord m) hm (under_band s h₀ ha hm')).mp
    simpa using pack_down h₀ h m
  · intro h
    apply recover h₀
    filter_upwards [h,hsmall,eventually_ge_atTop 239] with m h hm hm'
    simpa using (five_test (hord m) hm (under_band s h₀ ha hm')).mpr h

end
end ContinuousPacking
end SquareLists
