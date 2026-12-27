import Variation.Rooted

/-!
# Growing a branch in a larger population

With n vertices globally, each local vertex gets probability 1/n.
The remaining probability leaves this tree unchanged. If the tree
has n vertices, this is exactly ordinary uniform attachment.

The same global clock works on the two pieces of a cut. Hence a
superadditive score stays superadditive under this operation.
-/

noncomputable section
namespace Variation.Tree

variable {t x a : Tree}

/-- A vertex outside the cut branch is either the root or inside
one of the other branches. Here we defer the root choice. -/
private theorem Cut.local_sum (p : Cut t x a) (f g h : Tree → ℝ)
    (split : ∀ z ∈ t.inside, ∀ v w, Cut z v w → g v + h w ≤ f z) :
    total x.grow (fun v => g v + h a) + total a.inside (fun w => g x + h w) ≤
      total t.inside f := by
  induction t generalizing a f h with
  | tip => simp [Cut,cuts] at p
  | put d e _ ih =>
    rw [inside_put, total.append, total.map, total.map]
    rw [inside_put] at split
    have first (v) (hv : v ∈ d.grow) :=
      split (put v e) (List.mem_append_left _ (List.mem_map_of_mem hv))
    have rest (w) (hw : w ∈ e.inside) :=
      split (put d w) (List.mem_append_right _ (List.mem_map_of_mem hw))
    rcases cut_put.mp p with ⟨rfl,rfl⟩ | ⟨u,k,rfl⟩
    · exact add_le_add (total.mono fun v hv => first _ hv _ _ (front _ _))
        (total.mono fun w hw => rest _ hw _ _ (front _ _))
    rw [inside_put, total.append, total.map, total.map]
    have s := ih k (fun z => f (put d z)) (fun w => h (put d w))
      (fun z hz v w q => rest z hz v _ (q.behind _))
    rw [add_left_comm]
    exact add_le_add (total.mono fun v hv => first _ hv _ _ (k.behind _)) s

theorem Cut.grow_sum (p : Cut t x a) (f g h : Tree → ℝ)
    (split : ∀ z ∈ t.grow, ∀ v w, Cut z v w → g v + h w ≤ f z) :
    total x.grow g + x.order * h a + (a.order * g x + total a.grow h) ≤ total t.grow f := by
  have i := p.local_sum f g h fun z hz => split z (List.mem_cons_of_mem _ hz)
  have j := split _ List.mem_cons_self _ _ (p.behind tip)
  rw [total.add, total.const, grow_len, total.add, total.const] at i
  rw [show total a.grow h = h (put tip a) + total a.inside h from rfl,
    show total t.grow f = f (put tip t) + total t.inside f from rfl, ← a.inside_len, Nat.cast_add,
    Nat.cast_one]
  linarith

def step (n : ℕ) (f : Tree → ℝ) (t : Tree) :=
  (total t.grow f + ((n:ℝ)-t.order)*f t) / n

theorem step_mono {n : ℕ} (ht : t.order ≤ n) {f g : Tree → ℝ}
    (h : ∀ z : Tree, z.order ≤ n+1 → f z ≤ g z) : step n f t ≤ step n g t := by
  have w : (t.order:ℝ) ≤ n := by exact_mod_cast ht
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (total.mono fun z hz => h z (by rw [grow_order hz]; omega))
    (mul_le_mul_of_nonneg_left (h t (by omega)) (sub_nonneg.mpr w))

theorem step_const {n : ℕ} (hn : 0 < n) (c : ℝ) (t : Tree) : step n (fun _ => c) t = c := by
  rw [step,total.const,grow_len,div_eq_iff (by positivity : (n:ℝ) ≠ 0)]
  ring

theorem Cut.step_sum {n : ℕ} (p : Cut t x a) (ht : t.order ≤ n) (f g h : Tree → ℝ)
    (split : ∀ z : Tree, z.order ≤ n+1 → ∀ v w, Cut z v w → g v + h w ≤ f z) :
    step n g x + step n h a ≤ step n f t := by
  have i := p.grow_sum f g h fun z hz => split z (by rw [grow_order hz]; omega)
  have j := split t (by omega) x a p
  have w : (t.order:ℝ) ≤ n := by exact_mod_cast ht
  have e : (x.order:ℝ) + a.order = t.order := by exact_mod_cast p.split
  have k := mul_le_mul_of_nonneg_left j (sub_nonneg.mpr w)
  simp only [step, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← e] at k ⊢
  linarith

theorem mean_step {n : ℕ} (hn : 0 < n) (f : Tree → ℝ) :
    mean n (step n f) = mean (n+1) f := by
  rw [mean.step hn]
  exact mean.cong fun t ht => by simp [step, ht]

end Variation.Tree
