import Family

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 700000

/-- Arbitrarily fine finite rules. The same approximating sequence works
for every choice of integer weights asymptotic to k times the scale. -/
def Fit (n k v : ℝ) : Prop :=
  ∃ (q : ℝ → ℕ) (f : ℝ → Rule), (∀ s, Family (q s) (f s)) ∧
    Tendsto (fun s => (q s:ℝ)/s) atTop (𝓝 n) ∧
    ∀ K : ℝ → ℤ, Tendsto (fun s => (K s:ℝ)/s) atTop (𝓝 k) →
      Tendsto (fun s => value (q s) (f s) (K s)/s^4) atTop (𝓝 v)

variable {n k v m t b : ℝ}

lemma Fit.empty (k : ℝ) : Fit 0 k 0 := by
  refine ⟨fun _ => 0,fun _ _ _ _ => false,fun _ => .nil _,?_,?_⟩
  · simp
  intro K _
  simp [value,total]

lemma Fit.scale (g : Fit n k v) (hb : 0 < b) : Fit (b*n) (b*k) (b^4*v) := by
  obtain ⟨q,f,hf,hq,hs⟩ := g
  have A : Tendsto (fun s : ℝ => b*s) atTop atTop :=
    tendsto_id.const_mul_atTop hb
  have B : Tendsto (fun s : ℝ => s/b) atTop atTop :=
    tendsto_id.atTop_div_const hb
  refine ⟨fun s => q (b*s),fun s => f (b*s),fun _ => hf _,?_,?_⟩
  · apply ((hq.comp A).const_mul b).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
    simp only [Function.comp_apply]
    field_simp
  intro K hk
  have e := hs (fun s => K (s/b)) (by
    have h := (hk.comp B).div_const b
    rw [mul_div_cancel_left₀ _ hb.ne'] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s p
    simp only [Function.comp_apply]
    field_simp)
  apply ((e.comp A).const_mul (b^4)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s p
  simp only [Function.comp_apply,mul_div_cancel_left₀ _ hb.ne']
  field_simp

lemma literal_peel (l q h : ℕ) (f : Rule) (j : ℤ) (s : ℝ) (p : 0 < s) :
    let y : ℝ := ↑l+↑q
    let x : ℤ := 2*((l:ℤ)+q)-j
    value (l+q+h) (layer l q (flip f)) j / s^4 =
      base ((y+h)/s) ((j:ℝ)/s) (y/s) - 2*((x:ℝ)/s)*((q:ℝ)/s)^3 -
        2*((x:ℝ)/s)*((l:ℝ)/s)*(s⁻¹)^2 + value q f x / s^4 := by
  dsimp
  rw [peel]
  rw [reflect,show 2*(q:ℤ)-(j-2*l) = 2*((l:ℤ)+q)-j by ring]
  unfold base
  push_cast
  field_simp
  ring

lemma Fit.add (ht : m ≤ t) (hn : t ≤ n)
    (g : Fit m (2*t-k) v) :
    Fit n k (base n k t - 2*(2*t-k)*m^3 + v) := by
  obtain ⟨q,f,hf,hq,hs⟩ := g
  let l (s : ℝ) := ⌈(t-m)*s⌉₊
  let h (s : ℝ) := ⌈(n-t)*s⌉₊
  let w (s : ℝ) := l s + q s
  have L : Tendsto (fun s => (l s:ℝ)/s) atTop (𝓝 (t-m)) :=
    tendsto_nat_ceil_mul_div_atTop (sub_nonneg.mpr ht)
  have H : Tendsto (fun s => (h s:ℝ)/s) atTop (𝓝 (n-t)) :=
    tendsto_nat_ceil_mul_div_atTop (sub_nonneg.mpr hn)
  have T : Tendsto (fun s => ((l s:ℝ)+q s)/s) atTop (𝓝 t) := by
    simpa only [add_div,sub_add_cancel] using L.add hq
  have N : Tendsto (fun s => ((l s:ℝ)+q s+h s)/s) atTop (𝓝 n) := by
    simpa only [add_div,add_sub_cancel] using T.add H
  refine ⟨fun s => w s+h s, fun s => layer (l s) (q s) (flip (f s)),
    fun s => .next _ _ (.rev (hf s)),by simpa only [w,Nat.cast_add] using N,?_⟩
  intro K hk
  let X : ℝ → ℤ := fun s => 2*((l s:ℤ)+q s)-K s
  have E : Tendsto (fun s => (X s:ℝ)/s) atTop (𝓝 (2*t-k)) := by
    simpa only [X,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast,
      Int.cast_ofNat,sub_div,mul_div_assoc] using (T.const_mul 2).sub hk
  have J : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have F : Tendsto (fun s => base (((l s:ℝ)+q s+h s)/s) ((K s:ℝ)/s) (((l s:ℝ)+q s)/s))
      atTop (𝓝 (base n k t)) := by
    have hc : Continuous (fun y : ℝ × ℝ × ℝ => base y.1 y.2.1 y.2.2) := by
      unfold base; fun_prop
    have tg := (hc.tendsto (n,k,t)).comp (N.prodMk_nhds (hk.prodMk_nhds T))
    simpa only [Function.comp_def] using tg
  have goal := ((F.sub ((E.const_mul 2).mul (hq.pow 3))).sub
    (((E.const_mul 2).mul L).mul (J.pow 2))).add (hs X E)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at goal
  apply goal.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s p
  exact (literal_peel (l s) (q s) (h s) (f s) (K s) s p).symm

lemma Fit.start (k : ℝ) : Fit 1 k 0 := by
  simpa [base] using Fit.add (k:=k) (le_refl 0) zero_le_one (Fit.empty _)

end
end NestedCut.Unequal.Sharp
