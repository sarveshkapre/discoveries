import Variation.Probability
import Variation.Blocks

/-!
# Forcing arbitrarily large relative matches

At a future record s, the high moment norm of the relaxation up to
order Dks costs at most a constant times (Dk)^a times the rooted mean at s. On the other hand, k large
branches can earn k times that mean. The strict inequality a<1 is
what makes this comparison decisive.
-/

noncomputable section
namespace Variation
open Filter Real

theorem upper_mean {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x)
    (h : moment U p n n ≤ x^p) : pair n n U ≤ x := by
  obtain _ | q := p
  · omega
  exact (pow_le_pow_iff_left₀ (pair.nonneg fun _ _ _ _ => U_nonneg _ _) hx hp.ne').mp
    ((pair_power hn hn U_nonneg q).trans h)

private theorem enough_pieces {a C L : ℝ} (D : ℕ) (ha : a < 1) :
    ∃ k : ℕ, 0 < k ∧ L*(C*((D*k:ℕ):ℝ)^a) < k := by
  have w := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨k,p,h⟩ := exists_lt_of_tendsto_atTop w 1 (L*C*(D:ℝ)^a)
  refine ⟨k,p,?_⟩
  change _ < (k:ℝ)^(1-a) at h
  rw [rpow_sub (by positivity), rpow_one, lt_div_iff₀ (by positivity)] at h
  rw [Nat.cast_mul,mul_rpow (by positivity) (by positivity)]
  linarith only [h]

/-- For a fixed expansion window D, the same threshold and probability
work at every good starting size. -/
theorem amplify {a C L : ℝ} {p D : ℕ} (ha : a < 1) (hc : 0 < C)
    (hp : 2 ≤ p) (hl : 0 < L) (hD : 0 < D) :
    ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s, Good a C p s → ∀ n, 2*k*s < n → n ≤ D*k*s →
        δ ≤ chance n (fun t u => L * pair n n U < R t u) := by
  obtain ⟨k,hk,win⟩ := enough_pieces (L := L) (C := C) D ha
  let K := D*k
  let M := C*(K:ℝ)^a
  let c := (1/((K:ℝ)*K))^k * ((k:ℝ)-L*M)
  have pk : 0 < K := Nat.mul_pos hD hk
  have pm : 0 < M := by unfold M; positivity
  have pc : 0 < c := mul_pos (by positivity) (sub_pos.mpr win)
  obtain ⟨δ,pd,d⟩ := positive_chance pc pm hp
  refine ⟨k,hk,δ,pd,fun s z n low high => ?_⟩
  have rs := zero_lt_one.trans_le (r_one z.1 z.1)
  have pn : 0 < n := by omega
  have h := z.2 K pk n pn high
  have w := many z.1 pk k low low high high (L * pair n n U)
  have top := upper_mean pn (by omega : 0 < p) (mul_pos pm rs).le h
  apply d (mul_nonneg hl.le (pair.nonneg fun _ _ _ _ => U_nonneg _ _)) rs _ h
  unfold c
  rw [mul_assoc]
  refine le_trans ?_ w
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_max_of_le_right (by linarith only [mul_le_mul_of_nonneg_left top hl.le])

/-- A simultaneous assertion throughout each selected size interval. -/
def OnBlock (H B : ℕ) (P : ℕ → Prop) (i : ℕ) : Prop :=
  ∀ n : ℕ, block H B i ≤ n → n < B*block H B i → P n

theorem large_blocks {L ε : ℝ} (hl : 0 < L) (he : 0 < ε) :
    ∃ (H B : ℕ) (δ : ℝ), 0 < H ∧ 2 ≤ B ∧ 0 < δ ∧
      Covers ε (OnBlock H B (fun n =>
        δ ≤ chance n (fun t u => L * pair n n U < R t u))) := by
  obtain ⟨a,l,u⟩ := exists_between γ_lt_one
  obtain ⟨C,p,N,hc,hp,hn,rules⟩ := good_records l u
  obtain ⟨B,q,h⟩ := many_peaks he l
  have pb : 0 < B := by omega
  have pn : 0 < N := by omega
  obtain ⟨k,hk,δ,v,d⟩ := amplify u hc hp hl (by positivity : 0 < 3*B*B)
  let H := 3*B*k*N
  refine ⟨H,B,δ,by unfold H; positivity,q,v,(h N hn).mono ?_⟩
  intro i hi n small big
  obtain ⟨s,x,y,z⟩ := hi
  have low := (block_ge q N i).trans x
  have pos := pn.trans_le low
  apply d s (rules s low z) n
  · refine lt_of_lt_of_le ?_ small
    calc
      2*k*s < 3*k*s := Nat.mul_lt_mul_of_pos_right (by omega) pos
      _ ≤ 3*k*(B*block N B i) := Nat.mul_le_mul_left _ y.le
      _ = block H B i := by unfold H block; ring
  refine big.le.trans ?_
  calc
    _ = 3*B*B*k*block N B i := by unfold H block; ring
    _ ≤ _ := Nat.mul_le_mul_left _ x

theorem large_match {L : ℝ} (hl : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n : ℕ in atTop,
      δ ≤ chance n (fun t u => L * pair n n U < R t u) := by
  obtain ⟨H,B,δ,p,q,h,w⟩ := large_blocks hl (by norm_num : (0:ℝ) < 1/2)
  have t := tendsto_pow_atTop_atTop_of_one_lt (show 1 < B from q)
  refine ⟨δ,h,frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨j,a⟩ := eventually_atTop.mp (t.eventually (eventually_ge_atTop N))
  obtain ⟨i,u,v⟩ := frequently_atTop.mp (w.often (by norm_num)) j
  have b := p.trans_le (block_ge q H i)
  refine ⟨block H B i,(a i u).trans (Nat.le_mul_of_pos_right _ p),v _ le_rfl ?_⟩
  exact lt_mul_of_one_lt_left b q

end Variation
