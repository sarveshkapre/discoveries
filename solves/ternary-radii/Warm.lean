import Rates

/-! Reset the quadratic potential after reducing the degree to 1,260.
The first 400 rows are still exact at the reset. -/
namespace Ternary.Quad.Warm
open Finset Ternary.Small
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {d D : ℕ} {b B h H : ℚ}

def T (u : Rows J) (x : Slot × Color) : Point J :=
  (3 * Small.price x.1)⁻¹ • test (query u (index x.1) x.2)

lemma tr (u : Rows J) : TraceBound (front u 400) (T u) (1345/90000) := by
  intro p d hp hd
  let U (x : Slot × Color) := (3 * Small.price x.1)⁻¹ • projected p (query u (index x.1) x.2)
  refine ⟨U,?_,?_⟩
  · unfold energy
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i : Slot, (Small.price i)⁻¹^2 * d / 9 := by
        apply sum_le_sum
        intro i _
        simp only [U,scale_norm,← mul_sum]
        have g := mul_le_mul_of_nonneg_left (row_energy u hp hd (index i))
          (sq_nonneg ((3 * Small.price i)⁻¹))
        refine g.trans (le_of_eq ?_)
        rw [mul_inv]
        ring
      _ ≤ _ := by
        simp only [div_eq_mul_inv,←sum_mul]
        linarith [mul_le_mul_of_nonneg_right Small.charge (Nat.cast_nonneg (α := ℚ) d)]
  · intro v hv hm _
    simp only [load,T,U,scale_stat,stat_on_live hv hm]

structure Hold (u : Rows J) (p q : Point J) (d : ℕ) (b h : ℚ) : Prop where
  valid : Valid q
  refines : Refines q p
  first : ∀ i, 0 < i → i ≤ 400 → ∀ c, massAt u q i c = massAt u p i c
  bands : ∀ x, |err (T u) (fun x => stat (T u x) p) q x| ≤ 1
  bound : bank (T u) (fun x => stat (T u x) p) q b ≤ h
  size : Budget q d ∨ stat (loss q) q ≤ 0

lemma init (u : Rows J) (hp : Valid p) (hs : Budget p 24060) :
    Hold u p p 24060 0 0 := by
  refine ⟨hp,fun _ _ => id,fun _ _ _ _ => rfl,?_,?_,.inl hs⟩
  · intro x; simp [err]
  · simp [bank,risk,err]

def Ok (d D : ℕ) (b h B H : ℚ) : Prop :=
  1345/90000 ≤ B ∧ b ≤ B ∧ h ≤ H ∧ h+(B-b)*((d:ℚ)/2) ≤ H ∧
  (D+1:ℚ)*(1345/90000) ≤ (D+1-800-H)*B ∧ 800+H < D+1

instance (d D : ℕ) (b h B H : ℚ) : Decidable (Ok d D b h B H) := by
  unfold Ok
  infer_instance

lemma go (hf : Hold u p q d b h) (D : ℕ) (B H : ℚ) (hs : Ok d D b h B H) :
    ∃ z, Hold u p z D B H := by
  obtain ⟨hB,hb,hh,hV,h1,h2⟩ := hs
  have he : (Fintype.card (Fin 400 × Fin 2) : ℚ) = 800 := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    norm_num
  have main : bank (T u) (fun x => stat (T u x) p) q B ≤ H + B*0 := by
    have hv := hf.bound
    unfold bank at *
    rcases hf.size with sz|sz
    · linarith only [hv,hV,mul_le_mul_of_nonneg_left (total_expense hf.valid sz) (sub_nonneg.mpr hb)]
    · linarith only [hv,hh,mul_le_mul_of_nonneg_left sz (sub_nonneg.mpr hb)]
  obtain ⟨z,hz,hr,ha,hg,hk,hf'⟩ := phase hf.valid hf.bands (front u 400)
    (by linarith : 0 < B) hB (tr u) D H 0 main (by rw [he]; exact h1) (by rw [he]; exact h2)
  exact ⟨z,hz,hr.trans hf.refines,fun i l r c =>
    (first_two u hf.valid hz ha i l r c).trans (hf.first i l r c),hg,by simpa using hk,hf'⟩

theorem warmup (u : Rows J) (hp : Valid p) (hs : Budget p 24060) :
    ∃ q, Hold u p q 1260 (119426/1000000) (606406830/2000000) := by
  have h0 := init u hp hs
  obtain ⟨p1,h1⟩ := go h0 7000 (17465/1000000) (420207900/2000000) (by decide +kernel)
  obtain ⟨p2,h2⟩ := go h1 3600 (20867/1000000) (444021900/2000000) (by decide +kernel)
  obtain ⟨p3,h3⟩ := go h2 2500 (25412/1000000) (460383900/2000000) (by decide +kernel)
  obtain ⟨p4,h4⟩ := go h3 1900 (32983/1000000) (479311400/2000000) (by decide +kernel)
  obtain ⟨p5,h5⟩ := go h4 1550 (46497/1000000) (504988000/2000000) (by decide +kernel)
  obtain ⟨p6,h6⟩ := go h5 1390 (63970/1000000) (532071150/2000000) (by decide +kernel)
  obtain ⟨p7,h7⟩ := go h6 1310 (85074/1000000) (561405710/2000000) (by decide +kernel)
  exact go h7 1260 (119426/1000000) (606406830/2000000) (by decide +kernel)

lemma budget_zero (hp : Valid p) (hz : stat (loss p) p ≤ 0) : Budget p 0 := by
  obtain ⟨z,hz',hr,_,ha,hb⟩ := optimize (loss p) hp (fun _ : Fin 0 => p)
  rw [Fintype.card_fin] at hb
  obtain ⟨w,rfl⟩ := integral hz' hb
  have h := ha.trans hz
  rw [stat_comm,stat_test] at h
  have he : p = test w := by
    funext j c
    have e := (single_le_sum (s := univ) (f := fun t => loss p t (w t))
      (fun t _ => sub_nonneg.mpr (hp.le _ _)) (mem_univ j)).trans h
    have hw : p j (w j) = 1 := le_antisymm (hp.le _ _) (sub_nonpos.mp e)
    by_cases hc : c = w j
    · simp [test,hc,hw]
    · have h2 := sum_le_sum_of_subset_of_nonneg
        (subset_univ ({c,w j} : Finset Color)) (fun t _ _ => hp.nonneg j t)
      rw [sum_pair hc,hp.mass,hw] at h2
      simp only [test,if_neg hc]
      exact le_antisymm (by linarith) (hp.nonneg _ _)
  rw [he]
  exact hb

lemma bridge (hs : Stage u 4010 p) : ∃ q, Pass u p q 2400 3 ∧ Budget q 1260 := by
  obtain ⟨q,h⟩ := warmup u hs.valid hs.size
  have hq : Budget q 1260 := by
    rcases h.size with sz|sz
    · exact sz
    · have ht := budget_zero h.valid sz
      unfold Budget at *
      omega
  refine ⟨q,⟨h.valid,h.refines,?_,h.first,?_⟩,hq⟩
  · unfold Budget at *
    omega
  · intro x c
    have h1 := h.bands (x,c)
    have pos := mul_pos (by norm_num : (0:ℚ) < 3) (positive_price x)
    simp only [err,T,scale_stat,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pos)] at h1
    simpa only [massAt,mul_one,Nat.cast_ofNat] using (inv_mul_le_iff₀ pos).mp h1

theorem reduced (u : Rows J) : ∃ q, Stage u 400 q ∧ Budget q 1260 := by
  obtain ⟨p,h⟩ := shrink u (le_refl 4010)
  obtain ⟨q,hq,hb⟩ := bridge h
  refine ⟨q,⟨hq.valid,hq.budget,?_,?_,?_⟩,hb⟩
  · intro i l v c
    rw [hq.first i l v c,h.exactRows i l (by omega) c]
  · intro i l v c
    by_cases g : i ≤ 4010
    · have he := early hq i l g c
      rw [h.exactRows i (by omega) g c] at he
      exact he
    · have hm := middle hq i (not_le.mp g) v c
      have hx := h.nearRows i (not_le.mp g) (by omega) c
      norm_num at hx ⊢
      linarith [abs_sub_le (massAt u q i c) (massAt u p i c) (avg J)]
  · intro w hw hr i l c
    by_cases v : 68170 < i
    · exact h.farRows _ hw (hr.trans hq.refines) i v c
    have hx := h.nearRows i (by omega) (by omega) c
    have ht := late hq i l (not_lt.mp v) c
    have hd := shift_limit hq.valid hw hr hq.budget (query u i c)
    change |massAt u w i c - massAt u q i c| ≤ (↑(2400 : ℕ) : ℚ) at hd
    norm_num at hx hd
    linarith [abs_sub_le (massAt u q i c) (massAt u p i c) (avg J),
      abs_sub_le (massAt u w i c) (massAt u q i c) (avg J)]

#print axioms warmup
#print axioms reduced
end
end Ternary.Quad.Warm
