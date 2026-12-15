import Rates

namespace Ternary.Quad
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {d D m : ℕ} {b B h H : ℚ}

def base (u : Rows J) (p : Point J) (x : Index × Color) := stat (meters u x) p

structure Frame (u : Rows J) (p q : Point J) (d : ℕ) (b h : ℚ) : Prop where
  valid : Valid q
  refines : Refines q p
  first : ∀ i, 0 < i → i ≤ 3 → ∀ c, massAt u q i c = massAt u p i c
  bounds : ∀ x, |err (meters u) (base u p) q x| ≤ 1
  reserve : bank (meters u) (base u p) q b ≤ h + b*27
  size : Budget q d ∨ stat (loss q) q ≤ 27

lemma start (u : Rows J) (hp : Valid p) (hs : Budget p 2400) :
    Frame u p p 2400 0 0 := by
  refine ⟨hp,fun _ _ => id,fun _ _ _ _ => rfl,?_,?_,.inl hs⟩
  · intro x
    simp [err,base]
  · simp [bank,risk,err,base]

def Step (d D m : ℕ) (b h B H : ℚ) : Prop :=
  m ≤ 361 ∧ 0 < B ∧ b ≤ B ∧ charge m ≤ B ∧ h ≤ H ∧
  h + (B-b)*((d:ℚ)/2-27) ≤ H ∧
  (D+1 : ℚ)*charge m ≤ (D+1-(6+2*(m:ℚ))-H)*B ∧
  6+2*(m:ℚ)+H < D+1

instance (d D m : ℕ) (b h B H : ℚ) : Decidable (Step d D m b h B H) := by
  unfold Step
  infer_instance

lemma next (hf : Frame u p q d b h) (D m : ℕ) (B H : ℚ) (hstep : Step d D m b h B H) :
    ∃ z, Frame u p z D B H := by
  obtain ⟨hm,hB,hb,hs,hh,hV,h1,h2⟩ := hstep
  have hlim : bank (meters u) (base u p) q B ≤ H + B*27 := by
    have hc := hf.reserve
    unfold bank at *
    rcases hf.size with sz|sz
    · linarith only [hc,hV,mul_le_mul_of_nonneg_left (total_expense hf.valid sz) (sub_nonneg.mpr hb)]
    · linarith only [hc,hh,mul_le_mul_of_nonneg_left sz (sub_nonneg.mpr hb)]
  have he : (Fintype.card (Locks m) : ℚ) = 6+2*m := by
    simp only [Locks,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    push_cast
    ring
  obtain ⟨z,hz,hr,ha,hg,hk,hf'⟩ := phase hf.valid hf.bounds (lock u m) hB hs (trace u m hm)
    D H 27 hlim (by rw [he]; exact h1) (by rw [he]; exact h2)
  refine ⟨z,hz,hr.trans hf.refines,?_,hg,hk,hf'⟩
  intro i hi ht c
  exact (first_two u hf.valid hz (fun x => ha (.inl x)) i hi ht c).trans (hf.first i hi ht c)

/- The 24 rate changes are checked in the kernel on rational numbers. -/
set_option maxHeartbeats 1000000 in
theorem schedule (u : Rows J) (hp : Valid p) (hs : Budget p 2400) :
    ∃ q, Frame u p q 54 (1119499/1000000) (86226795/2000000) := by
  have h0 := start u hp hs
  obtain ⟨p1,h1⟩ := next h0 2049 235 (16892/1000000) (39628632/2000000) (by decide +kernel)
  obtain ⟨p2,h2⟩ := next h1 1749 211 (17824/1000000) (41487972/2000000) (by decide +kernel)
  obtain ⟨p3,h3⟩ := next h2 1494 190 (18882/1000000) (43281282/2000000) (by decide +kernel)
  obtain ⟨p4,h4⟩ := next h3 1275 169 (20100/1000000) (45035202/2000000) (by decide +kernel)
  obtain ⟨p5,h5⟩ := next h4 1089 150 (21491/1000000) (46733613/2000000) (by decide +kernel)
  obtain ⟨p6,h6⟩ := next h5 930 133 (23099/1000000) (48397893/2000000) (by decide +kernel)
  obtain ⟨p7,h7⟩ := next h6 794 116 (24969/1000000) (50036013/2000000) (by decide +kernel)
  obtain ⟨p8,h8⟩ := next h7 678 102 (27145/1000000) (51646253/2000000) (by decide +kernel)
  obtain ⟨p9,h9⟩ := next h8 578 89 (29726/1000000) (53256797/2000000) (by decide +kernel)
  obtain ⟨p10,h10⟩ := next h9 494 78 (32724/1000000) (54827749/2000000) (by decide +kernel)
  obtain ⟨p11,h11⟩ := next h10 422 67 (36301/1000000) (56401629/2000000) (by decide +kernel)
  obtain ⟨p12,h12⟩ := next h11 360 58 (40626/1000000) (57993229/2000000) (by decide +kernel)
  obtain ⟨p13,h13⟩ := next h12 307 49 (45881/1000000) (59601259/2000000) (by decide +kernel)
  obtain ⟨p14,h14⟩ := next h13 262 41 (52291/1000000) (61222989/2000000) (by decide +kernel)
  obtain ⟨p15,h15⟩ := next h14 224 34 (60148/1000000) (62857245/2000000) (by decide +kernel)
  obtain ⟨p16,h16⟩ := next h15 191 28 (70216/1000000) (64568805/2000000) (by decide +kernel)
  obtain ⟨p17,h17⟩ := next h16 163 22 (83116/1000000) (66336105/2000000) (by decide +kernel)
  obtain ⟨p18,h18⟩ := next h17 139 17 (100209/1000000) (68199242/2000000) (by decide +kernel)
  obtain ⟨p19,h19⟩ := next h18 119 13 (122769/1000000) (70116842/2000000) (by decide +kernel)
  obtain ⟨p20,h20⟩ := next h19 102 9 (154225/1000000) (72161482/2000000) (by decide +kernel)
  obtain ⟨p21,h21⟩ := next h20 87 6 (202463/1000000) (74476906/2000000) (by decide +kernel)
  obtain ⟨p22,h22⟩ := next h21 74 3 (282425/1000000) (77115652/2000000) (by decide +kernel)
  obtain ⟨p23,h23⟩ := next h22 63 0 (425832/1000000) (79983792/2000000) (by decide +kernel)
  exact next h23 54 0 (1119499/1000000) (86226795/2000000) (by decide +kernel)

#print axioms schedule
end
end Ternary.Quad
