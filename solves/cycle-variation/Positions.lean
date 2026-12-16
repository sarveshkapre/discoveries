import Signals
namespace NestedCut.Four
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


/- The four triples in deletion order are A, B, C, D.
   The two copies of the square have triples (A,Y,Z) and (B,V,T). -/
def A (F : RealRule) (p : Space) := F p.1 p.2.1 p.2.2.1
lemma mA {F : RealRule} (h : BorelRule F) : Measurable (A F) :=
  h.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst)))

def B (F : RealRule) (p : Space) := F p.1 p.2.1 p.2.2.2
lemma mB {F : RealRule} (h : BorelRule F) : Measurable (B F) :=
  h.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.snd)))

def C (F : RealRule) (p : Space) := F p.1 p.2.2.1 p.2.2.2
lemma mC {F : RealRule} (h : BorelRule F) : Measurable (C F) :=
  h.comp (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd)))

def D (F : RealRule) (p : Space) := F p.2.1 p.2.2.1 p.2.2.2
lemma mD {F : RealRule} (h : BorelRule F) : Measurable (D F) :=
  h.comp (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd)))

def Y (F : RealRule) (p : Space) := F p.2.2.1 p.1 p.2.1
lemma mY {F : RealRule} (h : BorelRule F) : Measurable (Y F) :=
  h.comp (measurable_snd.snd.fst.prodMk (measurable_fst.prodMk (measurable_snd.fst)))

def Z (F : RealRule) (p : Space) := F p.1 p.2.2.1 p.2.1
lemma mZ {F : RealRule} (h : BorelRule F) : Measurable (Z F) :=
  h.comp (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_snd.fst)))

def V (F : RealRule) (p : Space) := F p.2.2.2 p.1 p.2.1
lemma mV {F : RealRule} (h : BorelRule F) : Measurable (V F) :=
  h.comp (measurable_snd.snd.snd.prodMk (measurable_fst.prodMk (measurable_snd.fst)))

def T (F : RealRule) (p : Space) := F p.1 p.2.2.2 p.2.1
lemma mT {F : RealRule} (h : BorelRule F) : Measurable (T F) :=
  h.comp (measurable_fst.prodMk (measurable_snd.snd.snd.prodMk (measurable_snd.fst)))

lemma perm2341 (g : Space → ℝ) : mean (fun p => g (p.2.1,p.2.2.1,p.2.2.2,p.1)) = mean g :=
  (lawA (fun p => (fun p => g (swapC p)) (swapB p))).trans ((lawB (fun p => g (swapC p))).trans ((lawC g)))

lemma perm3412 (g : Space → ℝ) : mean (fun p => g (p.2.2.1,p.2.2.2,p.1,p.2.1)) = mean g :=
  (lawB (fun p => (fun p => (fun p => g (swapB p)) (swapC p)) (swapA p))).trans ((lawA (fun p => (fun p => g (swapB p)) (swapC p))).trans ((lawC (fun p => g (swapB p))).trans ((lawB g))))

lemma perm1342 (g : Space → ℝ) : mean (fun p => g (p.1,p.2.2.1,p.2.2.2,p.2.1)) = mean g :=
  (lawB (fun p => g (swapC p))).trans ((lawC g))

lemma perm3124 (g : Space → ℝ) : mean (fun p => g (p.2.2.1,p.1,p.2.1,p.2.2.2)) = mean g :=
  (lawB (fun p => g (swapA p))).trans ((lawA g))

lemma perm4123 (g : Space → ℝ) : mean (fun p => g (p.2.2.2,p.1,p.2.1,p.2.2.1)) = mean g :=
  (lawC (fun p => (fun p => g (swapA p)) (swapB p))).trans ((lawB (fun p => g (swapA p))).trans ((lawA g)))

lemma perm1423 (g : Space → ℝ) : mean (fun p => g (p.1,p.2.2.2,p.2.1,p.2.2.1)) = mean g :=
  (lawC (fun p => g (swapB p))).trans ((lawB g))

lemma perm3142 (g : Space → ℝ) : mean (fun p => g (p.2.2.1,p.1,p.2.2.2,p.2.1)) = mean g :=
  (lawB (fun p => (fun p => g (swapC p)) (swapA p))).trans ((lawA (fun p => g (swapC p))).trans ((lawC g)))

lemma perm1324 (g : Space → ℝ) : mean (fun p => g (p.1,p.2.2.1,p.2.1,p.2.2.2)) = mean g :=
  (lawB g)

lemma perm4132 (g : Space → ℝ) : mean (fun p => g (p.2.2.2,p.1,p.2.2.1,p.2.1)) = mean g :=
  (lawC (fun p => (fun p => (fun p => g (swapC p)) (swapA p)) (swapB p))).trans ((lawB (fun p => (fun p => g (swapC p)) (swapA p))).trans ((lawA (fun p => g (swapC p))).trans ((lawC g))))

lemma ipAD {F : RealRule} (hf : BorelRule F) :
    ip (A F) (D F) = 1 - 4 * prob F := by
  have h := twoInt (mA hf) (mD hf) (fun a d => (oneZero a d : ℝ))
    (by intro a d; cases a <;> cases d <;> norm_num [oneZero])
  have he : mean (fun p => (oneZero (A F p) (D F p) : ℝ)) = prob F := by
    rw [to_iterated h.int]
    simp only [A, D, prob, intervalIntegral.integral_of_le zero_le_one, unif]
  have hm : mean (fun p => spin (D F p)) = mean (fun p => spin (A F p)) :=
    perm2341 (fun p => spin (A F p))
  have hs := (((HasMean.const 1).sub (h.scale 4)).add (bitInt (mA hf))).sub (bitInt (mD hf))
  have ht : ∀ p, 1 - 4 * (oneZero (A F p) (D F p) : ℝ) + spin (A F p) - spin (D F p) =
      spin (A F p) * spin (D F p) := by
    intro p
    cases A F p <;> cases D F p <;> norm_num [oneZero,spin]
  unfold ip
  rw [(hs.congr (g:=fun p => spin (A F p) * spin (D F p)) ht).eq, he, hm, add_sub_cancel_right]

end
end NestedCut.Four
