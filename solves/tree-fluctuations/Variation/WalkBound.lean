import Variation.Walk

/-!
# Both possible directions of the common path

The high-moment estimate survives the path maximum at the cost
of one fixed constant. Apply it twice, once in each orientation.
-/

noncomputable section
namespace Variation
open Variation.Tree

def fee (p : ℕ) := 2*(1+2*(p:ℝ))^p

theorem fee_pos (p : ℕ) : 0 < fee p := by unfold fee; positivity

theorem extend_rec {f : Tree → Tree → ℝ} (hf : ∀ t u, 0 ≤ f t u) {p : ℕ} (hp : 0 < p)
    (n m : ℕ) : moment (extend f) p n m ≤ (1+2*(p:ℝ))^p * moment f p n m +
      2*mass n (fun i => moment (extend f) p i m) := by
  refine le_trans (pair.mono (n := n) (m := m) fun t u _ _ => extend_pow hf t u hp) ?_
  rw [pair.add,pair.mul,pair.mul]
  refine le_of_eq (congrArg (_ + ·) (congrArg ((2:ℝ)*·) ?_))
  have h (t : Tree) :
      mean m (fun u => marked (fun x _ => extend f x u ^ p) t) =
      marked (fun x _ => mean m (fun u => extend f x u ^ p)) t :=
    mean_marked m t (fun x _ u => extend f x u ^ p)
  rw [pair]
  simp_rw [h]
  rw [cut_size_law]
  rfl

/-- A bound at every positive pair of sizes up to the same N. -/
def Controlled (B : Box) (p : ℕ) (K : ℝ) (f : Tree → Tree → ℝ) :=
  ∀ {n m : ℕ}, 0 < n → 0 < m → n ≤ B.N → m ≤ B.N →
    moment f p n m ≤ K * B.W n m ^ p

theorem Controlled.flip {B : Box} {p : ℕ} {K : ℝ} {f : Tree → Tree → ℝ}
    (h : Controlled B p K f) : Controlled B p K (fun x y => f y x) := by
  intro n m hn hm u v
  rw [moment,pair.swap]
  rw [show B.W n m = B.W m n by rw [Box.W, Box.W, mul_comm (share _ n _)]]
  exact h hm hn v u

theorem Controlled.extend_one {B : Box} {p : ℕ} {K : ℝ} {f : Tree → Tree → ℝ}
    (h : Controlled B p K f) (hf : ∀ t u, 0 ≤ f t u)
    (hk : 0 ≤ K) (hp : 0 < p) (big : 8 ≤ B.b*p) :
    Controlled B p (fee p * K) (extend f) := by
  intro n m hn hm u v
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have w := pow_nonneg (B.nonneg n m) p
    have z := mul_nonneg (mul_nonneg (fee_pos p).le hk) w
    have d : mass n (fun i => moment (extend f) p i m) ≤
        fee p * K * B.W n m ^ p * (1/8) := by
      refine le_trans (mass_mono (g := fun i => (fee p*K*B.W n m^p) * share B.b i n ^ p)
        fun i hi e => (ih i e hi (e.le.trans u)).trans ?_) ?_
      · rw [B.left hn i m, mul_pow,← mul_assoc]
      rw [mass_mul]
      exact mul_le_mul_of_nonneg_left
        ((share_power (by linarith : 1 < B.b*p) hn).trans
          (one_div_le_one_div_of_le (by norm_num) big)) z
    have c := mul_le_mul_of_nonneg_left (h hn hm u v)
      (by positivity : 0 ≤ (1+2*(p:ℝ))^p)
    refine (extend_rec hf hp n m).trans ?_
    unfold fee at z d ⊢
    linarith only [d,c,z]

/-- An explicit upper relaxation. At each vertex of a single
downward path we allow an entire new best path in the other tree. -/
def U (t u : Tree) := extend (fun v w => extend R w v) t u

theorem R_le_U (t u : Tree) : R t u ≤ U t u :=
  (R_symm _ _).le.trans ((walk_start (fun z => R z t) u).trans
    (walk_start (fun v => extend R u v) t))

def budget (b : ℝ) (q : ℕ) := fee (q+1) * (fee (q+1) * (cap b q)^(q+1))

theorem budget_pos (b : ℝ) (q : ℕ) : 0 < budget b q :=
  mul_pos (fee_pos _) (mul_pos (fee_pos _) (pow_pos (cap_pos _ _) _))

theorem upper_control (B : Box) {q : ℕ} (big : 8 ≤ B.b*((q+1:ℕ):ℝ)) :
    Controlled B (q+1) (budget B.b q) U := by
  have h : Controlled B (q+1) (cap B.b q ^ (q+1)) R := by
    intro n m hn hm u v
    rw [← mul_pow]
    exact B.high big hn hm u v
  have z := pow_nonneg (cap_pos B.b q).le (q+1)
  have j : Controlled B (q+1) (fee (q+1) * cap B.b q ^ (q+1)) (extend R) :=
    h.extend_one R_nonneg z (Nat.succ_pos _) big
  intro n m hn hm un um
  exact Controlled.extend_one (f := fun x y => extend R y x) (Controlled.flip j) (fun t u => (R_nonneg u t).trans (walk_start (fun x => R x t) u))
    (mul_nonneg (fee_pos _).le z) (Nat.succ_pos _) big hn hm un um

end Variation
