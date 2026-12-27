import Variation.Peaks

/-!
# Most geometric intervals contain a peak

The price at order n is at most a constant minus (a−γ) log n.
A drop in one step is at most (a−b) log B. Such a drop can occur
only in a block that contains a maximizing size. Take b close to γ.
-/

noncomputable section
namespace Variation
open Filter Finset Real
open scoped Classical

/-- Among the first j intervals at least (1−ε)j work for every large j. -/
def Covers (ε : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ᶠ j : ℕ in atTop, (1-ε)*j ≤ ((range j).filter P).card

theorem Covers.mono {ε : ℝ} {P Q : ℕ → Prop} (h : Covers ε P)
    (g : ∀ i, P i → Q i) : Covers ε Q := by
  filter_upwards [h] with j w
  refine w.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,g i (mem_filter.mp hi).2⟩

theorem Covers.often {ε : ℝ} {P : ℕ → Prop} (h : Covers ε P) (he : ε < 1) :
    ∃ᶠ i in atTop, P i := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨K,e⟩ := exists_nat_gt ((N:ℝ)/(1-ε))
  rw [div_lt_iff₀ (sub_pos.mpr he)] at e
  obtain ⟨j,k,u⟩ := (h.and (eventually_ge_atTop K)).exists
  by_contra! f
  have t : (range j).filter P ⊆ range N := by
    intro i hi
    exact mem_range.mpr (lt_of_not_ge (fun z => f i z (mem_filter.mp hi).2))
  have v := card_le_card t
  rw [card_range] at v
  have q : (K:ℝ) ≤ j := by exact_mod_cast u
  linarith only [k.trans (Nat.cast_le.mpr v),e,mul_le_mul_of_nonneg_right q (sub_pos.mpr he).le]

def block (N B i : ℕ) := B^i*N

theorem block_next (N B i : ℕ) : block N B (i+1) = B * block N B i := by
  rw [block,block,pow_succ',mul_assoc]

theorem block_ge {B : ℕ} (h : 2 ≤ B) (N i : ℕ) : N ≤ block N B i :=
  Nat.le_mul_of_pos_left N (pow_pos (lt_of_lt_of_le (by decide) h) _)

def Contains (a : ℝ) (N B i : ℕ) :=
  ∃ s, block N B i ≤ s ∧ s < B*block N B i ∧ Record a s

namespace PeakMap
variable {a b : ℝ} {B N : ℕ} (P : PeakMap a)

theorem charge (g : GainAt B b) (h : 2 ≤ N) (j : ℕ) :
    P.F N - P.F (block N B j) ≤
      (((range j).filter (Contains a N B)).card:ℝ) * ((a-b)*log B) := by
  let f := fun i => P.F (block N B i)
  have u : ∀ i, f i - f (i+1) ≤ if Contains a N B i then (a-b)*log B else 0 := by
    intro i
    have q := h.trans (block_ge g.1 N i)
    unfold f
    rw [block_next]
    split
    · exact P.fall g q
    next e =>
      apply P.flat g.1 q
      exact le_of_not_gt (fun v => e ⟨_, P.later _ q,v,P.record q⟩)
  have v := sum_le_sum (s := range j) (fun i _ => u i)
  rw [sum_range_sub',← sum_filter,sum_const,nsmul_eq_mul] at v
  simpa only [f,block,pow_zero,one_mul] using v

include P in
theorem many_blocks {ε : ℝ} (l : γ < a) (e : (1-ε)*(a-b) < a-γ)
    (g : GainAt B b) (h : 2 ≤ N) :
    Covers ε (Contains a N B) := by
  have p := g.1
  have u : b ≤ γ := le_csSup rates_bdd (show b ∈ rates from ⟨B,g⟩)
  have v : 0 < a-b := sub_pos.mpr (u.trans_lt l)
  have z : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by omega)
  have f := log_pos z
  have w := sub_pos.mpr e
  let c := log (4*2^γ) - (a-γ)*log N - P.F N
  obtain ⟨k,hk⟩ := exists_nat_gt (c/(((a-γ)-(1-ε)*(a-b))*log B))
  rw [div_lt_iff₀ (by positivity)] at hk
  filter_upwards [eventually_ge_atTop k] with j hj
  have s := hk.trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hj) (by positivity))
  have m := P.envelope l (h.trans (block_ge p N j))
  have pn : 0 < N := by omega
  have pb : 0 < B := by omega
  rw [block,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity : (B:ℝ)^j ≠ 0) (by positivity),log_pow] at m
  have d := P.charge g h j
  unfold c at s
  unfold block at d
  apply le_of_mul_le_mul_right _ (mul_pos v f)
  linarith only [m,d,s]

end PeakMap

theorem many_peaks {ε a : ℝ} (he : 0 < ε) (l : γ < a) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ N ≥ 2, Covers ε (Contains a N B) := by
  let b := γ - ε*(a-γ)
  have p : 0 < a-γ := sub_pos.mpr l
  have d : b < γ := sub_lt_self _ (mul_pos he p)
  have e : (1-ε)*(a-b) < a-γ := by
    unfold b
    linarith only [mul_pos (mul_pos he he) p]
  obtain ⟨B,g⟩ := below_rate d
  obtain ⟨P⟩ := peak_exists l
  exact ⟨B,g.1,fun _ h => P.many_blocks l e g h⟩

end Variation
