import StrictGap
import Stronger
import Mathlib.MeasureTheory.Function.Floor
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


open Finset
/- Equal-width bin integration from the construction preprint, RealCut.lean. -/
def binOf (q : ℕ) (x : ℝ) : ℕ := ⌊x * q⌋₊

lemma bin_integral {q : ℕ} (hq : 0 < q) (g : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, g (binOf q x)) = (∑ i ∈ range q, g i) / q := by
  let a : ℕ → ℝ := fun i => i / (q:ℝ)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have le (i : ℕ) : a i ≤ a (i+1) := by
    unfold a
    exact div_le_div_of_nonneg_right (by push_cast; linarith) hq'.le
  have agree (i : ℕ) :
      Set.EqOn (fun x => g (binOf q x)) (fun _ => g i) (Set.Ico (a i) (a (i+1))) := by
    intro x hx
    obtain ⟨lo,hi⟩ := hx
    have lo' : (i:ℝ) ≤ x*q := (div_le_iff₀ hq').mp lo
    have hi' : x*q < (i:ℝ)+1 := by
      simpa using (lt_div_iff₀ hq').mp (show x < (↑(i+1 : ℕ):ℝ)/q from hi)
    exact congrArg g ((Nat.floor_eq_iff ((Nat.cast_nonneg i).trans lo')).mpr ⟨lo',hi'⟩)
  have int (i : ℕ) (_ : i < q) :
      IntervalIntegrable (fun x => g (binOf q x)) volume (a i) (a (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (le i)]
    have hh : IntervalIntegrable (fun _ => g i) volume (a i) (a (i+1)) := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (le i)] at hh
    exact hh.congr_fun (agree i).symm measurableSet_Ico
  have hs := intervalIntegral.sum_integral_adjacent_intervals int
  rw [show a 0 = 0 by simp [a], show a q = 1 by exact div_self (ne_of_gt hq')] at hs
  rw [← hs, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le (le i), ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico (agree i), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le i), intervalIntegral.integral_const, smul_eq_mul]
  unfold a
  push_cast
  ring


variable {n : ℕ}

def idx (hn : 0 < n) (x : ℝ) : Fin n := ⟨binOf n x % n, Nat.mod_lt _ hn⟩

lemma avg (hn : 0 < n) (g : Fin n → ℝ) :
    (∫ x in (0:ℝ)..1, g (idx hn x)) = (∑ i, g i) / n := by
  let r := fun k : ℕ => g ⟨k%n,Nat.mod_lt _ hn⟩
  change (∫ x in (0:ℝ)..1, r (binOf n x)) = _
  rw [bin_integral hn, sum_range]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact congrArg g (Fin.ext (Nat.mod_eq_of_lt i.isLt))

abbrev Coloring (n : ℕ) := SDP.Word (Fin n) → Bool

def lift (hn : 0 < n) (f : Coloring n) : RealRule := fun x y z => f (idx hn x,idx hn y,idx hn z)

theorem lift_borel (hn : 0 < n) (f : Coloring n) : BorelRule (lift hn f) := by
  have h : Measurable (binOf n) := (measurable_id.mul_const (n:ℝ)).nat_floor
  let g := fun x : ℕ => (⟨x%n, Nat.mod_lt _ hn⟩ : Fin n)
  exact (measurable_of_countable (fun p : ℕ × ℕ × ℕ => f (g p.1,g p.2.1,g p.2.2))).comp
    ((h.comp measurable_fst).prodMk ((h.comp measurable_snd.fst).prodMk (h.comp measurable_snd.snd)))

def event (f : Coloring n) (p : SDP.Quad (Fin n)) : ℝ :=
  oneZero (f (SDP.A p)) (f (SDP.D p))

theorem transfer (hn : 0 < n) (f : Coloring n) :
    prob (lift hn f) = (∑ p, event f p) / (n:ℝ)^4 := by
  let G := fun w x y z => event f (w,x,y,z)
  let h := fun w x y => (∑ z, G w x y z) / n
  let k := fun w x => (∑ y, h w x y) / n
  let r := fun w => (∑ x, k w x) / n
  have hz (w x y : Fin n) : (∫ z in (0:ℝ)..1, G w x y (idx hn z)) = h w x y :=
    avg hn (G w x y)
  have hy (w x : Fin n) : (∫ y in (0:ℝ)..1, h w x (idx hn y)) = k w x := avg hn (h w x)
  have hx (w : Fin n) : (∫ x in (0:ℝ)..1, k w (idx hn x)) = r w := avg hn (k w)
  change (∫ w in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    G (idx hn w) (idx hn x) (idx hn y) (idx hn z)) = _
  simp only [hz, hy, hx, avg hn r]
  simp only [r,k,h,G,Fintype.sum_prod_type,← Finset.sum_div]
  ring

end
end NestedCut.Four.Rect
