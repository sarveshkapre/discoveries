import FirstEighteen
import Survival
import Six

/-!
Check finite greedy prefixes, then compare the five- and six-coefficient
rules. The prefix test does not assume any a priori bound on the gaps.
-/
namespace SignedGreedy.Recovery

def allowed (r : Rule) (f : ℕ → ℤ) (n : ℕ) (x : ℤ) : Bool :=
  (List.range (n+1)).all (fun i => decide (i+r.h ≤ n → r.old f i ≠ x)) &&
  (if r.h ≤ n+1 then
    decide (r.mark f (n+1-r.h) x ≠ x) &&
    (List.range (n+1)).all (fun j => decide (r.mark f (n+1-r.h) x ≠ f j))
   else true)

theorem allowed_iff {r : Rule} {f : ℕ → ℤ} {n : ℕ} {x : ℤ} :
    allowed r f n x = true ↔ r.Allowed f n x := by
  unfold allowed Rule.Allowed
  by_cases h : r.h ≤ n+1
  · simp only [if_true,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
      h,true_implies,Nat.lt_succ_iff]
    exact ⟨fun ⟨a,b⟩ => ⟨fun i hi => a i (by omega) hi,b⟩,fun ⟨a,b⟩ => ⟨fun i _ => a i,b⟩⟩
  · simp only [if_false,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
      h,false_implies,and_true]
    exact ⟨fun a i hi => a i (by omega) hi,fun a i _ => a i⟩

def traceOK (r : Rule) (f : ℕ → ℤ) (n : ℕ) : Bool :=
  f 0 == 1 && (List.range n).all (fun i =>
    decide (f i < f (i+1)) && allowed r f i (f (i+1)) &&
    (List.range ((f (i+1)-f i-1).toNat)).all
      (fun d => !allowed r f i (f i+1+(d:ℤ))))

theorem prefix_correct {r : Rule} {a f : ℕ → ℤ} {n : ℕ} (g : Greedy r a)
    (ok : traceOK r f n = true) : ∀ i ≤ n, a i = f i := by
  simp only [traceOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at ok
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact g.start.trans ok.1.symm
    | succ j =>
      have past : ∀ i ≤ j, a i = f i := fun i b => ih i (by omega) (by omega)
      have prev := past j le_rfl
      obtain ⟨⟨lt,permit⟩,none⟩ := ok.2 j (by omega)
      have upper := g.least j (f (j+1)) (by omega)
        ((allowed_congr past _).mpr (allowed_iff.mp permit))
      by_contra bad
      have st := g.step j
      let d := (a (j+1)-f j-1).toNat
      have fail := none d (by unfold d; omega)
      rw [show f j+1+(d:ℤ)=a (j+1) by unfold d; omega] at fail
      have good := allowed_iff.mpr ((allowed_congr past _).mp (g.ok j))
      simp [good] at fail

def mimic : Rule where
  h := 4
  c := fun i => match i with
    | 0 => 1
    | 1 => -8
    | 2 => 18
    | _ => -17
  u := 7
  width := by decide
  last := by decide

def other (i : ℕ) : ℤ := if i = 17 then 29 else sample i

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem six_trace {a : ℕ → ℤ} (g : Greedy Six.rule a) :
    ∀ i < 18, a i = sample i := by
  have chk : traceOK Six.rule sample 17 = true := by decide +kernel
  exact fun i hi => prefix_correct g chk i (by omega)

theorem five_trace {b : ℕ → ℤ} (g : Greedy mimic b) :
    (∀ i < 17, b i = sample i) ∧ b 17 = 29 := by
  have chk : traceOK mimic other 17 = true := by decide +kernel
  have ok := prefix_correct g chk
  refine ⟨fun i hi => ?_, ok 17 le_rfl⟩
  exact (ok i (by omega)).trans (if_neg (by omega))

/-- Any sum-one rule producing the first eighteen terms of our example
needs six coefficients, with no restrictions on their magnitudes. -/
theorem six_needed {a b : ℕ → ℤ} {r : Rule}
    (g : Greedy Six.rule a) (g' : Greedy r b) (hs : r.total = 1)
    (same : ∀ i < 18, a i = b i) : 6 ≤ r.h+1 := by
  have h := required_length g' hs (fun i hi => (same i hi).symm.trans (six_trace g i hi))
  omega

/-- Seventeen terms are insufficient. Both complete runs exist. -/
theorem sharp : ∃ a b, Greedy Six.rule a ∧ Greedy mimic b ∧
    mimic.total = 1 ∧ mimic.h+1 = 5 ∧ (∀ i < 17, a i = b i) ∧
    a 17 = 28 ∧ b 17 = 29 := by
  obtain ⟨a, ga⟩ := exists_greedy (r := Six.rule) (by decide)
  obtain ⟨b, gb⟩ := exists_greedy (r := mimic) (by decide)
  obtain ⟨first,last⟩ := five_trace gb
  exact ⟨a,b,ga,gb,by decide,rfl,
    fun i hi => (six_trace ga i (by omega)).trans (first i hi).symm,
    six_trace ga 17 (by decide),last⟩

end SignedGreedy.Recovery
