import QuasipolynomialFromFormula
import GreedyCollision

open Polynomial
open scoped BigOperators

namespace GreedyQuasipolynomial
open BoundedPresburger

/-- On one parameter progression, the known terms are integral polynomials
after multiplication by a common positive denominator. -/
structure StepPolynomials (k : ℕ) where
  h : Polynomial ℤ
  scale : ℕ
  weights : Fin k → Polynomial ℤ
  last : Polynomial ℤ

def StepPolynomials.Models {k : ℕ} (d : StepPolynomials k) (t h : ℕ) : Prop :=
  0 < d.scale ∧ d.h.eval (t:ℤ) = (h:ℤ) ∧
    (∀ i, (d.weights i).eval (t:ℤ) = (d.scale:ℤ)*(g h (i.val+1):ℤ)) ∧
    d.last.eval (t:ℤ) = (d.scale:ℤ)*(g h k:ℤ)

namespace BoundedPresburger

noncomputable def only {n : ℕ} (j : Fin n) (p : Polynomial ℤ) : Fin n → Polynomial ℤ :=
  fun i => if i=j then p else 0

@[simp] theorem sum_only {n : ℕ} (j : Fin n) (p : Polynomial ℤ) (t : ℕ) (v : Fin n → ℕ) :
    ∑ i, (only j p i).eval (t:ℤ)*(v i:ℤ) = p.eval (t:ℤ)*(v j:ℤ) := by
  classical
  simp only [only, apply_ite (eval (t:ℤ)), eval_zero, ite_mul, zero_mul]
  simp

theorem evalAffine_append {m n : ℕ} (c : Polynomial ℤ) (a : Fin m → Polynomial ℤ)
    (b : Fin n → Polynomial ℤ) (t : ℕ) (u : Fin m → ℕ) (v : Fin n → ℕ) :
    evalAffine c (Fin.append a b) t (Fin.append u v) =
      c.eval (t:ℤ) + (∑ i, (a i).eval (t:ℤ)*(u i:ℤ)) + (∑ i, (b i).eval (t:ℤ)*(v i:ℤ)) := by
  simp [evalAffine, Fin.sum_univ_add, add_assoc]

end BoundedPresburger

private noncomputable def countsCore {k n : ℕ} (d : StepPolynomials k) (s : ℕ) (j : Fin n) :
    Formula ((k+k)+n) :=
  let pBudget := Fin.append (fun _ : Fin k => C (-1 : ℤ)) (fun _ : Fin k => 0)
  let qBudget := Fin.append (fun _ : Fin k => 0) (fun _ : Fin k => C (-1 : ℤ))
  let balance := Fin.append d.weights (fun i : Fin k => -d.weights i)
  .and (.nonneg d.h (Fin.append pBudget (fun _ => 0)))
    (.and (.nonneg (d.h-C (s:ℤ)) (Fin.append qBudget (fun _ => 0)))
      (.eqZero 0 (Fin.append balance (only j (C (-(d.scale:ℤ)*(s:ℤ)))))))

private theorem countsCore_spec {k n t h w s : ℕ} {d : StepPolynomials k}
    (hd : d.Models t h) (hs : 1 ≤ s) (j : Fin n) (v : Fin n → ℕ) (p q : Fin k → ℕ) :
    Holds (countsCore d s j) t w (Fin.append (Fin.append p q) v) ↔
      CountsCollision h k (v j) s p q := by
  have hP (a : Fin k → ℕ) :
      (∑ i, (d.weights i).eval (t:ℤ)*(a i:ℤ)) =
        (d.scale:ℤ)*((∑ i, a i*g h (i.val+1) : ℕ):ℤ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hd.2.2.1 i]
    ring
  have hQ (a : Fin k → ℕ) :
      (∑ i, (-d.weights i).eval (t:ℤ)*(a i:ℤ)) =
        -((d.scale:ℤ)*((∑ i, a i*g h (i.val+1) : ℕ):ℤ)) := by
    simp_rw [eval_neg, neg_mul, Finset.sum_neg_distrib]
    rw [hP]
  have hpos : 0 < (d.scale:ℤ) := by exact_mod_cast hd.1
  have hne : (d.scale:ℤ) ≠ 0 := hpos.ne'
  simp only [countsCore, Holds, evalAffine_append, Fin.sum_univ_add, Fin.append_left, Fin.append_right, eval_C, eval_zero, eval_sub,
    neg_one_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_only,
    Finset.sum_neg_distrib, ← Nat.cast_sum, hd.2.1, hP, hQ]
  have hz (a b : ℤ) : (d.scale:ℤ)*a + (-((d.scale:ℤ)*b)) + (-(d.scale:ℤ)*(s:ℤ))*(v j : ℤ) = 0 ↔
      a = b+(s:ℤ)*(v j : ℤ) := by
    have he : (d.scale:ℤ)*a + (-((d.scale:ℤ)*b)) + (-(d.scale:ℤ)*(s:ℤ))*(v j : ℤ) =
      (d.scale:ℤ)*(a-(b+(s:ℤ)*(v j : ℤ))) := by ring
    rw [he, mul_eq_zero, or_iff_right hne, sub_eq_zero]
  rw [hz]
  constructor
  · rintro ⟨hp,hq,he⟩
    refine ⟨hs,?_,?_,?_⟩
    · have hpp : ((∑ i, p i : ℕ):ℤ) ≤ (h:ℤ) := by omega
      exact_mod_cast hpp
    · have hqq : (s:ℤ)+((∑ i, q i : ℕ):ℤ) ≤ (h:ℤ) := by omega
      exact_mod_cast hqq
    · have heq : (s:ℤ)*(v j:ℤ)+↑(∑ i, q i*g h (i.val+1)) = ↑(∑ i, p i*g h (i.val+1)) := by
        linarith only [he]
      exact_mod_cast heq
  · intro hc
    have hp : (∑ i, p i : ℕ) ≤ h := hc.2.1
    have hq : s+(∑ i, q i : ℕ) ≤ h := hc.2.2.1
    have he : (s:ℤ)*(v j:ℤ)+↑(∑ i, q i*g h (i.val+1)) = ↑(∑ i, p i*g h (i.val+1)) := by
      exact_mod_cast hc.2.2.2
    exact ⟨by omega,by omega,by linarith only [he]⟩

private noncomputable def collisionFormula {k n : ℕ} (d : StepPolynomials k) (s : ℕ) (j : Fin n) :
    Formula n :=
  .ex (m := k+k) (countsCore d s j)

theorem collisionFormula_spec {k n t h w s : ℕ} {d : StepPolynomials k}
    (hd : d.Models t h) (hh : h < t^w) (hs : 1 ≤ s) (j : Fin n) (v : Fin n → ℕ) :
    Holds (collisionFormula d s j) t w v ↔
      ∃ p q : Fin k → ℕ, CountsCollision h k (v j) s p q := by
  simp only [collisionFormula, Holds]
  constructor
  · rintro ⟨c,_,hc⟩
    let p (i : Fin k) := c (i.castAdd k)
    let q (i : Fin k) := c (i.natAdd k)
    have he : Fin.append p q = c := by
      funext i
      refine Fin.addCases (fun l => ?_) (fun r => ?_) i
      · exact Fin.append_left p q l
      · exact Fin.append_right p q r
    exact ⟨p,q,(countsCore_spec hd hs j v p q).mp (he ▸ hc)⟩
  · rintro ⟨p,q,hc⟩
    refine ⟨Fin.append p q,?_,(countsCore_spec hd hs j v p q).mpr hc⟩
    intro i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i
    · rw [Fin.append_left]
      exact ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hc.2.1).trans_lt hh
    · rw [Fin.append_right]
      have hq : (∑ i, q i) ≤ h := by have := hc.2.2.1; omega
      exact ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans hq).trans_lt hh

private def scaleLower (k : ℕ) : ℕ := 2*(k+1)^(k+1)

private def copyCap (k : ℕ) : ℕ := scaleLower k*2^k

private noncomputable def forbidList {k n : ℕ} (d : StepPolynomials k) (j : Fin n) :
    List ℕ → Formula n
  | [] => .eqZero 0 (fun _ => 0)
  | s::l => .and (.not (collisionFormula d s j)) (forbidList d j l)

private theorem forbidList_spec {k n t h w : ℕ} {d : StepPolynomials k}
    (hd : d.Models t h) (hh : h < t^w) (j : Fin n) (v : Fin n → ℕ) (l : List ℕ)
    (hl : ∀ s ∈ l, 1 ≤ s) :
    Holds (forbidList d j l) t w v ↔ ∀ s ∈ l, ∀ p q : Fin k → ℕ, ¬ CountsCollision h k (v j) s p q := by
  induction l with
  | nil => simp [forbidList,Holds,evalAffine]
  | cons s l ih =>
    simp only [forbidList,Holds, collisionFormula_spec hd hh (hl s List.mem_cons_self) j v]
    rw [ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))]
    simp only [List.mem_cons,forall_eq_or_imp,not_exists]

private theorem mem_copy_range (k s : ℕ) : s ∈ List.range' 1 (copyCap k) ↔ 1 ≤ s ∧ s ≤ copyCap k := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i,hi,rfl⟩
    simp only [one_mul]
    omega
  · rintro ⟨hs,hb⟩
    refine ⟨s-1,by omega,?_⟩
    simp only [one_mul]
    omega

private noncomputable def eligibleFormula {k n : ℕ} (d : StepPolynomials k) (j : Fin n) :
    Formula n :=
  .and (.nonneg (-d.last-C (d.scale:ℤ)) (only j (C (d.scale:ℤ))))
    (.and (.nonneg (-(d.h^k)) (only j (C (scaleLower k:ℤ))))
      (forbidList d j (List.range' 1 (copyCap k))))

private theorem eligibleFormula_spec {k n t h w : ℕ} {d : StepPolynomials k}
    (hd : d.Models t h) (hh : 1 ≤ h) (hhw : h < t^w) (j : Fin n) (v : Fin n → ℕ) :
    Holds (eligibleFormula d j) t w v ↔
      h^k ≤ scaleLower k*v j ∧ Admissible h (positivePrefix h k) (v j) := by
  have hpos : 0 < (d.scale:ℤ) := by exact_mod_cast hd.1
  have hlast : 0 ≤ -((d.scale:ℤ)*(g h k:ℤ))-(d.scale:ℤ)+(d.scale:ℤ)*(v j:ℤ) ↔
      g h k < v j := by
    have hring : -((d.scale:ℤ)*(g h k:ℤ))-(d.scale:ℤ)+(d.scale:ℤ)*(v j:ℤ) =
      (d.scale:ℤ)*((v j:ℤ)-(g h k:ℤ)-1) := by ring
    rw [hring,mul_nonneg_iff_of_pos_left hpos]
    omega
  have hlo : 0 ≤ -((h:ℤ)^k)+(scaleLower k:ℤ)*(v j:ℤ) ↔ h^k ≤ scaleLower k*v j := by
    constructor
    · intro h'
      have hh' : (h:ℤ)^k ≤ (scaleLower k:ℤ)*(v j:ℤ) := by linarith only [h']
      exact_mod_cast hh'
    · intro h'
      have hh' : (h:ℤ)^k ≤ (scaleLower k:ℤ)*(v j:ℤ) := by exact_mod_cast h'
      linarith only [hh']
  simp only [eligibleFormula,Holds,evalAffine,sum_only,eval_neg,eval_pow,eval_sub,eval_C,
    hd.2.1,hd.2.2.2,hlast,hlo]
  rw [forbidList_spec hd hhw j v _ (fun s hs => ((mem_copy_range k s).mp hs).1)]
  constructor
  · rintro ⟨hx,hcut,hn⟩
    refine ⟨hcut,(admissible_iff_no_counts hh hx).mpr ?_⟩
    intro s p q hs
    have hcap := collision_multiplicity_bound hh (by simpa only [scaleLower] using hcut) hs
    exact hn s ((mem_copy_range k s).mpr ⟨hs.1,hcap⟩) p q hs
  · rintro ⟨hcut,hA⟩
    have hx : g h k < v j := by
      cases k with
      | zero => exact hA.1
      | succ k =>
        apply hA.2.1
        exact Finset.mem_insert_self _ _
    refine ⟨hx,hcut,?_⟩
    intro s _ p q hs
    exact (admissible_iff_no_counts hh hx).mp hA s p q hs

/-- The bounded parametric formula for the next greedy term. Its first conjunct
tests admissibility, and its second excludes smaller eligible values. -/
noncomputable def minimumFormula {k : ℕ} (d : StepPolynomials k) : Formula 1 :=
  .and (eligibleFormula d (0 : Fin 1))
    (.not (.ex (m:=1)
      (.and (.nonneg (C (-1 : ℤ))
        (Fin.append (fun _ : Fin 1 => C (-1 : ℤ)) (fun _ : Fin 1 => 1)))
        (eligibleFormula d (0 : Fin (1+1))))))

theorem minimumFormula_spec {k t h w x : ℕ} {d : StepPolynomials k}
    (hd : d.Models t h) (hh : 1 ≤ h) (hhw : h < t^w)
    (hgw : g h (k+1) < t^w) :
    Holds (minimumFormula d) t w (fun _ => x) ↔ x = g h (k+1) := by
  have hsmaller (y : Fin 1 → ℕ) :
      0 ≤ evalAffine (C (-1:ℤ)) (Fin.append (fun _ : Fin 1 => C (-1 : ℤ)) (fun _ : Fin 1 => 1))
        t (Fin.append y (fun _ => x)) ↔ y 0 < x := by
    simp only [evalAffine_append,Fin.sum_univ_one,eval_C,eval_one,neg_one_mul,one_mul]
    omega
  have hhead (y : Fin 1 → ℕ) : Fin.append y (fun _ => x : Fin 1 → ℕ) 0 = y 0 := by
    exact Fin.append_left y (fun _ => x) (0 : Fin 1)
  simp only [minimumFormula,Holds,eligibleFormula_spec hd hh hhw,hsmaller,hhead]
  constructor
  · rintro ⟨⟨_,hxA⟩,hn⟩
    have hmin := g_le_of_admissible hxA
    by_contra! hne
    apply hn
    refine ⟨fun _ => g h (k+1),fun _ => hgw,?_, g_lower hh k, g_succ_admissible hh k⟩
    change g h (k+1) < x
    omega
  · intro h
    subst x
    refine ⟨⟨g_lower hh k,g_succ_admissible hh k⟩,?_⟩
    rintro ⟨y,_,hlt,_,hA⟩
    exact (not_lt_of_ge (g_le_of_admissible hA)) hlt

/-- Once the preceding terms are polynomial on a progression, the next one
is eventually quasipolynomial in its progression parameter. -/
theorem quasipolynomial_next_on_progression (k : ℕ) (d : StepPolynomials k)
    (m r w N : ℕ) (hN : 2 ≤ N)
    (hm : ∀ t ≥ N, d.Models t (m*t+r) ∧ 1 ≤ m*t+r ∧ (m*t+r)<t^w ∧
      g (m*t+r) (k+1)<t^w) :
    EventuallyQuasipolynomial (fun t => g (m*t+r) (k+1)) := by
  apply quasipolynomial_of_singleton_formula _ (minimumFormula d) w N
  · intro t ht
    exact ⟨hN.trans ht,(hm t ht).2.2.2⟩
  · intro t ht x _
    obtain ⟨hs,hh,hw,hg⟩ := hm t ht
    exact minimumFormula_spec hs hh hw hg

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.collisionFormula_spec
#print axioms GreedyQuasipolynomial.quasipolynomial_next_on_progression
