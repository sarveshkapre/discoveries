import GeneralSearch

open Polynomial GreedyQuasipolynomial GreedyQuasipolynomial.BoundedPresburger
namespace BoundedGreedy

/-- The bounded parametric formula for the next greedy term. Its first conjunct
tests admissibility, and its second excludes smaller eligible values. -/
noncomputable def nextFormula {k : ℕ} (G : ℕ) (d : StepPolynomials k) : Formula 1 :=
  .and (eligible G d (0 : Fin 1))
    (.not (.ex (m:=1)
      (.and (.nonneg (C (-1 : ℤ))
        (Fin.append (fun _ : Fin 1 => C (-1 : ℤ)) (fun _ : Fin 1 => 1)))
        (eligible G d (0 : Fin (1+1))))))

theorem nextFormula_spec {k t h w x G : ℕ} (hG : 1 ≤ G) {d : StepPolynomials k}
    (hd : Model G d t h) (hh : 1 ≤ h) (hhw : h < t^w)
    (hgw : gamma G h (k+1) < t^w) :
    Holds (nextFormula G d) t w (fun _ => x) ↔ x = gamma G h (k+1) := by
  have hsmaller (y : Fin 1 → ℕ) :
      0 ≤ evalAffine (C (-1:ℤ)) (Fin.append (fun _ : Fin 1 => C (-1 : ℤ)) (fun _ : Fin 1 => 1))
        t (Fin.append y (fun _ => x)) ↔ y 0 < x := by
    simp only [evalAffine_append,Fin.sum_univ_one,eval_C,eval_one,neg_one_mul,one_mul]
    omega
  have hhead (y : Fin 1 → ℕ) : Fin.append y (fun _ => x : Fin 1 → ℕ) 0 = y 0 := by
    exact Fin.append_left y (fun _ => x) (0 : Fin 1)
  simp only [nextFormula,Holds,eligible_spec hd hG hh hhw,hsmaller,hhead]
  constructor
  · rintro ⟨⟨_,hxA⟩,hn⟩
    have hmin := gamma_min hG hh hxA
    by_contra! hne
    apply hn
    refine ⟨fun _ => gamma G h (k+1),fun _ => hgw,?_, gamma_lower hG hh k, gamma_valid hG hh k⟩
    change gamma G h (k+1) < x
    omega
  · intro h
    subst x
    refine ⟨⟨gamma_lower hG hh k,gamma_valid hG hh k⟩,?_⟩
    rintro ⟨y,_,hlt,_,hA⟩
    exact (not_lt_of_ge (gamma_min hG hh hA)) hlt

/-- Once the preceding terms are polynomial on a progression, the next one
is eventually quasipolynomial in its progression parameter. -/
theorem eqp_next {G : ℕ} (hG : 1 ≤ G) (k : ℕ) (d : StepPolynomials k)
    (m r w N : ℕ) (hN : 2 ≤ N)
    (hm : ∀ t ≥ N, Model G d t (m*t+r) ∧ 1 ≤ m*t+r ∧ (m*t+r)<t^w ∧
      gamma G (m*t+r) (k+1)<t^w) :
    EventuallyQuasipolynomial (fun t => gamma G (m*t+r) (k+1)) := by
  apply quasipolynomial_of_singleton_formula _ (nextFormula G d) w N
  · intro t ht
    exact ⟨hN.trans ht,(hm t ht).2.2.2⟩
  · intro t ht x _
    obtain ⟨hs,hh,hw,hg⟩ := hm t ht
    exact nextFormula_spec hG hs hh hw hg

end BoundedGreedy

#print axioms BoundedGreedy.eqp_next
