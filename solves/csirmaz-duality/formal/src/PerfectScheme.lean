import SchemeEntropy

/-! A finite joint distribution of a secret and participant shares.
Privacy uses independence in the actual law; recovery is exact on the
support. The construction provides the stronger all-outcomes recovery. -/
namespace CsirmazAudit
open Real

structure FiniteScheme (P : Type) where
  Outcome : Type
  finiteOutcome : Fintype Outcome
  k : ℕ
  law : @FiniteLaw Outcome finiteOutcome
  secret : Outcome → Fin k
  Alphabet : P → Type
  finiteAlphabet : ∀ p, Fintype (Alphabet p)
  decidableAlphabet : ∀ p, DecidableEq (Alphabet p)
  share : (p : P) → Outcome → Alphabet p

attribute [instance] FiniteScheme.finiteOutcome FiniteScheme.finiteAlphabet
  FiniteScheme.decidableAlphabet

namespace FiniteScheme

variable {P : Type} (D : FiniteScheme P)

def observe (S : Finset P) (x : D.Outcome) (p : S) : D.Alphabet p.val := D.share p.val x

noncomputable def perfect (authorized : Finset P → Prop) : Prop :=
  2 ≤ D.k ∧
    (∀ S, authorized S → ∃ decode : (∀ p : S, D.Alphabet p.val) → Fin D.k,
      ∀ x, 0 < D.law.prob x → decode (D.observe S x) = D.secret x) ∧
    (∀ S, ¬authorized S → ∀ s v,
      margin (fun x ↦ (D.secret x, D.observe S x)) D.law.prob (s,v) =
        margin D.secret D.law.prob s * margin (D.observe S) D.law.prob v)

noncomputable def secretEntropy := entropy (margin D.secret D.law.prob)

noncomputable def shareEntropy (p : P) : ℝ :=
  entropy (margin (D.share p) D.law.prob)

end FiniteScheme

set_option maxHeartbeats 3000000 in
/-- From finite near-ideal rank laws to a finite perfect scheme with any
prescribed upper bound strictly above one on the share/secret entropy ratios. -/
theorem perfect_rank_scheme {P : Type} [Fintype P] [DecidableEq P]
    (r : Finset P → ℕ) (R : ℕ) (posR : 0 < R) (full : r Finset.univ = R)
    (cap : ∀ S, r S ≤ R) (atoms : ∀ p, r {p} ≤ 1)
    (approx : FiniteLawRankApproximable r) (η : ℝ) (posη : 0 < η) :
    ∃ D : FiniteScheme P, D.perfect (fun S ↦ r S = R) ∧
      0 < D.secretEntropy ∧ ∀ p, D.shareEntropy p ≤ (1 + η) * D.secretEntropy := by
  classical
  obtain ⟨a,n,k,C,d,hk,capacity,privacy,recover⟩ :=
    rank_primal r R posR full cap atoms (rank_approximation_of_laws r approx) η posη
  have kpos : 0 < k := by omega
  let alphabet (p : P) := Set.range (fun row : ↥C ↦ fun i ↦ row.val i p)
  let value (p : P) (x : ↥C) : alphabet p := ⟨_, Set.mem_range_self x⟩
  let D : FiniteScheme P :=
    ⟨Σ s : Fin k, (d s).Seed, inferInstance, k, Dealer.joint d kpos, Sigma.fst, (fun p ↦ ↥(alphabet p)),
      fun p ↦ inferInstanceAs (Fintype (alphabet p)),
      fun p ↦ inferInstanceAs (DecidableEq (alphabet p)),
      fun p x ↦ value p ((d x.1).row x.2)⟩
  have secret : D.secretEntropy = log k := Dealer.joint_secret_entropy d kpos
  refine ⟨D, ⟨hk, ?_, ?_⟩, ?_, ?_⟩
  · intro S h
    obtain ⟨dec, works⟩ := recover S h
    refine ⟨fun v ↦ dec (fun i p ↦ (v p).val i), ?_⟩
    intro x _
    exact works x.1 x.2
  · intro S h s v
    let view (row : ↥C) (p : S) : alphabet p.val := value p.val row
    let forget (y : ∀ p : S, alphabet p.val) (i : Fin n) (p : S) : Fin a := (y p).val i
    have injective : Function.Injective forget := by
      intro x y eq
      funext p
      exact Subtype.ext (funext fun i ↦ congrFun (congrFun eq i) p)
    have same (s t : Fin k) (v : ∀ p : S, alphabet p.val) :
        (d s).mass view v = (d t).mass view v := by
      have old := privacy S h s t (forget v)
      have mass_eq (u : Fin k) : (d u).mass view v = (d u).mass
          (fun row : ↥C ↦ restrictRow S ∘ row.val) (forget v) := by
        unfold Dealer.mass
        apply Finset.sum_congr rfl
        intro i _
        change (if view ((d u).row i) = v then _ else _) =
          (if forget (view ((d u).row i)) = forget v then _ else _)
        simp only [injective.eq_iff]
      rw [mass_eq, mass_eq]
      exact old
    exact Dealer.independence d kpos view same s v
  · rw [secret]
    exact log_pos (show (1 : ℝ) < k by exact_mod_cast (show 1 < k by omega))
  · intro p
    rw [secret]
    exact (Dealer.joint_share_entropy d kpos (value p)).trans (capacity p)

#print axioms perfect_rank_scheme
end CsirmazAudit
