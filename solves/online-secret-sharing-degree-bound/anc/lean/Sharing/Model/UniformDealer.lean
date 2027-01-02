import Sharing.Model.Policy

/-! # From packet equalities to perfect sharing

A common finite secret and seed give a law for every public report.
For a winning team, equal observations force equal secrets. For a losing
team, a translation of the seed sends every observation to an identical
one for any other secret. These hypotheses concern the whole team at once.
-/
namespace Hyper
open CsirmazAudit Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {K R : Type} {W : Report n → Type}
    {T : Family n} {I : Edge n}

def Agrees (send : (i : Report n) → K → R → W i) (T : Family n) (I : Edge n) (s t : K) (r r' : R) :=
  ∀ v ∈ I, send (report T v) s r = send (report T v) t r'

variable [Fintype K] [Nonempty K] [Fintype R] [Nonempty R] [∀ i, Fintype (W i)]
    (send : (i : Report n) → K → R → W i)

def uniformDealer (s : Fin (Fintype.card K)) : Dealer ((i : Report n) → W i) where
  Seed := R
  finiteSeed := inferInstance
  weight _ := 1 / (Fintype.card R : ℝ)
  row r a := send a ((Fintype.equivFin K).symm s) r
  nonneg _ := by positivity
  normalized := by
    have ne : (Fintype.card R : ℝ) ≠ 0 := by positivity
    rw [sum_const,card_univ,nsmul_eq_mul]
    field_simp

def uniformPolicy : Policy n where
  Outcome := Σ s, (uniformDealer send s).Seed
  finiteOutcome := inferInstance
  k := Fintype.card K
  law := Dealer.joint (uniformDealer send) Fintype.card_pos
  secret := Sigma.fst
  Alphabet := W
  finiteAlphabet a := inferInstanceAs (Fintype (W a))
  decidableAlphabet a := inferInstanceAs (DecidableEq (W a))
  share a x := (uniformDealer send x.1).row x.2 a

omit [NeZero n] in
theorem uniform_mass (s : Fin (uniformPolicy send).k) :
    margin (uniformPolicy send).secret (uniformPolicy send).law.prob s =
       1 / ((uniformPolicy send).k : ℝ) :=
  Dealer.joint_secret_mass (uniformDealer send) Fintype.card_pos s

theorem perfect_of_translation [AddGroup R] (key : 2 ≤ Fintype.card K)
    (recover : ∀ I, wins T I → ∀ s t r r', Agrees send T I s t r r' → s = t)
    (hide : ∀ I, ¬wins T I → ∀ s t, ∃ u, ∀ r, Agrees send T I s t r (r+u)) :
    (run (uniformPolicy send) T).perfect (wins T) := by
  refine ⟨key,?_,?_⟩
  · intro S yes
    let D := run (uniformPolicy send) T
    let view := D.observe S
    have unique (x y : D.Outcome) (e : view x = view y) : D.secret x = D.secret y := by
      apply (Fintype.equivFin K).symm.injective
      exact recover S yes _ _ x.2 y.2 (fun i hi ↦ congrFun e ⟨i,hi⟩)
    let zero : Fin D.k := ⟨0,Fintype.card_pos⟩
    refine ⟨fun y ↦ if a : ∃ x, view x = y then D.secret a.choose else zero, ?_⟩
    intro x _
    have q : ∃ y, view y = view x := ⟨x,rfl⟩
    change (if a : ∃ y, view y = view x then D.secret a.choose else zero) = D.secret x
    rw [dif_pos q]
    exact unique _ _ q.choose_spec
  · intro S no s y
    let f : ((a : Report n) → W a) → ((i : S) → W (report T i.val)) :=
      fun x i ↦ x (report T i.val)
    refine @Dealer.independence _ _ (uniformDealer send)
        ((i : S) → W (report T i.val)) inferInstance Fintype.card_pos f ?_ s y
    intro u w y
    obtain ⟨t,ht⟩ := hide S no ((Fintype.equivFin K).symm u) ((Fintype.equivFin K).symm w)
    unfold Dealer.mass
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
    intro r
    have q : f ((uniformDealer send u).row r) = f ((uniformDealer send w).row (r+t)) :=
      funext fun i ↦ ht r _ i.property
    rw [q]
    rfl

end
end Hyper
