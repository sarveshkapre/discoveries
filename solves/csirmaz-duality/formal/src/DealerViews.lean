import PrivateLabels
import Mathlib.Tactic

/-! Exact privacy is preserved by observing a function of a private view.
A qualified view which identifies the row recovers its secret label. -/
namespace CsirmazAudit.Dealer

variable {Row : Type}

noncomputable def mass {View : Type} [DecidableEq View] (D : Dealer Row)
    (obs : Row → View) (v : View) : ℝ :=
  ∑ i : D.Seed, if obs (D.row i) = v then D.weight i else 0

theorem mass_pushforward {View Image : Type} [Fintype View] [DecidableEq View]
    [DecidableEq Image] (D : Dealer Row) (obs : Row → View) (f : View → Image) (v : Image) :
    D.mass (f ∘ obs) v = ∑ w : View, if f w = v then D.mass obs w else 0 := by
  classical
  unfold mass
  let term (w : View) (i : D.Seed) : ℝ :=
    if f w = v then (if obs (D.row i) = w then D.weight i else 0) else 0
  have exchange (w : View) : (if f w = v then
      ∑ i : D.Seed, if obs (D.row i) = w then D.weight i else 0 else 0) =
      ∑ i : D.Seed, term w i := by
    by_cases hw : f w = v <;> simp [term, hw]
  simp only [exchange]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (obs (D.row i))]
  · simp [term]
  · intro w _ hw
    simp [term, Ne.symm hw]
  · simp

theorem privacy_pushforward {View Image : Type} [Fintype View] [DecidableEq View]
    [DecidableEq Image] (D E : Dealer Row) (obs : Row → View) (f : View → Image)
    (private_view : ∀ w, D.mass obs w = E.mass obs w) :
    ∀ v, D.mass (f ∘ obs) v = E.mass (f ∘ obs) v := by
  intro v
  simp only [mass_pushforward, private_view]

theorem recover {Label View : Type} [Nonempty Label] (D : Label → Dealer Row)
    (obs : Row → View) (inj : Function.Injective obs)
    (disj : ∀ s t i j, (D s).row i = (D t).row j → s = t) :
    ∃ decode : View → Label, ∀ s i, decode (obs ((D s).row i)) = s := by
  classical
  let decode (v : View) : Label :=
    if h : ∃ s, ∃ i : (D s).Seed, obs ((D s).row i) = v then h.choose
    else Classical.arbitrary Label
  refine ⟨decode, ?_⟩
  intro s i
  have hit : ∃ t, ∃ j : (D t).Seed, obs ((D t).row j) = obs ((D s).row i) := ⟨s,i,rfl⟩
  simp only [decode, dif_pos hit]
  obtain ⟨j, hj⟩ := hit.choose_spec
  exact disj hit.choose s j i (inj hj)

#print axioms privacy_pushforward
#print axioms recover
end CsirmazAudit.Dealer
