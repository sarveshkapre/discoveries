import Sharing.Path.PairModel
import Sharing.Path.PathBounds

/-! # Transferring arbitrary perfect policies to graphs preserves the full law -/
namespace PairBridge
open Arrival Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {n d a : ℕ} [NeZero n] {E : Graph} {S : Team}

variable {I J : Type} [Fintype I] [Fintype J]

def good (D : Hyper.Policy n) (f : I → Hyper.Report n) (p : Prop) :=
  let view := fun (x : D.Outcome) (j : I) ↦ D.share (f j) x
  (p → ∃ decode : (∀ j : I, D.Alphabet (f j)) → Fin D.k,
    ∀ x, 0 < D.law.prob x → decode (view x) = D.secret x) ∧
  (¬ p → ∀ s v, margin (fun x ↦ (D.secret x,view x)) D.law.prob (s,v) =
    margin D.secret D.law.prob s * margin view D.law.prob v)

omit [NeZero n] in
theorem transport (D : Hyper.Policy n) {f : I → Hyper.Report n} {g : J → Hyper.Report n}
    (e : I ≃ J) (h : ∀ i, f i = g (e i)) {p : Prop} (ok : good D f p) : good D g p := by
  have fe : f = fun i ↦ g (e i) := funext h
  subst f
  let restrict := fun (w : (j : J) → D.Alphabet (g j)) (i : I) ↦ w (e i)
  have inj : Function.Injective restrict := by
    intro x y eq
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun eq i
  constructor
  · intro yes
    obtain ⟨decode,k⟩ := ok.1 yes
    exact ⟨fun v ↦ decode (restrict v),k⟩
  · intro no s v
    have k := ok.2 no s (restrict v)
    let u := fun (x : D.Outcome) (j : J) ↦ D.share (g j) x
    change margin (fun x ↦ (D.secret x,restrict (u x))) D.law.prob (s,restrict v) =
      margin D.secret D.law.prob s * margin (fun x ↦ restrict (u x)) D.law.prob (restrict v) at k
    change margin (fun x ↦ (D.secret x,u x)) D.law.prob (s,v) =
      margin D.secret D.law.prob s * margin u D.law.prob v
    simpa only [margin, Prod.mk.injEq, inj.eq_iff] using k

def lower (D : Hyper.Policy n) : Policy where
  Outcome := D.Outcome
  finiteOutcome := D.finiteOutcome
  k := D.k
  law := D.law
  secret := D.secret
  Alphabet r := D.Alphabet (pack n r)
  finiteAlphabet _ := D.finiteAlphabet _
  decidableAlphabet _ := D.decidableAlphabet _
  share r := D.share (pack n r)

theorem same_law (D : Hyper.Policy n)
    (ok : (Hyper.run D (edges n E)).perfect (Hyper.wins (edges n E))) :
    correct (run (lower D) E) E n := by
  intro S sub
  have orig : good D (fun i : castTeam n S ↦ Hyper.report (edges n E) i.val)
      (Hyper.wins (edges n E) (castTeam n S)) :=
    ⟨ok.2.1 _,ok.2.2 _⟩
  rw [same_win sub] at orig
  suffices good D (fun j : S ↦ pack n (report E j.val)) (wins E S) from this
  refine transport D (teamEquiv sub) ?_ orig
  intro i
  change Hyper.report (edges n E) i.val = pack n (report E i.val.val)
  rw [commutes E i.val.isLt,idx_fin]

theorem to_graph (fr : Network.Frame E n d a) {t : ℝ}
    (u : Hyper.universal n d t) : feasible E n t := by
  obtain ⟨D,p,k⟩ := u
  refine ⟨lower D,p,?_⟩
  intro f bf inj
  obtain ⟨ok,cap⟩ := k _ (valid (fr.pullback f bf inj))
  refine ⟨same_law D ok,?_⟩
  intro i hi
  change D.shareEntropy (pack n (report (pull E f) i)) ≤ t * D.secretEntropy
  rw [commutes _ hi]
  exact cap _

end
end PairBridge
