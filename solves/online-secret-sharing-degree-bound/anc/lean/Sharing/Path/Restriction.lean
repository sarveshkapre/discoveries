import Sharing.Path.Entropy
import Sharing.Path.Placements

/-! # Restriction to an induced graph

The full distribution survives restriction, including decoding on the support.
Using the extended-real infimum keeps the monotonicity argument independent
of any construction or attainment assumption.
-/
namespace Arrival
open Finset CsirmazAudit
noncomputable section
open scoped Classical

private def validView (D : Policy) (S : Team) (f : S → ℕ × Graph) (ok : Prop) :=
  let view := fun (x : D.Outcome) (i : S) ↦ D.share (f i) x
  (ok → ∃ decode : (∀ i : S, D.Alphabet (f i)) → Fin D.k,
    ∀ x, 0 < D.law.prob x → decode (view x) = D.secret x) ∧
  (¬ ok → ∀ s v, margin (fun x ↦ (D.secret x,view x)) D.law.prob (s,v) =
    margin D.secret D.law.prob s * margin view D.law.prob v)

private theorem reports_eq {k : ℕ} {G L : Graph}
    (e : agrees G L k) {i : ℕ} (hi : i < k) : report G i = report L i := by
  unfold report
  congr 1
  funext u v
  exact propext ⟨fun ⟨l,r,a⟩ ↦ ⟨l,r,(e u v (by omega) (by omega)).mp a⟩,
    fun ⟨l,r,a⟩ ↦ ⟨l,r,(e u v (by omega) (by omega)).mpr a⟩⟩

theorem achieves.restrict {G L : Graph} {n k : ℕ} {D : Policy} {t : ℝ}
    (h : achieves D G n t) (b : Fits G n L k) : achieves D L k t := by
  refine ⟨h.1,?_⟩
  intro f bf inj
  have ord : Fits L k (pull L f) k := ⟨f,bf,inj,fun _ _ _ _ ↦ Iff.rfl⟩
  obtain ⟨kn,g,bg,ig,e⟩ := (b.trans ord).extend
  obtain ⟨ok,cap⟩ := h.2 g bg ig
  constructor
  · intro S sub
    have good : validView D S (fun i ↦ report (pull G g) i) (wins (pull G g) S) :=
      ok S (sub.trans (range_mono kn))
    have same : (fun i : S ↦ report (pull G g) i) = (fun i : S ↦ report (pull L f) i) :=
      funext (fun i ↦ reports_eq e (mem_range.mp (sub i.property)))
    rw [same, e.win S sub] at good
    exact good
  · intro i hi
    have upper : D.shareEntropy (report (pull G g) i) ≤ t * D.secretEntropy :=
      cap i (lt_of_lt_of_le hi kn)
    rw [reports_eq e hi] at upper
    exact upper

/-- The infimum of feasible normalized caps. For the empty set the value is +∞. -/
def complexity (G : Graph) (n : ℕ) : EReal := ⨅ t ∈ feasible G n, (t : EReal)

theorem Fits.mono {G L : Graph} {n k : ℕ} (b : Fits G n L k) :
    complexity L k ≤ complexity G n := by
  unfold complexity
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  obtain ⟨D,h⟩ := ht
  exact iInf₂_le t (show t ∈ feasible L k from ⟨D,h.restrict b⟩)

theorem path_le_cycle (n : ℕ) : complexity path n ≤ complexity (cycle (n+1)) (n+1) :=
  (path_in_cycle n).mono

end
end Arrival
