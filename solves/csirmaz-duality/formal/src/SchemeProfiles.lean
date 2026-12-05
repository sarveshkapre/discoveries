import ShannonFinite
import PerfectScheme

/-! The entropy profile of a finite scheme on its share coordinates
and one extra coordinate for the secret. -/
namespace CsirmazAudit
open Finset

namespace FiniteScheme
variable {P : Type} (D : FiniteScheme P)

def observations : ObservationLaw (Option P) where
  Row := D.Outcome
  finiteRow := D.finiteOutcome
  law := D.law
  Alphabet
    | none => Fin D.k
    | some p => D.Alphabet p
  finiteAlphabet
    | none => inferInstance
    | some p => D.finiteAlphabet p
  eqAlphabet
    | none => inferInstance
    | some p => D.decidableAlphabet p
  coordinate
    | none => D.secret
    | some p => D.share p

theorem observation_secret [DecidableEq P] :
    D.observations.profile {none} = D.secretEntropy :=
  D.observations.profile_singleton none

theorem observation_share [DecidableEq P] (p : P) :
    D.observations.profile {some p} = D.shareEntropy p :=
  D.observations.profile_singleton (some p)

theorem observation_view [DecidableEq P] (S : Finset P) :
    D.observations.profile (S.image some) = entropy (margin (D.observe S) D.law.prob) :=
  (D.observations.profile_reindex some S).symm

private theorem observation_view_secret [DecidableEq P] (S : Finset P) :
    D.observations.profile (insert none (S.image some)) =
      entropy (margin (fun x ↦ (D.secret x, D.observe S x)) D.law.prob) := by
  rw [ObservationLaw.profile_insert]
  let e : (Fin D.k × ((i : S) → D.Alphabet i.val)) ↪
      (((i : S.image some) → D.observations.Alphabet i.val) × Fin D.k) :=
    ⟨fun z ↦ (fun i ↦
        match eq : i.val with
        | none => False.elim (by simpa [eq] using i.property)
        | some p => z.2 ⟨p, by simpa [eq] using i.property⟩, z.1),
      fun x y eq ↦ Prod.ext (congrArg Prod.snd eq) (funext fun i ↦
        congrFun (congrArg Prod.fst eq) ⟨some i.val, mem_image_of_mem some i.property⟩)⟩
  have eq : (fun x ↦ (D.observations.restrict (S.image some) x, D.observations.coordinate none x)) =
      e ∘ (fun x ↦ (D.secret x, D.observe S x)) := by
    funext x
    apply Prod.ext
    · funext ⟨i,hi⟩
      cases i
      · simp at hi
      · rfl
    · rfl
  rw [eq]
  exact entropy_margin_embedding _ e _

theorem observation_access [DecidableEq P] {auth : Finset P → Prop}
    [DecidablePred auth] (perfect : D.perfect auth) (S : Finset P) :
    D.observations.profile (insert none (S.image some)) =
      D.observations.profile (S.image some) + if auth S then 0 else D.secretEntropy := by
  rw [D.observation_view, D.observation_view_secret]
  by_cases access : auth S
  · obtain ⟨decode,exactly⟩ := perfect.2.1 S access
    let e : ((i : S) → D.Alphabet i.val) ↪ (Fin D.k × ((i : S) → D.Alphabet i.val)) :=
      ⟨fun v ↦ (decode v,v), fun _ _ eq ↦ congrArg Prod.snd eq⟩
    have same :
        margin (fun x ↦ (D.secret x,D.observe S x)) D.law.prob =
          margin (e ∘ D.observe S) D.law.prob := by
      funext v
      unfold margin
      apply Finset.sum_congr rfl
      intro x _
      rcases eq_or_lt_of_le (D.law.nonneg x) with m | m
      · simp [← m]
      · have aux : (D.secret x,D.observe S x) = e (D.observe S x) :=
          Prod.ext ((exactly x m).symm) rfl
        simp only [aux, Function.comp_apply]
    rw [if_pos access, add_zero, same]
    exact entropy_margin_embedding _ e _
  · have same : margin (fun x ↦ (D.secret x,D.observe S x)) D.law.prob =
      fun z ↦ margin D.secret D.law.prob z.1 * margin (D.observe S) D.law.prob z.2 :=
      funext fun ⟨s,v⟩ ↦ perfect.2.2 S access s v
    rw [if_neg access, same, entropy_prod _ _ ((margin_total _ _).trans D.law.total)
      ((margin_total _ _).trans D.law.total), add_comm]
    rfl

end FiniteScheme

def groupedSet {P Q : Type} [Fintype P] [DecidableEq Q] (group : P → Q) (S : Finset Q) :
    Finset P := univ.filter (fun p ↦ group p ∈ S)

def ObservationLaw.group {P Q : Type} [Fintype P] [DecidableEq P] [DecidableEq Q] (D : ObservationLaw P)
    (group : P → Q) : ObservationLaw Q where
  Row := D.Row
  finiteRow := D.finiteRow
  law := D.law
  Alphabet q := (i : (univ.filter (fun p ↦ group p = q) : Finset P)) → D.Alphabet i.val
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate q := D.restrict (univ.filter (fun p ↦ group p = q))

theorem ObservationLaw.profile_group {P Q : Type} [Fintype P] [DecidableEq P] [DecidableEq Q]
    (D : ObservationLaw P) (group : P → Q) (S : Finset Q) :
    (D.group group).profile S = D.profile (groupedSet group S) := by
  let e : ((i : groupedSet group S) → D.Alphabet i.val) ↪ ((j : S) → (D.group group).Alphabet j.val) :=
    ⟨fun x j i ↦ x ⟨i.val, by
      have eq := (mem_filter.mp i.property).2
      simpa [groupedSet,eq] using j.property⟩, fun x y eq ↦ by
        funext i
        have hs : group i.val ∈ S := (mem_filter.mp i.property).2
        have hg : i.val ∈ univ.filter (fun p ↦ group p = group i.val) := by simp
        exact congrFun (congrFun eq (⟨group i.val,hs⟩ : S)) ⟨i.val,hg⟩⟩
  exact entropy_margin_embedding (D.restrict _) e D.law.prob

#print axioms FiniteScheme.observation_access
#print axioms ObservationLaw.profile_group
end CsirmazAudit
