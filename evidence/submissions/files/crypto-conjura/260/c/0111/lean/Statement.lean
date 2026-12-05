import CircleAccess
import CircleEntropyProfile

namespace CircleFiniteProbability

open CircleAccess

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  {V : Fin 8 → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The original circle access rule on an arbitrary finite probability law.
Recovery is required on the support, privacy is independence of each
unauthorized view from the secret, and the secret is sampled uniformly. -/
structure PerfectCircleLaw (p : Law Ω) (x : ∀ i, Ω → V i) : Prop where
  recover : ∀ m : Fin 128, CircleAccess.qualified m.val = true →
    ∀ v w : Ω, 0 < p.weight v → 0 < p.weight w →
      observe x (coalition m.val) v = observe x (coalition m.val) w → x 7 v = x 7 w
  privateView : ∀ m : Fin 128, CircleAccess.qualified m.val = false →
    ∀ (a : (i : coalition m.val) → V i) (s : V 7),
      (p.map (fun w => (observe x (coalition m.val) w,x 7 w))).weight (a,s) =
        (p.map (observe x (coalition m.val))).weight a * (p.map (x 7)).weight s
  uniformSecret : ∀ s : V 7, (p.map (x 7)).weight s = (Fintype.card (V 7) : ℝ)⁻¹

/-- Every finite perfect scheme needs a largest share of at least 50/33
times the secret size. The seven alphabets may differ. -/
def CircleLowerBound.{u} : Prop :=
  ∀ {Ω : Type u} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {V : Fin 8 → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (p : Law Ω) (x : ∀ i, Ω → V i), PerfectCircleLaw p x →
    ∀ largest : ℝ, (∀ i : Fin 8, i.val < 7 → Real.log (Fintype.card (V i)) ≤ largest) →
    1 < Fintype.card (V 7) → (50 / 33 : ℝ) ≤ largest / Real.log (Fintype.card (V 7))

end CircleFiniteProbability
