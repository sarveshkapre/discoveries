import Ranked.Route
import Ranked.Matching
import Ranked.Ewens

/-!
# The product probability space

There are two kinds of indices. Each tree address reads an independent
probability row. Each pair (arrival, depth) reads an independent uniform
point. The unused half of each coordinate lets us use one product type.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked.Sample

abbrev Index := Host × (Address ⊕ (ℕ × ℕ))
abbrev Space := Index → Mark
abbrev law := iid Index (uniform.prod pd)

def atNode (k : Key) : Index := (k.1,.inl k.2)
def atDraw (a : Host) (n d : ℕ) : Index := (a,.inr (n,d))

def rows : Array Space := fun k ω => (ω (atNode k)).2

def coin (a : Host) (n d : ℕ) (ω : Space) := (ω (atDraw a n d)).1

def environment (a : Host) (ω : Space) (v : Address) := rows (a,v) ω

def points (a : Host) (n : ℕ) (ω : Space) (d : ℕ) := coin a n d ω

def rays : Rays Space := fun a n ω => draw (environment a ω) (points a n ω)

theorem split_law : Splits law pd rows := by
  refine ⟨fun k => ?_,fun k => (measurable_pi_apply (atNode k)).snd,?_,pd_deletion⟩
  · exact measurePreserving_snd.hasLaw.comp (iid_law (atNode k))
  · have e : Function.Injective atNode := by
      rintro ⟨a,v⟩ ⟨b,w⟩ h
      simpa [atNode] using h
    exact ((iid_independent (ν := uniform.prod pd)).precomp e).comp
      (fun _ => Prod.snd) (fun _ => measurable_snd)

theorem row_valid (k : Key) : ∀ᵐ ω ∂law, Valid (rows k ω) :=
  ((split_law.law k).measurePreserving (split_law.meas k)).quasiMeasurePreserving.ae pd_valid

theorem uniform_law (a : Host) (n d : ℕ) : HasLaw (coin a n d) uniform law :=
  measurePreserving_fst.hasLaw.comp (iid_law (atDraw a n d))

theorem visible_row {T : Set Index} {k : Key} (h : atNode k ∈ T) :
    Measurable[dataAt T] (rows k) := (read_at h).snd

theorem visible_coin {T : Set Index} {a : Host} {n d : ℕ} (h : atDraw a n d ∈ T) :
    Measurable[dataAt T] (coin a n d) := (read_at h).fst

theorem visible_ray {T : Set Index} (a : Host) (n : ℕ)
    (s : ∀ v, atNode (a,v) ∈ T) (t : ∀ j, atDraw a n j ∈ T) :
    Measurable[dataAt T] (rays a n) := by
  let _ : MeasurableSpace Space := dataAt T
  exact draw_meas (W := environment a) (U := points a n)
    (fun v => visible_row (s v)) (fun j => visible_coin (t j))

theorem ray_meas (a : Host) (n : ℕ) : Measurable (rays a n) :=
  (visible_ray (T := Set.univ) a n (fun _ => mem_univ _) (fun _ => mem_univ _)).mono
    (data_le _) le_rfl

def side (a : Host) : Set Index := {k | k.1 = a}

theorem side_meas (a : Host) : Measurable[dataAt (side a)] (stream rays a) := by
  let _ : MeasurableSpace Space := dataAt (side a)
  exact measurable_pi_iff.mpr fun n => visible_ray a n (fun _ => rfl) (fun _ => rfl)

theorem independent : IndepFun (stream rays 0) (stream rays 1) law := by
  apply data_independent (side_meas _) (side_meas _)
  exact disjoint_left.mpr fun _ h k => zero_ne_one ((Eq.symm h).trans k)

/-- Exclude just one coordinate, the current particle's mark at depth d. -/
def seen (a : Host) (n d : ℕ) : Set Index := {atDraw a n d}ᶜ

theorem included (a : Host) (n d : ℕ) (k : Key) : atNode k ∈ seen a n d := by
  simp [atNode, seen, atDraw]

theorem history_le (a : Host) (n d : ℕ) :
    history rows rays a n ≤ dataAt (seen a n d) := by
  refine sup_le (iSup₂_le fun k _ => measurable_iff_comap_le.mp
    (visible_row (included a n d k))) (iSup₂_le fun i hi => ?_)
  apply measurable_iff_comap_le.mp
  refine visible_ray a i (fun v => included _ _ _ _) (fun j => ?_)
  have ne : i ≠ n := (show i < n from hi).ne
  simp [seen, atDraw, ne]

theorem prefix_meas (a : Host) (n : ℕ) (v : Address) :
    MeasurableSet[dataAt (seen a n v.length)] {ω | visits (rays a n ω) v} := by
  let _ : MeasurableSpace Space := dataAt (seen a n v.length)
  have m : Measurable fun ω => walk (environment a ω) (points a n ω) v.length := by
    refine walk_meas (W := environment a) (U := points a n)
      (fun t => visible_row (included a n v.length (a,t))) v.length
      (fun k hk => visible_coin (a := a) (n := n) (d := k) ?_)
    simp [seen, atDraw, hk.ne]
  simp only [rays, draw_hit]
  exact measurableSet_eq_fun m measurable_const

end Ranked.Sample
