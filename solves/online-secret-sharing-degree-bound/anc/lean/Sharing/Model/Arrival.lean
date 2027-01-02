import Sharing.Model.FiniteEntropy

/-! # Policies on a graph revealed in arrival order

Arrival numbers and hidden positions are zero-based. A complete order maps the first
n arrival numbers injectively into the first n positions. The continuation outside
that range is immaterial. The only inputs to the policy are the time and the edges
seen so far, labeled by arrival numbers. All the shares use a common probability law.
-/
namespace Arrival

open CsirmazAudit Finset
noncomputable section
open scoped Classical

abbrev Graph := ℕ → ℕ → Prop
abbrev Team := Finset ℕ

/-- An ordered induced copy of the graph H on the first k arrival numbers. -/
def Fits (G : Graph) (n : ℕ) (H : Graph) (k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, i < k → f i < n) ∧
    (∀ i j, i < k → j < k → f i = f j → i = j) ∧
    ∀ i j, i < k → j < k → (G (f i) (f j) ↔ H i j)

/-- A valid prefix is always realizable in a complete arrival order. -/
theorem complete {n k : ℕ} (f : ℕ → ℕ) (hk : k ≤ n)
    (bound : ∀ i, i < k → f i < n)
    (inj : ∀ i j, i < k → j < k → f i = f j → i = j) :
    ∃ g : ℕ → ℕ, (∀ i, i < n → g i < n) ∧
      (∀ i j, i < n → j < n → g i = g j → i = j) ∧ ∀ i, i < k → g i = f i := by
  by_cases e : k = n
  · subst k
    exact ⟨f, bound, inj, fun _ _ ↦ rfl⟩
  have lt : #((range k).image f) < #(range n) := by
    apply lt_of_le_of_lt card_image_le
    simpa using (show k < n by omega)
  obtain ⟨a, ha, fresh⟩ := exists_mem_notMem_of_card_lt_card lt
  have diff (i) (h : i < k) : f i ≠ a :=
    fun he ↦ fresh (mem_image.mpr ⟨i,mem_range.mpr h,he⟩)
  let f' := fun i ↦ if i < k then f i else a
  have bound' : ∀ i, i < k+1 → f' i < n := by
    intro i hi
    unfold f'
    split
    · exact bound i (by assumption)
    · exact mem_range.mp ha
  have inj' : ∀ i j, i < k+1 → j < k+1 → f' i = f' j → i = j := by
    intro i j hi hj he
    unfold f' at he
    split_ifs at he with u v v
    · exact inj i j u v he
    · exact False.elim (diff i u he)
    · exact False.elim (diff j v he.symm)
    · omega
  obtain ⟨g,b,c,ext⟩ := complete f' (by omega : k+1 ≤ n) bound' inj'
  exact ⟨g,b,c, fun i hi ↦ (ext i (by omega)).trans (if_pos hi)⟩
termination_by n-k

theorem Fits.trans {G H K : Graph} {n k r : ℕ}
    (a : Fits G n H k) (b : Fits H k K r) : Fits G n K r := by
  obtain ⟨f,bf,if',ef⟩ := a
  obtain ⟨g,bg,ig,eg⟩ := b
  exact ⟨f ∘ g, fun i hi ↦ bf _ (bg _ hi),
    fun i j hi hj eq ↦ ig i j hi hj (if' _ _ (bg _ hi) (bg _ hj) eq),
    fun i j hi hj ↦ (ef _ _ (bg _ hi) (bg _ hj)).trans (eg _ _ hi hj)⟩

def pull (G : Graph) (f : ℕ → ℕ) : Graph := fun i j ↦ G (f i) (f j)

def agrees (H K : Graph) (k : ℕ) :=
  ∀ i j, i < k → j < k → (H i j ↔ K i j)

theorem Fits.extend {G H : Graph} {n k : ℕ} (a : Fits G n H k) :
    k ≤ n ∧ ∃ f : ℕ → ℕ, (∀ i, i < n → f i < n) ∧
      (∀ i j, i < n → j < n → f i = f j → i = j) ∧ agrees (pull G f) H k := by
  obtain ⟨f,bf,inj,ef⟩ := a
  have hk : k ≤ n := by
    rw [← card_range k, ← card_range n]
    exact card_le_card_of_injOn f (fun i hi ↦ mem_range.mpr (bf i (mem_range.mp hi)))
      (fun i hi j hj ↦ inj i j (mem_range.mp hi) (mem_range.mp hj))
  obtain ⟨g,bg,ig,eg⟩ := complete f hk bf inj
  refine ⟨hk,g,bg,ig,?_⟩
  intro i j hi hj
  simpa only [pull, eg i hi, eg j hj] using (show G (g i) (g j) ↔ H i j by
    rw [eg i hi,eg j hj]; exact ef i j hi hj)

abbrev Policy := FiniteScheme (ℕ × Graph)

def report (G : Graph) (t : ℕ) : ℕ × Graph :=
  (t, fun i j ↦ i ≤ t ∧ j ≤ t ∧ G i j)

def run (D : Policy) (G : Graph) : FiniteScheme ℕ where
  Outcome := D.Outcome
  finiteOutcome := D.finiteOutcome
  k := D.k
  law := D.law
  secret := D.secret
  Alphabet i := D.Alphabet (report G i)
  finiteAlphabet _ := D.finiteAlphabet _
  decidableAlphabet _ := D.decidableAlphabet _
  share i := D.share (report G i)

def wins (G : Graph) (S : Team) : Prop := ∃ i ∈ S, ∃ j ∈ S, G i j

/-- Perfect recovery on the support and statistical independence for all other teams. -/
def correct (F : FiniteScheme ℕ) (G : Graph) (n : ℕ) :=
  ∀ S ⊆ range n,
    (wins G S → ∃ decode : (∀ p : S, F.Alphabet p.val) → Fin F.k,
      ∀ x, 0 < F.law.prob x → decode (F.observe S x) = F.secret x) ∧
    (¬ wins G S → ∀ s v,
      margin (fun x ↦ (F.secret x,F.observe S x)) F.law.prob (s,v) =
        margin F.secret F.law.prob s * margin (F.observe S) F.law.prob v)

/-- Test *only* full orders. Identical prefixes agree by the definition of report. -/
def achieves (D : Policy) (G : Graph) (n : ℕ) (t : ℝ) :=
  0 < D.secretEntropy ∧ ∀ f : ℕ → ℕ, (∀ i, i < n → f i < n) →
    (∀ i j, i < n → j < n → f i = f j → i = j) →
    correct (run D (pull G f)) (pull G f) n ∧
      ∀ i, i < n → (run D (pull G f)).shareEntropy i ≤ t * D.secretEntropy

/-- Quantifying over schemes avoids assuming an optimum is attained. -/
def feasible (G : Graph) (n : ℕ) : Set ℝ := {t | ∃ D, achieves D G n t}

def H (D : Policy) (G : Graph) (S : Team) :=
  (run D G).observations.profile (S.image some)

theorem agrees.entropy {G K : Graph} {k : ℕ} (a : agrees G K k) (D : Policy)
    {S : Team} (h : S ⊆ range k) : H D G S = H D K S := by
  have key (t : ℕ) (ht : t ∈ S) : report G t = report K t := by
    have u := mem_range.mp (h ht)
    unfold report
    congr 1
    funext i j
    exact propext ⟨fun ⟨l,r,e⟩ ↦ ⟨l,r,(a i j (by omega) (by omega)).mp e⟩,
      fun ⟨l,r,e⟩ ↦ ⟨l,r,(a i j (by omega) (by omega)).mpr e⟩⟩
  have as_image (E : Graph) :
      H D E S = D.observations.profile (S.image (fun i ↦ some (report E i))) := by
    unfold H
    rw [FiniteScheme.observation_view]
    exact D.observations.profile_reindex (fun i ↦ some (report E i)) S
  rw [as_image G,as_image K]
  congr 1
  exact image_congr (fun t ht ↦ congrArg some (key t ht))

end
end Arrival
