import Coverage

/-!
# From arbitrary seatings to the finite certificate

Work with the full cycle before choosing an origin. Rotation preserves the edge set.
The theorem `faithful` transports both the access rule and the information available
at each arrival. This part depends on neither the field nor the certificate tables.
-/


namespace Seven.History

/-- The later endpoint is the time of the report. The earlier endpoint is the
    neighbour that the arriving participant reveals. Neither is a seat label. -/
def report (a b : ℕ) := (max a b, min a b)

def walk (a : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | b :: l => report a b :: walk b l

def ring : List ℕ → Finset (ℕ × ℕ)
  | [] => ∅
  | a :: l => (walk a (l ++ [a])).toFinset

def transcript (t : ℕ) (q : List ℕ) :=
  (ring q).filter (fun e => e.1 ≤ t)

theorem walk_split (a b : ℕ) (l r : List ℕ) :
    walk a (l ++ b :: r) = walk a (l ++ [b]) ++ walk b r := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons c l ih => simp [walk, ih c]

theorem reroot (a : ℕ) (l : List ℕ) : ring (a :: l) = ring (l ++ [a]) := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [List.cons_append, ring, List.append_assoc, List.nil_append]
    rw [walk_split b a l [b]]
    simp [walk, Finset.union_comm]

theorem rotate (l r : List ℕ) : ring (l ++ r) = ring (r ++ l) := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, reroot, List.append_assoc, ih]
    simp

theorem invariant {q q' : List ℕ} (h : q.IsRotated q') : ring q = ring q' := by
  obtain ⟨n, le, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take le, rotate, List.take_append_drop]

theorem report_eq (a b c d : ℕ) :
    report a b = report c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [report, Prod.mk.injEq]
  omega

theorem shape {p : List ℕ} (hp : valid p) :
    ∃ a b c d e f, p = [a, b, c, d, e, f] ∧ ([a, b, c, d, e, f, 6] : List ℕ).Nodup := by
  have len : p.length = 6 := hp.length_eq
  have nd : (p ++ [6]).Nodup := (hp.append_right [6]).nodup_iff.mpr (by decide)
  obtain ⟨a, b, c, d, e, f, rfl⟩ : ∃ a b c d e f, p = [a, b, c, d, e, f] := by
    obtain _ | ⟨a, p⟩ := p <;> simp at len
    obtain _ | ⟨b, p⟩ := p <;> simp at len
    obtain _ | ⟨c, p⟩ := p <;> simp at len
    obtain _ | ⟨d, p⟩ := p <;> simp at len
    obtain _ | ⟨e, p⟩ := p <;> simp at len
    obtain _ | ⟨f, p⟩ := p <;> simp at len
    subst p
    exact ⟨a, b, c, d, e, f, rfl⟩
  exact ⟨a, b, c, d, e, f, rfl, nd⟩

theorem no_repetition {a b c d e f : ℕ} (hn : [a, b, c, d, e, f, 6].Nodup) :
    (walk a [b, c, d, e, f, 6, a]).Nodup := by
  simp only [walk, List.nodup_cons, List.mem_cons, List.not_mem_nil, report_eq] at *
  grind

def weight (e : ℕ × ℕ) : ℕ := 2 ^ (7 * e.1 + e.2)

theorem walk_value (t a : ℕ) (l : List ℕ) :
    visible t (a :: l) =
      ((walk a l).map (fun e => if e.1 ≤ t then weight e else 0)).sum := by
  induction l generalizing a with
  | nil => simp [walk, visible]
  | cons b l ih => simp [walk, visible, ih, report, weight]

theorem factor {p : List ℕ} (hp : valid p) (t : ℕ) :
    visible t (tour p) = (transcript t (p ++ [6])).sum weight := by
  obtain ⟨a, b, c, d, e, f, rfl, hn⟩ := shape hp
  change visible t (a :: [b, c, d, e, f, 6, a]) =
    ((walk a [b, c, d, e, f, 6, a]).toFinset.filter (fun z => z.1 ≤ t)).sum weight
  rw [Finset.sum_filter, List.sum_toFinset _ (no_repetition hn), walk_value]

/-- A coalition of arrival numbers contains both ends of some original edge. -/
def qualifies (q : List ℕ) (A : Finset ℕ) :=
  ∃ e ∈ ring q, e.1 ∈ A ∧ e.2 ∈ A

def stamp (p : List ℕ) (i : V) := p.getD i.val 6

private theorem stamp_eq_get (a b c d e f : ℕ) :
    stamp [a, b, c, d, e, f] = ([a, b, c, d, e, f, 6] : List ℕ).get := by
  funext i
  fin_cases i <;> rfl

theorem one_to_one {p : List ℕ} (hp : valid p) : Function.Injective (stamp p) := by
  obtain ⟨a, b, c, d, e, f, rfl, hn⟩ := shape hp
  rw [stamp_eq_get]
  exact List.nodup_iff_injective_get.mp hn

theorem reaches {p : List ℕ} (hp : valid p) (t : ℕ) :
    (∃ i, stamp p i = t) ↔ t ∈ p ++ [6] := by
  obtain ⟨a, b, c, d, e, f, rfl, _⟩ := shape hp
  rw [stamp_eq_get]
  exact (List.mem_iff_get (l := [a, b, c, d, e, f, 6]) (a := t)).symm

theorem both (x y : ℕ) (A : Finset ℕ) :
    ((report x y).1 ∈ A ∧ (report x y).2 ∈ A) ↔ x ∈ A ∧ y ∈ A := by
  rcases le_total x y with h | h
  · simp [report, max_eq_right h, min_eq_left h, and_comm]
  · simp [report, max_eq_left h, min_eq_right h]

theorem access {p : List ℕ} (hp : valid p) (S : Finset V) :
    auth S ↔ qualifies (p ++ [6]) (S.image (stamp p)) := by
  have mem (i : V) : stamp p i ∈ S.image (stamp p) ↔ i ∈ S := by
    simp [Finset.mem_image, (one_to_one hp).eq_iff]
  obtain ⟨a, b, c, d, e, f, rfl, _⟩ := shape hp
  generalize h : S.image (stamp [a, b, c, d, e, f]) = A at *
  have ha : a ∈ A ↔ 0 ∈ S := mem 0
  have hb : b ∈ A ↔ 1 ∈ S := mem 1
  have hc : c ∈ A ↔ 2 ∈ S := mem 2
  have hd : d ∈ A ↔ 3 ∈ S := mem 3
  have he : e ∈ A ↔ 4 ∈ S := mem 4
  have hf : f ∈ A ↔ 5 ∈ S := mem 5
  have hg : 6 ∈ A ↔ 6 ∈ S := mem 6
  simp only [auth, qualifies, List.cons_append, List.nil_append, ring, walk,
    List.toFinset_cons, List.toFinset_nil, Finset.exists_mem_insert, both,
    ha, hb, hc, hd, he, hf, hg, Finset.notMem_empty, false_and, exists_false, or_false]

/-- Compute an address using only reports that have already been made. -/
def key (q : List ℕ) (t : ℕ) : Addr := (t, (transcript t q).sum weight)

/-- Every original seating has a faithful representation in the certificate.
    It uses one slot per arrival, preserves every coalition, and issues exactly
    the address computed from the reports available at that time. -/
theorem faithful {q : List ℕ} (hq : q.Perm [0, 1, 2, 3, 4, 5, 6]) :
    ∃ p, valid p ∧ Function.Injective (stamp p) ∧
      (∀ t, (∃ i, stamp p i = t) ↔ t ∈ q) ∧
      (∀ S, auth S ↔ qualifies q (S.image (stamp p))) ∧
      (∀ i, addr p i = key q (stamp p i)) := by
  obtain ⟨p, hp, hr⟩ := Seven.cut q hq
  refine ⟨p, hp, one_to_one hp, fun t => (reaches hp t).trans hr.mem_iff.symm, ?_, ?_⟩
  · intro S
    unfold qualifies
    rw [invariant hr]
    exact access hp S
  · intro i
    simp only [addr, stamp, key, factor hp, transcript, invariant hr]

/-- A run described directly in terms of report sets. The map f records
    when each slot arrived. The policy is given only the time and its transcript. -/
def issued (D : Policy) (q : List ℕ) (f : V → ℕ) : CsirmazAudit.FiniteScheme V where
  Outcome := D.Outcome
  finiteOutcome := D.finiteOutcome
  k := D.k
  law := D.law
  secret := D.secret
  Alphabet i := D.Alphabet (key q (f i))
  finiteAlphabet _ := D.finiteAlphabet _
  decidableAlphabet _ := D.decidableAlphabet _
  share i := D.share (key q (f i))

/-- Use one dealer on every seating, identifying each position by its arrival time. -/
def works (D : Policy) (b : ℝ) :=
  ∀ q : List ℕ, q.Perm [0, 1, 2, 3, 4, 5, 6] →
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ t, (∃ i, f i = t) ↔ t ∈ q) ∧
      (issued D q f).perfect (fun S => qualifies q (S.image f)) ∧
      ∀ i, (issued D q f).shareEntropy i ≤ b * D.secretEntropy

/-- Transport security and the share bound through the same relabeling. -/
theorem transfer (D : Policy) (b : ℝ)
    (h : ∀ p, valid p → (run D p).perfect auth ∧
      ∀ i, (run D p).shareEntropy i ≤ b * D.secretEntropy) :
    works D b := by
  intro q hq
  obtain ⟨p, hp, inj, onto, ok, index⟩ := faithful hq
  refine ⟨stamp p, inj, onto, ?_⟩
  have rule : auth = (fun S => qualifies q (S.image (stamp p))) :=
    funext fun S => propext (ok S)
  have eq : addr p = key q ∘ stamp p := funext index
  have game : run D p = issued D q (stamp p) := by
    unfold run issued
    rw [eq]
    rfl
  rw [← game, ← rule]
  exact h p hp

theorem all_orders {b : ℝ} (h : feasible b) :
    ∃ D : Policy, 0 < D.secretEntropy ∧ works D b := by
  obtain ⟨D, pos, good⟩ := h
  exact ⟨D, pos, transfer D b good⟩

end Seven.History
