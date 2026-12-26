module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace ForbiddenPatterns

/-- A finite signed graph pattern with distinct positive and negative requirements. -/
structure Pattern where
  order : ℕ
  present : SimpleGraph (Fin order)
  absent : SimpleGraph (Fin order)
  consistent : ∀ ⦃x y⦄, present.Adj x y → ¬ absent.Adj x y

def Realizes {V : Type*} (G : SimpleGraph V) (p : Pattern) : Prop :=
  ∃ e : Fin p.order ↪ V,
    (∀ ⦃x y⦄, p.present.Adj x y → G.Adj (e x) (e y)) ∧
    (∀ ⦃x y⦄, p.absent.Adj x y → ¬ G.Adj (e x) (e y))

def Free {V : Type*} (G : SimpleGraph V) (P : Set Pattern) : Prop :=
  ∀ ⦃p⦄, p ∈ P → ¬ Realizes G p

def Equivalent (P Q : Set Pattern) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), Free G P ↔ Free G Q

def Subpattern (p q : Pattern) : Prop :=
  ∃ e : Fin p.order ↪ Fin q.order,
    (∀ ⦃x y⦄, p.present.Adj x y → q.present.Adj (e x) (e y)) ∧
    (∀ ⦃x y⦄, p.absent.Adj x y → q.absent.Adj (e x) (e y))

def Completes (R : Set Pattern) (p q : Pattern) : Prop :=
  Subpattern p q ∧
    ∀ {V : Type} (G : SimpleGraph V), Free G R → Realizes G p → Realizes G q

def Removable (P : Set Pattern) (p : Pattern) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), Realizes G p → ¬ Free G (P \ {p})

def Irreducible (P : Set Pattern) : Prop :=
  ∀ ⦃p⦄, p ∈ P →
    ¬ Removable P p ∧ (∀ q, Completes (P \ {p}) p q → Subpattern q p)

theorem realizes_comap_of_witness {V : Type*} {G : SimpleGraph V} {p : Pattern}
    (e : Fin p.order ↪ V)
    (hpos : ∀ ⦃x y⦄, p.present.Adj x y → G.Adj (e x) (e y))
    (hneg : ∀ ⦃x y⦄, p.absent.Adj x y → ¬ G.Adj (e x) (e y)) :
    Realizes (G.comap e) p :=
  ⟨Function.Embedding.refl _, hpos, hneg⟩

theorem realizes_of_comap {V W : Type*} {G : SimpleGraph V} (e : W ↪ V) {p : Pattern}
    (h : Realizes (G.comap e) p) : Realizes G p := by
  obtain ⟨f, hpos, hneg⟩ := h
  exact ⟨f.trans e, hpos, hneg⟩

theorem free_comap {V W : Type*} {G : SimpleGraph V} (e : W ↪ V) {P : Set Pattern}
    (h : Free G P) : Free (G.comap e) P :=
  fun _ hmem hr => h hmem (realizes_of_comap e hr)

/-- Testing the finite induced completions of the forbidden patterns is enough
for every host, including infinite graphs. -/
theorem inclusion_of_test {V : Type*} {P Q : Set Pattern} {N : ℕ}
    (hP : ∀ ⦃p⦄, p ∈ P → p.order ≤ N)
    (test : ∀ n ≤ N, ∀ H : SimpleGraph (Fin n), Free H Q → Free H P)
    (G : SimpleGraph V) : Free G Q → Free G P := by
  intro hG p hp hr
  obtain ⟨e, hpos, hneg⟩ := hr
  exact test p.order (hP hp) (G.comap e) (free_comap e hG) hp
    (realizes_comap_of_witness e hpos hneg)

/-- An exact equivalence criterion with an explicit upper bound on the host order. -/
theorem bounded_criterion (P Q : Set Pattern) (N : ℕ)
    (hP : ∀ ⦃p⦄, p ∈ P → p.order ≤ N)
    (hQ : ∀ ⦃q⦄, q ∈ Q → q.order ≤ N) :
    Equivalent P Q ↔ ∀ n ≤ N, ∀ H : SimpleGraph (Fin n), Free H P ↔ Free H Q := by
  constructor
  · intro h n _ H
    exact h H
  · intro h V G
    constructor
    · exact inclusion_of_test hQ (fun n hn H => (h n hn H).mp) G
    · exact inclusion_of_test hP (fun n hn H => (h n hn H).mpr) G

/-- Exact finite test for two finite systems, using the maximum pattern order. -/
theorem finite_criterion (P Q : Finset Pattern) :
    Equivalent (↑P) (↑Q) ↔
      ∀ n ≤ max (P.sup Pattern.order) (Q.sup Pattern.order),
        ∀ H : SimpleGraph (Fin n), Free H (↑P) ↔ Free H (↑Q) := by
  apply bounded_criterion
  · exact fun _ hp => le_trans (Finset.le_sup hp) (le_max_left _ _)
  · exact fun _ hq => le_trans (Finset.le_sup hq) (le_max_right _ _)

/-- Directional criterion testing only completions of members of the
system on the conclusion side. -/
theorem inclusion_criterion (P Q : Set Pattern) :
    (∀ {V : Type} (G : SimpleGraph V), Free G Q → Free G P) ↔
      ∀ p ∈ P, ∀ H : SimpleGraph (Fin p.order), Realizes H p → ¬ Free H Q := by
  constructor
  · intro h p hp H hr hf
    exact h H hf hp hr
  · intro h V G hf p hp hr
    obtain ⟨e, hpos, hneg⟩ := hr
    exact h p hp (G.comap e) (realizes_comap_of_witness e hpos hneg) (free_comap e hf)

/-- The fully specified obstructions are the violated hosts all of whose
proper induced subgraphs avoid the patterns. -/
def MinimalObstruction (P : Set Pattern) {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ¬ Free H P ∧ ∀ m < n, ∀ e : Fin m ↪ Fin n, Free (H.comap e) P

private theorem obstruction_in_comap (P : Set Pattern) (n : ℕ)
    (H : SimpleGraph (Fin n)) (h : ¬ Free H P) :
    ∃ m, ∃ e : Fin m ↪ Fin n, MinimalObstruction P (H.comap e) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hm : ∀ m < n, ∀ e : Fin m ↪ Fin n, Free (H.comap e) P
    · exact ⟨n, Function.Embedding.refl _, h, hm⟩
    · push Not at hm
      obtain ⟨m, hmn, e, he⟩ := hm
      obtain ⟨k, f, hf⟩ := ih m hmn (H.comap e) he
      exact ⟨k, f.trans e, hf⟩

theorem minimal_obstruction_order {P : Set Pattern} {N n : ℕ}
    (hP : ∀ ⦃p⦄, p ∈ P → p.order ≤ N)
    {H : SimpleGraph (Fin n)} (h : MinimalObstruction P H) : n ≤ N := by
  by_contra! hlt
  apply h.1
  intro p hp hr
  obtain ⟨e, hpos, hneg⟩ := hr
  exact h.2 p.order (lt_of_le_of_lt (hP hp) hlt) e hp
    (realizes_comap_of_witness e hpos hneg)

/-- The collection of minimal fully specified obstructions is canonical. -/
theorem canonical_criterion (P Q : Set Pattern) :
    Equivalent P Q ↔
      ∀ n (H : SimpleGraph (Fin n)), MinimalObstruction P H ↔ MinimalObstruction Q H := by
  constructor
  · intro eq n H
    unfold MinimalObstruction
    simp only [eq H, eq (H.comap _)]
  · intro same
    have incl (P Q : Set Pattern)
        (hm : ∀ n (H : SimpleGraph (Fin n)), MinimalObstruction P H → MinimalObstruction Q H) :
        ∀ {V : Type} (G : SimpleGraph V), Free G Q → Free G P := by
      intro V G hf p hp hr
      obtain ⟨e, hpos, hneg⟩ := hr
      have hbad : ¬ Free (G.comap e) P :=
        fun hh => hh hp (realizes_comap_of_witness e hpos hneg)
      obtain ⟨m, f, hm'⟩ := obstruction_in_comap P p.order (G.comap e) hbad
      exact (hm m _ hm').1 (free_comap f (free_comap e hf))
    intro V G
    exact ⟨incl Q P (fun n H => (same n H).mpr) G,
      incl P Q (fun n H => (same n H).mp) G⟩


def wildcard : Pattern := ⟨2, ⊥, ⊥, fun _ _ h => False.elim h⟩

def edge : Pattern := ⟨2, ⊤, ⊥, fun _ _ _ h => h⟩

def nonedge : Pattern := ⟨2, ⊥, ⊤, fun _ _ h => False.elim h⟩

theorem wildcard_equivalent : Equivalent {wildcard} {edge, nonedge} := by
  intro V G
  constructor
  · intro hf p hp hr
    have hr' : Realizes G wildcard := by
      obtain ⟨e, _, _⟩ := hr
      rcases hp with hp | hp
      · subst p
        exact ⟨e, fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
      · change p = nonedge at hp
        subst p
        exact ⟨e, fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
    exact hf (Set.mem_singleton _) hr'
  · intro hf p hp hr
    change p = wildcard at hp
    subst p
    obtain ⟨e, _, _⟩ := hr
    change Fin 2 ↪ V at e
    by_cases ha : G.Adj (e 0) (e 1)
    · apply hf (Set.mem_insert _ _)
      refine ⟨e, ?_, fun _ _ h => False.elim h⟩
      intro x y h
      change Fin 2 at x y
      have hxy : x ≠ y := h
      fin_cases x <;> fin_cases y <;> simp_all [G.adj_comm] <;> exact ha
    · apply hf (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      refine ⟨e, fun _ _ h => False.elim h, ?_⟩
      intro x y h
      change Fin 2 at x y
      have hxy : x ≠ y := h
      fin_cases x <;> fin_cases y <;> simp_all [G.adj_comm] <;> exact ha

private theorem wildcard_of_embedding {V : Type*} (G : SimpleGraph V) (e : Fin 2 ↪ V) :
    Realizes G wildcard :=
  ⟨e, fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩

private theorem edge_top : Realizes (⊤ : SimpleGraph (Fin 2)) edge :=
  ⟨Function.Embedding.refl _, fun _ _ h => h, fun _ _ h => False.elim h⟩

private theorem nonedge_bot : Realizes (⊥ : SimpleGraph (Fin 2)) nonedge :=
  ⟨Function.Embedding.refl _, fun _ _ h => False.elim h, fun _ _ _ h => h⟩

private theorem no_present_of_bot {q : Pattern}
    (h : Realizes (⊥ : SimpleGraph (Fin 2)) q) :
    ∀ ⦃x y⦄, ¬ q.present.Adj x y := by
  obtain ⟨_, hp, _⟩ := h
  intro _ _ hxy
  exact hp hxy

private theorem no_absent_of_top {q : Pattern}
    (h : Realizes (⊤ : SimpleGraph (Fin 2)) q) :
    ∀ ⦃x y⦄, ¬ q.absent.Adj x y := by
  obtain ⟨e, _, hn⟩ := h
  intro _ _ hxy
  exact hn hxy (e.injective.ne hxy.ne)

private theorem edge_not_bot : ¬ Realizes (⊥ : SimpleGraph (Fin 2)) edge := by
  intro hr
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact no_present_of_bot hr (x := (0 : Fin 2)) (y := (1 : Fin 2)) h01

private theorem nonedge_not_top : ¬ Realizes (⊤ : SimpleGraph (Fin 2)) nonedge := by
  intro hr
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact no_absent_of_top hr (x := (0 : Fin 2)) (y := (1 : Fin 2)) h01

private theorem order_le_two {q : Pattern} {H : SimpleGraph (Fin 2)} (h : Realizes H q) :
    q.order ≤ 2 := by
  obtain ⟨e, _, _⟩ := h
  simpa using Fintype.card_le_of_embedding e

/-- The wildcard pair is already terminal, even under semantic deletion. -/
theorem wildcard_irreducible : Irreducible {wildcard} := by
  intro p hp
  change p = wildcard at hp
  subst p
  have hf (G : SimpleGraph (Fin 2)) : Free G ({wildcard} \ {wildcard}) := by
    simp [Free]
  have ht := wildcard_of_embedding (⊤ : SimpleGraph (Fin 2)) (Function.Embedding.refl _)
  have hb := wildcard_of_embedding (⊥ : SimpleGraph (Fin 2)) (Function.Embedding.refl _)
  constructor
  · intro rem
    exact rem _ hb (hf _)
  · intro q h
    have hqt := h.2 _ (hf _) ht
    have hqb := h.2 _ (hf _) hb
    exact ⟨Fin.castLEEmb (order_le_two hqb),
      fun _ _ hxy => False.elim (no_present_of_bot hqb hxy),
      fun _ _ hxy => False.elim (no_absent_of_top hqt hxy)⟩

/-- The specified edge and nonedge form another terminal system. -/
theorem specified_irreducible : Irreducible {edge, nonedge} := by
  intro p hp
  rcases hp with hp | hp
  · subst p
    have hf : Free (⊤ : SimpleGraph (Fin 2)) ({edge, nonedge} \ {edge}) := by
      intro q hq
      rcases hq.1 with hq' | hq'
      · exact False.elim (hq.2 hq')
      · change q = nonedge at hq'
        simpa only [hq'] using nonedge_not_top
    constructor
    · intro rem
      exact rem _ edge_top hf
    · intro q h
      have hq := h.2 _ hf edge_top
      let f : Fin q.order ↪ Fin 2 := Fin.castLEEmb (order_le_two hq)
      exact ⟨f, fun _ _ hxy => f.injective.ne hxy.ne,
        fun _ _ hxy => False.elim (no_absent_of_top hq hxy)⟩
  · change p = nonedge at hp
    subst p
    have hf : Free (⊥ : SimpleGraph (Fin 2)) ({edge, nonedge} \ {nonedge}) := by
      intro q hq
      rcases hq.1 with hq' | hq'
      · simpa only [hq'] using edge_not_bot
      · exact False.elim (hq.2 hq')
    constructor
    · intro rem
      exact rem _ nonedge_bot hf
    · intro q h
      have hq := h.2 _ hf nonedge_bot
      let f : Fin q.order ↪ Fin 2 := Fin.castLEEmb (order_le_two hq)
      exact ⟨f, fun _ _ hxy => False.elim (no_present_of_bot hq hxy),
        fun _ _ hxy => f.injective.ne hxy.ne⟩

private theorem wildcard_ne_edge : wildcard ≠ edge := by
  intro h
  exact edge_not_bot (h ▸ wildcard_of_embedding (⊥ : SimpleGraph (Fin 2))
     (Function.Embedding.refl _))

private theorem wildcard_ne_nonedge : wildcard ≠ nonedge := by
  intro h
  exact nonedge_not_top (h ▸ wildcard_of_embedding (⊤ : SimpleGraph (Fin 2))
     (Function.Embedding.refl _))

/-- The proposed operations have distinct irreducible equivalent outputs. -/
theorem noncanonical :
    ∃ P Q : Set Pattern, P.Finite ∧ Q.Finite ∧ P ≠ Q ∧
      Equivalent P Q ∧ Irreducible P ∧ Irreducible Q := by
  refine ⟨{wildcard}, {edge, nonedge}, Set.finite_singleton _, ?_, ?_,
    wildcard_equivalent, wildcard_irreducible, specified_irreducible⟩
  · exact (Set.finite_singleton _).insert _
  · intro h
    have hw : wildcard ∈ ({edge, nonedge} : Set Pattern) := h ▸ Set.mem_singleton _
    rcases hw with he | hn
    · exact wildcard_ne_edge he
    · exact wildcard_ne_nonedge hn

def DeletionStep (P Q : Set Pattern) : Prop :=
  ∃ p ∈ P, Removable P p ∧ Q = P \ {p}

private theorem remove_insert_of_not_mem {s : Set Pattern} {a : Pattern}
    (ha : a ∉ s) : insert a s \ {a} = s := by
  ext x
  constructor
  · intro hx
    rcases hx.1 with he | hm
    · exact False.elim (hx.2 he)
    · exact hm
  · intro hm
    refine ⟨Set.mem_insert_of_mem a hm, ?_⟩
    intro he
    change x = a at he
    subst x
    exact ha hm

private theorem edge_ne_nonedge : edge ≠ nonedge := by
  intro h
  exact nonedge_not_top (h ▸ edge_top)

/-- The same starting system has two incompatible terminal outputs using
only semantic deletions. Each output is terminal even with completion allowed. -/
theorem deletion_not_confluent :
    DeletionStep {wildcard, edge, nonedge} {edge, nonedge} ∧
    DeletionStep {wildcard, edge, nonedge} {wildcard, nonedge} ∧
    DeletionStep {wildcard, nonedge} {wildcard} := by
  have eqW : ({wildcard, edge, nonedge} : Set Pattern) \ {wildcard} =
      {edge, nonedge} := by
    apply remove_insert_of_not_mem
    rintro (h | h)
    · exact wildcard_ne_edge h
    · exact wildcard_ne_nonedge h
  have eqE : ({wildcard, edge, nonedge} : Set Pattern) \ {edge} =
      {wildcard, nonedge} := by
    rw [Set.insert_comm wildcard edge {nonedge}]
    apply remove_insert_of_not_mem
    rintro (h | h)
    · exact wildcard_ne_edge h.symm
    · exact edge_ne_nonedge h
  have eqN : ({wildcard, nonedge} : Set Pattern) \ {nonedge} =
      {wildcard} := by
    rw [Set.pair_comm]
    exact remove_insert_of_not_mem (fun h => wildcard_ne_nonedge h.symm)
  constructor
  · refine ⟨wildcard, Set.mem_insert _ _, ?_, eqW.symm⟩
    intro V G hw hf
    rw [eqW] at hf
    exact (wildcard_equivalent G).mpr hf (Set.mem_singleton _) hw
  · constructor
    · refine ⟨edge, Set.mem_insert_of_mem _ (Set.mem_insert _ _), ?_, eqE.symm⟩
      intro V G he hf
      rw [eqE] at hf
      obtain ⟨e, _, _⟩ := he
      exact hf (Set.mem_insert _ _) (wildcard_of_embedding G e)
    · refine ⟨nonedge, Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_, eqN.symm⟩
      intro V G hn hf
      rw [eqN] at hf
      obtain ⟨e, _, _⟩ := hn
      exact hf (Set.mem_singleton _) (wildcard_of_embedding G e)

#print axioms finite_criterion
#print axioms inclusion_criterion
#print axioms canonical_criterion
#print axioms noncanonical
#print axioms deletion_not_confluent

end ForbiddenPatterns
