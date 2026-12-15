import FeedbackExpansion

namespace OrientationRectangles.Deletion.Expansion

variable {I : Type*}

def predecessors (D : Diagram I) (g : I) (a : Arms) : Set I :=
  {j | ∃ b, marked a b ∧ D.reads g b j}

inductive Seen (D : Diagram I) (A O : Set I) (p : I → Arms) : I → Prop
  | root {i} : i ∈ A → i ∈ O → Seen D A O p i
  | read {i j} : Seen D A O p i → j ∈ A → j ∈ predecessors D i (p i) → Seen D A O p j

theorem seen_allowed {D : Diagram I} {A O : Set I} {p : I → Arms} {i}
    (h : Seen D A O p i) : i ∈ A := by
  cases h with
  | root hi _ => exact hi
  | read _ hi _ => exact hi

def visible (D : Diagram I) (A O : Set I) (p : I → Arms) : Set (I × Bool) :=
  {q | Seen D A O p q.1 ∧ marked (p q.1) q.2}

theorem seen_erase (D : Diagram I) (A O : Set I) (p : I → Arms) (g : I)
    (ha : g ∈ A) (ho : g ∈ O) (i : I) :
    Seen D A O p i ↔ i = g ∨ Seen D (A \ {g}) (O ∪ predecessors D g (p g)) p i := by
  classical
  constructor
  · intro h
    induction h with
    | @root j hj oj =>
      by_cases eq : j = g
      · exact Or.inl eq
      · exact Or.inr (.root ⟨hj,eq⟩ (Or.inl oj))
    | @read j k _ hk read ih =>
      by_cases eq : k = g
      · exact Or.inl eq
      · apply Or.inr
        rcases ih with rfl|prev
        · exact .root ⟨hk,eq⟩ (Or.inr read)
        · exact .read prev ⟨hk,eq⟩ read
  · rintro (rfl|h)
    · exact .root ha ho
    · induction h with
      | root hj oj =>
        rcases oj with original|from_g
        · exact .root hj.1 original
        · exact .read (.root ha ho) hj.1 from_g
      | read _ hj edge ih => exact .read ih hj.1 edge

theorem visible_erase (D : Diagram I) (A O : Set I) (p : I → Arms) (g : I)
    (ha : g ∈ A) (ho : g ∈ O) :
    stamp g (p g) (visible D (A \ {g}) (O ∪ predecessors D g (p g)) p) =
      visible D A O p := by
  ext ⟨i,b⟩
  change (_ ∧ _) ∨ (i = g ∧ _) ↔ Seen D A O p i ∧ marked (p i) b
  rw [seen_erase D A O p g ha ho i]
  by_cases eq : i = g
  · subst i
    tauto
  · simp [eq]

def tracing (p : I → Arms) : Expansion I → Term I
  | .unit => (∅,1)
  | .split g l r b =>
      match p g with
      | .left => prefixTerm g .left (l.tracing p)
      | .right => prefixTerm g .right (r.tracing p)
      | .both => prefixTerm g .both (b.tracing p)

theorem tracing_congr {A : Set I} {t : Expansion I} (h : t.allowed A)
    {p q : I → Arms} (agree : ∀ i ∈ A, p i = q i) : t.tracing p = t.tracing q := by
  induction t generalizing A with
  | unit => rfl
  | split g l r b il ir ib =>
    obtain ⟨hg,hl,hr,hb⟩ := h
    have sub : ∀ i ∈ A \ {g}, p i = q i := fun i hi => agree i hi.1
    simp only [tracing,agree g hg,il hl sub,ir hr sub,ib hb sub]

theorem tracing_mem (p : I → Arms) (t : Expansion I) : t.tracing p ∈ t.terms := by
  induction t with
  | unit => simp [tracing,terms]
  | split g l r b il ir ib =>
    cases hg : p g <;> simp [tracing,terms,hg,List.mem_map_of_mem,il,ir,ib]

theorem terms_traced {A : Set I} {t : Expansion I} (h : t.allowed A) :
    ∀ v ∈ t.terms, ∃ p : I → Arms, t.tracing p = v := by
  classical
  induction t generalizing A with
  | unit =>
    intro v hv
    simp only [terms,List.mem_singleton] at hv
    exact ⟨fun _ => .left,hv.symm⟩
  | split g l r b il ir ib =>
    obtain ⟨_,hl,hr,hb⟩ := h
    have patch (u : Expansion I) (hu : u.allowed (A \ {g})) (p : I → Arms) (a : Arms) :
        u.tracing (Function.update p g a) = u.tracing p := by
      apply tracing_congr hu
      exact fun i hi => Function.update_of_ne hi.2 _ _
    intro v hv
    simp only [terms,List.mem_append,List.mem_map] at hv
    rcases hv with ((⟨w,hw,rfl⟩|⟨w,hw,rfl⟩)|⟨w,hw,rfl⟩)
    · obtain ⟨p,rfl⟩ := il hl _ hw
      exact ⟨Function.update p g .left,by simp [tracing,patch l hl]⟩
    · obtain ⟨p,rfl⟩ := ir hr _ hw
      exact ⟨Function.update p g .right,by simp [tracing,patch r hr]⟩
    · obtain ⟨p,rfl⟩ := ib hb _ hw
      exact ⟨Function.update p g .both,by simp [tracing,patch b hb]⟩

theorem pred_left (D : Diagram I) (g : I) : predecessors D g .left = readSet D g false := by
  ext j
  simp [predecessors,readSet,marked]

theorem pred_right (D : Diagram I) (g : I) : predecessors D g .right = readSet D g true := by
  ext j
  simp [predecessors,readSet,marked]

theorem pred_both (D : Diagram I) (g : I) (O : Set I) :
    O ∪ predecessors D g .both = (O ∪ readSet D g false) ∪ (O ∪ readSet D g true) := by
  ext j
  simp [predecessors,readSet,marked,Bool.exists_bool]
  tauto

theorem exists_traced_expansion (D : Diagram I) (A : Finset I) (O : Set I) :
    ∃ t : Expansion I, t.allowed (A : Set I) ∧
      (∀ raw, t.evaluate raw = indicator (reject D A O raw)) ∧
      ∀ p, (t.tracing p).1 = visible D A O p := by
  classical
  induction A using Finset.strongInductionOn generalizing O with
  | _ A ih =>
    by_cases active : ∃ g ∈ A, g ∈ O
    · obtain ⟨g,ha,ho⟩ := active
      let L := O ∪ readSet D g false
      let R := O ∪ readSet D g true
      have proper := Finset.erase_ssubset ha
      obtain ⟨l,hl,el,tl⟩ := ih (A.erase g) proper L
      obtain ⟨r,hr,er,tr⟩ := ih (A.erase g) proper R
      obtain ⟨b,hb,eb,tb⟩ := ih (A.erase g) proper (L ∪ R)
      refine ⟨.split g l r b,?_,?_,?_⟩
      · simpa only [allowed,Finset.coe_erase,Finset.mem_coe] using
          And.intro ha (And.intro hl (And.intro hr hb))
      · intro raw
        rw [evaluate,el,er,eb,Finset.coe_erase]
        exact (signed_deletion D A O g ha ho raw).symm
      · intro p
        have main := visible_erase D A O p g ha ho
        cases hg : p g with
        | left =>
          simpa only [tracing,hg,prefixTerm,tl,Finset.coe_erase,L,pred_left] using main
        | right =>
          simpa only [tracing,hg,prefixTerm,tr,Finset.coe_erase,R,pred_right] using main
        | both =>
          simpa only [tracing,hg,prefixTerm,tb,Finset.coe_erase,L,R,pred_both] using main
    · refine ⟨.unit,trivial,?_,?_⟩
      · intro raw
        have h : reject D A O raw :=
          fun i hi fired => active ⟨i,((fires_iff D A raw i).1 fired).1,hi⟩
        simp [evaluate,indicator,h]
      · intro p
        have no {j : I} (h : Seen D (A : Set I) O p j) : False := by
          induction h with
          | root ha ho => exact active ⟨_,ha,ho⟩
          | read _ _ _ ih => exact ih
        ext q
        exact ⟨fun h => h.elim,fun h => (no h.1).elim⟩

/-- The monomial supports are precisely the distinct masks obtained by
    backwards tracing any nonempty arm selection at each reached gate. -/
theorem ternary_support (D : Diagram I) (A : Finset I) (O : Set I) :
    ∃ ts : List (Term I), ts.Pairwise distinct ∧
      (∀ v ∈ ts, v.2 = 1 ∨ v.2 = -1) ∧
      (∀ S, (∃ v ∈ ts, v.1 = S) ↔ ∃ p, visible D A O p = S) ∧
      ∀ raw, (ts.map (termValue raw)).sum = indicator (reject D A O raw) := by
  obtain ⟨t,allowed,valueLaw,reached⟩ := exists_traced_expansion D A O
  refine ⟨t.terms,terms_distinct allowed,term_unit_coeff t,?_,fun raw =>
    (evaluate_terms raw t).trans (valueLaw raw)⟩
  intro S
  constructor
  · rintro ⟨v,h,hS⟩
    obtain ⟨p,rfl⟩ := terms_traced allowed v h
    exact ⟨p,(reached p).symm.trans hS⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,tracing_mem p t,reached p⟩

#print axioms ternary_support
end OrientationRectangles.Deletion.Expansion
