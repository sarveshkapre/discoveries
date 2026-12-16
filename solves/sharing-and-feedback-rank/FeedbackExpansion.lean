import FeedbackDeletion

namespace OrientationRectangles.Deletion

variable {I : Type*}

/-- The three children successively request the left arm, right arm, or both.
    Each path requests any one gate at most once. -/
inductive Expansion (I : Type*) where
  | unit
  | split (g : I) (left right both : Expansion I)

namespace Expansion

def allowed : Expansion I → Set I → Prop
  | .unit, _ => True
  | .split g l r b, A =>
      g ∈ A ∧ l.allowed (A \ {g}) ∧ r.allowed (A \ {g}) ∧ b.allowed (A \ {g})

noncomputable def evaluate (raw : Set (I × Bool)) : Expansion I → ℤ
  | .unit => 1
  | .split g l r b =>
      let u := indicator ((g,false) ∉ raw)
      let v := indicator ((g,true) ∉ raw)
      u * l.evaluate raw + v * r.evaluate raw - u * v * b.evaluate raw

/-- Every finite cyclic program has a finite signed decision tree. -/
theorem exists_expansion (D : Diagram I) (A : Finset I) (O : Set I) :
    ∃ t : Expansion I, t.allowed (A : Set I) ∧
      ∀ raw, t.evaluate raw = indicator (reject D A O raw) := by
  classical
  induction A using Finset.strongInductionOn generalizing O with
  | _ A ih =>
    by_cases any : ∃ g ∈ A, g ∈ O
    · obtain ⟨g,ha,ho⟩ := any
      let L := O ∪ readSet D g false
      let R := O ∪ readSet D g true
      have proper := Finset.erase_ssubset ha
      obtain ⟨l,hl,el⟩ := ih (A.erase g) proper L
      obtain ⟨r,hr,er⟩ := ih (A.erase g) proper R
      obtain ⟨b,hb,eb⟩ := ih (A.erase g) proper (L ∪ R)
      refine ⟨.split g l r b,?_,?_⟩
      · simpa only [allowed,Finset.coe_erase,Finset.mem_coe] using
          And.intro ha (And.intro hl (And.intro hr hb))
      · intro raw
        rw [evaluate,el,er,eb,Finset.coe_erase]
        exact (signed_deletion D A O g ha ho raw).symm
    · refine ⟨.unit, trivial, ?_⟩
      intro raw
      have h : reject D A O raw :=
        fun i hi fired => any ⟨i,((fires_iff D A raw i).1 fired).1,hi⟩
      simp [evaluate,indicator,h]

inductive Arms where
  | left | right | both
  deriving DecidableEq

def marked (m : Arms) (b : Bool) : Prop :=
  match m with
  | .left => b = false
  | .right => b = true
  | .both => True

def stamp (g : I) (m : Arms) (S : Set (I × Bool)) : Set (I × Bool) :=
  S ∪ {p | p.1 = g ∧ marked m p.2}

def Supported (A : Set I) (S : Set (I × Bool)) := ∀ p ∈ S, p.1 ∈ A

theorem stamp_supported (g : I) (m : Arms) {A : Set I} {S : Set (I × Bool)}
    (hg : g ∈ A) (h : Supported (A \ {g}) S) : Supported A (stamp g m S) := by
  intro p hp
  rcases hp with hold|hnew
  · exact (h p hold).1
  · exact hnew.1.symm ▸ hg

theorem stamp_decode (g : I) {a b : Arms} {A : Set I} {S T : Set (I × Bool)}
    (hs : Supported (A \ {g}) S) (ht : Supported (A \ {g}) T)
    (eq : stamp g a S = stamp g b T) : a = b ∧ S = T := by
  have missing (U : Set (I × Bool)) (hu : Supported (A \ {g}) U) (c : Bool) :
      (g,c) ∉ U := fun hc => (hu (g,c) hc).2 rfl
  have bits (c : Bool) : marked a c ↔ marked b c := by
    have e := Set.ext_iff.mp eq (g,c)
    simpa [stamp,missing S hs c,missing T ht c] using e
  constructor
  · have leftBit := bits false
    have rightBit := bits true
    cases a <;> cases b <;> simp_all [marked]
  · ext p
    by_cases hit : p.1 = g
    · obtain ⟨i,c⟩ := p
      change i = g at hit
      subst i
      simp only [missing S hs c,missing T ht c]
    · simpa [stamp,hit] using Set.ext_iff.mp eq p

abbrev Term (I : Type*) := Set (I × Bool) × ℤ

def sign : Arms → ℤ
  | .left | .right => 1
  | .both => -1

def prefixTerm (g : I) (a : Arms) (t : Term I) : Term I :=
  (stamp g a t.1,sign a * t.2)

def terms : Expansion I → List (Term I)
  | .unit => [(∅,1)]
  | .split g l r b =>
      l.terms.map (prefixTerm g .left) ++ r.terms.map (prefixTerm g .right) ++
      b.terms.map (prefixTerm g .both)

theorem terms_supported {t : Expansion I} {A : Set I} (h : t.allowed A) :
    ∀ s ∈ t.terms, Supported A s.1 := by
  induction t generalizing A with
  | unit =>
    intro s hs
    simp only [terms,List.mem_singleton] at hs
    subst s
    exact fun _ h => h.elim
  | split g l r b il ir ib =>
    obtain ⟨hg,hl,hr,hb⟩ := h
    intro s hs
    simp only [terms,List.mem_append,List.mem_map] at hs
    rcases hs with ((⟨v,mem,rfl⟩|⟨v,mem,rfl⟩)|⟨v,mem,rfl⟩)
    · exact stamp_supported _ _ hg (il hl v mem)
    · exact stamp_supported _ _ hg (ir hr v mem)
    · exact stamp_supported _ _ hg (ib hb v mem)

def distinct (v w : Term I) := v.1 ≠ w.1

theorem prefix_pairwise {t : Expansion I} {A : Set I} {g : I}
    (a : Arms) (h : t.allowed (A \ {g})) (uniq : t.terms.Pairwise distinct) :
    (t.terms.map (prefixTerm g a)).Pairwise distinct := by
  apply List.pairwise_map.mpr
  exact uniq.imp_of_mem fun hu hv ne eq =>
    ne (stamp_decode g (terms_supported h _ hu) (terms_supported h _ hv) eq).2

theorem prefix_cross {t u : Expansion I} {A : Set I} {g : I}
    {a b : Arms} (ne : a ≠ b) (h : t.allowed (A \ {g})) (k : u.allowed (A \ {g})) :
    ∀ v ∈ t.terms.map (prefixTerm g a), ∀ w ∈ u.terms.map (prefixTerm g b), distinct v w := by
  intro v hv w hw eq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
  exact ne (stamp_decode g (terms_supported h _ hx) (terms_supported k _ hy) eq).1

theorem terms_distinct {t : Expansion I} {A : Set I} (h : t.allowed A) :
    t.terms.Pairwise distinct := by
  induction t generalizing A with
  | unit => simp [terms]
  | split g l r b il ir ib =>
    obtain ⟨_,hl,hr,hb⟩ := h
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨prefix_pairwise _ hl (il hl),
      prefix_pairwise _ hr (ir hr),prefix_cross (by decide) hl hr⟩,
      prefix_pairwise _ hb (ib hb),?_⟩
    intro v hv w hw
    rcases List.mem_append.mp hv with hvl|hvr
    · exact prefix_cross (by decide) hl hb v hvl w hw
    · exact prefix_cross (by decide) hr hb v hvr w hw

theorem term_unit_coeff (t : Expansion I) : ∀ s ∈ t.terms, s.2 = 1 ∨ s.2 = -1 := by
  induction t with
  | unit => simp [terms]
  | split g l r b il ir ib =>
    intro s hs
    simp only [terms,List.mem_append,List.mem_map] at hs
    rcases hs with ((⟨v,h,rfl⟩|⟨v,h,rfl⟩)|⟨v,h,rfl⟩)
    · simpa [prefixTerm,sign] using il v h
    · simpa [prefixTerm,sign] using ir v h
    · rcases ib v h with pos|neg
      · simp [prefixTerm,sign,pos]
      · simp [prefixTerm,sign,neg]

theorem disjoint_stamp (g : I) (a : Arms) (S raw : Set (I × Bool)) :
    Disjoint (stamp g a S) raw ↔
      Disjoint S raw ∧ ∀ b, marked a b → (g,b) ∉ raw := by
  rw [stamp,Set.disjoint_union_left]
  apply and_congr_right
  intro _
  rw [Set.disjoint_left]
  constructor
  · intro h b hb
    exact h ⟨rfl,hb⟩
  · rintro h ⟨i,b⟩ ⟨rfl,hb⟩
    exact h b hb

noncomputable def termValue (raw : Set (I × Bool)) (v : Term I) : ℤ :=
  v.2 * indicator (Disjoint v.1 raw)

noncomputable def factor (raw : Set (I × Bool)) (g : I) (a : Arms) : ℤ :=
  match a with
  | .left => indicator ((g,false) ∉ raw)
  | .right => indicator ((g,true) ∉ raw)
  | .both => -(indicator ((g,false) ∉ raw) * indicator ((g,true) ∉ raw))

theorem termValue_prefix (raw : Set (I × Bool)) (g : I) (a : Arms) (v : Term I) :
    termValue raw (prefixTerm g a v) = factor raw g a * termValue raw v := by
  classical
  cases a <;> by_cases s : Disjoint v.1 raw <;> by_cases l : (g,false) ∈ raw <;>
    by_cases r : (g,true) ∈ raw <;>
    simp [termValue,prefixTerm,sign,factor,indicator,disjoint_stamp,Bool.forall_bool,marked,s,l,r]

theorem sum_prefix (raw : Set (I × Bool)) (g : I) (a : Arms) (vs : List (Term I)) :
    ((vs.map (prefixTerm g a)).map (termValue raw)).sum =
      factor raw g a * (vs.map (termValue raw)).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons,List.sum_cons,ih,termValue_prefix,mul_add]

theorem evaluate_terms (raw : Set (I × Bool)) (t : Expansion I) :
    (t.terms.map (termValue raw)).sum = t.evaluate raw := by
  induction t with
  | unit => simp [terms,evaluate,termValue,indicator]
  | split g l r b il ir ib =>
    simp only [terms,List.map_append,List.sum_append,sum_prefix,il,ir,ib,factor,evaluate]
    ring

/-- On any finite feedback diagram the zero predicate is an integer sum of
    distinct squarefree monomials in absent input bits, each weighted ±1. -/
theorem signed_support (D : Diagram I) (A : Finset I) (O : Set I) :
    ∃ ts : List (Term I), ts.Pairwise distinct ∧
      (∀ v ∈ ts, Supported (A : Set I) v.1 ∧ (v.2 = 1 ∨ v.2 = -1)) ∧
      ∀ raw, (ts.map (termValue raw)).sum = indicator (reject D A O raw) := by
  obtain ⟨t,h,valueLaw⟩ := exists_expansion D A O
  exact ⟨t.terms,terms_distinct h,fun s hs =>
    ⟨terms_supported h _ hs,term_unit_coeff t _ hs⟩,
    fun raw => (evaluate_terms raw t).trans (valueLaw raw)⟩

#print axioms signed_support
end Expansion
end OrientationRectangles.Deletion
