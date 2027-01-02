import Sharing.Vector.History

/-! # The exact packet transmitted to each participant

Each block sends a pair of symbols. A triple adds one scalar. The
three projected vectors are never charged as three pairs.
-/

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}
    {c l : Channel}
    {F : Type} [Field F]
variable {s t β : Vec F} {r r' : Seed F n d}
open Extra (Own partners)

abbrev Place (n : ℕ) := Unit ⊕ (ℕ × Fin n) ⊕ Day n
def places (T : Family n) (v : Fin n) (d : ℕ) : Finset (Place n) :=
  disjSum (if Own T v d then {()} else ∅)
    (disjSum (range (count T d v) ×ˢ partners v) (batch T v))
def triples (T : Family n) (v : Fin n) := (batch T v).filter Block.Triple

def word (e : Day n) (y : Channel → Vec F) : Vec F :=
  if e.Triple then ((y .ab).1, (y .ac).2) else y .both
def third (y : Channel → Vec F) : F := (y .bc).1 + (y .bc).2

omit [NeZero n] in
theorem readout {b z : Channel → Vec F} :
    (word e b = word e z ∧ (e.Triple → third b = third z)) ↔
    ∀ c, e.uses c → c.project (b c) = c.project (z c) := by
  by_cases h : e.Triple
  · constructor
    · rintro ⟨u,p⟩ c v
      have w := p h
      cases c <;> simp_all [word,third,Block.uses]
    intro u
    have ab := u .ab (by simp [Block.uses,h])
    have ac := u .ac (by simp [Block.uses,h])
    have bc := u .bc (by simp [Block.uses,h])
    simp [word,h,third] at *
    exact ⟨⟨ab,ac⟩,bc⟩
  simp [word,Block.uses,h]

def emit (T : Family n) (v : Fin n) (s : Vec F) (r : Seed F n d) : Place n → Vec F
  | .inl _ => r.1 v
  | .inr (.inl (j,i)) => r.2 {v,i} (cut d j)
  | .inr (.inr e) => word e (value T s r e)

def plus (T : Family n) (s : Vec F) (r : Seed F n d) (e : Day n) := third (value T s r e)

theorem known (T : Family n) (v : Fin n) :
    places (past T v) v d = places T v d ∧ triples (past T v) v = triples T v := by
  simp only [places,triples,Own,count,seen T (le_refl v),Extra.seen_links T (le_refl v),
    seen_batch T (le_refl v)]
  exact ⟨by congr 2,trivial⟩

theorem history (T : Family n) (v : Fin n) (s : Vec F) (r : Seed F n d)
    (x : Place n) (hx : x ∈ places T v d) :
    emit (past T v) v s r x = emit T v s r x := by
  rcases x with _|_|e
  · rfl
  · rfl
  have m : e ∈ batch T v := by simpa only [places,inr_mem_disjSum] using hx
  exact congrArg (word e) (funext (history_value T m s r))

theorem history_plus (T : Family n) (m : e ∈ triples T v) (s : Vec F) (r : Seed F n d) :
    plus (past T v) s r e = plus T s r e :=
  congrArg third (funext (history_value T (mem_filter.mp m).1 s r))

theorem same_iff : Same T I s t r r' ↔
    (∀ v ∈ I, ∀ x ∈ places T v d, emit T v s r x = emit T v t r' x) ∧
    (∀ v ∈ I, ∀ e ∈ triples T v, plus T s r e = plus T t r' e) := by
  constructor
  · intro a
    constructor
    · intro v hv x hx
      rcases x with u|⟨j,i⟩|e
      · have h : Own T v d := by
          by_contra no
          simp [places,no] at hx
        exact a.own _ hv h
      · have h : j < count T d v ∧ i ∈ partners v := by simpa [places] using hx
        exact a.pair _ hv _ h.2 _ h.1
      · have h : e ∈ batch T v := by simpa [places] using hx
        exact (readout.mpr (a.outputs v hv e h)).1
    intro v hv e m
    exact (readout.mpr (a.outputs v hv e (mem_filter.mp m).1)).2 (mem_filter.mp m).2
  rintro ⟨x,y⟩
  refine ⟨fun v hv h ↦ ?_, fun v hv i m j w ↦ ?_, fun v hv e h ↦ ?_⟩
  · exact x v hv (.inl ()) (by simp [places,h])
  · exact x v hv (.inr (.inl (j,i))) (by simp [places,w,m])
  exact readout.mp ⟨x v hv (.inr (.inr e)) (by simp [places,h]),
    fun a ↦ y v hv e (mem_filter.mpr ⟨h,a⟩)⟩

end
end VectorSharing
