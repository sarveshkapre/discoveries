import Ranked.Matching

/-!
# A formulation using only vertex subsets and parents

A set contains all ancestors exactly when it is closed under the parent
map. On such a set an injection commuting with the two parent maps
preserves and reflects edges. This version does not use words, ranks
or the auxiliary split representation.
-/

noncomputable section
open Finset
namespace Ranked
variable {n : ℕ}

/-- The root is its own parent. All other edges point to earlier labels. -/
def parent (p : Parents n) : Vertex n → Vertex n := Fin.cases 0 (Parents.prev p)

@[simp] theorem parent_root (p : Parents n) : parent p 0 = 0 := rfl

@[simp] theorem parent_child (p : Parents n) (i : Fin n) : parent p i.succ = Parents.prev p i :=
  Fin.cases_succ _

/-- A rooted subtree of p with a specified root-preserving copy in q. -/
structure Embeds (p q : Parents n) (A : Finset (Vertex n)) (f : Vertex n → Vertex n) : Prop where
  root : 0 ∈ A
  fixed : f 0 = 0
  inj : Set.InjOn f A
  closed : ∀ i ∈ A, parent p i ∈ A
  commutes : ∀ i ∈ A, f (parent p i) = parent q (f i)

def edgeOf (p : Parents n) (x y : Vertex n) :=
  x ≠ y ∧ (parent p x = y ∨ parent p y = x)

theorem Embeds.reflects {p q : Parents n} {A : Finset (Vertex n)} {f : Vertex n → Vertex n}
    (h : Embeds p q A f) {x y : Vertex n} (hx : x ∈ A) (hy : y ∈ A) :
    edgeOf q (f x) (f y) ↔ edgeOf p x y := by
  have eq {u v : Vertex n} (hu : u ∈ A) (hv : v ∈ A) : f u = f v ↔ u = v :=
    ⟨fun e => h.inj hu hv e,congrArg f⟩
  rw [edgeOf, edgeOf, ← h.commutes _ hx, ← h.commutes _ hy, ne_eq, ne_eq,
    eq hx hy, eq (h.closed _ hx) hy, eq (h.closed _ hy) hx]

/-- Largest size using common roots. The unrestricted optimum is at least this large. -/
def maximumRooted (p q : Parents n) : ℕ := by
  classical
  exact (univ.filter (fun A : Finset (Vertex n) => ∃ f, Embeds p q A f)).sup Finset.card

theorem Embeds.le {p q : Parents n} {A : Finset (Vertex n)} {f : Vertex n → Vertex n}
    (h : Embeds p q A f) : A.card ≤ maximumRooted p q := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,⟨f,h⟩⟩)

theorem maximum_self (p : Parents n) : maximumRooted p p = n+1 := by
  classical
  have e : Embeds p p univ id :=
    ⟨mem_univ _,rfl,Function.injective_id.injOn,fun _ _ => mem_univ _,fun _ _ => rfl⟩
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · simpa [Vertex] using card_le_univ i
  · simpa [Vertex] using e.le

theorem Match.le {p q : Parents n} {k : ℝ} (h : Match p q k) (hk : 0 < k) :
    k ≤ (maximumRooted p q:ℝ) := by
  obtain ⟨S,c,b,⟨g,gi,g0,ge⟩,⟨t,ti,t0,te⟩⟩ := h
  have s0 : [] ∈ S := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast hk.trans_le b)
    exact c List.nil_prefix hv
  let A := S.image g
  let f := t ∘ Function.invFunOn g S
  have e {v} (hv : v ∈ S) : f (g v) = t v := congrArg t (gi.leftInvOn_invFunOn hv)
  have a : 0 ∈ A := mem_image.mpr ⟨[],s0,g0⟩
  have z : f 0 = 0 := by rw [← g0, e s0, t0,g0]
  have step (x : Vertex n) (hx : x ∈ A) :
      parent p x ∈ A ∧ f (parent p x) = parent q (f x) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    cases v using List.reverseRecOn with
    | nil => simp [g0,z,a]
    | append_singleton v j =>
      have hv' := c (List.prefix_append v [j]) hv
      obtain ⟨i,hi,pa⟩ := ge _ _ hv
      obtain ⟨l,hl,pb⟩ := te _ _ hv
      rw [e hv,hi,hl,parent_child,parent_child,← pa,← pb,e hv']
      exact ⟨mem_image_of_mem g hv', rfl⟩
  have m : Embeds p q A f := by
    refine ⟨a,z,?_,fun i hi => (step i hi).1,fun i hi => (step i hi).2⟩
    intro x hx y hy hxy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [e hv,e hw] at hxy
    exact congrArg g (ti hv hw hxy)
  have ca : A.card = S.card := card_image_iff.mpr gi
  exact b.trans (Nat.cast_le.mpr (ca.ge.trans m.le))

end Ranked
