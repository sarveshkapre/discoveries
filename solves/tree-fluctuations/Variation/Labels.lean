import Variation.Draw

/-!
# A supply of labels for matching branches

Join words differing by one leading letter. Above the word r, reserve
the branch i::r for a matched pair. All other children can use labels
strictly larger than i. This lets the two drawings agree on a common
connected set without imposing any order on the siblings.
-/

noncomputable section
namespace Variation.Graph
open Variation.Tree Finset

def words : Net where
  Adj x y := ∃ i : ℕ, x = i::y ∨ y = i::x
  symm := ⟨fun _ _ ⟨i,h⟩ => ⟨i,h.symm⟩⟩
  loopless := by
    constructor
    rintro x ⟨i,h⟩
    have e : x = i::x := h.elim id id
    have := congrArg List.length e
    simp at this

def room (r : Label) (k : ℕ) (x : Label) :=
  x = r ∨ ∃ i ≥ k, ∃ p : Label, x = p ++ (i::r)

variable {A B : Vertices} {x y r : Label} {k : ℕ}

theorem longer (h : room r k x) : r.length ≤ x.length := by
  rcases h with rfl | ⟨_,_,p,rfl⟩
  · exact le_rfl
  simp
  omega

theorem suffix (h : room (k::r) 0 x) : ∃ p, x = p ++ (k::r) := by
  rcases h with rfl | ⟨i,_,p,rfl⟩
  · exact ⟨[],rfl⟩
  exact ⟨p++[i],by simp⟩

theorem different (h : room (k::r) 0 x) (g : room r (k+1) y) :
    x ≠ y := by
  rintro rfl
  obtain ⟨p,rfl⟩ := suffix h
  rcases g with e | ⟨i,hi,q,u⟩
  · have t := congrArg List.length e
    simp at t
    omega
  have t := (List.append_inj' u (by simp)).2
  have e := (List.cons.inj t).1
  omega

theorem rooms (h : ∀ x ∈ A, room (k::r) 0 x) (g : ∀ y ∈ B, room r (k+1) y) :
    ∀ z ∈ A ∪ B, room r k z := by
  intro z hz
  rcases mem_union.mp hz with a | b
  · exact .inr ⟨k,le_rfl,suffix (h z a)⟩
  rcases g z b with e | ⟨i,hi,t⟩
  · exact .inl e
  exact .inr ⟨i,by omega,t⟩

theorem word_bridge (h : ∀ x ∈ A, room (k::r) 0 x) (g : ∀ y ∈ B, room r (k+1) y)
    (ha : k::r ∈ A) (hb : r ∈ B) : Bridge words A B (k::r) r := by
  refine ⟨ha,hb,disjoint_left.mpr (fun x hx hy => different (h x hx) (g x hy) rfl),
    ⟨k,.inl rfl⟩,?_⟩
  intro x y hx hy e
  obtain ⟨i,d | d⟩ := e
  · rcases g y hy with rfl | ⟨j,hj,p,rfl⟩
    · obtain ⟨l,w⟩ := suffix (h x hx)
      have eq := d.symm.trans w
      have u := congrArg List.length eq
      cases l
      · exact ⟨w,rfl⟩
      simp at u
      omega
    · have m : room r (k+1) x := .inr ⟨j,hj,i::p,d⟩
      exact (different (h x hx) m rfl).elim
  have m : room (k::r) 0 y := by
    rcases h x hx with e | ⟨j,hj,p,rfl⟩
    · exact .inr ⟨i,Nat.zero_le _,[],by simp [d,e]⟩
    exact .inr ⟨j,hj,i::p,d⟩
  exact (different m (g y hy) rfl).elim

theorem draw_any (t : Tree) (r : Label) (k : ℕ) :
    ∃ A, Draw words t A r ∧ ∀ x ∈ A, room r k x := by
  induction t generalizing r k with
  | tip => exact ⟨{r},.root _,fun _ e => .inl (mem_singleton.mp e)⟩
  | put x a ih jh =>
    obtain ⟨A,f,h⟩ := ih (k::r) 0
    obtain ⟨B,g,w⟩ := jh r (k+1)
    exact ⟨_,.join f g (word_bridge h w f.mem g.mem),rooms h w⟩

end Variation.Graph
