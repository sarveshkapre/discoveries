import ShiftGap
import ShiftDepth

/-! The two displayed siblings lose exactly one path at the first
level at which separation becomes possible. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

variable {c e : ℕ}

theorem spaced_counts (n : ℕ) (gu : Good u) (su : Small m u) (x : m+n≤a) (y : a+n<b)
    (z : m+n≤c) (t : c+n<e) :
    census (ext a b u) n = census (ext c e u) n := by
  apply (spaced n gu su x y z t).census_eq
  · exact ext_good.mpr ⟨gu,su.weaken (by omega),by omega⟩
  · exact ext_good.mpr ⟨gu,su.weaken (by omega),by omega⟩

theorem first_collision (n : ℕ) (gu : Good u) (su : Small m u)
    (x : m+(n+1) ≤ a) (y : a+(n+1)<b) (z : m+(n+1)≤c) (t : c+(n+1)=e) :
    census (ext a b u) (n+1) = census (ext c e u) (n+1) + 1 := by
  induction n generalizing u m a b c e
  case zero =>
    have one (w : Word) : census w 1 = (kids w).length := by
      have q (l : List Word) : l.flatMap (layer 0) = l := by
        induction l with
        | nil => rfl
        | cons t l h => rw [List.flatMap_cons,h]; rfl
      rw [census,layer,q]
    simp only [Nat.zero_add,one,ext_kids gu su (show m<a by omega) (show a<b by omega),
      ext_kids gu su (show m<c by omega) (show c<e by omega),
      if_pos (show a+1<b by omega),if_neg (show ¬c+1<e by omega),
      List.length_append,List.length_map,List.length_cons,
      List.length_nil]
  case succ n ih =>
    have e1 : ∀ v ∈ kids u, census (ext a b v) (n+1) = census (ext c e v) (n+1) := by
      intro v hv
      exact spaced_counts _ (mem_kids.mp hv).2 (small_kid su hv) (by omega)
        (by omega) (by omega) (by omega)
    have e2 := spaced_counts (n+1) gu su (show m+(n+1)≤a by omega) (show a+(n+1)<b+1 by omega)
      (show m+(n+1)≤c by omega) (show c+(n+1)<e+1 by omega)
    have e3 := ih (a:=a+1) (b:=b) (c:=c+1) (e:=e) gu su
      (by omega) (by omega) (by omega) (by omega)
    have e4 (l : List Word) (s : l ⊆ kids u) :
        ((l.map (ext a b)).flatMap (layer (n+1))).length =
        ((l.map (ext c e)).flatMap (layer (n+1))).length := by
      induction l with
      | nil => rfl
      | cons w l hh =>
        have hw := e1 w (s (.head _))
        have hl := hh (fun _ hv => s (.tail _ hv))
        simp only [List.map_cons,List.flatMap_cons,List.length_append,hl]
        exact congrArg (· + _) hw
    unfold census at e2 e3 ⊢
    have eq (w : Word) : layer (n+1+1) w = (kids w).flatMap (layer (n+1)) := rfl
    rw [eq,eq,
      ext_kids gu su (show m<a by omega) (show a<b by omega),
      ext_kids gu su (show m<c by omega) (show c<e by omega),
      if_pos (show a+1<b by omega),if_pos (show c+1<e by omega)]
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.length_append,
      List.length_nil,e4 _ (fun _ x => x), e2,e3]
    omega

theorem sharp_example (t : ℕ) :
    census (left t) (t+1) = census (right t) (t+1) + 1 :=
  first_collision t good_nil (m:=0) small_nil (a:=t+1) (b:=2*t+4) (c:=t+2)
    (e:=2*t+3) (by omega) (by omega) (by omega) (by omega)

theorem first_difference (t : ℕ) :
    Twin t (left t) (right t) ∧ ¬Twin (t+1) (left t) (right t) := by
  obtain ⟨_,l,r,_,v⟩ := long_siblings t
  refine ⟨v,fun h => ?_⟩
  have z := h.census_eq (mem_kids.mp l).2 (mem_kids.mp r).2
  have := sharp_example t
  omega

def boxes : Word → ℕ
  | [] => 0
  | a::t => a+1+boxes t

theorem small_boxes (u : Word) : Small (boxes u) u := by
  induction u with
  | nil => exact small_nil
  | cons a u ih =>
    rw [boxes,small_cons]
    exact ⟨by omega,ih.weaken (by omega)⟩

theorem sibling_bound (a : u ∈ kids w) (b : v ∈ kids w)
    (h : Twin (5*(boxes w+1)) u v) : u = v :=
  linear_depth (mem_kids.mp a).2 (mem_kids.mp b).2 (small_kid (small_boxes w) a)
    (small_kid (small_boxes w) b) h

theorem every_size (n : ℕ) (hn : 6≤n) :
    ∃ w u v, Good w ∧ boxes w=n ∧ u ∈ kids w ∧ v ∈ kids w ∧
      u≠v ∧ Twin ((n-1)/3-1) u v := by
  let a := n/3-1
  let b := n-n/3-1
  have y : a+1<b := by dsimp [a,b]; omega
  have x : a<b := by omega
  refine ⟨[a,b],[a,b+1],[a+1,b],by simp [Above,x],?_,?_,?_,by simp,?_⟩
  · simp only [boxes,a,b]
    omega
  · exact mem_kids.mpr ⟨.inr (by simp [bumps]),by simp [Above]; omega⟩
  · exact mem_kids.mpr ⟨.inr (by simp [bumps]),by simp [Above,y]⟩
  · apply spaced ((n-1)/3-1) good_nil (m:=0) small_nil
      (a:=a) (b:=b+1) (c:=a+1) (e:=b) <;> dsimp [a,b] <;> omega

#print axioms every_size
#print axioms sibling_bound
#print axioms sharp_example
#print axioms first_difference
end Shift
