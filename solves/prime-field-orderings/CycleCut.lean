import Mathlib

/-! For Graham's question we compare nonempty prefix sums only.
We keep the starting vertex separate. -/

namespace PrimeWalk

variable {G : Type} [AddCommGroup G]

def walk (a : G) : List G → List G
  | [] => []
  | b :: l => (a+b) :: walk (a+b) l

def Valid (l : List G) := (walk 0 l).Nodup

theorem translate (a b : G) (l : List G) :
    walk (a+b) l = (walk b l).map (a+·) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => simp only [walk, List.map_cons, add_assoc, ih]

theorem from_zero (a : G) (l : List G) :
    walk a l = (walk 0 l).map (a+·) := by
  simpa only [add_zero] using translate a 0 l

theorem shift (a : G) (l : List G) :
    (walk a l).Nodup ↔ Valid l := by
  rw [from_zero, List.nodup_map_iff (add_right_injective a)]
  rfl

theorem compose (a : G) (l r : List G) :
    walk a (l ++ r) = walk a l ++ walk (a + l.sum) r := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons b l ih => simp [walk, ih, add_assoc]

@[simp] theorem walk_length (a : G) (l : List G) :
    (walk a l).length = l.length := by
  induction l generalizing a <;> simp_all [walk]

theorem prefix_vertex {x a : G} {s : List G} (h : x ∈ walk a s) :
    ∃ l r, s = l ++ r ∧ a + l.sum = x := by
  induction s generalizing a with
  | nil => simp [walk] at h
  | cons b s ih =>
    rcases List.mem_cons.mp h with h | h
    · exact ⟨[b],s,rfl,by simp [h]⟩
    · obtain ⟨l,r,he,hx⟩ := ih h
      exact ⟨b::l,r,by rw [he]; rfl,by simpa [add_assoc] using hx⟩

theorem rotate {l r : List G} (hz : (l ++ r).sum = 0) :
    walk l.sum (r ++ l) = walk l.sum r ++ walk 0 l := by
  rw [compose, ← List.sum_append, hz]

theorem rotate_valid {l r : List G} (hz : (l ++ r).sum = 0)
    (hv : Valid (l ++ r)) : Valid (r ++ l) := by
  apply (shift l.sum _).mp
  rw [rotate hz]
  unfold Valid at hv
  rw [compose, zero_add] at hv
  exact List.perm_append_comm.nodup_iff.mp hv

theorem cut_last {x y : G} {l : List G} (hz : (l ++ [y]).sum = 0)
    (hv : Valid (l ++ [y])) : Valid (x :: l) := by
  have hs : l.sum + y = 0 := by simpa using hz
  unfold Valid at hv ⊢
  simp only [compose, zero_add, walk, hs] at hv
  have h : (0 :: walk 0 l).Nodup :=
    (List.perm_append_comm (l₁ := walk 0 l) (l₂ := [0])).nodup_iff.mp hv
  rw [walk, zero_add, from_zero x l]
  simpa only [List.map_cons, add_zero] using h.map (add_right_injective x)

theorem insert_after {s : List G} {u x : G} (hz : s.sum = 0) (hv : Valid s)
    (hx : x ∈ walk 0 s) (hout : x + u ∉ walk 0 s) :
    ∃ t, t.Perm s ∧ Valid (t ++ [u]) := by
  obtain ⟨l,r,rfl,h⟩ := prefix_vertex hx
  rw [zero_add] at h
  subst x
  refine ⟨r ++ l,List.perm_append_comm,?_⟩
  have hr : (r ++ l).sum = 0 := by
    rw [List.sum_append, add_comm, ← List.sum_append, hz]
  apply (shift l.sum _).mp
  rw [compose,hr,add_zero,rotate hz,walk,walk]
  have hd := (shift l.sum _).mpr (rotate_valid hz hv)
  rw [rotate hz] at hd
  refine List.nodup_append.mpr ⟨hd, by simp, ?_⟩
  intro a ha b hb
  have hb' : b = l.sum + u := by simpa using hb
  intro he
  apply hout
  rw [compose,zero_add,← hb',← he]
  exact List.perm_append_comm.mem_iff.mp ha

end PrimeWalk
#print axioms PrimeWalk.rotate_valid
#print axioms PrimeWalk.cut_last
#print axioms PrimeWalk.insert_after
