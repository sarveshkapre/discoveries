import QuintRealize

/-! Count a union of pairwise disjoint lanes. All cutoffs are inclusive. -/
namespace SignedGreedy.Quint
namespace Span

def disjoint : List Span → Bool
  | [] => true
  | s::ts => ts.all (fun t => s.misses t) && disjoint ts

def size (s : Span) (x : ℤ) := max 0 ((min s.h x-s.l)/12+1)
def count (ts : List Span) (x : ℤ) := (ts.map (fun t => t.size x)).sum

theorem size_step (s : Span) (x : ℤ) :
    (s.Has x → s.size x=s.size (x-1)+1) ∧ (¬s.Has x → s.size x=s.size (x-1)) := by
  unfold Has size
  constructor <;> intro h <;> omega

theorem count_step {ts : List Span} (h : disjoint ts) (x : ℤ) :
    (inList ts x → count ts x=count ts (x-1)+1) ∧
    (¬inList ts x → count ts x=count ts (x-1)) := by
  induction ts with
  | nil => simp [inList,count]
  | cons s ts ih =>
    have q : inList (s::ts) x ↔ s.Has x ∨ inList ts x := by
      simp [inList]
    simp only [q,count,List.map_cons,List.sum_cons]
    simp only [disjoint,Bool.and_eq_true] at h
    specialize ih h.2
    unfold count at ih
    obtain ⟨yes,no⟩ := s.size_step x
    by_cases hs : s.Has x
    · have := ih.2 (missList h.1 hs)
      specialize yes hs
      simp only [hs,true_or,not_true_eq_false,false_implies,and_true,true_implies]
      omega
    · specialize no hs
      simp only [hs,false_or]
      constructor
      · intro u
        have := ih.1 u
        omega
      · intro u
        have := ih.2 u
        omega

theorem flat {ts : List Span} (h : disjoint ts) {x y : ℤ}
    (lt : x < y) (yh : inList ts y)
    (between : ∀ z, x < z → z < y → ¬ inList ts z) :
    count ts y = count ts x+1 := by
  have eq (u : ℕ) (hi : x+u<y) : count ts (x+u)=count ts x := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [(count_step h _).2 (between _ (by omega) hi),
        show x+((u+1:ℕ):ℤ)-1=x+u by omega]
      exact ih (by omega)
  have r := eq (y-1-x).toNat (by omega)
  rw [show x+((y-1-x).toNat:ℤ)=y-1 by omega] at r
  rw [(count_step h _).1 yh,r]

end Span

namespace Table

def lengthCheck (T : Table) (L : ℤ) : Bool :=
  Span.disjoint T.choices && decide (Span.count T.choices (-1)=0 ∧ Span.count T.choices T.last=L)

variable {T : Table} {a : ℕ → ℤ} {k m : ℕ} {X L : ℤ} {F : ℤ → Prop}

theorem count (g : Greedy (rule T.m) a) (ok : T.check) (e : T.Entry a k X F)
    (len : T.lengthCheck L) (km : k≤m)
    (last : a (m+3)=X+T.last+1) : (m:ℤ)+4=k+L := by
  simp only [lengthCheck,Bool.and_eq_true,decide_eq_true_eq] at len
  have h := ending ok
  have := h.start
  have := h.stop
  have done : T.Done a k X T.last := by
    intro r hr b hb lt
    exact up_to g ok e T.last.toNat r hr b hb (by omega)
  obtain ⟨s,hs,p,_,_,_⟩ := h.final
  have v := row ok hs
  obtain ⟨j,u⟩ := done s hs s.hi ⟨v.ord,le_rfl,v.residue⟩ (by have := v.d;omega)
  have mj : m=j+1 := by
    have q : m+3=j+1+3 := g.mono.injective (by rw [last,u.after.h3,p])
    omega
  have rank (r : ℕ) (lo : k≤r) (hi : r ≤ m+3) :
      Span.count T.choices (a r-1-X) = r+1-(k:ℤ) := by
    induction r,lo using Nat.le_induction with
    | base =>
      rw [e.start.h0,show X+1-1-X=0 by omega,
        (Span.count_step len.1 0).1 (T.init_pick le_rfl (by decide)),zero_sub,len.2.1]
      omega
    | succ r hr ih =>
      have past := g.mono.monotone hr
      rw [e.start.h0] at past
      have next := g.step r
      have le := g.mono.monotone hi
      rw [last] at le
      have yr : T.picked (a (r+1)-1-X) := prefix_pick (j:=r+1) g e u.ledger (by omega) (by omega) (by omega)
      have t : Span.count T.choices (a (r+1)-1-X) = Span.count T.choices (a r-1-X)+1 := by
        apply Span.flat len.1 (by omega) yr
        intro z l h' chosen
        have hit := taken ok e done chosen (by omega)
        exact between g (i:=r) (by omega) (by omega) hit
      have := ih (by omega)
      omega
  have endRank := rank (m+3) (by omega) le_rfl
  rw [last,show X+T.last+1-1-X=T.last by omega,len.2.2] at endRank
  omega

end Table
end SignedGreedy.Quint
