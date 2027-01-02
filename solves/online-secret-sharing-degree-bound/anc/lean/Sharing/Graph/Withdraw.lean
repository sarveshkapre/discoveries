import Sharing.Graph.Footprints

/-! # Which tickets can an old neighbor spend?

A sink gets one evaluation shared by its two edges, so it asks each
neighbor for one fewer ticket. At the very last step we may have to
spend h+1 on the old edge instead of h. There is then no next step.
-/

namespace Frontier
open Arrival Network Finset
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j q : ℕ} {S : Packet}

theorem live_neighbor (e : E i j) (hj : j < k) : 0 < rank E i k :=
  card_pos.mpr ⟨j, mem_before.mpr ⟨hj,e⟩⟩

theorem unique_neighbor {l : ℕ} (one : rank E i k = 1)
    (e : E i j) (hj : j < k) (f : E i l) (hl : l < k) : j = l := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  have same (v) (ev : E i v) (hv : v < k) : v = x :=
    mem_singleton.mp (hx ▸ (show v ∈ before E i k from mem_before.mpr ⟨hv,ev⟩))
  exact (same _ e hj).trans (same _ f hl).symm

theorem rank_next (E : Graph) (i k : ℕ) :
    rank E i (k+1) = rank E i k + if E i k then 1 else 0 := by
  have out : k ∉ before E i k := by simp
  by_cases e : E i k
  · have u : before E i (k+1) = insert k (before E i k) := by
      ext j
      simp only [mem_before, mem_insert]
      rcases lt_trichotomy j k with l|rfl|r
      · simp [l, l.ne, Nat.lt_succ_of_lt l]
      · simp [e]
      · simp [r.ne', r.not_gt, Nat.not_lt.mpr r]
    unfold rank
    rw [u, card_insert_of_notMem out, if_pos e]
  · have u : before E i (k+1) = before E i k := by
      ext j
      by_cases d : j = k
      · simp [d, e]
      · simp only [mem_before]
        exact and_congr_left' (by omega)
    simp [rank,u,e]

/-- Tokens spent at one old neighbor, in their original versions.
The split into private and opposite tickets is only needed before the last
arrival. Every old holder named in a footprint really is old. -/
structure Draw (E : Graph) (P : Book) (k h i q : ℕ) (S : Packet) : Prop where
  size : #S = 2*h-q
  source : ∀ t ∈ S, Trace P k t {i} ∅ ∨ ∃ j < k, E i j ∧ Trace P k t {i} {j}
  private_count : k+1 < h+3 → rank E i k = 1 →
    #{t ∈ S | Trace P k t {i} ∅} = h-q
  edge_count : k+1 < h+3 → ∀ j < k, E i j →
    #{t ∈ S | Trace P k t {i} {j}} = h

theorem Draw.held (d : Draw E P k h i q S) : S ⊆ P i := by
  intro t ht
  rcases d.source t ht with a|⟨j,_,_,a⟩ <;> exact a.on_left i (by simp)

/-- If a ticket is reversed, exactly one old vertex sees the opposite
version, and at most one old vertex already sees that reversal. -/
theorem Draw.trace (d : Draw E P k h i q S) {t : Ticket} (ht : t ∈ S) :
    ∃ A : Team, #A ≤ 1 ∧ (∀ j ∈ A, j < k ∧ E i j) ∧ Trace P k t {i} A := by
  rcases d.source t ht with a|⟨j,hj,e,a⟩
  · exact ⟨∅, by simp, by simp, a⟩
  · exact ⟨{j}, by simp, by simp [hj,e], a⟩

theorem Draw.isolated (d : Draw E P k h i q S) (zero : rank E i k = 0) {t : Ticket}
    (ht : t ∈ S) : Trace P k t {i} ∅ := by
  rcases d.source t ht with a|⟨j,hj,e,_⟩
  · exact a
  have pos := live_neighbor e hj
  omega

private theorem draw_endpoint (g : Frame E (h+3) 2 (h+3)) (e : E i j) (hj : j < k)
    (one : rank E i k = 1) {r s : ℕ} (raw : Supply P k {i} ∅ r)
    (shared : Supply P k {i} {j} s) (size : r+s = 2*h-q)
    (early : k+1 < h+3 → r = h-q ∧ s = h) :
    ∃ V, Draw E P k h i q V := by
  obtain ⟨U,cu,pu⟩ := raw
  obtain ⟨V,cv,pv⟩ := shared
  have ne : i ≠ j := by rintro rfl; exact g.loop i e
  have dif (t : Ticket) (a : Trace P k t {i} {j}) (b : Trace P k t {i} ∅) : False :=
    a.different hj ne b rfl
  have dis : Disjoint U V :=
    disjoint_left.mpr (fun t u v ↦ dif t (pv _ v) (pu _ u))
  refine ⟨U ∪ V, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint dis, cu, cv, size]
  · intro t ht
    exact (mem_union.mp ht).imp (pu t) (fun z ↦ ⟨j,hj,e,pv t z⟩)
  · intro lt _
    have eq : (U ∪ V).filter (fun t ↦ Trace P k t {i} ∅) = U := by
      ext t
      rw [mem_filter, mem_union]
      exact ⟨fun p ↦ p.1.resolve_right (fun u ↦ dif t (pv _ u) p.2),
        fun u ↦ ⟨.inl u,pu _ u⟩⟩
    rw [eq, cu, (early lt).1]
  · intro lt w hw ew
    obtain rfl := unique_neighbor one e hj ew hw
    have eq : (U ∪ V).filter (fun t ↦ Trace P k t {i} {j}) = V := by
      ext t
      rw [mem_filter, mem_union]
      exact ⟨fun p ↦ p.1.resolve_left (fun u ↦ dif t p.2 (pu _ u)),
        fun u ↦ ⟨.inr u,pv _ u⟩⟩
    rw [eq, cv, (early lt).2]

/-- Withdrawal lemma. The same statement covers a new endpoint (q=0)
and the individual portions at a sink (q=1). -/
theorem withdraw (g : Frame E (h+3) 2 (h+3)) (stock : Reserves E P k h)
    (hh : 2 ≤ h) (hk : k < h+3) (hi : i < k) (e : E k i) (hq : q ≤ 1) :
    ∃ V, Draw E P k h i q V := by
  have old := (g.earlier (g.symm _ _ e) hi hk).2
  by_cases zero : rank E i k = 0
  · obtain ⟨V, size, all⟩ := (stock.alone i hi zero).trim (by omega : 2*h-q ≤ 4*h-k)
    refine ⟨V, size, fun t ht ↦ .inl (all _ ht), fun _ a ↦ (zero_ne_one (zero.symm.trans a)).elim, ?_⟩
    intro _ j hj ej
    have pos := live_neighbor ej hj
    omega
  have one : rank E i k = 1 := by omega
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < #(before E i k) from by unfold rank at one; omega)
  obtain ⟨hj,ej⟩ := mem_before.mp mj
  have pos := live_neighbor (g.symm _ _ ej) hi
  by_cases edge : rank E j k = 1
  · obtain ⟨raw,shared⟩ := stock.short i hi j hj ej one edge
    by_cases lt : k+1 < h+3
    · exact draw_endpoint g ej hj one (raw.trim (by omega : h-q ≤ _))
        (shared.trim (by omega : h ≤ _)) (by omega) (by simp)
    · exact draw_endpoint g ej hj one (raw.trim (by omega : h-1 ≤ _))
        (shared.trim (by omega : 2*h-q-(h-1) ≤ _)) (by omega) (by omega)
  · obtain ⟨raw,shared⟩ := stock.long i hi j hj ej one (by omega)
    exact draw_endpoint g ej hj one (raw.trim (by omega : h-q ≤ _)) shared (by omega) (by simp)

end
end Frontier
