import Sharing.Graph.BookStep

/-! # What the delivery can touch

A private slot at a nonneighbor can only be used by an invitation. An
edge with neither endpoint selected keeps all its available labels. If
one endpoint is selected, the precise withdrawal list protects the rest.
-/

namespace Frontier.Filled
open Arrival Network Finset
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j m n : ℕ} {S V : Packet}
  {c : ℕ → Ticket} {t : Ticket}

theorem private_use (a : Filled E P k h V S c) (z : Labels E P k h)
    (hi : i < k) (ni : ¬ E k i) (tr : Trace P k t {i} ∅) (touch : Touched S t) :
    i ∈ invite E k h ∧ c i = t := by
  obtain ⟨u,hu,eq⟩ := touch
  rcases a.old_point z hi (tr.on_left _ (by simp)) hu eq with v|b
  · obtain ⟨j,hj,e,w,hw,r⟩ := (a.main.backed _ v).old
    have same := (tr.sole hj hw (r.trans eq)).1
    exact (ni (same ▸ e)).elim
  exact ⟨b.1,b.2.1⟩

theorem minus_one (a : Filled E P k h V S c) (z : Labels E P k h)
    (hi : i < k) (ni : ¬ E k i) (s : Supply P k {i} ∅ m) (cost : n+1 ≤ m) :
    Supply (append P k S) (k+1) {i} ∅ n := by
  refine s.keep (V:={c i}) (by simp [hi.ne']) (by simp) ?_ (by simpa using cost)
  intro t tr touch
  exact mem_singleton.mpr (a.private_use z hi ni tr touch).2.symm

theorem same_edge (a : Filled E P k h V S c) (z : Labels E P k h)
    (hi : i < k) (hj : j < k) (ij : i ≠ j) (ni : ¬E k i) (nj : ¬E k j)
    (s : Supply P k {i} {j} m) : Supply (append P k S) (k+1) {i} {j} m := by
  refine s.preserve (by simp [hi.ne']) (by simp [hj.ne']) ?_ le_rfl
  rintro t tr ⟨u,hu,eq⟩
  rcases a.old_point z hi (tr.on_left _ (by simp)) hu eq with v|⟨p,w,_⟩
  · obtain ⟨l,hl,e,t',mt,r⟩ := (a.main.backed _ v).old
    rcases tr.exact_at l hl t' mt (r.trans eq) with x|x
    · exact ni ((mem_singleton.mp x.1) ▸ e)
    · exact nj ((mem_singleton.mp x.1) ▸ e)
  · have bad := a.pick i p
    rw [w] at bad
    exact tr.different hj ij bad rfl

theorem same_pair (a : Filled E P k h V S c) (z : Labels E P k h)
    (hi : i < k) (hj : j < k) (ij : i ≠ j) (ni : ¬E k i)
    (s : Partners P k i j) : Partners (append P k S) (k+1) i j := by
  obtain ⟨t,B,num,tr⟩ := s
  -- Drop any indices outside the actual prefix from the witness.
  have trimmed : Trace P k t {i,j} (B ∩ range k) := by
    refine ⟨tr.binary,tr.on_left,fun l ml ↦ tr.on_right l (mem_inter.mp ml).1,?_⟩
    intro l hl u mu eq
    exact (tr.exact_at l hl u mu eq).imp_right (fun x ↦
      ⟨mem_inter.mpr ⟨x.1,mem_range.mpr hl⟩, x.2⟩)
  refine ⟨t, B ∩ range k, (card_le_card inter_subset_left).trans num,
    trimmed.keep (by simp [hi.ne',hj.ne']) (by simp) ?_⟩
  rintro ⟨u,hu,eq⟩
  have p := tr.on_left i (by simp)
  have q := tr.on_left j (by simp)
  have eq' : u = t := Prod.ext eq (by
    by_contra ne
    exact ni (a.neighbor z hi p hu eq ne))
  subst u
  rcases a.old_point z hi p hu rfl with v|⟨m,e,_⟩
  · exact ij ((a.main.backed _ v).thin _ hi p _ hj q)
  · have raw := a.pick i m
    rw [e] at raw
    exact ij (raw.sole hj q rfl).1.symm

/-- At a selected vertex i with no triangle, every old ticket with only
unnamed other holders must be accounted for by i's own draw. -/
theorem accounting (a : Filled E P k h V S c) (z : Labels E P k h)
    (hi : i < k) (ei : E k i) (sep : ∀ j < k, E i j → ¬E k j) :
    ∃ W, Draw E P k h i (back E k - 1) W ∧ (∀ t ∈ W, reverse t ∈ S) ∧
      ∀ t A, Trace P k t {i} A → (∀ j ∈ A, ¬E k j) → Touched S t → t ∈ W := by
  rcases a.main.spent i hi ei with ⟨j,hj,e,f⟩|⟨W,d,p,use⟩
  · exact (sep j hj e f).elim
  refine ⟨W,d, fun _ mt ↦ a.belongs (p _ mt), ?_⟩
  rintro t A tr free ⟨u,hu,eq⟩
  have old := tr.on_left i (by simp)
  have v := (a.old_point z hi old hu eq).resolve_right
    (fun r ↦ (invited.mp r.1).2.2.2.2.1 ei)
  rcases use t old ⟨u,v,eq⟩ with ok|⟨j,hj,ne,e,w,hw,r⟩
  · exact ok
  rcases tr.exact_at j hj _ hw r with m|m
  · exact (ne (mem_singleton.mp m.1)).elim
  · exact (free _ m.1 e).elim

/-- An old isolate gets its first edge. A sink takes 2h−1 private slots,
and a new endpoint takes 2h. -/
theorem open_edge (a : Filled E P k h V S c) (z : Labels E P k h)
    (stock : Reserves E P k h) (hi : i < k) (ei : E k i) (zero : rank E i k = 0)
    {r : ℕ} (pay : r + (2*h - (back E k - 1)) ≤ 4*h-k) :
    Supply (append P k S) (k+1) {i} ∅ r ∧
    Supply (append P k S) (k+1) {i} {k} (2*h - (back E k - 1)) := by
  have sep (l) (hl : l < k) (e : E i l) : ¬E k l := by
    have pos := live_neighbor e hl
    omega
  obtain ⟨W,d,p,use⟩ := a.accounting z hi ei sep
  constructor
  · apply (stock.alone _ hi zero).keep (V:=W) (by simp [hi.ne']) (by simp)
    · exact fun t tr ↦ use t ∅ tr (by simp)
    · rwa [d.size]
  · rw [←d.size]
    exact new_edge hi (a.simple z) (fun t ht ↦ ⟨d.isolated zero ht,p _ ht⟩)

end
end Frontier.Filled
