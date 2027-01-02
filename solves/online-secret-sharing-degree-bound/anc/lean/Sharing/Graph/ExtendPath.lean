import Sharing.Graph.Maintain

/-! # Extending a path

One withdrawal does three jobs. It covers the arriving edge, leaves half
the original edge available at the far endpoint, and supplies a partner
ticket in case the next vertex closes a four-cycle.
-/

namespace Frontier.Filled
open Arrival Network Finset
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j : ℕ} {S V : Packet} {c : ℕ → Ticket}

/-- Vertex j now joins the arrival, and i is j's old neighbor. -/
theorem far_end (a : Filled E P k h V S c) (g : Frame E (h+3) 2 (h+3))
    (z : Ready E P k h) (hh : 2 ≤ h) (lt : k+1 < h+3)
    (hi : i < k) (hj : j < k) (ij : E i j) (one : rank E i k = 1)
    (ni : ¬E k i) (ej : E k j) :
    Supply (append P k S) (k+1) {i} ∅ (2*h+2-(k+1)) ∧
    Supply (append P k S) (k+1) {i} {j} h ∧ Partners (append P k S) (k+1) i k := by
  have hk := Nat.lt_of_succ_lt lt
  have ji := g.symm _ _ ij
  have jl := (g.earlier (g.symm _ _ ej) hj hk).2
  have jp := live_neighbor ji hi
  have j1 : rank E j k = 1 := by omega
  have sep (l) (hl : l < k) (e : E j l) : ¬E k l := by
    rwa [unique_neighbor j1 e hl ji hi]
  obtain ⟨raw,edge⟩ := (z.2 hk).short _ hi _ hj ij one j1
  obtain ⟨W,d,p,use⟩ := a.accounting z.1 hj ej sep
  let T := W.filter fun t ↦ Trace P k t {j} {i}
  have size : #T = h := d.edge_count lt i hi ji
  refine ⟨?_, Supply.flip ?_, ?_⟩
  · refine raw.preserve (by simp [hi.ne']) (by simp) ?_ (by omega)
    intro t tr touch
    have ask := (a.private_use z.1 hi ni tr touch).1
    exact (invited.mp ask).2.2.2.2.2 ⟨j,hj,ej,ij⟩
  · refine edge.flip.keep (V:=T) (by simp [hj.ne']) (by simp [hi.ne']) ?_ (by omega)
    intro t tr touch
    exact mem_filter.mpr ⟨use t {i} tr (by simpa using ni) touch,tr⟩
  · obtain ⟨t,m⟩ := card_pos.mp (show 0 < #T by omega)
    obtain ⟨mt,tr⟩ := mem_filter.mp m
    have common := tr.flip.add (by simp [hj.ne']) (a.simple z.1) (p t mt)
    exact ⟨reverse t,{j},by simp,by rwa [pair_comm]⟩

/-- When the new vertex extends an older path, h fresh reversals at its
neighbor create h available tickets on the new edge. -/
theorem new_end (a : Filled E P k h V S c) (g : Frame E (h+3) 2 (h+3))
    (z : Labels E P k h) (lt : k+1 < h+3)
    (hi : i < k) (ei : E k i) (one : rank E i k = 1) (b : back E k = 1) :
    Supply (append P k S) (k+1) {k} ∅ (2*h+2-(k+1)) ∧
    Supply (append P k S) (k+1) {k} {i} h := by
  have sep (l) (hl : l < k) (e : E i l) (kl : E k l) : False := by
    obtain rfl := unique_neighbor b ei hi kl hl
    exact g.loop _ e
  obtain ⟨W,d,p,_⟩ := a.accounting z hi ei sep
  obtain ⟨j,mj⟩ := card_eq_one.mp (show #(before E i k) = 1 from one)
  obtain ⟨hj,ij⟩ := mem_before.mp (show j ∈ before E i k by simp [mj])
  have ne : j ≠ i := by rintro rfl; exact g.loop _ ij
  refine ⟨(a.fresh z).trim (spare_extension hi ei b hj ne (g.symm _ _ ij)), Supply.flip ?_⟩
  let T := W.filter fun t ↦ Trace P k t {i} ∅
  have size : #T = h := by simpa only [b, Nat.sub_self, Nat.sub_zero] using d.private_count lt one
  rw [←size]
  exact new_edge hi (a.simple z) (fun t ht ↦
    ⟨(mem_filter.mp ht).2,p t (mem_filter.mp ht).1⟩)

theorem partnership (a : Filled E P k h V S c) (g : Frame E (h+3) 2 (h+3))
    (z : Ready E P k h) (hh : 2 ≤ h) (lt : k+1 < h+3)
    (hi : i < k) (ni : ¬E k i) (il : rank E i k < 2) (bl : back E k < 2) :
    Partners (append P k S) (k+1) i k := by
  by_cases shared : ∃ j < k, E k j ∧ E i j
  · obtain ⟨j,hj,ej,ij⟩ := shared
    have pos := live_neighbor ij hj
    exact (a.far_end g z hh lt hi hj ij (by omega) ni ej).2.2
  have ask := invited.mpr ⟨hi,lt,bl,il,ni,shared⟩
  have tr := (a.pick i ask).add (by simp) (a.simple z.1) (a.copy ask)
  exact ⟨c i,∅,by simp,by rwa [pair_comm]⟩

end
end Frontier.Filled
