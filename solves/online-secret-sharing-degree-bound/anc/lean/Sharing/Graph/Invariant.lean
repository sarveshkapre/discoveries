import Sharing.Graph.ExtendPath

/-! # The label invariant survives one more report -/

namespace Frontier
open Arrival Network Finset
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j : ℕ} {S V : Packet} {c : ℕ → Ticket}

theorem arrival_rank (g : Frame E (h+3) 2 (h+3)) :
    rank E k (k+1) = back E k := by rw [rank_next,if_neg (g.loop _),Nat.add_zero]; rfl

theorem old_live (live : rank E i (k+1) ≤ 1) :
    rank E i k ≤ 1 ∧ (E i k → rank E i k = 0) ∧ (¬E i k → rank E i k = rank E i (k+1)) := by
  rw [rank_next] at *
  split <;> simp_all

namespace Filled

theorem start (a : Filled E P k h V S c) (z : Ready E P k h) (hh : 2 ≤ h)
    (lt : k+1 < h+3) (hi : i < k) (ei : E k i) (zero : rank E i k = 0)
    (b : back E k = 1) :
    Supply (append P k S) (k+1) {i} ∅ (2*h+1-(k+1)) ∧
    Supply (append P k S) (k+1) {k} ∅ (2*h+1-(k+1)) ∧
    Supply (append P k S) (k+1) {i} {k} (2*h) := by
  obtain ⟨u,v⟩ := a.open_edge z.1 (z.2 (Nat.lt_of_succ_lt lt)) hi ei zero
    (r:=2*h+1-(k+1)) (by rw [b]; omega)
  exact ⟨u,(a.fresh z.1).trim (spare_endpoint hi ei b),by simpa [b] using v⟩

theorem isolated_edge (a : Filled E P k h V S c) (g : Frame E (h+3) 2 (h+3))
    (z : Ready E P k h) (hh : 2 ≤ h) (lt : k+1 < h+3)
    (hi : i < k+1) (hj : j < k+1) (ij : E i j)
    (one : rank E i (k+1) = 1) (other : rank E j (k+1) = 1) :
    Supply (append P k S) (k+1) {i} ∅ (2*h+1-(k+1)) ∧
    Supply (append P k S) (k+1) {i} {j} (2*h) := by
  have ii := old_live one.le
  have jj := old_live other.le
  have ne : i ≠ j := by rintro rfl; exact g.loop _ ij
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with now|ik
  · subst i
    rw [arrival_rank g] at one
    have r := a.start z hh lt (by omega : j < k) ij (jj.2.1 (g.symm _ _ ij)) one
    exact ⟨r.2.1,r.2.2.flip⟩
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with now|jk
  · subst j
    rw [arrival_rank g] at other
    have r := a.start z hh lt ik (g.symm _ _ ij) (ii.2.1 ij) other
    exact ⟨r.1,r.2.2⟩
  have ip := live_neighbor ij jk
  have jp := live_neighbor (g.symm _ _ ij) ik
  have ni : ¬E k i := fun e ↦ ip.ne' (ii.2.1 (g.symm _ _ e))
  have nj : ¬E k j := fun e ↦ jp.ne' (jj.2.1 (g.symm _ _ e))
  obtain ⟨raw,edge⟩ := (z.2 (Nat.lt_of_succ_lt lt)).short _ ik _ jk ij (by omega) (by omega)
  exact ⟨a.minus_one z.1 ik ni raw (by omega),a.same_edge z.1 ik jk ne ni nj edge⟩

theorem path_end (a : Filled E P k h V S c) (g : Frame E (h+3) 2 (h+3))
    (z : Ready E P k h) (hh : 2 ≤ h) (lt : k+1 < h+3)
    (hi : i < k+1) (hj : j < k+1) (ij : E i j)
    (one : rank E i (k+1) = 1) (other : 2 ≤ rank E j (k+1)) :
    Supply (append P k S) (k+1) {i} ∅ (2*h+2-(k+1)) ∧
    Supply (append P k S) (k+1) {i} {j} h := by
  have hk := Nat.lt_of_succ_lt lt
  have ii := old_live one.le
  have ne : i ≠ j := by rintro rfl; exact g.loop _ ij
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with now|ik
  · subst i
    rw [arrival_rank g] at one
    have jk : j < k := by omega
    have jl := (g.earlier (g.symm _ _ ij) jk hk).2
    rw [rank_next] at other
    exact a.new_end g z.1 lt jk ij (by split at other <;> omega) one
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with now|jk
  · subst j
    rw [arrival_rank g] at other
    have b := le_antisymm (g.back_le hk) other
    obtain ⟨r,s⟩ := a.open_edge z.1 (z.2 hk) ik (g.symm _ _ ij) (ii.2.1 ij)
      (r:=2*h+2-(k+1)) (by rw [b]; omega)
    exact ⟨r,s.trim (by rw [b]; omega)⟩
  have ip := live_neighbor ij jk
  have ni : ¬E k i := fun e ↦ ip.ne' (ii.2.1 (g.symm _ _ e))
  by_cases ej : E k j
  · have r := a.far_end g z hh lt ik jk ij (by omega) ni ej
    exact ⟨r.1,r.2.1⟩
  have nj : ¬ E j k := fun f ↦ ej (g.symm _ _ f)
  rw [rank_next, if_neg nj, Nat.add_zero] at other
  obtain ⟨raw,edge⟩ := (z.2 hk).long _ ik _ jk ij (by omega) other
  exact ⟨a.minus_one z.1 ik ni raw (by omega),a.same_edge z.1 ik jk ne ni ej edge⟩

/-- If both newcomers' neighbors remain live they were isolates. The
old common label either stays unused or becomes a common-neighbor label. -/
theorem join_pair (a : Filled E P k h V S c) (z : Labels E P k h)
    (hi : i < k) (hj : j < k) (ei : E k i) (zero : rank E i k = 0)
    (s : Partners P k i j) : Partners (append P k S) (k+1) i j := by
  obtain ⟨t,B,_,tr⟩ := s
  have p := tr.on_left i (by simp)
  have bare : Trace P k t {i,j} ∅ := by
    refine ⟨tr.binary,tr.on_left,by simp,?_⟩
    intro l hl u mu eq
    rcases tr.exact_at l hl u mu eq with r|⟨_,rfl⟩
    · exact .inl r
    have e := z.safe i hi l hl _ p _ mu rfl (reverse_ne tr.binary).symm
    exact ((live_neighbor e hl).ne' zero).elim
  have outside : k ∉ ({i,j} : Team) := by simp [hi.ne',hj.ne']
  by_cases used : Touched S t
  · obtain ⟨u,hu,eq⟩ := used
    have v := (a.old_point z hi p hu eq).resolve_right
      (fun r ↦ (invited.mp r.1).2.2.2.2.1 ei)
    have diff := ((a.main.backed _ v).exact_at i hi _ p eq.symm).mp ei
    have bit := a.main.binary i hi ei zero u v
    have same := bare.binary
    have opp := reverse_ne bare.binary
    have alt := bare.flip.binary
    have e : u = reverse t := Prod.ext eq (by omega)
    have r : reverse t ∈ S := e ▸ hu
    exact ⟨t,{k}, by simp, by simpa using (bare.flip.add outside (a.simple z) r).flip⟩
  exact ⟨t,∅,by simp,bare.keep outside (by simp) used⟩

theorem next (a : Filled E P k h V S c) (g : Frame E (h+3) 2 (h+3))
    (z : Ready E P k h) (hh : 2 ≤ h) (hk : k < h+3) : Ready E (append P k S) (k+1) h := by
  refine ⟨a.labels z.1 g hh hk, fun lt ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i hi zero
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|ik
    · rw [arrival_rank g] at zero
      exact (a.fresh z.1).trim (spare_alone zero)
    · have ni : ¬E k i := by
        intro e
        exact (live_neighbor (g.symm _ _ e) (Nat.lt_succ_self k)).ne' zero
      have old := rank_mono E i (Nat.le_succ k)
      exact a.minus_one z.1 ik ni ((z.2 hk).alone _ ik (Nat.eq_zero_of_le_zero (old.trans_eq zero))) (by omega)
  · exact fun _ hi _ hj e ↦ a.isolated_edge g z hh lt hi hj e
  · exact fun _ hi _ hj e ↦ a.path_end g z hh lt hi hj e
  · intro i hi j hj ne il jl ij
    have il' := (rank_mono E i (Nat.le_succ k)).trans_lt il
    have jl' := (rank_mono E j (Nat.le_succ k)).trans_lt jl
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with now|ik
    · subst i
      rw [arrival_rank g] at il
      exact (a.partnership g z hh lt (by omega) ij jl' il).symm
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with now|jk
    · subst j
      rw [arrival_rank g] at jl
      exact a.partnership g z hh lt ik (fun e ↦ ij (g.symm _ _ e)) il' jl
    have s := (z.2 hk).pair _ ik _ jk ne il' jl' ij
    by_cases ei : E k i
    · have zero := (old_live (Nat.le_of_lt_succ il)).2.1 (g.symm _ _ ei)
      exact a.join_pair z.1 ik jk ei zero s
    exact a.same_pair z.1 ik jk ne ei s

end Filled
end
end Frontier
