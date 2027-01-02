import Sharing.Copy.PrefixPressure

/-! # One triple makes the graph guarantee impossible

There are n−5 old isolates, three old participants in a completed triple,
and two places left. A path extension bounds each conditional information
from above. A common neighbor and one conditional copy bound their weighted
sum from below. All branches are actual finite schemes from the same policy.
-/

namespace ThreeGroups
open CsirmazAudit Hyper Finset
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {E W Q : Edge n} {D : Policy n} {a b c x y : Fin n} {δ : ℝ}

theorem upper_info (h : FitsCap D δ) (size : #E = 3) (nx : x ∉ E) (ny : y ∉ E)
    (ax : a < x) (bx : b < x) (ab : a ≠ b) (xy : x < y)
    (earlier : ∀ i ∈ W, i < x) (na : a ∉ W) (nb : b ∉ W)
    (ea : a ∈ E) (eb : b ∈ E) (sub : E ⊆ insert a (insert b W)) :
    (run D {E}).info a b W ≤ (1 - (2 * W.card + 2 : ℝ) * δ) * D.secretEntropy := by
  have k := shape size nx nx ab ax.ne ax.ne bx.ne bx.ne
  have cap (u : Fin n) (ux : u < x) :
      (run D {E}).jointH {u} ≤ (2 - δ) * D.secretEntropy := by
    have early : ∀ i ∈ ({u} : Edge n), i < x := by simpa using ux
    rw [← unchanged (a:=a) (b:=b) D _ early early, FiniteScheme.single_joint]
    exact (h _ k).2 u
  have left := remaining h size nx ax earlier na
    (fun t ↦ by simpa [ab.symm, nb] using t eb) (cap a ax)
  have right := remaining h size nx bx earlier nb
    (fun t ↦ by simpa [ab, na] using t ea) (cap b bx)
  have both := path h size nx ny ax bx ab xy earlier na nb ea eb sub
  unfold FiniteScheme.info
  linarith only [left, right, both]

/-- Use the common-neighbor history on a,b. The losses on the right are
all measured on the old triple, where each also admits a path extension. -/
theorem lower_info (h : FitsCap D δ) (ee : E = {a,b,c}) (size : #E = 3)
    (ax : a < x) (bx : b < x) (cx : c < x) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (earlier : ∀ i ∈ Q, i < x) (na : a ∉ Q) (nb : b ∉ Q) (nc : c ∉ Q) :
    δ * D.secretEntropy ≤
      2 * (run D {E}).info a b (insert c Q) + (run D {E}).info a c (insert b Q) +
        (run D {E}).info b c (insert a Q) := by
  have nx : x ∉ E := by simp [ee, ax.ne', bx.ne', cx.ne']
  have ox : x ∉ Q := fun hx ↦ lt_irrefl x (earlier _ hx)
  obtain ⟨ok, cap⟩ := h _ (shape size nx nx ab ax.ne ax.ne bx.ne bx.ne)
  have small := FiniteScheme.hidden_triple (a:=a) (b:=b) (c:=c) (x:=x) (Q:=Q) ok
    (by simp [ee, insert_subset_iff, ac.symm, bc.symm, nc, ax.ne', bx.ne', ox])
    (by simp [ee, insert_subset_iff, ax.ne, ac, na, bx.ne, bc, nb])
    (by simp) (by simp)
  change 2 * D.secretEntropy - _ ≤ _ at small
  have agree (U : Edge n) (s : U ⊆ insert a (insert b (insert c Q))) :
      (run D (branch E a b x x)).jointH U = (run D {E}).jointH U := by
    have early : ∀ i ∈ insert a (insert b (insert c Q)), i < x := by
      simp only [forall_mem_insert]
      exact ⟨ax, bx, cx, earlier⟩
    exact unchanged D U (fun i hi ↦ early i (s hi)) (fun i hi ↦ early i (s hi))
  have localInfo (p q r : Fin n) (u : insert p (insert q (insert r Q)) =
      insert a (insert b (insert c Q))) :
      (run D (branch E a b x x)).info p q (insert r Q) =
        (run D {E}).info p q (insert r Q) := by
    have incl := u.subset
    unfold FiniteScheme.info
    rw [agree _ ((insert_subset_insert p (subset_insert q _)).trans incl),
        agree _ ((subset_insert p _).trans incl), agree _ incl,
        agree _ ((subset_insert q _).trans ((subset_insert p _).trans incl))]
  rw [localInfo a b c rfl, localInfo a c b (by simp only [insert_comm]),
      localInfo b c a (by simp only [insert_comm])] at small
  linarith only [small, cap x]

/-- With only three minimal groups, a common degree-two policy cannot save
more than 4/(8n−23). The result is about arbitrary finite policies. -/
theorem barrier (hn : 5 ≤ n) (h : Common n (2-δ)) :
    δ ≤ 4 / (8 * (n : ℝ) - 23) := by
  obtain ⟨D, pos, hD⟩ := h
  have cost : FitsCap D δ := hD
  let a : Fin n := ⟨n-5, by omega⟩
  let b : Fin n := ⟨n-4, by omega⟩
  let c : Fin n := ⟨n-3, by omega⟩
  let x : Fin n := ⟨n-2, by omega⟩
  let y : Fin n := ⟨n-1, by omega⟩
  let E : Edge n := {a,b,c}
  let Q := Iio a
  have ab : a < b := by change n-5 < n-4; omega
  have bc : b < c := by change n-4 < n-3; omega
  have ac := ab.trans bc
  have cx : c < x := by change n-3 < n-2; omega
  have bx := bc.trans cx
  have ax := ab.trans bx
  have xy : x < y := by change n-2 < n-1; omega
  have size : #E = 3 := by simp [E,ab.ne,ac.ne,bc.ne]
  have nx : x ∉ E := by simp [E,ax.ne',bx.ne',cx.ne']
  have ny : y ∉ E := by simp [E,(ax.trans xy).ne',(bx.trans xy).ne',(cx.trans xy).ne']
  have early : ∀ i ∈ Q, i < x := fun _ hi ↦ (mem_Iio.mp hi).trans ax
  have na : a ∉ Q := by simp [Q]
  have nb : b ∉ Q := by simp [Q, ab.not_gt]
  have nc : c ∉ Q := by simp [Q, ac.not_gt]
  have low := lower_info cost (E:=E) rfl size ax bx cx ab.ne ac.ne bc.ne early na nb nc
  have left := upper_info (W:=insert c Q) cost size nx ny ax bx ab.ne xy
    (by rw [forall_mem_insert]; exact ⟨cx, early⟩) (by simp [ac.ne,na]) (by simp [bc.ne,nb])
    (by simp [E]) (by simp [E]) (by simp [E,insert_subset_iff])
  have mid := upper_info (W:=insert b Q) cost size nx ny ax cx ac.ne xy
    (by rw [forall_mem_insert]; exact ⟨bx, early⟩) (by simp [ab.ne,na]) (by simp [bc.ne',nc])
    (by simp [E]) (by simp [E]) (by simp [E,insert_subset_iff])
  have right := upper_info (W:=insert a Q) cost size nx ny bx cx bc.ne xy
    (by rw [forall_mem_insert]; exact ⟨ax, early⟩) (by simp [ab.ne',nb]) (by simp [ac.ne',nc])
    (by simp [E]) (by simp [E]) (by simp [E,insert_subset_iff])
  have card : #Q = n-5 := by simp [Q,a]
  simp only [card_insert_of_notMem na, card_insert_of_notMem nb, card_insert_of_notMem nc,
    card, Nat.cast_succ, Nat.cast_sub hn, Nat.cast_zero] at left mid right
  have lower : (5:ℝ) ≤ n := by exact_mod_cast hn
  apply (le_div_iff₀ (by linarith : 0 < 8 * (n:ℝ) - 23)).mpr
  apply le_of_mul_le_mul_right _ pos
  linarith only [low, left, mid, right]

end
end ThreeGroups
