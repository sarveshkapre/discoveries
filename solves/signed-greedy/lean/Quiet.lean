import Residue

/-!
A long interval with bounded gaps forces a permanent bound if marks from
the more distant past cannot reach its final part. The translation step
adapts the finite-state proof of Periodic.lean to a local hypothesis.
-/
open Finset
namespace SignedGreedy
namespace Window

variable {r : Rule} {a : ℕ → ℤ} {G : ℤ} {L n m : ℕ}

theorem local_span {I N : ℕ} (hg : ∀ i, I ≤ i → i < N → gap a i ≤ G)
    (i k : ℕ) (hi : I ≤ i) (hk : i+k ≤ N) : a (i+k) - a i ≤ (k : ℤ)*G := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hg (i+k) (by omega) (by omega)
    unfold gap at h
    rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    specialize ih (by omega)
    omega

private theorem transferHere (g : Greedy r a) (hs : r.total = 1)
    {I : ℕ} (early : I ≤ m)
    (clean : ∀ i < I, r.old a i ≤ a (m+L))
    (hg : ∀ i, I ≤ i → i < m+L → gap a i ≤ G)
    (next : gap a (n+L) ≤ G) (hw : r.h ≤ L) (far : (r.weight+1)*r.h*G ≤ L)
    {z : ℤ} (eq : ∀ k ≤ L, a (m+k) = a (n+k) + z) :
    gap a (m+L) ≤ gap a (n+L) := by
  let x := a (n+L+1)
  have hx : a (m+L) < x + z := by have := eq L le_rfl; have := g.step (n+L); unfold x; omega
  have xpos : x+z-a (m+L) ≤ G := by
    have := eq L le_rfl; have := next; unfold gap at this; unfold x; omega
  have hh := r.width
  have ok := g.ok (n+L)
  have new := ok.2 (by omega)
  have tr : r.mark a (m+L+1-r.h) (x+z) = r.mark a (n+L+1-r.h) x + z := by
    apply translate_mark hs
    intro k hk
    rw [show m+L+1-r.h+k = m+(L+1-r.h+k) by omega,
        show n+L+1-r.h+k = n+(L+1-r.h+k) by omega]
    exact eq _ (by omega)
  have localErr (i : ℕ) (start : I ≤ i) (ends : i+r.h-1 ≤ m+L) (y : ℤ) (hy : a (i+r.h-1) < y)
      (step : y-a (i+r.h-1) ≤ G) :
      |r.mark a i y - y| ≤ (L : ℤ) := by
    have span := local_span (a := a) hg i (r.h-1) start (by omega)
    rw [Int.natCast_sub (by omega : 1 ≤ r.h), Nat.cast_one,
        show i+(r.h-1) = i+r.h-1 by omega] at span
    have err := Rule.deviation g i y (by
      have := g.mono.monotone (show i ≤ i+r.h-1 by omega); omega)
      (fun j hj => (g.mono.monotone (by omega : i+j ≤ i+r.h-1)).trans hy.le)
    rw [hs, one_mul] at err
    apply err.trans
    have h := Int.mul_le_mul_of_nonneg_left (by linarith : y-a i ≤ (r.h : ℤ)*G)
      r.weight_pos.le
    have p := next; have := g.step (n+L); unfold gap at p
    have := Int.mul_nonneg (Int.natCast_nonneg r.h) (show 0 ≤ G by omega)
    linarith
  have works : r.Allowed a (m+L) (x+z) := by
    constructor
    · intro i hi hit
      by_cases before : i < m
      · by_cases old : i < I
        · have := clean i old
          omega
        unfold Rule.old at hit
        have bound := g.rise (show i ≤ m+L by omega)
        have span := local_span (a := a) hg i r.h (by omega) hi
        have abs0 := Rule.old_deviation g i hs.ge
        rw [hs, one_mul, abs_le] at abs0
        have remote := Int.mul_le_mul_of_nonneg_left span (by have := r.weight_pos; omega : 0 ≤ r.weight+1)
        unfold Rule.old at abs0
        have away : a i + (L : ℤ) ≤ a (m+L) := by omega
        linarith [abs0.2]
      · let k := i-m
        have idx : m+k = i := by unfold k; omega
        have mk : r.old a i = r.old a (n+k) + z := by
          rw [← idx]
          unfold Rule.old
          rw [Nat.add_assoc, Nat.add_assoc n, eq (k+r.h) (by omega)]
          apply translate_mark hs
          intro j hj
          rw [Nat.add_assoc, Nat.add_assoc n]
          exact eq _ (by omega)
        exact ok.1 (n+k) (by omega) (by unfold x at hit; omega)
    · intro _
      rw [tr]
      refine ⟨by unfold x; have := new.1; omega, ?_⟩
      intro j hj hit
      by_cases before : j < m
      · have sep := g.rise hj
        have err := localErr (m+L+1-r.h) (by omega) (by omega) (x+z)
          (by rwa [show m+L+1-r.h+r.h-1 = m+L by omega])
          (by rwa [show m+L+1-r.h+r.h-1 = m+L by omega])
        rw [tr, abs_le] at err
        omega
      · have here := eq (j-m) (by omega)
        rw [Nat.add_sub_of_le (by omega : m ≤ j)] at here
        have := new.2 (n+(j-m)) (by omega)
        unfold x at hit; omega
  have := g.least _ _ hx works
  have := eq L le_rfl
  unfold gap; unfold x at *
  omega

/-- In a bounded stretch immediately before a larger gap, two translated
windows cannot coincide after all remote marks are behind them. -/
private theorem no_repeat (g : Greedy r a) (hs : r.total = 1)
    {n m I N : ℕ} (hg : ∀ i, I ≤ i → i < N → gap a i ≤ G) (jump : G < gap a N)
    (hw : r.h ≤ L) (far : (r.weight+1)*r.h*G ≤ L)
    (early : I ≤ n) (lt : n < m) (last : m+L ≤ N)
    (clean : ∀ i < I, r.old a i ≤ a (n+L))
    {z : ℤ} (eq : ∀ k ≤ L, a (m+k) = a (n+k) + z) : False := by
  have cl : ∀ i < I, r.old a i ≤ a (m+L) :=
    fun i hi => (clean i hi).trans (g.mono.monotone (by omega))
  have ab := transferHere g hs (show I ≤ m by omega) cl
    (fun i l p => hg i l (by omega)) (hg (n+L) (by omega) (by omega)) hw far eq
  have hlast : m+L < N := by
    have bd := hg (n+L) (by omega) (by omega)
    by_contra! h
    rw [show m+L=N by omega] at ab
    omega
  have ba := transferHere g hs early clean
    (fun i l p => hg i l (by omega)) (hg (m+L) (by omega) hlast) hw far
    (z := -z) (fun k h => by have := eq k h; omega)
  have shift (k : ℕ) (hk : k ≤ L) : a (m+1+k) = a (n+1+k)+z := by
    by_cases h : k < L
    · rw [show m+1+k = m+(k+1) by omega, show n+1+k = n+(k+1) by omega]
      exact eq (k+1) h
    · rw [show m+1+k=m+L+1 by omega, show n+1+k=n+L+1 by omega]
      have := eq L le_rfl
      unfold gap at ab ba
      omega
  exact no_repeat g hs hg jump hw far (show I ≤ n+1 by omega)
    (show n+1 < m+1 by omega) (by omega)
    (fun i hi => (clean i hi).trans (g.mono.monotone (by omega))) shift
termination_by N - (m+L)
decreasing_by omega

/-- A stretch longer than the old forward reach plus a fixed buffer
cannot be followed by a larger gap. -/
theorem buffer (g : Greedy r a) (hs : r.total = 1) (pos : 1 ≤ G) :
    ∃ H : ℤ, 0 ≤ H ∧ ∀ (I J n : ℕ) (K : ℤ), I ≤ J → J ≤ n → 0 ≤ K →
      (∀ i, I ≤ i → i < J → gap a i ≤ G) →
      (∀ i, i+r.h ≤ n → r.old a i ≤ a (i+r.h)+K) →
      G < gap a n → a J-a I ≤ K+H := by
  classical
  let L := r.h + ((r.weight+1)*r.h*G).toNat
  have hw : r.h ≤ L := by unfold L; omega
  have far : (r.weight+1)*r.h*G ≤ L := by unfold L; omega
  let β := Fin (L+1) → Fin (((L : ℤ)*G).toNat+1)
  let Q := Fintype.card β
  let H := ((r.h:ℤ)+L+Q)*G
  have gp : 0 ≤ G := by omega
  have H0 : 0 ≤ H := Int.mul_nonneg (by omega) gp
  refine ⟨H, H0, ?_⟩
  intro I J n K ij jn kp small reach jump
  by_contra! wide
  have len : I+(r.h+L+Q) < J := by
    by_contra! short
    have span := local_span small I (J-I) le_rfl (by omega)
    rw [Nat.add_sub_of_le ij] at span
    have le := Int.mul_le_mul_of_nonneg_right
      (show ((J-I:ℕ):ℤ) ≤ (r.h:ℤ)+L+Q by omega) gp
    unfold H at wide
    omega
  let U := J-(L+Q)
  have low : I+r.h ≤ U := by unfold U; omega
  have top : U+Q+L=J := by unfold U; omega
  have clean (i) (hi : i < I) : r.old a i ≤ a U := by
    have old := reach i (by omega)
    have mono := g.mono.monotone (by omega : i+r.h ≤ I+r.h)
    have s := local_span small I r.h le_rfl (by omega)
    have f := local_span small U (Q+L) (by omega) (by omega)
    rw [← Nat.add_assoc, top, Nat.cast_add] at f
    unfold H at wide
    linarith
  let state : Fin (Q+1) → β := fun q k =>
    ⟨(a (U+q.val+k.val)-a (U+q.val)).toNat, by
      have bd := local_span small (U+q.val) k.val (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_right (show (k.val : ℤ) ≤ L by omega) gp
      omega⟩
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt state
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self Q)
  have one : ∃ k : ℕ, J ≤ k ∧ G < gap a k := ⟨n, jn, jump⟩
  let N := Nat.find one
  have jN : J ≤ N := (Nat.find_spec one).1
  have hg (k) (ik : I ≤ k) (kn : k < N) : gap a k ≤ G := by
    by_cases pre : k < J
    · exact small k ik pre
    · exact le_of_not_gt fun w => Nat.find_min one kn ⟨by omega, w⟩
  have contra (p q : Fin (Q+1)) (lt : p.val < q.val) (e : state p = state q) : False := by
    apply no_repeat (m := U+q.val) (n := U+p.val) g hs hg (Nat.find_spec one).2 hw far
      (by omega) (by omega) (by omega)
      (fun k hk => (clean k hk).trans (g.mono.monotone (by omega)))
      (z := a (U+q.val)-a (U+p.val))
    intro k hk
    have f := congrArg Fin.val (congrFun e ⟨k, by omega⟩)
    change (a (U+p.val+k)-a (U+p.val)).toNat =
      (a (U+q.val+k)-a (U+q.val)).toNat at f
    have := g.mono.monotone (show U+p.val ≤ U+p.val+k by omega)
    have := g.mono.monotone (show U+q.val ≤ U+q.val+k by omega)
    omega
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => ne (Fin.ext h)) with left|right
  · exact contra i j left eq
  · exact contra j i right eq.symm

end Window
end SignedGreedy
