import Backward

/-!
The borderline case for the backward bound. With a positive last coefficient, a large
gap needs a previous gap nearly as large within its own block. Chasing these
gaps backwards crosses the left edge of that block. The trial marks would
have to clear that extra gap as well, which costs more than the allowed loss.
-/
namespace SignedGreedy

variable {r : Rule} {a : ℕ → ℤ} {n : ℕ} {M D G : ℤ}

/-- Move back one step in a chain of large gaps. -/
private theorem previous_large (g : Greedy r a) (hs : r.total = 1)
    (hu : 0 < r.u) (hn : r.backCost ≤ r.u) (hm : 1 ≤ M)
    (hg : ∀ i, i < n → gap a i ≤ M*M)
    (hD : r.cost*M + r.h + 1 < D)
    (room : r.mass*M ≤ G-D) (top : G ≤ M*M) (jump : G < gap a n) :
    ∃ j, n+1-r.h ≤ j ∧ j < n ∧ G-D < gap a j := by
  by_contra! small
  have high (x : ℤ) (lo : a n+(G-D) < x) (_ : x ≤ a n+G) (hw : r.h ≤ n+1) :
      a (n+1-r.h) < r.mark a (n+1-r.h) x := by
    apply lt_of_lt_of_le _ (mark_lower_of_backward g hs small hw x)
    have right := Int.mul_lt_mul_of_pos_left (show G-D < x-a n by omega) hu
    have extra := Int.mul_le_mul_of_nonneg_right hn
      ((Int.mul_pos (mass_pos r hs.ge) hm).le.trans room)
    linarith only [right,extra]
  have len := count_after (L := r.h) g hs hm hg
    (by omega : a n + r.mass*M ≤ a n+(G-D))
    (by omega : a n+G ≤ a n+M*M)
    (by unfold gap at jump; omega) high
  omega

/-- After h moves we have crossed the beginning of the original block,
but we went back fewer than two block lengths. -/
private theorem chain_escape (g : Greedy r a) (hs : r.total = 1)
    (hu : 0 < r.u) (hn : r.backCost ≤ r.u) (hm : 1 ≤ M)
    (hg : ∀ i, i < n → gap a i ≤ M*M)
    (dp : 0 < D) (hD : r.cost*M + r.h + 1 < D)
    (room : r.mass*M + r.h*D ≤ M*M) (jump : M*M < gap a n) :
    ∃ j, n+1-(r.h+r.h) ≤ j ∧ j < n+1-r.h ∧ M*M-r.h*D < gap a j := by
  have hw := r.width
  have moves (k : ℕ) (bound : k ≤ r.h) :
      ∃ j, n+1-(r.h+r.h) ≤ j ∧ j ≤ n ∧ M*M-k*D < gap a j ∧
        (j < n+1-r.h ∨ j+k ≤ n) := by
    induction k with
    | zero => exact ⟨n, by omega, le_rfl, by simpa, Or.inr (by omega)⟩
    | succ k ih =>
      obtain ⟨j,low,up,big,loc⟩ := ih (by omega)
      have step : ((k+1 : ℕ) : ℤ)*D = k*D + D := by push_cast; ring
      by_cases done : j < n+1-r.h
      · exact ⟨j,low,up,by omega,Or.inl done⟩
      have vs := Int.mul_le_mul_of_nonneg_right
        (show ((k+1 : ℕ) : ℤ) ≤ r.h by omega) dp.le
      have nn := Int.mul_nonneg (Int.natCast_nonneg k) dp.le
      obtain ⟨l,lo,lt,b⟩ := previous_large g hs hu hn hm
        (fun i hi => hg i (by omega)) hD (by omega : r.mass*M ≤ M*M-k*D-D)
        (by omega) big
      exact ⟨l,by omega,by omega,by omega, Or.inr (by omega)⟩
  obtain ⟨j,low,_,size,loc⟩ := moves r.h le_rfl
  exact ⟨j,low,by omega,size⟩

theorem bounded_of_backward_le (g : Greedy r a) (hs : r.total = 1)
    (hu : 0 < r.u) (hn : r.backCost ≤ r.u) : ∃ G : ℤ, ∀ n, gap a n ≤ G := by
  have cp := cost_pos r hs.ge
  have wp := mass_pos r hs.ge
  have hw := Int.natCast_nonneg r.h
  let C := r.cost+1
  let M := r.mass + (r.u+(r.h:ℤ))*C + 2*r.h+4
  let D := C*M
  have cpos : 0 < C := by unfold C; omega
  have factor : 1 ≤ r.u + (r.h:ℤ) := by omega
  have enough := Int.mul_le_mul_of_nonneg_right factor cpos.le
  have hm : 1 ≤ M := by unfold M; omega
  have dp : 0 < D := Int.mul_pos cpos hm
  have hD : r.cost*M + (↑(r.h+r.h) : ℤ) + 1 < D := by
    have me : 2*(r.h : ℤ)+1 < M := by unfold M; omega
    have eq : D = r.cost*M+M := by unfold D C; ring
    omega
  have cap : r.mass*M+(r.u+(r.h:ℤ))*D ≤ M*M := by
    have sub := Int.mul_le_mul_of_nonneg_right
      (show r.mass+(r.u+(r.h:ℤ))*C ≤ M by unfold M; omega) (show 0 ≤ M by omega)
    unfold D
    linarith only [sub]
  have pay := Int.mul_le_mul_of_nonneg_right hu dp.le
  have pay' := Int.mul_nonneg hw dp.le
  have room : r.mass*M + r.h*D ≤ M*M := by linarith only [cap,pay,dp]
  have mass : r.mass*M ≤ M*M-D := by linarith only [cap,pay,pay']
  refine ⟨M*M, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! jump
    obtain ⟨j,low,up,big⟩ := chain_escape g hs hu hn hm ih dp (by omega) room jump
    have left := g.mono.monotone low
    have right := g.mono.monotone (show j+1 ≤ n+1-r.h by omega)
    have high (x : ℤ) (lo : a n+(M*M-D) < x) (_ : x ≤ a n+M*M) (len : r.h ≤ n+1) :
        a (n+1-(r.h+r.h)) < r.mark a (n+1-r.h) x := by
      apply lt_of_lt_of_le _ (mark_lower_of_backward g hs (fun i _ hi => ih i hi) len x)
      have advance := Int.mul_lt_mul_of_pos_left (show M*M-D < x-a n by omega) hu
      have budget := Int.mul_le_mul_of_nonneg_right hn (mul_self_nonneg M)
      have currency := Int.mul_pos wp (show 0 < M by omega)
      unfold gap at big
      linarith only [advance,budget,cap,currency,big,left,right]
    have len := count_after (L := r.h+r.h) g hs hm ih
      (by omega : a n + r.mass*M ≤ a n+(M*M-D)) le_rfl
      (by unfold gap at jump; omega) high
    omega

theorem periodic_of_backward_le (g : Greedy r a) (hs : r.total = 1)
    (hu : 0 < r.u) (hn : r.backCost ≤ r.u) : PeriodicGaps a := by
  obtain ⟨_, hg⟩ := bounded_of_backward_le g hs hu hn
  exact periodic_of_bounded g hs hg

end SignedGreedy
