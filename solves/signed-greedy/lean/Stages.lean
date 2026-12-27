import RowLaw

/-!
A stage consists of m equal rows of stride 2m. Their next-row marks
and their delayed marks merge into the early holes of the next stage.
-/

namespace SignedGreedy.Dyadic

private theorem splitEarly {m s x : ℕ} (hm : 2 ≤ m) :
    P m (2*s) x ↔ P (2*m) s x ∨ Q m s x := by
  unfold P Q
  constructor
  · rintro ⟨i, hi, hx⟩
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine .inr ⟨k, by omega, ?_⟩
      rw [hx,hk]
      ring
    · refine .inl ⟨k, by omega, ?_⟩
      rw [hx,hk, Nat.add_mul, Nat.one_mul]
      rw [show 2*k*m = k*(2*m) by ring]
      omega
  · rintro (⟨i, hi, hx⟩|⟨i, hi, hx⟩)
    · refine ⟨2*i+1, by omega, ?_⟩
      rw [hx, Nat.add_mul, Nat.one_mul]
      rw [show 2*i*m = i*(2*m) by ring]
      omega
    · refine ⟨2*i, by omega, ?_⟩
      rw [hx]
      ring

/-- A mark in this suffix falls in one of its holes or at an odd
offset from the next copy's late region. -/
private def Target (b : ℕ) (w : List ℕ) (z : ℕ) : Prop :=
  emits skip w z ∨ ∃ y, P 2 (b/2) y ∧ z = w.sum+(b-1+y)

/-- Incoming early marks can arrive in each of the L nominal rows,
including the two nominal rows of the tail. -/
private structure Suffix (L s : ℕ) (w : List ℕ) : Prop where
  safe : ∀ z, emits (fire (s*L-1)) w z → Target (s*L) w z
  cover : ∀ z, Target (s*L) w z → P L s z ∨ emits (fire (s*L-1)) w z
  incoming : ∀ i < L, ∀ x, P L s x → Target (s*L) w (i*(2*(s*L)-3)+x)

private theorem targetAppend {b : ℕ} {v w : List ℕ} {z : ℕ}
    (h : Target b w z) : Target b (v ++ w) (v.sum+z) := by
  rcases h with h|⟨y,hy,rfl⟩
  · exact .inl (emitJoin.mpr (.inr ⟨_,h,rfl⟩))
  · exact .inr ⟨y,hy,by rw [List.sum_append]; omega⟩

private theorem suffixTail {s : ℕ} (hs : 0 < s) : Suffix 2 s (copies [2] (s-1)) := by
  have holes (z : ℕ) : emits skip (copies [2] (s-1)) z ↔ P 2 s z := by
    rw [emitCopies]
    simp [P, emits, skip, show ∀ y : ℕ, 0 < y ∧ y < 2 ↔ y = 1 from by omega]
  have half : s*2/2 = s := by omega
  constructor
  · intro z hz
    obtain ⟨i,hi,y,hy,rfl⟩ := emitCopies.mp hz
    simp [emits, fire] at hy
    exact .inr ⟨i*2+1, ⟨i, by omega, rfl⟩, by simp; omega⟩
  · rintro z (hz|⟨x,⟨i,hi,hx⟩,rfl⟩)
    · exact .inl ((holes z).mp hz)
    · refine .inr (emitCopies.mpr ⟨i, by omega, (s*2-1)*2, .inl rfl, ?_⟩)
      simp
      omega
  · intro i hi x hx
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.zero_add]
      exact .inl ((holes x).mpr hx)
    · exact .inr ⟨x, by rwa [half], by simp; omega⟩

private theorem targetSplit {b : ℕ} {v w : List ℕ} {z : ℕ}
    (h : Target b (v ++ w) z) : emits skip v z ∨ ∃ y, Target b w y ∧ z = v.sum+y := by
  rcases h with h|⟨y,hy,rfl⟩
  · rcases emitJoin.mp h with hv|⟨x,hx,hz⟩
    · exact .inl hv
    · exact .inr ⟨x,.inl hx,hz⟩
  · exact .inr ⟨w.sum+(b-1+y), .inr ⟨y,hy,rfl⟩, by rw [List.sum_append]; omega⟩

private theorem suffixStep (laws : Laws) {m s : ℕ} {w : List ℕ} (hm : 2 ≤ m)
    (hs : 0 < s) (ih : Suffix m (2*s) w) :
    Suffix (2*m) s (copies (row (2*m) s) m ++ w) := by
  let D := 2*(s*(2*m))-3
  let v := copies (row (2*m) s) m
  let F := fire (s*(2*m)-1)
  have hL : 4 ≤ 2*m := by omega
  have rowSpan : (row (2*m) s).sum = D := laws.span hL hs
  have span : v.sum = m*D := by unfold v; rw [sumCopies, rowSpan]
  obtain ⟨safe,cover,incoming⟩ := ih
  rw [show 2*s*m = s*(2*m) by ring] at safe cover incoming
  have rowHole (i : ℕ) (hi : i < m) (x : ℕ)
      (h : P (2*m) s x ∨ Late (2*m) s x) : emits skip v (i*D+x) :=
    emitCopies.mpr ⟨i,hi,x,(laws.holes hL hs).mpr h,by rw [rowSpan]⟩
  have rowMark (i : ℕ) (hi : i < m) (x : ℕ)
      (h : Late (2*m) s x ∨
          (∃ y, P (2*m) s y ∧ x = D+y) ∨ ∃ y, Q m s y ∧ x = m*D+y) :
      emits F v (i*D+x) :=
    emitCopies.mpr ⟨i,hi,x,(laws.marks hm hs).mpr h,by rw [rowSpan]⟩
  -- The last row sends P and the first sends Q to the same new boundary.
  have boundary (x : ℕ) (h : P m (2*s) x) : emits F v (v.sum+x) := by
    rcases (splitEarly hm).mp h with hp|hq
    · rw [span, show m*D+x = (m-1)*D+(D+x) by
        have he : (m-1)*D+D = m*D := by rw [← Nat.succ_mul, show (m-1).succ = m by omega]
        omega]
      exact rowMark (m-1) (by omega) _ (.inr (.inl ⟨x,hp,rfl⟩))
    · simpa only [span,Nat.zero_mul,Nat.zero_add] using
        rowMark 0 (by omega) (m*D+x) (.inr (.inr ⟨x,hq,rfl⟩))
  have landing (i : ℕ) (hi : i < m) (x : ℕ) (h : P m (2*s) x) :
      Target (s*(2*m)) (v ++ w) (m*D+(i*D+x)) := by
    rw [← span]
    exact targetAppend (incoming i hi x h)
  constructor
  · intro z hz
    rcases emitJoin.mp hz with hv|⟨x,hx,rfl⟩
    · obtain ⟨i,hi,x,hx,hz⟩ := emitCopies.mp hv
      rw [rowSpan] at hz
      rw [hz]
      rcases (laws.marks hm hs).mp hx with hl|⟨y,hp,rfl⟩|⟨y,hq,rfl⟩
      · exact .inl (emitJoin.mpr (.inl (rowHole i hi x (.inr hl))))
      · change Target _ _ (i*D+(D+y))
        rw [show i*D+(D+y) = (i+1)*D+y by rw [Nat.succ_mul]; omega]
        rcases Nat.lt_or_ge (i+1) m with lt|ge
        · exact .inl (emitJoin.mpr (.inl (rowHole (i+1) lt y (.inl hp))))
        · rw [show i+1=m by omega]
          simpa only [Nat.zero_mul,Nat.zero_add] using
            landing 0 (by omega) y ((splitEarly hm).mpr (.inl hp))
      · change Target _ _ (i*D+(m*D+y))
        rw [show i*D+(m*D+y) = m*D+(i*D+y) by omega]
        exact landing i hi y ((splitEarly hm).mpr (.inr hq))
    · exact targetAppend (safe x hx)
  · intro z hz
    rcases targetSplit hz with hv|⟨x,hx,rfl⟩
    · obtain ⟨i,hi,x,hx,hz⟩ := emitCopies.mp hv
      rw [rowSpan] at hz
      rw [hz]
      rcases (laws.holes hL hs).mp hx with hp|hl
      · cases i with
        | zero => exact .inl (by simpa using hp)
        | succ i =>
          rw [Nat.succ_mul i D, Nat.add_assoc (i*D)]
          exact .inr (emitJoin.mpr (.inl (rowMark i (by omega) _ (.inr (.inl ⟨x,hp,rfl⟩)))))
      · exact .inr (emitJoin.mpr (.inl (rowMark i hi x (.inl hl))))
    · rcases cover x hx with hp|hw
      · exact .inr (emitJoin.mpr (.inl (boundary x hp)))
      · exact .inr (emitJoin.mpr (.inr ⟨x,hw,rfl⟩))
  · intro i hi x hx
    rcases Nat.lt_or_ge i m with lt|ge
    · exact .inl (emitJoin.mpr (.inl (rowHole i lt x (.inl hx))))
    · change Target _ _ (i*D+x)
      rw [show i*D+x = m*D+((i-m)*D+x) by
        rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le ge]]
      exact landing (i-m) (by omega) x ((splitEarly hm).mpr (.inl hx))

private theorem suffixRest (laws : Laws) (k s : ℕ) (hs : 0 < s) :
    Suffix (2^(k+1)) s (rest k s) := by
  induction k generalizing s with
  | zero => exact suffixTail hs
  | succ k ih =>
    have hm : 2 ≤ 2^(k+1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos k
      omega
    rw [rest, show 2^(k+2) = 2*2^(k+1) by rw [Nat.pow_succ _ (k+1), Nat.mul_comm]]
    exact suffixStep laws hm hs (ih (2*s) (by omega))

/-- With the incoming early marks of the first row, the suffix marks
exactly its holes and the odd offsets from the next late region. -/
theorem balance (laws : Laws) (k s : ℕ) (hs : 0 < s) (z : ℕ) :
    (emits (fire (s*2^(k+1)-1)) (rest k s) z ∨ P (2^(k+1)) s z) ↔
    (emits skip (rest k s) z ∨ ∃ x, P 2 (s*2^k) x ∧ z = (rest k s).sum + (s*2^(k+1)-1+x)) := by
  obtain ⟨safe, cover, incoming⟩ := suffixRest laws k s hs
  have half : s*2^(k+1)/2 = s*2^k := by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
  rw [← half]
  constructor
  · rintro (hm|hp)
    · exact safe z hm
    · simpa only [Target,Nat.zero_mul,Nat.zero_add] using
        incoming 0 (Nat.two_pow_pos (k+1)) z hp
  · exact fun h => (cover z h).symm

end SignedGreedy.Dyadic
