import WordDefs

/-!
From finite mark and hole certificates to an infinite greedy expansion.
A full copy covers all its own holes. Extraneous marks may fall in holes
of the next copy. No mark arriving from a hypothetical negative copy
is needed for the first copy.
-/

namespace SignedGreedy
namespace WordBridge

variable {w : List ℕ} {q : ℕ}

private def digit (w : List ℕ) (hw : 0 < w.length) (n : ℕ) : ℕ :=
  w[n % w.length]'(Nat.mod_lt n hw)

private def offset (w : List ℕ) (n : ℕ) : ℕ :=
  w.sum * (n / w.length) + (w.take (n % w.length)).sum

private theorem offset_at (hw : 0 < w.length) (k i : ℕ) (hi : i < w.length) :
    offset w (w.length*k+i) = w.sum*k + (w.take i).sum := by
  simp [offset, Nat.mul_add_div hw, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

private theorem digit_at (hw : 0 < w.length) (k i : ℕ) (hi : i < w.length) :
    digit w hw (w.length*k+i) = w[i] := by
  simp [digit, Nat.mod_eq_of_lt hi]

private theorem step (hw : 0 < w.length) (n : ℕ) :
    offset w (n+1) = offset w n + digit w hw n := by
  have general (k i : ℕ) (hi : i < w.length) :
      offset w (w.length*k+i+1) = offset w (w.length*k+i) + digit w hw (w.length*k+i) := by
    rw [offset_at hw k i hi, digit_at hw k i hi, Nat.add_assoc]
    have h : (w.take (i+1)).sum = (w.take i).sum + w[i] := by
      rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]
    rcases Nat.lt_or_ge (i+1) w.length with lt|ge
    · rw [offset_at hw k (i+1) lt, h, Nat.add_assoc]
    · have he : i+1 = w.length := by omega
      have ht : w.take (i+1) = w := by rw [he, List.take_length]
      rw [ht] at h
      rw [he, show w.length*k+w.length = w.length*(k+1)+0 by ring,
        offset_at hw (k+1) 0 hw, Nat.mul_add, Nat.mul_one]
      simp only [List.take_zero, List.sum_nil, Nat.add_zero]
      omega
  simpa only [Nat.div_add_mod] using general (n / w.length) (n % w.length) (Nat.mod_lt n hw)

private theorem digit_pos (hw : 0 < w.length) (pos : ∀ d ∈ w, 0 < d) (n : ℕ) :
    0 < digit w hw n := pos _ (List.getElem_mem (Nat.mod_lt n hw))

private theorem increasing (hw : 0 < w.length) (pos : ∀ d ∈ w, 0 < d) :
    StrictMono (offset w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [step hw]
  exact Nat.lt_add_of_pos_right (digit_pos hw pos n)

private theorem departure (hw : 0 < w.length) (n : ℕ) :
    Graph w (w.take (n % w.length)).sum (digit w hw n) := by
  let i := n % w.length
  refine ⟨w.take i, w.drop (i+1), ?_, rfl⟩
  have h := (List.take_append_drop i w).symm
  rw [List.drop_eq_getElem_cons (show i < w.length from Nat.mod_lt n hw)] at h
  exact h

private theorem locate (hw : 0 < w.length) {x d : ℕ} (hx : Graph w x d) (k : ℕ) :
    ∃ n, offset w n = w.sum*k+x ∧ digit w hw n = d := by
  obtain ⟨u,v,h,rfl⟩ := hx
  subst w
  have hi : u.length < (u ++ d :: v).length := by simp
  refine ⟨(u ++ d :: v).length*k+u.length, ?_, ?_⟩
  · rw [offset_at hw k _ hi, List.take_left]
  · rw [digit_at hw k _ hi, List.getElem_append_right (le_refl _)]
    simp

private theorem dep_mod (hw : 0 < w.length) (pos : ∀ d ∈ w, 0 < d) (n : ℕ) :
    Graph w (offset w n % w.sum) (digit w hw n) := by
  have ht : (w.take (n % w.length)).sum < w.sum := by
    have h := List.sum_take_add_sum_drop w (n % w.length)
    rw [List.drop_eq_getElem_cons (Nat.mod_lt n hw), List.sum_cons] at h
    have := pos _ (List.getElem_mem (Nat.mod_lt n hw))
    omega
  rw [offset, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  exact departure hw n

private theorem no_hit (hw : 0 < w.length) (pos : ∀ d ∈ w, 0 < d)
    (safe : ∀ x d, Graph w x d → Hole w (x+q*d) ∨ ∃ z, x+q*d = w.sum+z ∧ Hole w z)
    (i j : ℕ) : offset w i + q * digit w hw i ≠ offset w j := by
  have h : Hole w ((offset w i + q * digit w hw i) % w.sum) := by
    rw [offset, Nat.add_assoc, Nat.mul_add_mod]
    rcases safe _ _ (departure hw i) with h | ⟨z, hz, h⟩
    · rwa [Nat.mod_eq_of_lt h.1]
    · rwa [hz, Nat.add_mod_left, Nat.mod_eq_of_lt h.1]
  intro e
  rw [e] at h
  exact h.2 ⟨_, dep_mod hw pos j⟩

private theorem hit (hw : 0 < w.length) (pos : ∀ d ∈ w, 0 < d) (hq : 1 < (q : ℤ))
    (cover : ∀ y, Hole w y → ∃ x d, Graph w x d ∧ x+q*d=y)
    (n y : ℕ) (lo : offset w n < y) (hi : y < offset w (n+1)) :
    ∃ i < n, offset w i + q * digit w hw i = y := by
  have inc := increasing hw pos
  have span : 0 < w.sum := by
    have h := List.sum_take_add_sum_drop w 0
    rw [List.drop_eq_getElem_cons hw, List.sum_cons] at h
    have := pos _ (List.getElem_mem hw)
    omega
  have h : Hole w (y % w.sum) := by
    refine ⟨Nat.mod_lt _ span, ?_⟩
    rintro ⟨d,hd⟩
    obtain ⟨i, hi', _⟩ := locate hw hd (y / w.sum)
    rw [Nat.div_add_mod] at hi'
    rcases Nat.lt_or_ge n i with lt|ge
    · have := inc.monotone (show n+1 ≤ i from lt)
      omega
    · have := inc.monotone ge
      omega
  obtain ⟨x,d,hx,he⟩ := cover _ h
  obtain ⟨i,hi',hd⟩ := locate hw hx (y / w.sum)
  have eq : offset w i + q * digit w hw i = y := by
    rw [hi', hd, Nat.add_assoc, he, Nat.div_add_mod]
  refine ⟨i, ?_, eq⟩
  by_contra! ge
  have hle : offset w (n+1) ≤ offset w (i+1) := inc.monotone (Nat.succ_le_succ ge)
  rw [step hw i] at hle
  have := Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) (digit_pos hw pos i)
  rw [one_mul] at this
  omega

end WordBridge

open WordBridge

/-- The greedy run follows all copies, including the initial one, of a
positive word whose marks miss departures and cover its holes. -/
theorem word_greedy {w : List ℕ} {q : ℕ} {a : ℕ → ℤ} {hn : (q : ℤ) ≠ 0}
    (hq : 1 < (q : ℤ)) (g : Greedy (pair (q : ℤ) hn) a) (hw : 0 < w.length)
    (pos : ∀ d ∈ w, 0 < d)
    (safe : ∀ x d, Graph w x d → Hole w (x+q*d) ∨ ∃ z, x+q*d = w.sum+z ∧ Hole w z)
    (cover : ∀ y, Hole w y → ∃ x d, Graph w x d ∧ x+q*d=y) :
    ∀ n, gap a n = (w[n%w.length]'(Nat.mod_lt n hw) : ℤ) := by
  have value (m : ℕ) : a m = (offset w m : ℤ) + 1 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero => simp [g.start, offset]
      | succ n =>
        have current : a n = (offset w n : ℤ) + 1 := ih _ (by omega)
        have old (i : ℕ) (hi : i < n) :
            a i + (q : ℤ) * gap a i =
              ((offset w i + q * digit w hw i : ℕ) : ℤ) + 1 := by
          rw [gap, ih i (by omega), ih (i+1) (by omega), step hw i,
            Nat.cast_add, Nat.cast_add, Nat.cast_mul]
          ring
        have next : (offset w (n+1) : ℤ) + 1 = a n + (digit w hw n : ℤ) := by
          rw [step hw n, Nat.cast_add, current]
          omega
        have hd := digit_pos hw pos n
        have prod := Int.mul_lt_mul_of_pos_right hq (show 0 < (digit w hw n : ℤ) by omega)
        rw [one_mul] at prod
        apply le_antisymm
        · rw [next]
          apply g.least n _ (by omega)
          rw [pair_allowed]
          refine ⟨?_, by omega, ?_⟩
          · rintro ⟨i, hi, he⟩
            rw [old i hi, ← next] at he
            exact no_hit hw pos safe i (n+1) (by omega)
          · rintro ⟨i, hi, he⟩
            have := g.mono.monotone hi
            omega
        · by_contra! smaller
          let y := (a (n+1) - 1).toNat
          have yn : (y : ℤ) + 1 = a (n+1) := by
            have := g.lower (n+1)
            unfold y
            omega
          have gt := g.step n
          obtain ⟨i, hi, he⟩ := hit hw pos hq cover n y (by omega) (by omega)
          have ok := g.ok n
          rw [show a (n+1) = a n + gap a n by unfold gap; omega, pair_allowed] at ok
          apply ok.1
          refine ⟨i, hi, ?_⟩
          rw [old i hi, he, yn, gap]
          omega
  intro n
  change gap a n = (digit w hw n : ℤ)
  rw [gap, value n, value (n+1), step hw n, Nat.cast_add]
  omega

end SignedGreedy
