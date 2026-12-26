import Base
namespace AtlasPartitions
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable {M : Nat} [NeZero M]
attribute [local simp] Fin.one_mul Fin.mul_one Fin.mul_zero Fin.zero_mul
def ok (q : Nat) (Q : Poly M) (states : List (Poly M)) (safe : Fin M → Bool) : Bool :=
  states.all fun x =>
    let prod := mul x Q
    (List.range q).all fun d =>
      let y := pick q d prod
      states.contains y && (d == 0 || safe (y.headD 0))

theorem positive (q : Nat) (Q : Poly M) (s : Sq M) (states : List (Poly M))
    (safe : Fin M → Bool) (hq : 1 < q)
    (hs : s = filt Q (up q s)) (hz : s 0 = 1)
    (hc : ok q Q states safe = true)
    (x : Poly M) (hx : x ∈ states) (n : Nat) (hn : n > 0) :
    safe (filt x s n) = true := by
  simp only [ok,List.all_eq_true,List.mem_range, Bool.and_eq_true,
    List.contains_iff_mem, Bool.or_eq_true,beq_iff_eq] at hc
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have hd := Nat.mod_lt n (show 0 < q by omega)
    have hi := hc x hx _ hd
    rw [hs, ← filt_mul]
    conv => lhs; arg 1; arg 3; rw [← Nat.div_add_mod n q]
    rw [digit_step _ _ _ hd]
    by_cases h : n/q = 0
    · have ne : n%q ≠ 0 := by
        have g := Nat.div_add_mod n q
        rw [h,Nat.mul_zero] at g
        omega
      have h0 (y : Poly M) : filt y s 0 = y.headD 0 := by
        cases y <;> simp [filt,hz]
      rw [h,h0]
      exact hi.2.resolve_left ne
    · exact ih (n/q) (Nat.div_lt_self hn hq) _ hi.1 (Nat.pos_of_ne_zero h)

/-- K colors for every power of q, and e additional colors at one. -/
def count (q K e : Nat) : Nat → Nat := geom e (uniform q K)

def cert (q K e D : Nat) (Q : Poly M) (states : List (Poly M)) (safe : Fin M → Bool) : Bool :=
  numeratorOK q K (D+e) Q && states.contains (diffs M D) && ok q Q states safe

theorem certify (q K e D : Nat) (Q : Poly M) (states : List (Poly M))
    (safe : Fin M → Bool) (hq : 1 < q) (hc : cert q K e D Q states safe = true)
    (n : Nat) (hn : n>0) :
    safe (Fin.ofNat M (count q K e n)) = true := by
  simp only [cert,Bool.and_eq_true,List.contains_iff_mem] at hc
  have hz : state M q K (D+e) 0 = 1 := by
    simp only [state,red,geom_zero,uniform,stages_zero]
    rfl
  have h := positive q Q (state M q K (D+e)) states safe hq
    (state_rule q K (D+e) Q hq hc.1.1) hz hc.2 _ hc.1.2 n hn
  rw [state,geom_add,diff_geometric] at h
  exact h


-- Base 2, 11 colors, 0 extra colors at one, 70 polynomial states.
def Qa_2_11 : Poly 32 := [1, 26, 16, 6, 31]
def Xa_2_11 : List (Poly 32) := [
  [1, 17, 9, 25, 21, 5, 13, 29, 3, 19, 27, 11, 7, 23, 15, 31],
  [1, 19, 20, 12, 14, 26, 4, 28, 25, 11],
  [11, 25, 28, 4, 26, 14, 12, 20, 19, 1],
  [1, 18, 23, 28, 31, 18, 9],
  [13, 10, 11, 12, 19, 10, 21],
  [11, 22, 13, 20, 21, 22, 19],
  [23, 14, 1, 4, 9, 14, 31],
  [1, 27, 18, 30, 29, 23],
  [12, 24, 16, 8, 4],
  [13, 31, 10, 6, 25, 11],
  [28, 24, 16, 8, 20],
  [11, 25, 6, 10, 31, 13],
  [20, 8, 16, 24, 28],
  [23, 29, 30, 18, 27, 1],
  [4, 8, 16, 24, 12],
  [1, 0, 10, 8, 13],
  [21, 8, 26, 0, 9],
  [12, 0, 24, 0, 28],
  [16, 16, 16, 16],
  [13, 0, 2, 8, 9],
  [17, 8, 18, 0, 21],
  [28, 0, 24, 0, 12],
  [11, 0, 14, 24, 15],
  [23, 24, 30, 0, 19],
  [20, 0, 8, 0, 4],
  [23, 0, 6, 24, 11],
  [19, 24, 22, 0, 31],
  [4, 0, 8, 0, 20],
  [1, 26, 28, 22, 19],
  [26, 18, 14, 6],
  [21, 26, 4, 22, 23],
  [10, 2, 30, 22],
  [24, 24, 8, 8],
  [13, 18, 12, 30, 23],
  [18, 10, 22, 14],
  [17, 18, 20, 30, 11],
  [2, 26, 6, 30],
  [11, 30, 20, 18, 17],
  [30, 6, 26, 2],
  [23, 30, 12, 18, 13],
  [14, 22, 10, 18],
  [8, 8, 24, 24],
  [23, 22, 4, 26, 21],
  [22, 30, 2, 10],
  [19, 22, 28, 26, 1],
  [6, 14, 18, 26],
  [1, 16, 10, 24, 13],
  [20, 20, 28, 28],
  [26, 2, 14, 22],
  [22, 14, 2, 26],
  [21, 24, 26, 16, 9],
  [28, 28, 20, 20],
  [10, 18, 30, 6],
  [6, 30, 18, 10],
  [13, 16, 2, 24, 9],
  [4, 4, 12, 12],
  [18, 26, 22, 30],
  [30, 22, 26, 18],
  [17, 24, 18, 16, 21],
  [12, 12, 4, 4],
  [2, 10, 6, 14],
  [14, 6, 10, 2],
  [11, 16, 14, 8, 15],
  [23, 8, 30, 16, 19],
  [23, 16, 6, 8, 11],
  [19, 8, 22, 16, 31],
  [20, 4, 28, 12],
  [28, 12, 20, 4],
  [4, 20, 12, 28],
  [12, 28, 4, 20]]
def safea_2_11 : Fin 32 → Bool := fun z => z != 0
theorem oka_2_11 : cert 2 11 0 15 Qa_2_11 Xa_2_11 safea_2_11 = true := by decide +kernel
theorem a_2_11 (n : Nat) (hn : n>0) :
    safea_2_11 (Fin.ofNat 32 (count 2 11 0 n)) = true :=
  certify 2 11 0 15 Qa_2_11 Xa_2_11 safea_2_11 (by decide) oka_2_11 n hn
#print axioms a_2_11
/-- The claimed exceptional form in the published Conjecture 2. -/
def special (p K : Nat) : Prop :=
  ∃ u s : Nat, 1 ≤ u ∧ u < p ∧ K=(p-1)*(u*p^s-1)

theorem eleven_outside : ¬ special 2 11 := by
  rintro ⟨u,s,hu,lt,e⟩
  have : u=1 := by omega
  rw [this] at e
  simp only [Nat.one_mul, show 2-1=1 by decide] at e
  have aux : ∀ j : Nat, 2^j ≠ 12 := by
    intro j
    by_cases h : j < 4
    · have f : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases f with e|e|e|e <;> rw [e] <;> decide
    · have f : 2^4 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  apply aux s
  omega

theorem all_indices (n : Nat) : ¬ 32 ∣ uniform 2 11 n := by
  cases n with
  | zero => change ¬ 32 ∣ 1; decide
  | succ n =>
    intro div
    have nn := a_2_11 (n+1) (by omega)
    have e : Fin.ofNat 32 (count 2 11 0 (n+1)) = 0 := by
      apply Fin.ext
      rw [Fin.val_ofNat]
      exact Nat.mod_eq_zero_of_dvd div
    rw [e] at nn
    contradiction

/-- Explicit witness in the complement of the conjectured exceptional family.
    Even the fixed power 2^5 never divides an output. -/
theorem uniform_counterexample :
    ¬ special 2 11 ∧ ∀ n, ¬ 2^5 ∣ uniform 2 11 n :=
  ⟨eleven_outside,all_indices⟩
#print axioms uniform_counterexample


end AtlasPartitions
