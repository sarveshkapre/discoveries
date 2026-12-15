import Mathlib

/-! The deletion argument for a shortest maximizer, on any alphabet.
Sum over insertion slots. Slots giving identical words contribute separately. -/
namespace RunDeletion
variable {α : Type} [DecidableEq α]

def occ : List α → List α → Nat
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 1
  | b :: w, c :: v => occ w (c :: v) + if b = c then occ w v else 0

def slots (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: u => (a :: b :: u) :: (slots a u).map (List.cons b)

def total (w : List α) (a : α) (u : List α) :=
  ((slots a u).map (occ w)).sum

lemma append_slots (b c : α) (w : List α) (s : List (List α)) :
    ((s.map (List.cons c)).map (occ (b::w))).sum =
      ((s.map (List.cons c)).map (occ w)).sum +
        if b = c then (s.map (occ w)).sum else 0 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons, List.sum_cons, occ, ih]
    split <;> omega

lemma empty (a : α) (u : List α) : total [] a u = 0 := by
  cases u with
  | nil => simp [total, slots, occ]
  | cons c u =>
    simp only [total, slots, List.map_cons, List.sum_cons, occ, zero_add]
    generalize slots a u = l
    induction l with
    | nil => simp
    | cons z l ih => simp only [List.map_cons, List.sum_cons, occ, ih, zero_add]

lemma step (a b c : α) (w u : List α) :
    total (b::w) a (c::u) =
      total w a (c::u) + (if b = a then occ w (c::u) else 0)
        + (if b = c then total w a u else 0) := by
  simp only [total, slots, List.map_cons, List.sum_cons, occ, append_slots]
  omega

lemma balance (a : α) (w u : List α) :
    total w a u + u.count a * occ w u = w.count a * occ w u := by
  induction w generalizing u with
  | nil =>
    rw [empty]
    cases u <;> simp [occ]
  | cons b w ih =>
    cases u with
    | nil =>
      have h := ih []
      have one (x : List α) : occ x [] = 1 := by cases x <;> rfl
      simp only [total, slots, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.count_nil, zero_mul, one, Nat.mul_one] at h
      simp [total, slots, occ, h, one, List.count_cons, beq_iff_eq]
    | cons c v =>
      have h := ih (c::v)
      have h' := ih v
      rw [step, occ]
      by_cases hb : b = c
      · subst b
        by_cases ha : c = a
        · subst c
          simp only [List.count_cons, beq_self_eq_true, ite_true, Nat.add_mul, Nat.mul_add,
            Nat.one_mul] at h ⊢
          omega
        · simp only [List.count_cons, beq_iff_eq, ha, ite_false, ite_true, Nat.add_zero,
            Nat.mul_add] at h ⊢
          omega
      · simp only [List.count_cons, beq_iff_eq, hb, ite_false, Nat.add_zero, Nat.add_mul] at h ⊢
        split_ifs at h ⊢ <;> simp only [Nat.zero_mul, Nat.one_mul] at * <;> omega

lemma many (a : α) (l r : List α) (k : Nat) :
    k+1 ≤ (slots a (l ++ List.replicate k a ++ r)).count
       (l ++ List.replicate (k+1) a ++ r) := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero =>
      cases r <;> simp [slots, List.replicate_succ]
    | succ k ih =>
      rw [List.replicate_succ (n := k+1), List.replicate_succ (n := k)]
      simp only [List.cons_append, slots, List.count_cons, beq_self_eq_true, ite_true]
      rw [List.count_map_of_injective _ (List.cons a) List.cons_injective]
      simpa [List.replicate_succ] using ih
  | cons b l ih =>
    simp only [List.cons_append, slots, List.count_cons]
    rw [List.count_map_of_injective _ (List.cons b) List.cons_injective]
    omega

lemma lower (w v : List α) (s : List (List α)) :
    s.count v * occ w v ≤ (s.map (occ w)).sum := by
  induction s with
  | nil => simp
  | cons b s ih =>
    by_cases e : b = v
    · subst b
      simp only [List.count_cons, List.map_cons, List.sum_cons, beq_self_eq_true,
        ite_true, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq, e,
        ite_false, Nat.add_zero]
      omega

theorem unused (a : α) (w l r : List α) (k : Nat)
    (h : occ w (l ++ List.replicate k a ++ r) <
      occ w (l ++ List.replicate (k+1) a ++ r)) :
    (l ++ List.replicate (k+1) a ++ r).count a + (k+1) ≤ w.count a := by
  let v := l ++ List.replicate (k+1) a ++ r
  let u := l ++ List.replicate k a ++ r
  have less : (k+1) * occ w u < total w a u := by
    calc
      _ < (k+1) * occ w v := Nat.mul_lt_mul_of_pos_left h (by omega)
      _ ≤ _ := le_trans (Nat.mul_le_mul_right _ (many a l r k))
        (lower w v (slots a u))
  have t : (k+1+u.count a)*occ w u < w.count a * occ w u := by
    rw [Nat.add_mul, ← balance]
    omega
  have b := Nat.lt_of_mul_lt_mul_right t
  simp [u] at b ⊢
  omega

#print axioms RunDeletion.balance
#print axioms RunDeletion.unused
end RunDeletion
