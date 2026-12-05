import DuchonStatement

namespace DuchonCounts

open OMA.S_oeis_a060941
open Finset

private theorem card_indicator {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 :=
  (sum_boole (R := ℕ) P s).symm

private def prefixCount {m : ℕ} (w : Fin m → Bool) (k : ℕ) (b : Bool) : ℕ :=
  (univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = b)).card

private theorem prefix_snoc {m : ℕ} (w : Fin m → Bool) (last b : Bool)
    {k : ℕ} (hk : k ≤ m) :
    prefixCount (Fin.snoc w last) k b = prefixCount w k b := by
  unfold prefixCount
  simp only [card_indicator, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, not_lt.mpr hk]

private theorem full_snoc {m : ℕ} (w : Fin m → Bool) (last b : Bool) :
    prefixCount (Fin.snoc w last) (m+1) b =
      prefixCount w m b + if last = b then 1 else 0 := by
  unfold prefixCount
  simp only [card_indicator, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.is_lt]

theorem full_total {m : ℕ} (w : Fin m → Bool) :
    east w m + north w m = m := by
  unfold east north
  simp only [card_indicator, ← sum_add_distrib]
  calc
    _ = ∑ _i : Fin m, 1 := by
      apply sum_congr rfl
      intro i _
      cases w i <;> simp [i.isLt]
    _ = m := by simp

private def valid {m : ℕ} (w : Fin m → Bool) : Prop :=
  ∀ k ≤ m, 3 * north w k ≤ 2 * east w k

private instance {m : ℕ} (w : Fin m → Bool) : Decidable (valid w) := by
  unfold valid
  infer_instance

private theorem valid_snoc {m : ℕ} (w : Fin m → Bool) (last : Bool) :
    valid (Fin.snoc w last) ↔ valid w ∧
      3 * ((m+1) - east (Fin.snoc w last) (m+1)) ≤
        2 * east (Fin.snoc w last) (m+1) := by
  have total := full_total (Fin.snoc w last)
  have swap : (m+1) - east (Fin.snoc w last) (m+1) =
      north (Fin.snoc w last) (m+1) := by omega
  rw [swap]
  constructor
  · intro hw
    refine ⟨fun k hk => ?_, hw _ le_rfl⟩
    have h := hw k (by omega)
    change 3 * prefixCount (Fin.snoc w last) k false ≤
      2 * prefixCount (Fin.snoc w last) k true at h
    rw [prefix_snoc w last false hk, prefix_snoc w last true hk] at h
    exact h
  · rintro ⟨hw, full⟩ k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact full
    · have h := hw k (by omega)
      change 3 * prefixCount (Fin.snoc w last) k false ≤
        2 * prefixCount (Fin.snoc w last) k true
      rw [prefix_snoc w last false (by omega), prefix_snoc w last true (by omega)]
      exact h

private def literal (m e : ℕ) : ℕ :=
  ∑ w : Fin m → Bool, if east w m = e ∧ valid w then 1 else 0

private theorem literal_succ (m e : ℕ) :
    literal (m+1) e =
      if 3*(m+1-e) ≤ 2*e then
        literal m e + (if e=0 then 0 else literal m (e-1))
      else 0 := by
  unfold literal
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m+1) => Bool))]
  rw [Fintype.sum_prod_type]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_bool]
  have hfalse (w : Fin m → Bool) :
      east (Fin.snoc w false) (m+1) = east w m := by
    simpa [east, prefixCount] using full_snoc w false true
  have htrue (w : Fin m → Bool) :
      east (Fin.snoc w true) (m+1) = east w m + 1 := by
    simpa [east, prefixCount] using full_snoc w true true
  simp only [valid_snoc, htrue, hfalse]
  rw [add_comm]
  have replace_check (w : Fin m → Bool) (x : ℕ) :
      (x=e ∧ valid w ∧ 3*(m+1-x) ≤ 2*x) ↔
        ((x=e ∧ valid w) ∧ 3*(m+1-e) ≤ 2*e) := by
    constructor
    · rintro ⟨h, hw, hc⟩
      exact ⟨⟨h,hw⟩, h ▸ hc⟩
    · rintro ⟨⟨h,hw⟩, hc⟩
      exact ⟨h,hw,h.symm ▸ hc⟩
  simp_rw [replace_check]
  by_cases hvalid : 3*(m+1-e) ≤ 2*e
  · have he : e ≠ 0 := by omega
    simp only [hvalid, and_true, if_true, if_neg he]
    congr 1
    apply sum_congr rfl
    intro w _
    have eq : east w m + 1 = e ↔ east w m = e-1 := by omega
    simp only [eq]
  · simp only [hvalid, and_false, if_false, sum_const_zero, add_zero]

private theorem literal_zero (e : ℕ) : literal 0 e = if e=0 then 1 else 0 := by
  have hvalid (w : Fin 0 → Bool) : valid w := by simp [valid, east, north]
  have heast (w : Fin 0 → Bool) : east w 0 = 0 := by simp [east]
  simp [literal, hvalid, heast, (show (0:ℕ) = e ↔ e=0 from eq_comm)]

private def rows : ℕ → Array ℕ
  | 0 => #[1]
  | m+1 =>
    let previous := rows m
    Array.ofFn (n := m+2) fun e =>
      if 3*(m+1-(e : ℕ)) ≤ 2*(e : ℕ) then
        previous[e.val]?.getD 0 +
          (if e.val = 0 then 0 else previous[e.val - 1]?.getD 0)
      else 0

private theorem literal_too_high {m e : ℕ} (h : m < e) : literal m e = 0 := by
  unfold literal
  apply sum_eq_zero
  intro w _
  have total := full_total w
  have he : east w m ≠ e := by omega
  simp [he]

private theorem rows_eq_literal (m e : ℕ) : (rows m)[e]?.getD 0 = literal m e := by
  induction m generalizing e with
  | zero =>
    cases e <;> simp [rows, literal_zero]
  | succ m ih =>
    by_cases h : e < m+2
    · simp [rows, h, ih, literal_succ]
    · rw [literal_too_high (by omega)]
      simp [rows, h]

theorem duchon_eq_computed (n : ℕ) :
    duchon n = (rows (5*n))[3*n]?.getD 0 := by
  rw [rows_eq_literal]
  symm
  exact sum_boole _ _

theorem firstSeven (n : ℕ) (hn : n ≤ 7) :
    duchon n = (#[1, 2, 23, 377, 7229, 151491, 3361598, 77635093] : Array ℕ)[n]?.getD 0 := by
  rw [duchon_eq_computed]
  interval_cases n <;> decide +kernel

#print axioms firstSeven

end DuchonCounts
