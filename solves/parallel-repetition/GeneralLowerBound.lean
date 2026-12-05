import Mathlib

/-!
The necessity direction of Theorem 1 for the independent-flag witness.
Each round reveals a symbol for *every labelled copy*, even those already finished.
A doomed set is any predicate on the full history of the public symbols.
-/
namespace FlagRepetition

open Classical
noncomputable section

structure Round where
  escape : ℝ
  nonneg : 0 ≤ escape
  lt_one : escape < 1

/-- True denotes survival (the copy has not yet seen a success). -/
def maskMean (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f =>
    (1 - p) * maskMean p n (fun b => f (true :: b)) +
      p * maskMean p n (fun b => f (false :: b))

/-- Expectation of f under Bin(n,1-p), by conditioning on one trial. -/
def binomialMean (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f =>
    (1 - p) * binomialMean p n (fun k => f (k + 1)) + p * binomialMean p n f

def live : List Bool → ℕ
  | [] => 0
  | true :: s => live s + 1
  | false :: s => live s

def after (s b : List Bool) := List.zipWith Bool.and s b

/-- Discarding flags of already finished copies leaves the binomial law on the rest. -/
theorem survivor_law (p : ℝ) (s : List Bool) (f : ℕ → ℝ) :
    maskMean p s.length (fun b => f (live (after s b))) = binomialMean p (live s) f := by
  induction s generalizing f with
  | nil => rfl
  | cons b s ih =>
    cases b
    · simp [after, List.zipWith, live, maskMean] at *
      rw [ih]; ring
    · simp [after, List.zipWith, live, maskMean, binomialMean] at *
      rw [ih (fun k => f (k + 1)), ih f]

def below (a k : ℕ) : ℝ := if k < a then 1 else 0
def tail (p : ℝ) (m a : ℕ) := binomialMean p m (below a)

private theorem binomialMean_mono (r : Round) (n : ℕ) (f g : ℕ → ℝ)
    (h : ∀ k, f k ≤ g k) : binomialMean r.escape n f ≤ binomialMean r.escape n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ fun k => h (k+1))
      (sub_nonneg.mpr r.lt_one.le)) (mul_le_mul_of_nonneg_left (ih _ _ h) r.nonneg)

private theorem geometric_moment (p c : ℝ) (m : ℕ) :
    binomialMean p m (fun k => c * (1 / 2 : ℝ) ^ k) = c * ((1+p)/2)^m := by
  induction m generalizing c with
  | zero => simp [binomialMean]
  | succ m ih =>
    simp only [binomialMean]
    have shift : (fun k : ℕ => c * (1 / 2 : ℝ)^(k+1)) =
        (fun k : ℕ => (c * (1/2)) * (1/2 : ℝ)^k) := by
      funext k; rw [pow_succ]; ring
    rw [shift, ih, ih, pow_succ]; ring

/-- The binomial tail eventually fits every positive budget. -/
theorem threshold_exists (r : Round) (a : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, tail r.escape m a ≤ δ := by
  have pos : 0 < (2 : ℝ)^a := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ pos)
    (show (1 + r.escape)/2 < 1 by linarith [r.lt_one])
  refine ⟨m, le_trans (binomialMean_mono r m (below a)
    (fun k => (2:ℝ)^a * (1/2:ℝ)^k) ?_) ?_⟩
  · intro k
    show below a k ≤ (2:ℝ)^a * (1/2:ℝ)^k
    by_cases hk : k < a
    · simp only [below, if_pos hk, one_div, inv_pow, ← div_eq_mul_inv]
      apply (one_le_div (by positivity)).2
      exact pow_le_pow_right₀ (by norm_num) hk.le
    · simp only [below, if_neg hk]; positivity
  · rw [geometric_moment]
    simpa [mul_comm] using (lt_div_iff₀ pos).mp hm |>.le

/-- Backwards copy threshold, with the next round at the head of the list. -/
def threshold {δ : ℝ} (hδ : 0 < δ) : List Round → ℕ
  | [] => 1
  | r :: rs => Nat.find (threshold_exists r (threshold hδ rs) hδ)

/-- The verifier reveals a symbol. The projected flag is all the protocol needs,
but the certificate can depend on the entire symbol. -/
structure Observation (α : Type) where
  round : Round
  stays : α → Bool
  possible : α → Prop
  mean : (α → ℝ) → ℝ
  mono : ∀ {f g : α → ℝ}, (∀ x, possible x → f x ≤ g x) → mean f ≤ mean g
  flag_law : ∀ f : Bool → ℝ, mean (fun x => f (stays x)) =
    (1 - round.escape) * f true + round.escape * f false

/-- Binary flags allow arbitrary real probabilities in the transcript-tree model. -/
def bitObservation (r : Round) : Observation Bool where
  round := r
  stays := id
  possible _ := True
  mean f := (1-r.escape) * f true + r.escape * f false
  mono h := add_le_add (mul_le_mul_of_nonneg_left (h true trivial) (sub_nonneg.mpr r.lt_one.le))
    (mul_le_mul_of_nonneg_left (h false trivial) r.nonneg)
  flag_law _ := rfl

/-- Uniform public symbols 0,…,s+e−1: the first s stay, the other e escape.
The two sums partition the uniform challenge without hiding its label. -/
def uniformObservation (s e : ℕ) (hs : 0 < s) : Observation ℕ where
  round := {
    escape := (e:ℝ) / ((s:ℝ) + e)
    nonneg := by positivity
    lt_one := by
      have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
      apply (div_lt_one (by positivity)).2; linarith }
  stays j := decide (j < s)
  possible j := j < s+e
  mean f := ((∑ j ∈ Finset.range s, f j) + ∑ j ∈ Finset.range e, f (s+j)) / ((s:ℝ)+e)
  mono h := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add <;> apply Finset.sum_le_sum <;> intro j hj <;>
      have := Finset.mem_range.mp hj <;> apply h <;> omega
  flag_law f := by
    have yes : (∑ j ∈ Finset.range s, f (decide (j < s))) = (s:ℝ) * f true := by
      calc
        _ = ∑ _j ∈ Finset.range s, f true := by
          apply Finset.sum_congr rfl
          intro j hj; simp [Finset.mem_range.mp hj]
        _ = _ := by simp
    have no : (∑ j ∈ Finset.range e, f (decide (s+j < s))) = (e:ℝ) * f false := by simp
    change ((∑ j ∈ Finset.range s, f (decide (j < s))) +
      ∑ j ∈ Finset.range e, f (decide (s+j < s))) / ((s:ℝ)+e) = _
    rw [yes, no]
    have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
    have hn : (s:ℝ) + e ≠ 0 := by positivity
    dsimp
    field_simp [hn]; ring

/-- All copies independently draw one observable symbol in the current round. -/
def productMean {α : Type} (o : Observation α) : ℕ → (List α → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => o.mean fun x => productMean o n (fun xs => f (x :: xs))

private theorem productMean_mono {α : Type} (o : Observation α) (n : ℕ) (f g : List α → ℝ)
    (h : ∀ xs, xs.length = n → (∀ x ∈ xs, o.possible x) → f xs ≤ g xs) :
    productMean o n f ≤ productMean o n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl (by simp)
  | succ n ih =>
    exact o.mono fun x hx => ih _ _ fun xs hn hs =>
      h (x :: xs) (by simp [hn]) (by simpa using And.intro hx hs)

private theorem productMean_flags {α : Type} (o : Observation α) (n : ℕ) (f : List Bool → ℝ) :
    productMean o n (fun xs => f (xs.map o.stays)) = maskMean o.round.escape n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [productMean, List.map_cons, maskMean]
    have step (x : α) := ih (fun bs => f (o.stays x :: bs))
    simp_rw [step]
    exact o.flag_law (fun b => maskMean o.round.escape n (fun bs => f (b :: bs)))

abbrev History (α : Type) := List (List α)

/-- Transition and terminal clauses for a fixed doomed-set certificate.
The root clause for a false input is supplied separately in the final theorem. -/
def Admissible {α : Type} (δ : ℝ) (D : History α → Prop) :
    List (Observation α) → History α → List Bool → Prop
  | [], h, s => D h → 0 < live s
  | o :: rs, h, s =>
    (D h → productMean o s.length (fun xs => if D (xs :: h) then 0 else 1) ≤ δ) ∧
    ∀ xs, xs.length = s.length → (∀ x ∈ xs, o.possible x) →
      Admissible δ D rs (xs :: h) (after s (xs.map o.stays))

/-- Every doomed prefix has at least the threshold number of unfinished copies. -/
theorem doomed_requires_threshold {α : Type} {δ : ℝ} (hδ : 0 < δ) (D : History α → Prop)
    (rs : List (Observation α)) (h : History α) (s : List Bool)
    (cert : Admissible δ D rs h s) (doomed : D h) :
    threshold hδ (rs.map Observation.round) ≤ live s := by
  induction rs generalizing h s with
  | nil => exact cert doomed
  | cons o rs ih =>
    apply Nat.find_min'
    unfold tail
    rw [← survivor_law, ← productMean_flags]
    apply le_trans _ (cert.1 doomed)
    apply productMean_mono
    intro xs hx supported
    by_cases child : D (xs :: h)
    · have enough := ih _ _ (cert.2 xs hx supported) child
      simp [below, child, Nat.not_lt.mpr enough]
    · simp [below, child]; split <;> norm_num

/-- With m < u₀ there is no certificate on the full public transcript of the
flag witness. Each round can use a different distribution and alphabet size. -/
theorem no_certificate_below_threshold {α : Type} {δ : ℝ} (hδ : 0 < δ)
    (rs : List (Observation α)) (m : ℕ) (small : m < threshold hδ (rs.map Observation.round)) :
    ¬ ∃ D : History α → Prop, D [] ∧ Admissible δ D rs [] (List.replicate m true) := by
  rintro ⟨D, root, cert⟩
  have all_live : ∀ n, live (List.replicate n true) = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, live, ih]
  have enough := doomed_requires_threshold hδ D rs [] _ cert root
  rw [all_live] at enough
  exact (Nat.not_lt.mpr enough) small

/-- Specializing the general recurrence to two eight-symbol rounds gives seven. -/
theorem eight_symbol_threshold :
    let r := (uniformObservation 7 1 (by decide)).round
    threshold (show 0 < (1/512:ℝ) by norm_num) [r,r] = 7 := by
  let r := (uniformObservation 7 1 (by decide)).round
  have hδ : 0 < (1/512:ℝ) := by norm_num
  have rate : r.escape = 1/8 := by norm_num [r, uniformObservation]
  have last : threshold hδ [r] = 3 := by
    change Nat.find (threshold_exists r 1 hδ) = 3
    apply le_antisymm
    · apply Nat.find_min'; norm_num [tail, rate, binomialMean, below]
    · apply (Nat.le_find_iff _ _).2
      intro m hm; interval_cases m <;> norm_num [tail, rate, binomialMean, below]
  change Nat.find (threshold_exists r (threshold hδ [r]) hδ) = 7
  apply le_antisymm
  · apply Nat.find_min'; rw [last]; norm_num [tail, rate, binomialMean, below]
  · apply (Nat.le_find_iff _ _).2
    intro m hm; rw [last]; interval_cases m <;> norm_num [tail, rate, binomialMean, below]

#print axioms eight_symbol_threshold
#print axioms uniformObservation
#print axioms no_certificate_below_threshold

end
end FlagRepetition
