import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic
import Mathlib.Data.List.Permutation

/-!
# Entropy of finite observations

The common probability space supports every share that the dealer might issue.
`ObservationLaw.profile_submod` is ordinary submodularity. The two stronger access
inequalities at the end of the file use `FiniteScheme.observation_access` to insert
the secret into a view. Neither uses linearity or a graph-specific assumption.

Adapted from the earlier CsirmazAudit finite probability development.
-/

namespace CsirmazAudit
open Real Finset

structure FiniteLaw (A : Type) [Fintype A] where
  prob : A → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  total : ∑ a, prob a = 1

noncomputable def entropy {A : Type} [Fintype A] (mass : A → ℝ) : ℝ :=
  ∑ a, negMulLog (mass a)

noncomputable def margin {A B : Type} [Fintype A] [DecidableEq B] (f : A → B)
    (mass : A → ℝ) (b : B) : ℝ := ∑ a, if f a = b then mass a else 0

/-- A random row for a fixed secret. The seed space may depend on that secret. -/
structure Dealer (Row : Type) where
  Seed : Type
  finiteSeed : Fintype Seed
  weight : Seed → ℝ
  row : Seed → Row
  nonneg : ∀ i, 0 ≤ weight i
  normalized : (@Finset.univ Seed finiteSeed).sum weight = 1

attribute [instance] Dealer.finiteSeed

namespace Dealer
variable {Row : Type}

noncomputable def mass {View : Type} [DecidableEq View] (D : Dealer Row)
    (obs : Row → View) (v : View) : ℝ :=
  ∑ i : D.Seed, if obs (D.row i) = v then D.weight i else 0

end Dealer
theorem margin_total {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B)
    (p : A → ℝ) : ∑ b, margin f p b = ∑ a, p a := by
  unfold margin
  rw [Finset.sum_comm]
  simp

noncomputable def pushLaw {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : FiniteLaw A) : FiniteLaw B :=
  ⟨margin f p.prob, fun _ ↦ Finset.sum_nonneg (fun a _ ↦ by
    split <;> simp [p.nonneg]), (margin_total f p.prob).trans p.total⟩

theorem entropy_le_log_card {A : Type} [Fintype A] (p : FiniteLaw A) :
    entropy p.prob ≤ log (Fintype.card A) := by
  have npos : 0 < Fintype.card A := by
    by_contra! eq
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero eq)
    simpa using p.total
  let n : ℝ := Fintype.card A
  have hn : 0 < n := Nat.cast_pos.mpr npos
  have point (a : A) : negMulLog (n * p.prob a) ≤ 1 - n * p.prob a :=
    Real.negMulLog_le_one_sub_self (mul_nonneg hn.le (p.nonneg a))
  have total := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) ↦ point a)
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, p.total, one_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  change negMulLog n + n * entropy p.prob ≤ n - n at total
  rw [Real.negMulLog] at total
  by_contra! gt
  nlinarith [mul_pos hn (sub_pos.mpr gt)]

theorem entropy_uniform (k : ℕ) (hk : 0 < k) :
    entropy (fun _ : Fin k ↦ 1 / (k : ℝ)) = log k := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  simp only [entropy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.negMulLog, Real.log_div one_ne_zero h, Real.log_one]
  field_simp
  ring

namespace Dealer

variable {Row : Type} {k : ℕ} (D : Fin k → Dealer Row)

noncomputable def joint (hk : 0 < k) : FiniteLaw (Σ s, (D s).Seed) where
  prob x := (D x.1).weight x.2 / k
  nonneg x := div_nonneg ((D x.1).nonneg x.2) (Nat.cast_nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.sum_div, Dealer.normalized, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem joint_view_mass {V : Type} [DecidableEq V] (hk : 0 < k) (view : Row → V)
    (s : Fin k) (v : V) :
    margin (fun x : Σ t, (D t).Seed ↦ (x.1, view ((D x.1).row x.2)))
      (joint D hk).prob (s,v) = (D s).mass view v / k := by
  classical
  unfold margin
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single s]
  · unfold mass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases eq : view ((D s).row i) = v <;> simp [eq, joint]
  · intro t _ ht
    simp [ht]
  · simp

theorem joint_secret_mass (hk : 0 < k) (s : Fin k) :
    margin (fun x : Σ t, (D t).Seed ↦ x.1) (joint D hk).prob s = 1 / (k : ℝ) := by
  classical
  unfold margin
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · simp only [joint, if_true, ← Finset.sum_div, Dealer.normalized]
  · intro t _ ht
    simp [ht]
  · simp

theorem independence {V : Type} [DecidableEq V] (hk : 0 < k) (view : Row → V)
    (same : ∀ s t v, (D s).mass view v = (D t).mass view v) (s : Fin k) (v : V) :
    margin (fun x : Σ t, (D t).Seed ↦ (x.1, view ((D x.1).row x.2)))
      (joint D hk).prob (s,v) =
    margin (fun x : Σ t, (D t).Seed ↦ x.1) (joint D hk).prob s *
    margin (fun x : Σ t, (D t).Seed ↦ view ((D x.1).row x.2)) (joint D hk).prob v := by
  rw [joint_view_mass, joint_secret_mass]
  have viewed : margin (fun x : Σ t, (D t).Seed ↦ view ((D x.1).row x.2))
      (joint D hk).prob v = (D s).mass view v := by
    unfold margin
    rw [Fintype.sum_sigma]
    have piece (t : Fin k) :
        (∑ i : (D t).Seed, if view ((D t).row i) = v then (joint D hk).prob ⟨t,i⟩ else 0) =
        (D t).mass view v / k := by
      rw [mass, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases b : view ((D t).row i) = v <;> simp [b, joint]
    simp only [piece, same _ s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [viewed]
  ring

theorem joint_secret_entropy (hk : 0 < k) :
    entropy (margin (fun x : Σ t, (D t).Seed ↦ x.1) (joint D hk).prob) = log k := by
  rw [show (margin (fun x : Σ t, (D t).Seed ↦ x.1) (joint D hk).prob) =
    (fun _ : Fin k ↦ 1 / (k : ℝ)) from funext (joint_secret_mass D hk)]
  exact entropy_uniform k hk

theorem joint_share_entropy {V : Type} [Fintype V] [DecidableEq V]
    (hk : 0 < k) (view : Row → V) :
    entropy (margin (fun x : Σ t, (D t).Seed ↦ view ((D x.1).row x.2)) (joint D hk).prob) ≤
    log (Fintype.card V) :=
  entropy_le_log_card (pushLaw _ (joint D hk))

end Dealer
theorem entropy_margin_embedding {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : T → A) (e : A ↪ B) (mass : T → ℝ) :
    entropy (margin (e ∘ f) mass) = entropy (margin f mass) := by
  classical
  unfold entropy
  have atom (a : A) : margin (e ∘ f) mass (e a) = margin f mass a := by
    simp only [margin, Function.comp_apply, e.injective.eq_iff]
  have outside (b : B) (hb : b ∉ (Finset.univ : Finset A).map e) :
      margin (e ∘ f) mass b = 0 := by
    unfold margin
    refine Finset.sum_eq_zero fun x _ ↦ if_neg ?_
    intro eq
    exact hb (Finset.mem_map.mpr ⟨f x, Finset.mem_univ _, eq⟩)
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset A).map e))
    (fun b _ hb ↦ by simp [outside b hb])]
  simp only [Finset.sum_map, atom]

theorem margin_comp {T A B : Type} [Fintype T] [Fintype A] [DecidableEq A] [DecidableEq B]
    (f : T → A) (g : A → B) (mass : T → ℝ) :
    margin g (margin f mass) = margin (g ∘ f) mass := by
  classical
  funext b
  unfold margin
  have rearrange (a : A) :
      (if g a = b then ∑ t, if f t = a then mass t else 0 else 0) =
        ∑ t, if g a = b ∧ f t = a then mass t else 0 := by
    by_cases h : g a = b <;> simp [h]
  simp only [rearrange]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (f t)]
  · simp
  · intro a _ h
    simp [h.symm]
  · simp

/-- Random variables on a common finite space. Each coordinate can have its own alphabet. -/
structure ObservationLaw (P : Type) where
  Row : Type
  finiteRow : Fintype Row
  law : @FiniteLaw Row finiteRow
  Alphabet : P → Type
  finiteAlphabet : ∀ i, Fintype (Alphabet i)
  eqAlphabet : ∀ i, DecidableEq (Alphabet i)
  coordinate : (i : P) → Row → Alphabet i

attribute [instance] ObservationLaw.finiteRow ObservationLaw.finiteAlphabet ObservationLaw.eqAlphabet

def ObservationLaw.restrict {P : Type} (law : ObservationLaw P) (S : Finset P) (x : law.Row)
    (i : S) : law.Alphabet i.val := law.coordinate i.val x

noncomputable def ObservationLaw.profile {P : Type} [DecidableEq P] (law : ObservationLaw P) (S : Finset P) : ℝ :=
  entropy (margin (law.restrict S) law.law.prob)

noncomputable def FiniteLaw.prod {A B : Type} [Fintype A] [Fintype B]
    (X : FiniteLaw A) (Y : FiniteLaw B) : FiniteLaw (A × B) where
  prob x := X.prob x.1 * Y.prob x.2
  nonneg x := mul_nonneg (X.nonneg _) (Y.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Y.total, mul_one, X.total]

theorem entropy_prod {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (pt : ∑ a, p a = 1) (qt : ∑ b, q b = 1) :
    entropy (fun x : A × B ↦ p x.1 * q x.2) = entropy p + entropy q := by
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, qt, one_mul,
    ← Finset.mul_sum, pt]

noncomputable def ObservationLaw.reindex {P Q : Type} (D : ObservationLaw P) (f : Q → P) :
    ObservationLaw Q where
  Row := D.Row
  finiteRow := D.finiteRow
  law := D.law
  Alphabet i := D.Alphabet (f i)
  finiteAlphabet i := D.finiteAlphabet (f i)
  eqAlphabet i := D.eqAlphabet (f i)
  coordinate i := D.coordinate (f i)

set_option maxHeartbeats 900000 in
theorem ObservationLaw.profile_reindex {P Q : Type} [DecidableEq P] [DecidableEq Q]
    (D : ObservationLaw P) (f : Q → P) (S : Finset Q) :
    (D.reindex f).profile S = D.profile (S.image f) := by
  classical
  let e : ((i : S.image f) → D.Alphabet i.val) ↪ ((i : S) → (D.reindex f).Alphabet i.val) :=
    ⟨fun z i ↦ z ⟨f i.val, Finset.mem_image_of_mem f i.property⟩,
      fun x y eq ↦ by
        funext i
        obtain ⟨j, hj, hit⟩ := Finset.mem_image.mp i.property
        have same : (⟨f j, Finset.mem_image_of_mem f hj⟩ : S.image f) = i := Subtype.ext hit
        have value : x ⟨f j, Finset.mem_image_of_mem f hj⟩ =
            y ⟨f j, Finset.mem_image_of_mem f hj⟩ := congrFun eq (⟨j,hj⟩ : S)
        rwa [same] at value⟩
  change entropy (margin (e ∘ D.restrict (S.image f)) D.law.prob) = _
  exact entropy_margin_embedding _ e _

private theorem mass_nonneg {A B : Type} [Fintype A] [DecidableEq B]
    (X : FiniteLaw A) (g : A → B) (b : B) : 0 ≤ margin g X.prob b := by
  exact Finset.sum_nonneg (fun a _ ↦ by by_cases eq : g a = b <;> simp [eq, X.nonneg])

noncomputable def FiniteLaw.condition {A B : Type} [Fintype A] [DecidableEq B]
    (X : FiniteLaw A) (g : A → B) (b : B) : FiniteLaw A :=
  if h : margin g X.prob b = 0 then X else
    { prob := fun a ↦ (if g a = b then X.prob a else 0) / margin g X.prob b
      nonneg := fun a ↦ div_nonneg (by by_cases eq : g a = b <;> simp [eq, X.nonneg])
        (mass_nonneg X g b)
      total := by rw [← Finset.sum_div]; exact div_self h }

private theorem conditional_atom {A B : Type} [Fintype A] [DecidableEq B]
    (X : FiniteLaw A) (g : A → B) (b : B) (a : A) :
    margin g X.prob b * (X.condition g b).prob a =
      if g a = b then X.prob a else 0 := by
  unfold FiniteLaw.condition
  split
  · rename_i h
    rw [h, zero_mul]
    have le : (if g a = b then X.prob a else 0) ≤ margin g X.prob b :=
      Finset.single_le_sum (f := fun x ↦ if g x = b then X.prob x else 0)
        (fun x _ ↦ by by_cases eq : g x = b <;> simp [eq, X.nonneg]) (Finset.mem_univ a)
    rw [h] at le
    exact le_antisymm (by by_cases eq : g a = b <;> simp [eq, X.nonneg]) le
  · rename_i h
    exact mul_div_cancel₀ _ h

theorem conditional_margin {A B C : Type} [Fintype A] [DecidableEq B] [DecidableEq C]
    (X : FiniteLaw A) (f : A → B) (g : A → C) (b : B) (c : C) :
    margin (fun a ↦ (f a, g a)) X.prob (b,c) =
      margin g X.prob c * margin f (X.condition g c).prob b := by
  unfold margin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (if (f a, g a) = (b,c) then X.prob a else 0) =
    margin g X.prob c * (if f a = b then (X.condition g c).prob a else 0)
  by_cases eq : f a = b
  · rw [if_pos eq, conditional_atom]
    simp [eq]
  · simp [eq]

theorem entropy_chain {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (X : FiniteLaw A) (f : A → B) (g : A → C) :
    entropy (margin (fun a ↦ (f a, g a)) X.prob) =
      entropy (margin g X.prob) +
        ∑ c : C, margin g X.prob c * entropy (margin f (X.condition g c).prob) := by
  unfold entropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [conditional_margin, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, margin_total, FiniteLaw.total, one_mul]

noncomputable def ObservationLaw.condition {P : Type} (D : ObservationLaw P) (p : P)
    (value : D.Alphabet p) : ObservationLaw P :=
  { D with law := D.law.condition (D.coordinate p) value }

theorem ObservationLaw.profile_singleton {P : Type} [DecidableEq P] (D : ObservationLaw P) (p : P) :
    D.profile {p} = entropy (margin (D.coordinate p) D.law.prob) := by
  let e : D.Alphabet p ↪ ((i : ({p} : Finset P)) → D.Alphabet i.val) :=
    ⟨fun v i ↦ cast (congrArg D.Alphabet ((Finset.mem_singleton.mp i.property).symm)) v,
      fun x y eq ↦ congrFun eq ⟨p, Finset.mem_singleton_self p⟩⟩
  have same : D.restrict {p} = e ∘ D.coordinate p := by
    funext a ⟨i,hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    rfl
  unfold ObservationLaw.profile
  rw [same]
  exact entropy_margin_embedding _ _ _

theorem ObservationLaw.profile_insert {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S : Finset P) (p : P) :
    D.profile (insert p S) = entropy (margin (fun row ↦ (D.restrict S row, D.coordinate p row)) D.law.prob) := by
  let e : ((i : (insert p S : Finset P)) → D.Alphabet i.val) ↪
      (((i : S) → D.Alphabet i.val) × D.Alphabet p) :=
    ⟨fun z ↦ (fun i ↦ z ⟨i.val, Finset.mem_insert_of_mem i.property⟩,
      z ⟨p, Finset.mem_insert_self p S⟩), fun x y eq ↦ by
      funext ⟨i,hi⟩
      rcases Finset.mem_insert.mp hi with rfl | hin
      · exact congrArg Prod.snd eq
      · exact congrFun (congrArg Prod.fst eq) ⟨i,hin⟩⟩
  exact (entropy_margin_embedding (D.restrict (insert p S)) e D.law.prob).symm

theorem ObservationLaw.profile_chain {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S : Finset P) (p : P) :
    D.profile (insert p S) - D.profile {p} =
      ∑ c : D.Alphabet p, margin (D.coordinate p) D.law.prob c * (D.condition p c).profile S := by
  rw [D.profile_insert, D.profile_singleton, entropy_chain, add_sub_cancel_left]
  rfl

theorem FiniteLaw.prob_le_one {A : Type} [Fintype A] (p : FiniteLaw A) (a : A) : p.prob a ≤ 1 :=
  (Finset.single_le_sum (f := p.prob) (fun x _ ↦ p.nonneg x) (mem_univ a)).trans_eq p.total

theorem entropy_nonnegative {A : Type} [Fintype A] (p : FiniteLaw A) :
    0 ≤ entropy p.prob :=
  Finset.sum_nonneg (fun a _ ↦ Real.negMulLog_nonneg (p.nonneg a) (p.prob_le_one a))

private theorem log_ratio_sum_le {A : Type} [Fintype A] (p q : FiniteLaw A)
    (support : ∀ a, 0 < p.prob a → 0 < q.prob a) :
    (∑ a, p.prob a * (log (q.prob a) - log (p.prob a))) ≤ 0 := by
  have each (a : A) : p.prob a * (log (q.prob a) - log (p.prob a)) ≤ q.prob a - p.prob a := by
    rcases eq_or_lt_of_le (p.nonneg a) with hp | pp
    · simpa [← hp] using q.nonneg a
    · have qp := support a pp
      rw [← log_div qp.ne' pp.ne']
      have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos qp pp)) pp.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ pp.ne'] at h
  have total := Finset.sum_le_sum (fun a (_ : a ∈ (univ : Finset A)) ↦ each a)
  rwa [Finset.sum_sub_distrib, q.total, p.total, sub_self] at total

private theorem pair_margin_fst {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (mass : A × B → ℝ) (a : A) :
    margin Prod.fst mass a = ∑ b, mass (a,b) := by
  unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro x _ ne
    simp [ne]
  · simp

private theorem pair_margin_snd {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (mass : A × B → ℝ) (b : B) :
    margin Prod.snd mass b = ∑ a, mass (a,b) := by
  unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
  · simp
  · intro x _ ne
    simp [ne]
  · simp

theorem entropy_subadditive {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : FiniteLaw (A × B)) :
    entropy p.prob ≤ entropy (margin Prod.fst p.prob) + entropy (margin Prod.snd p.prob) := by
  let u := pushLaw Prod.fst p
  let v := pushLaw Prod.snd p
  have bn (z : A × B) : p.prob z ≤ u.prob z.1 ∧ p.prob z ≤ v.prob z.2 := by
    obtain ⟨a,b⟩ := z
    change p.prob (a,b) ≤ margin Prod.fst p.prob a ∧ p.prob (a,b) ≤ margin Prod.snd p.prob b
    rw [pair_margin_fst, pair_margin_snd]
    exact ⟨Finset.single_le_sum (fun x _ ↦ p.nonneg (a,x)) (mem_univ b),
      Finset.single_le_sum (fun x _ ↦ p.nonneg (x,b)) (mem_univ a)⟩
  have pos (z : A × B) (h : 0 < p.prob z) : 0 < (u.prod v).prob z :=
    mul_pos (h.trans_le (bn z).1) (h.trans_le (bn z).2)
  have point (z : A × B) :
      p.prob z * (log ((u.prod v).prob z) - log (p.prob z)) =
        p.prob z * log (u.prob z.1) + p.prob z * log (v.prob z.2) + negMulLog (p.prob z) := by
    rcases eq_or_lt_of_le (p.nonneg z) with h | h
    · simp [← h]
    · change p.prob z * (log (u.prob z.1 * v.prob z.2) - _) = _
      rw [log_mul (h.trans_le (bn z).1).ne' (h.trans_le (bn z).2).ne']
      simp only [negMulLog]
      ring
  have f : (∑ z, p.prob z * log (u.prob z.1)) = -entropy u.prob := by
    rw [Fintype.sum_prod_type]
    simp only [entropy, negMulLog, ← Finset.sum_neg_distrib, neg_mul, neg_neg, ← Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    change _ = margin Prod.fst p.prob a * _
    rw [pair_margin_fst]
  have s : (∑ z, p.prob z * log (v.prob z.2)) = -entropy v.prob := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [entropy, negMulLog, ← Finset.sum_neg_distrib, neg_mul, neg_neg, ← Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    change _ = margin Prod.snd p.prob b * _
    rw [pair_margin_snd]
  have bound := log_ratio_sum_le p (u.prod v) pos
  simp only [point, Finset.sum_add_distrib, f, s] at bound
  change entropy p.prob ≤ entropy u.prob + entropy v.prob
  unfold entropy at bound ⊢
  linarith

theorem entropy_joint_le {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (D : FiniteLaw T) (f : T → A) (g : T → B) :
    entropy (margin (fun row ↦ (f row,g row)) D.prob) ≤ entropy (margin f D.prob) + entropy (margin g D.prob) := by
  have law := entropy_subadditive (pushLaw (fun row ↦ (f row,g row)) D)
  change entropy (margin (fun row ↦ (f row,g row)) D.prob) ≤
    entropy (margin Prod.fst (margin (fun row ↦ (f row,g row)) D.prob)) +
      entropy (margin Prod.snd (margin (fun row ↦ (f row,g row)) D.prob)) at law
  rwa [margin_comp, margin_comp] at law

theorem ObservationLaw.profile_union {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S T : Finset P) : D.profile (S ∪ T) =
      entropy (margin (fun row ↦ (D.restrict S row,D.restrict T row)) D.law.prob) := by
  let e : ((i : (S ∪ T : Finset P)) → D.Alphabet i.val) ↪
      (((i : S) → D.Alphabet i.val) × ((i : T) → D.Alphabet i.val)) :=
    ⟨fun z ↦ (fun i ↦ z ⟨i.val, mem_union_left _ i.property⟩,
      fun i ↦ z ⟨i.val, mem_union_right _ i.property⟩), fun x y eq ↦ by
      funext ⟨i,hi⟩
      rcases mem_union.mp hi with h | h
      · exact congrFun (congrArg Prod.fst eq) ⟨i,h⟩
      · exact congrFun (congrArg Prod.snd eq) ⟨i,h⟩⟩
  exact (entropy_margin_embedding (D.restrict (S ∪ T)) e D.law.prob).symm

noncomputable def ObservationLaw.conditionOn {P : Type} (D : ObservationLaw P) (T : Finset P)
    (value : (i : T) → D.Alphabet i.val) : ObservationLaw P :=
  { D with law := D.law.condition (D.restrict T) value }

theorem ObservationLaw.profile_union_chain {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S T : Finset P) : D.profile (S ∪ T) - D.profile T =
      ∑ c, margin (D.restrict T) D.law.prob c * (D.conditionOn T c).profile S := by
  rw [D.profile_union]
  unfold ObservationLaw.profile
  rw [entropy_chain, add_sub_cancel_left]
  rfl

theorem ObservationLaw.profile_mono {P : Type} [DecidableEq P] (D : ObservationLaw P) :
    Monotone D.profile := by
  intro S T incl
  have chain := D.profile_union_chain T S
  rw [Finset.union_eq_left.mpr incl] at chain
  apply sub_nonneg.mp
  rw [chain]
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg
    ((pushLaw (D.restrict S) D.law).nonneg c)
    (entropy_nonnegative (pushLaw (D.restrict T) (D.conditionOn S c).law))

/-- Condition on the intersection and apply subadditivity inside each conditional law. -/
theorem ObservationLaw.profile_submod {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S T : Finset P) :
    D.profile (S ∪ T) + D.profile (S ∩ T) ≤ D.profile S + D.profile T := by
  let C := S ∩ T
  have cU := D.profile_union_chain (S ∪ T) C
  have cS := D.profile_union_chain S C
  have cT := D.profile_union_chain T C
  have l : C ⊆ S := inter_subset_left
  have r : C ⊆ T := inter_subset_right
  rw [Finset.union_eq_left.mpr (l.trans subset_union_left)] at cU
  rw [Finset.union_eq_left.mpr l] at cS
  rw [Finset.union_eq_left.mpr r] at cT
  have bound : (∑ c, margin (D.restrict C) D.law.prob c * (D.conditionOn C c).profile (S ∪ T)) ≤
      ∑ c, margin (D.restrict C) D.law.prob c *
        ((D.conditionOn C c).profile S + (D.conditionOn C c).profile T) := by
    apply Finset.sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ ((pushLaw (D.restrict C) D.law).nonneg c)
    rw [ObservationLaw.profile_union]
    exact entropy_joint_le _ _ _
  simp only [mul_add, Finset.sum_add_distrib] at bound
  rw [← cU, ← cS, ← cT] at bound
  linarith

theorem ObservationLaw.profile_empty {P : Type} [DecidableEq P] (D : ObservationLaw P) :
    D.profile ∅ = 0 := by
  let : Unique ((i : (∅ : Finset P)) → D.Alphabet i.val) := Pi.uniqueOfIsEmpty _
  unfold ObservationLaw.profile entropy
  rw [Fintype.sum_unique]
  have v : margin (D.restrict ∅) D.law.prob default = 1 := by
    unfold margin
    simpa only [Subsingleton.elim (D.restrict ∅ _) default, if_true] using D.law.total
  simp [v]
/-- The secret and shares as functions of the same outcome, with arbitrary finite alphabets. -/
structure FiniteScheme (P : Type) where
  Outcome : Type
  finiteOutcome : Fintype Outcome
  k : ℕ
  law : @FiniteLaw Outcome finiteOutcome
  secret : Outcome → Fin k
  Alphabet : P → Type
  finiteAlphabet : ∀ p, Fintype (Alphabet p)
  decidableAlphabet : ∀ p, DecidableEq (Alphabet p)
  share : (p : P) → Outcome → Alphabet p

attribute [instance] FiniteScheme.finiteOutcome FiniteScheme.finiteAlphabet
  FiniteScheme.decidableAlphabet

namespace FiniteScheme

variable {P : Type} (D : FiniteScheme P)

def observe (S : Finset P) (x : D.Outcome) (p : S) : D.Alphabet p.val := D.share p.val x

/-- Authorized views decode on the support. Each unauthorized joint view is independent of the secret. -/
noncomputable def perfect (authorized : Finset P → Prop) : Prop :=
  2 ≤ D.k ∧
    (∀ S, authorized S → ∃ decode : (∀ p : S, D.Alphabet p.val) → Fin D.k,
      ∀ x, 0 < D.law.prob x → decode (D.observe S x) = D.secret x) ∧
    (∀ S, ¬authorized S → ∀ s v,
      margin (fun x ↦ (D.secret x, D.observe S x)) D.law.prob (s,v) =
        margin D.secret D.law.prob s * margin (D.observe S) D.law.prob v)

noncomputable def secretEntropy := entropy (margin D.secret D.law.prob)

noncomputable def shareEntropy (p : P) : ℝ :=
  entropy (margin (D.share p) D.law.prob)

end FiniteScheme

namespace FiniteScheme
variable {P : Type} (D : FiniteScheme P)

/-- Index the secret by `none` and the share of participant `i` by `some i`. -/
def observations : ObservationLaw (Option P) where
  Row := D.Outcome
  finiteRow := D.finiteOutcome
  law := D.law
  Alphabet
    | none => Fin D.k
    | some p => D.Alphabet p
  finiteAlphabet
    | none => inferInstance
    | some p => D.finiteAlphabet p
  eqAlphabet
    | none => inferInstance
    | some p => D.decidableAlphabet p
  coordinate
    | none => D.secret
    | some p => D.share p

theorem observation_secret [DecidableEq P] :
    D.observations.profile {none} = D.secretEntropy :=
  D.observations.profile_singleton none

theorem observation_share [DecidableEq P] (p : P) :
    D.observations.profile {some p} = D.shareEntropy p :=
  D.observations.profile_singleton (some p)

theorem observation_view [DecidableEq P] (S : Finset P) :
    D.observations.profile (S.image some) = entropy (margin (D.observe S) D.law.prob) :=
  (D.observations.profile_reindex some S).symm

private theorem observation_view_secret [DecidableEq P] (S : Finset P) :
    D.observations.profile (insert none (S.image some)) =
      entropy (margin (fun x ↦ (D.secret x, D.observe S x)) D.law.prob) := by
  rw [ObservationLaw.profile_insert]
  let e : (Fin D.k × ((i : S) → D.Alphabet i.val)) ↪
      (((i : S.image some) → D.observations.Alphabet i.val) × Fin D.k) :=
    ⟨fun z ↦ (fun i ↦
        match eq : i.val with
        | none => False.elim (by simpa [eq] using i.property)
        | some p => z.2 ⟨p, by simpa [eq] using i.property⟩, z.1),
      fun x y eq ↦ Prod.ext (congrArg Prod.snd eq) (funext fun i ↦
        congrFun (congrArg Prod.fst eq) ⟨some i.val, mem_image_of_mem some i.property⟩)⟩
  have eq : (fun x ↦ (D.observations.restrict (S.image some) x, D.observations.coordinate none x)) =
      e ∘ (fun x ↦ (D.secret x, D.observe S x)) := by
    funext x
    apply Prod.ext
    · funext ⟨i,hi⟩
      cases i
      · simp at hi
      · rfl
    · rfl
  rw [eq]
  exact entropy_margin_embedding _ e _

/-- Adding the secret to a view costs exactly its entropy for unauthorized groups and zero otherwise. -/
theorem observation_access [DecidableEq P] {auth : Finset P → Prop}
    [DecidablePred auth] (perfect : D.perfect auth) (S : Finset P) :
    D.observations.profile (insert none (S.image some)) =
      D.observations.profile (S.image some) + if auth S then 0 else D.secretEntropy := by
  rw [D.observation_view, D.observation_view_secret]
  by_cases access : auth S
  · obtain ⟨decode,exactly⟩ := perfect.2.1 S access
    let e : ((i : S) → D.Alphabet i.val) ↪ (Fin D.k × ((i : S) → D.Alphabet i.val)) :=
      ⟨fun v ↦ (decode v,v), fun _ _ eq ↦ congrArg Prod.snd eq⟩
    have same :
        margin (fun x ↦ (D.secret x,D.observe S x)) D.law.prob =
          margin (e ∘ D.observe S) D.law.prob := by
      funext v
      unfold margin
      apply Finset.sum_congr rfl
      intro x _
      rcases eq_or_lt_of_le (D.law.nonneg x) with m | m
      · simp [← m]
      · have aux : (D.secret x,D.observe S x) = e (D.observe S x) :=
          Prod.ext ((exactly x m).symm) rfl
        simp only [aux, Function.comp_apply]
    rw [if_pos access, add_zero, same]
    exact entropy_margin_embedding _ e _
  · have same : margin (fun x ↦ (D.secret x,D.observe S x)) D.law.prob =
      fun z ↦ margin D.secret D.law.prob z.1 * margin (D.observe S) D.law.prob z.2 :=
      funext fun ⟨s,v⟩ ↦ perfect.2.2 S access s v
    rw [if_neg access, same, entropy_prod _ _ ((margin_total _ _).trans D.law.total)
      ((margin_total _ _).trans D.law.total), add_comm]
    rfl

section Access

variable [DecidableEq P] {auth : Finset P → Prop} [DecidablePred auth]

/-- Two authorized groups with an unauthorized intersection share an extra secret's
worth of information. Authorization of the union is supplied explicitly. -/
theorem access_submod (h : D.perfect auth) (A B : Finset P)
    (ha : auth A) (hb : auth B) (hi : ¬auth (A ∩ B)) (hu : auth (A ∪ B)) :
    D.observations.profile ((A ∪ B).image some) +
      (D.observations.profile ((A ∩ B).image some) + D.secretEntropy) ≤
    D.observations.profile (A.image some) + D.observations.profile (B.image some) := by
  have hsub := D.observations.profile_submod (insert none (A.image some))
    (insert none (B.image some))
  have union_eq : insert none (A.image some) ∪ insert none (B.image some) =
      insert none ((A ∪ B).image some) := by
    rw [image_union]
    ext x
    simp only [mem_union, mem_insert]
    tauto
  have inter_eq : insert none (A.image some) ∩ insert none (B.image some) =
      insert none ((A ∩ B).image some) := by
    rw [image_inter _ _ (Option.some_injective P)]
    ext x
    simp
  rw [union_eq, inter_eq] at hsub
  simpa only [D.observation_access h, if_pos ha, if_pos hb, if_pos hu, if_neg hi,
    add_zero] using hsub

/-- Crossing from an unauthorized view to an authorized one costs at least one secret. -/
theorem access_growth (h : D.perfect auth) (A B : Finset P)
    (hab : A ⊆ B) (ha : ¬auth A) (hb : auth B) :
    D.observations.profile (A.image some) + D.secretEntropy ≤
      D.observations.profile (B.image some) := by
  have hmono := D.observations.profile_mono
    (insert_subset_insert (none : Option P) (image_mono (f := some) hab))
  simpa only [D.observation_access h, if_neg ha, if_pos hb, add_zero] using hmono

end Access

end FiniteScheme

end CsirmazAudit
