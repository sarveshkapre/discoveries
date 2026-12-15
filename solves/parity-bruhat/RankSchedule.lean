import RankSlack

/- All positions are one-based. A delay d(j) counts the large letters
   before old position j. The trace records how many old letters have
   appeared at time t. No timing assumption is made about ties across words. -/
namespace RankSlack
abbrev Tape := Nat → Nat

def Schedule (m k : Nat) (d : Tape) :=
  (∀ j, 1 ≤ j → j ≤ m → d j ≤ k) ∧
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → d i ≤ d j

def Trace (m : Nat) (d c : Tape) :=
  (∀ t, c t ≤ m ∧ c t ≤ t) ∧
  ∀ t j, 1 ≤ j → j ≤ m → (j ≤ c t ↔ j + d j ≤ t)

def Serves (m : Nat) (u v : Word) (d e : Tape) :=
  ∀ j, 1 ≤ j → j ≤ m → ∃ i, j ≤ i ∧ i ≤ m ∧ i + d i ≤ j + e j ∧
    ∀ q, q ≤ m → R v j q ≤ R u i q

-- E(r,q) counts the first r large letters at or below a new cut q.
def Extra (E : Nat → Nat → Nat) :=
  ∀ a b q, a ≤ b → E b q + a ≤ E a q + b

def total (m : Nat) (w : Word) (c : Tape) (E : Nat → Nat → Nat) (t q : Nat) :=
  if q ≤ m then R w (c t) q else c t + E (t - c t) q

variable {m k : Nat} {u v : Word} {d e c f : Tape}

theorem before_old (U : Full m u) {i : Nat} (h : i ≤ m) : R u i m = i := by
  have := envelope U h (Nat.le_refl m)
  omega

theorem necessary (U : Full m u) (V : Full m v) (D : Trace m d c) (F : Trace m e f)
    (ordered : ∀ t q, q ≤ m → R v (f t) q ≤ R u (c t) q) : Serves m u v d e := by
  intro j pos hj
  let t := j + e j
  have fj : j ≤ f t := (F.2 t j pos hj).mpr (Nat.le_refl _)
  have h := ordered t m (by omega)
  rw [before_old U (D.1 t).1, before_old V (F.1 t).1] at h
  have ii : 1 ≤ c t := by omega
  refine ⟨c t, by omega, (D.1 t).1,
    (D.2 t (c t) ii (D.1 t).1).mp (Nat.le_refl _), ?_⟩
  intro q hq
  exact Nat.le_trans (grow v fj q).1 (ordered t q hq)

theorem sufficient (D : Trace m d c) (F : Trace m e f)
    {E : Nat → Nat → Nat} (large : Extra E) (A : Serves m u v d e) (t q : Nat) :
    total m v f E t q ≤ total m u c E t q := by
  have ct := D.1 t
  have ft := F.1 t
  have hit : f t ≤ c t ∧ (∀ r, r ≤ m → R v (f t) r ≤ R u (c t) r) := by
    by_cases z : f t = 0
    · simp [z, R]
    have pos : 1 ≤ f t := by omega
    obtain ⟨i,lo,hi,time,order⟩ := A (f t) pos ft.1
    have tick := (F.2 t (f t) pos ft.1).mp (Nat.le_refl _)
    have enough : i ≤ c t := (D.2 t i (by omega) hi).mpr (by omega)
    refine ⟨by omega, ?_⟩
    intro r hr
    exact Nat.le_trans (order r hr) (grow u enough r).1
  unfold total
  split
  · exact hit.2 q (by omega)
  have := large (t-c t) (t-f t) q (by omega)
  omega

theorem meet {d' e' : Tape} (A : Serves m u v d e) (B : Serves m u v d' e') :
    Serves m u v (fun i => min (d i) (d' i)) (fun j => min (e j) (e' j)) := by
  intro j p hj
  by_cases r : e j ≤ e' j
  · obtain ⟨i,a,b,l,c⟩ := A j p hj
    refine ⟨i,a,b,?_,c⟩
    dsimp only
    omega
  obtain ⟨i,a,b,l,c⟩ := B j p hj
  refine ⟨i,a,b,?_,c⟩
  dsimp only
  omega

theorem join {d' e' : Tape} (A : Serves m u v d e) (B : Serves m u v d' e')
    (U : Schedule m k d) (V : Schedule m k d') :
    Serves m u v (fun i => max (d i) (d' i)) (fun j => max (e j) (e' j)) := by
  intro j p hj
  obtain ⟨i,pi,hi,li,ci⟩ := A j p hj
  obtain ⟨a,pa,ha,la,ca⟩ := B j p hj
  by_cases q : i ≤ a
  · refine ⟨i,pi,hi,?_,ci⟩
    have := V.2 i a (by omega) q ha
    dsimp only
    omega
  refine ⟨a,pa,ha,?_,ca⟩
  have := U.2 a i (by omega) (by omega) hi
  dsimp only
  omega

theorem force_time (D : Schedule m k d) (A : Serves m u v d e)
    {a b q : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hb' : b ≤ m) (hq : q ≤ m)
    (gap : R u (a - 1) q < R v b q) :
    a + d a ≤ b + e b := by
  obtain ⟨i,pi,hi,time,cmp⟩ := A b hb hb'
  have ord : a ≤ i := by
    apply Nat.le_of_not_gt
    intro h
    have := (grow u (show i ≤ a - 1 by omega) q).1
    have := cmp q hq
    omega
  have := D.2 a i ha ord hi
  omega

#print axioms necessary
#print axioms sufficient
#print axioms meet
#print axioms join
#print axioms force_time
end RankSlack
