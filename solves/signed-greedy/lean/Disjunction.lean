import ObservedTests

namespace SignedGreedy.Recovery

/-- A refutation tree. At each node the certificate chooses a skipped
trial. There must be one branch for every reason the trial could fail. -/
inductive Tree where
  | clash
  | divisor (p : ℤ)
  | hit (i j : ℕ)
  | done
  | node (n : ℕ) (x : ℤ) (children : List Tree)

def pairAll (p : Form → Tree → Bool) : List Form → List Tree → Bool
  | [], [] => true
  | e::es, t::ts => p e t && pairAll p es ts
  | _, _ => false

theorem pair_sound {p : Form → Tree → Bool} {es : List Form} {ts : List Tree}
    (ok : pairAll p es ts = true) {e : Form} (mem : e ∈ es) :
    ∃ t, p e t = true := by
  induction es generalizing ts with
  | nil => simp at mem
  | cons a as ih =>
    cases ts with
    | nil => simp [pairAll] at ok
    | cons b bs =>
      rw [pairAll,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with eq|tail
      · exact ⟨b,eq.symm ▸ ok.1⟩
      · exact ih ok.2 tail

def forces (B : List Form) (e : Form) : Bool :=
  let z := clear B e
  z.constant && z.z == 0


def contradicts (p : ℤ) (v : Form) : Bool :=
  decide (p ∣ v.a) && decide (p ∣ v.b) && decide (p ∣ v.c) &&
  decide (p ∣ v.d) && decide (p ∣ v.e) && decide (¬ p ∣ v.z)

theorem impossible_of_divisor {p : ℤ} {v : Form} {w : Weights}
    (h : contradicts p v = true) (val : v.val w = 0) : False := by
  simp only [contradicts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,z⟩ := h
  have div : p ∣ v.a*w.p + v.b*w.q + v.c*w.r + v.d*w.s + v.e*w.t :=
    dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _))
       (dvd_mul_of_dvd_left c _)) (dvd_mul_of_dvd_left d _)) (dvd_mul_of_dvd_left e _)
  unfold Form.val at val
  exact z (dvd_neg.mp ((show v.a*w.p + v.b*w.q + v.c*w.r + v.d*w.s + v.e*w.t = -v.z
    by omega) ▸ div : p ∣ -v.z))

def verify (h N : ℕ) (f : ℕ → ℤ) (goal : List Form) :
    ℕ → List Form → Tree → Bool
  | 0, _, _ => false
  | _+1, B, .clash => B.any (fun e => e.constant && e.z != 0)
  | _+1,B,.divisor p => B.any (contradicts p)
  | _+1, B, .hit i j =>
    decide (i+h < N) && decide (j < N) && forces B (forbidden h f i j)
  | _+1, B, .done => goal.all (forces B)
  | k+1, B, .node n x ts =>
    decide (h ≤ n) && decide (n < N) && decide (f (n-1) < x) && decide (x < f n) &&
      pairAll (fun e => verify h N f goal k (B ++ [clear B e])) (causes h f n x) ts

variable {w : Weights} {h N : ℕ} {f : ℕ → ℤ} {goal B : List Form}

theorem forced (ctx : ∀ e ∈ B, e.val w = 0) {y : Form} (ok : forces B y = true) :
    y.val w = 0 := by
  simp only [forces,Bool.and_eq_true,beq_iff_eq] at ok
  exact (clear_iff ctx y).mp ((const_eq ok.1).trans ok.2)

theorem sound (fit : Fits h N f w) {k : ℕ} {t : Tree}
    (ok : verify h N f goal k B t = true) (ctx : ∀ e ∈ B, e.val w = 0) :
    ∀ e ∈ goal, e.val w = 0 := by
  induction k generalizing B t with
  | zero => simp [verify] at ok
  | succ k ih =>
    cases t with
    | clash =>
      rw [verify,List.any_eq_true] at ok
      obtain ⟨v,hv,q⟩ := ok
      simp only [Bool.and_eq_true,bne_iff_ne] at q
      exact False.elim (q.2 ((const_eq (w := w) q.1).symm.trans (ctx v hv)))
    | divisor p =>
      rw [verify,List.any_eq_true] at ok
      obtain ⟨e,he,bad⟩ := ok
      exact False.elim (impossible_of_divisor bad (ctx e he))
    | hit i j =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact False.elim (fit.avoids i j ok.1.1 ok.1.2 (forced ctx ok.2))
    | done =>
      rw [verify,List.all_eq_true] at ok
      exact fun e he => forced ctx (ok e he)
    | node n x ts =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨hn,hn'⟩,lo⟩,hi⟩,sub⟩ := ok
      obtain ⟨v,hv,eq⟩ := fit.rejects n x hn hn' lo hi
      obtain ⟨t,valid⟩ := pair_sound sub hv
      refine ih valid ?_
      intro u hu
      rcases List.mem_append.mp hu with old|last
      · exact ctx u old
      · rw [List.mem_singleton.mp last]
        exact (clear_iff ctx v).mpr eq

def impossible : List Form := [⟨0,0,0,0,0,1⟩]

theorem excludes {t : Tree} (fit : Fits h N f w)
    (ok : verify h N f impossible 6 [] t = true) : False := by
  have h := sound fit ok (by simp) ⟨0,0,0,0,0,1⟩ (by simp [impossible])
  simp [Form.val] at h

end SignedGreedy.Recovery
