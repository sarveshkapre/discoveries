import Six

namespace SignedGreedy.Six

variable {a : ℕ → ℤ} {n : ℕ} {p q r s t x y X G R Z v : ℤ} {F H : ℤ → Prop}

/-- A complete local state. We need the five most recent terms and
the set of earlier marks which are still ahead of the current term. -/
structure Frame (a : ℕ → ℤ) (n : ℕ) (p q r s t : ℤ) (F : ℤ → Prop) : Prop where
  h0 : a n = p
  h1 : a (n+1) = q
  h2 : a (n+2) = r
  h3 : a (n+3) = s
  h4 : a (n+4) = t
  ahead : ∀ z, t < z → ((∃ i < n, rule.old a i = z) ↔ F z)

def dot (p q r s t y : ℤ) := -15*p + 13*q + 2*r + 16*s - 12*t - 3*y

def Hit (a : ℕ → ℤ) (z : ℤ) := ∃ j, a j = z

theorem between (g : Greedy rule a) {i : ℕ} (hl : a i < v) (hr : v < a (i+1)) :
    ¬ Hit a v := by
  rintro ⟨j,rfl⟩
  rcases Nat.lt_or_ge i j with lt|ge
  · exact (not_lt_of_ge (g.mono.monotone (Nat.succ_le_iff.mpr lt))) hr
  · exact (not_lt_of_ge (g.mono.monotone ge)) hl

theorem Frame.eval (w : Frame a n p q r s t F) (z : ℤ) :
    rule.mark a n z = dot p q r s t z := by
  rw [mark_eq,w.h0,w.h1,w.h2,w.h3,w.h4,dot]

/-- Verify a trial and every rejection leading up to it. -/
theorem Frame.go (w : Frame a n p q r s t F) (g : Greedy rule a)
    (x v : ℤ) (H : ℤ → Prop)
    (advance : t < x) (free : ¬ F x) (value : dot p q r s t x = v)
    (self : v ≠ x) (fresh : t < v ∨ ¬ Hit a v)
    (reject : ∀ y, t < y → y < x → F y ∨ dot p q r s t y = y ∨
      (dot p q r s t y ≤ t ∧ Hit a (dot p q r s t y)))
    (future : ∀ z, x < z → ((F z ∨ z=v) ↔ H z)) :
    Frame a (n+1) q r s t x H := by
  have eq : rule.mark a n x = v := (w.eval x).trans value
  have tx : a (n+4) < x := w.h4.symm ▸ advance
  have ok : rule.Allowed a (n+4) x := by
    change (∀ i, i + 5 ≤ n+4 → rule.old a i ≠ x) ∧
      (5 ≤ n+4+1 → rule.mark a (n+4+1-5) x ≠ x ∧
        ∀ j, j ≤ n+4 → rule.mark a (n+4+1-5) x ≠ a j)
    rw [show n+4+1-5=n by omega,eq]
    refine ⟨fun i hi he => free ((w.ahead _ advance).mp ⟨i,by omega,he⟩),
      fun _ => ⟨self,?_⟩⟩
    intro j hj he
    rcases fresh with h|h
    · have := g.mono.monotone hj
      rw [w.h4] at this
      omega
    · exact h ⟨j,he.symm⟩
  have next : a (n+5) = x := by
    apply le_antisymm (g.least (n+4) x tx ok)
    by_contra! small
    have gt : t < a (n+5) := by rw [← w.h4]; exact g.step _
    have yes := g.ok (n+4)
    have nv := yes.2 (by change 5 ≤ n+4+1; omega)
    change rule.mark a (n+4+1-5) (a (n+5)) ≠ a (n+5) ∧
      ∀ j, j ≤ n+4 → rule.mark a (n+4+1-5) (a (n+5)) ≠ a j at nv
    rw [show n+4+1-5=n by omega,w.eval] at nv
    rcases reject _ gt small with hit|same|⟨lt,j,he⟩
    · obtain ⟨i,hi,hi'⟩ := (w.ahead _ gt).mpr hit
      exact yes.1 i (by change i+5 ≤ n+4; omega) hi'
    · exact nv.1 same
    · exact nv.2 j (g.mono.le_iff_le.mp (by rw [he,w.h4];exact lt)) he.symm
  refine ⟨w.h1,w.h2,w.h3,w.h4,next,?_⟩
  intro z hz
  have last : rule.old a n = v := by
    change rule.mark a n (a (n+5)) = v
    rw [next,eq]
  rw [← future z hz, ← w.ahead z (lt_trans advance hz)]
  constructor
  · rintro ⟨i,hi,hi'⟩
    by_cases h : i=n
    · subst i; exact .inr (hi'.symm.trans last)
    · exact .inl ⟨i,by omega,hi'⟩
  · rintro (⟨i,hi,h⟩|rfl)
    · exact ⟨i,by omega,h⟩
    · exact ⟨n,by omega,last⟩


theorem Frame.small (w : Frame a n p q r s t F) (g : Greedy rule a)
    (x v : ℤ) (H : ℤ → Prop)
    (checks : t < x ∧ ¬ F x ∧ dot p q r s t x = v ∧ v ≠ x)
    (fresh : t < v ∨ ¬ Hit a v)
    (reject : ∀ y, t < y → y < x → F y ∨ dot p q r s t y = y ∨
      dot p q r s t y = p ∨ dot p q r s t y = q ∨ dot p q r s t y = r ∨
      dot p q r s t y = s ∨ dot p q r s t y = t)
    (future : ∀ z, x < z → ((F z ∨ z=v) ↔ H z)) :
    Frame a (n+1) q r s t x H := by
  obtain ⟨ht,hf,hv,hx⟩ := checks
  apply w.go g x v H ht hf hv hx fresh _ future
  intro y lo hi
  have past (i : ℕ) (h : i ≤ n+4) (he : dot p q r s t y = a i) :
      dot p q r s t y ≤ t ∧ Hit a (dot p q r s t y) :=
    ⟨he.le.trans ((g.mono.monotone h).trans w.h4.le),i,he.symm⟩
  rcases reject y lo hi with h|h|h|h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (past n (by omega) (h.trans w.h0.symm)))
  · exact .inr (.inr (past (n+1) (by omega) (h.trans w.h1.symm)))
  · exact .inr (.inr (past (n+2) (by omega) (h.trans w.h2.symm)))
  · exact .inr (.inr (past (n+3) (by omega) (h.trans w.h3.symm)))
  · exact .inr (.inr (past (n+4) le_rfl (h.trans w.h4.symm)))

theorem Frame.hole (w : Frame a n p q r s t F) (g : Greedy rule a)
    (hv : (p<v ∧ v<q) ∨ (q<v ∧ v<r) ∨ (r<v ∧ v<s) ∨ (s<v ∧ v<t)) :
    ¬ Hit a v := by
  rcases hv with h|h|h|h
  · exact between g (i:=n) (by rw [w.h0];exact h.1) (by rw [w.h1];exact h.2)
  · exact between g (i:=n+1) (by rw [w.h1];exact h.1) (by rw [w.h2];exact h.2)
  · exact between g (i:=n+2) (by rw [w.h2];exact h.1) (by rw [w.h3];exact h.2)
  · exact between g (i:=n+3) (by rw [w.h3];exact h.1) (by rw [w.h4];exact h.2)

def Plain (_ : ℤ) : Prop := False

def Start (a : ℕ → ℤ) (n : ℕ) (X G : ℤ) :=
  Frame a n (X-G-4) (X-G-3) (X-G-2) (X-G) X Plain

def Good (X G : ℤ) := 50 ≤ G ∧ G%2 = 0 ∧ G%3 ≠ 0 ∧ X ≤ 16*G-14

def Far (X G z : ℤ) := z = X+2*G-2 ∨ z = X+15*G-13

def Column (a : ℕ → ℤ) (X t : ℤ) := ∀ z, X < z → z ≤ t → (z-X)%3=1 → Hit a z

structure Core (a : ℕ → ℤ) (n : ℕ) (X G R : ℤ) : Prop where
  run : Frame a n (R-9) (R-6) (R-5) (R-3) R (Far X G)
  hole : ¬ Hit a (R-14)
  hole' : ¬ Hit a (R-10)
  col : Column a X R
  phase : (R-X)%6 = 4

end SignedGreedy.Six
