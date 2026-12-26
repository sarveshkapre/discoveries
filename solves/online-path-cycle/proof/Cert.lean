import Packed

/-!
# The certificate checker and its soundness theorem

Each share row uses 53 blocks of 32 bits. An edge decoder uses 4 × 14 weights
of 7 bits each. The seven decoders occupy the first 2744 bits of a witness.
Each remaining block holds one 49 × 4 translation matrix, 32 bits per entry.
The implication `check_ok` is independent of how the tables were produced.
-/

open Finset Matrix

namespace Seven

def chunk (x bits i : ℕ) := (x >>> (bits*i)) % (2^bits)
abbrev Data := Addr → ℕ

def row (d : Data) (a : Addr) (i : K) := chunk (d a) 1696 i.val

def code (d : Data) : Code where
  A a := Matrix.of fun i j => (digit (row d a i) j.val : F)
  B a := Matrix.of fun i j => (digit (row d a i) (4+j.val) : F)

def test {ι : Type} [Fintype ι] (w x : ι → ℕ) (t : ℕ) : Bool :=
  let q := ((∑ k, w k * x k) - t)/67
  checkSum w x t q

theorem test_ok {ι : Type} [Fintype ι] (hn : Fintype.card ι ≤ 53)
    (w x : ι → ℕ) (t : ℕ) (hw : ∀ k, w k ≤ 127) (hx : ∀ k, clean (x k) 127 = true)
    (h : test w x t = true) (j : ℕ) (hj : j < 53) :
    (∑ k, (w k : F) * (digit (x k) j : F)) = (digit t j : F) :=
  checkSum_ok hn w x t _ hw hx h j hj

def allFin {n : ℕ} (f : Fin n → Bool) := (List.finRange n).all f

theorem checked {n : ℕ} {f : Fin n → Bool} (h : allFin f = true) (i : Fin n) :
    f i = true := List.all_eq_true.mp h i (List.mem_finRange _)

def number (p : List ℕ) := p.foldl (fun x y => 6*x+y) 0
abbrev Witness := ℕ → ℕ

def weight (z : ℕ) (i : I) : K ⊕ K → ℕ :=
  Sum.elim (fun j => chunk z 7 (14*i.val+j.val))
    (fun j => chunk z 7 (14*i.val+7+j.val))

def recCheck (x y : K → ℕ) (z : ℕ) :=
  allFin (fun i : I => test (weight z i) (Sum.elim x y) (radix^i.val))

def tidy (x : K → ℕ) := allFin fun k => clean (x k) 127

theorem single_sec : ∀ i j : I, digit (radix^i.val) j.val =
    if i = j then 1 else 0 := by decide +kernel

theorem single_pad : ∀ (i : I) (j : J), digit (radix^i.val) (4+j.val) = 0 := by decide +kernel

/-- The decoder recovers the four secret columns and annihilates all pad columns. -/
theorem rec_ok (d : Data) (p : List ℕ) (e : V × V) (z : ℕ)
    (tx : tidy (row d (addr p e.1)) = true) (ty : tidy (row d (addr p e.2)) = true)
    (h : recCheck (row d (addr p e.1)) (row d (addr p e.2)) z = true) :
    Rec (code d) p e := by
  let x := row d (addr p e.1)
  let y := row d (addr p e.2)
  let L : Dec := Matrix.of fun i j => (weight z i (.inl j) : F)
  let R : Dec := Matrix.of fun i j => (weight z i (.inr j) : F)
  have cleanxy (k : K ⊕ K) : clean (Sum.elim x y k) 127 = true := by
    cases k with
    | inl j => exact checked tx j
    | inr j => exact checked ty j
  have bound (i : I) (k : K ⊕ K) : weight z i k ≤ 127 := by
    cases k <;> exact Nat.le_of_lt_succ (Nat.mod_lt _ (show 0 < 2^7 by decide))
  have c (i : I) (j : ℕ) (hj : j < 53) :=
    test_ok (ι := K ⊕ K) (by simp [K]) (weight z i) (Sum.elim x y)
      (radix^i.val) (bound i) cleanxy (checked h i) j hj
  refine ⟨L, R, ?_, ?_⟩
  · ext i j
    have v := c i j.val (by omega)
    rw [Fintype.sum_sum_type, single_sec] at v
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at v
    exact v
  · ext i j
    have v := c i (4+j.val) (by omega)
    rw [Fintype.sum_sum_type, single_pad, Nat.cast_zero] at v
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
    exact v

def qrow (z : ℕ) (i : J) := chunk z 128 i.val

def pcheck (x z : ℕ) := test (fun j : J => digit x (4+j.val)) (qrow z) (x % radix^4)

def privCheck (rs : V → K → ℕ) (g : List V) (z : ℕ) :=
  (allFin fun j : J => clean (qrow z j) 127) &&
  g.all fun v => allFin fun k => pcheck (rs v k) z

theorem low (x : ℕ) (j : I) : digit (x % radix^4) j.val = digit x j.val := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x]
  rw [Nat.mod_mod_of_dvd _ (by rw [← pow_succ]; exact pow_dvd_pow _ (by omega))]

/-- One matrix read from the witness satisfies the shift identity for the entire group. -/
theorem priv_ok (d : Data) (p : List ℕ) (g : List V) (z : ℕ)
    (ht : ∀ v, tidy (row d (addr p v)) = true)
    (h : privCheck (fun v => row d (addr p v)) g z = true) :
    Priv (code d) p g := by
  obtain ⟨cl, m⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Matrix.of fun i j => (digit (qrow z i) j.val : F), ?_⟩
  intro v hv
  ext k j
  let x := row d (addr p v) k
  have a := test_ok (ι := J) (by simp [J]) (fun u => digit x (4+u.val)) (qrow z) (x % radix^4)
    (fun u => small _ (checked (ht v) k) _ (by omega)) (checked cl)
    (checked (List.all_eq_true.mp m v hv) k) j.val (by omega)
  rw [low] at a
  rw [Matrix.mul_apply]
  exact a

def check (d : Data) (w : Witness) (p : List ℕ) :=
  let rows := fun v => row d (addr p v)
  let z := w (number p)
  allFin (fun v => tidy (rows v)) &&
  (edges.all fun e => recCheck (rows e.1) (rows e.2) (chunk z 392 e.1.val)) &&
  (groups.all fun g => privCheck rows g (chunk (z >>> 2744) 6272 (groups.idxOf g)))

/-- Passing the finite check supplies all edge decoders and all joint privacy shifts. -/
theorem check_ok (d : Data) (w : Witness) (p : List ℕ) (h : check d w p = true) :
    Sound (code d) p := by
  unfold check at h
  dsimp only at h
  obtain ⟨hRows, hPrivacy⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hClean, hRecovery⟩ := Bool.and_eq_true_iff.mp hRows
  constructor
  · intro e he
    exact rec_ok d p e _ (checked hClean _) (checked hClean _)
      (List.all_eq_true.mp hRecovery e he)
  · intro g hg
    exact priv_ok d p g _ (checked hClean) (List.all_eq_true.mp hPrivacy g hg)

end Seven
