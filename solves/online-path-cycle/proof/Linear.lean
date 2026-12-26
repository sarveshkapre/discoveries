import Online

/-!
# From matrix identities to perfect secret sharing

A decoder for each edge establishes recovery. A single shift matrix for each maximal
independent set preserves its entire joint view. Translation is a bijection of the
uniform pad space. The final lemmas charge at most seven symbols for four secret symbols.
-/

open CsirmazAudit Finset Matrix

namespace Seven
abbrev F := ZMod 67
abbrev I := Fin 4
abbrev J := Fin 49
abbrev K := Fin 7
abbrev Sec := I → F
abbrev Pad := J → F
abbrev Share := K → F
abbrev AType := Matrix K I F
abbrev BType := Matrix K J F
abbrev Dec := Matrix I K F
abbrev Shift := Matrix J I F

/-- One pair of matrices per visible history, acting on the secret and on the pads. -/
structure Code where
  A : Addr → AType
  B : Addr → BType

def edges : List (V × V) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]

def groups : List (List V) := [[0, 2, 4], [0, 2, 5], [0, 3, 5], [1, 3, 5], [1, 3, 6], [1, 4, 6], [2, 4, 6]]

theorem edge_cover (T : Finset V) (h : auth T) :
    ∃ e ∈ edges, e.1 ∈ T ∧ e.2 ∈ T := by
  rcases h with h | h | h | h | h | h | h
  · exact ⟨(0, 1), by decide, h⟩
  · exact ⟨(1, 2), by decide, h⟩
  · exact ⟨(2, 3), by decide, h⟩
  · exact ⟨(3, 4), by decide, h⟩
  · exact ⟨(4, 5), by decide, h⟩
  · exact ⟨(5, 6), by decide, h⟩
  · exact ⟨(6, 0), by decide, h⟩

theorem group_cover (T : Finset V) (h : ¬auth T) :
    ∃ g ∈ groups, ∀ i ∈ T, i ∈ g := by
  -- Check the 128 subsets once. This also certifies that the list of triples is complete.
  have cover : ∀ S ∈ (Finset.univ : Finset V).powerset,
      ¬auth S → ∃ g ∈ groups, ∀ i ∈ S, i ∈ g := by decide +kernel
  exact cover T (mem_powerset.mpr (subset_univ T)) h

/-- The two halves of a decoder recover the secret and cancel the randomness. -/
def Rec (C : Code) (p : List ℕ) (e : V × V) : Prop :=
  ∃ L R : Dec,
    L * C.A (addr p e.1) + R * C.A (addr p e.2) = 1 ∧
    L * C.B (addr p e.1) + R * C.B (addr p e.2) = 0

/-- A common shift must work for every member of the group at once. -/
def Priv (C : Code) (p : List ℕ) (g : List V) : Prop :=
  ∃ Q : Shift, ∀ v ∈ g, C.B (addr p v) * Q = C.A (addr p v)

def Sound (C : Code) (p : List ℕ) :=
  (∀ e ∈ edges, Rec C p e) ∧ (∀ g ∈ groups, Priv C p g)

noncomputable section

def enc (C : Code) (a : Addr) (s : Sec) (r : Pad) : Share :=
  (C.A a).mulVec s + (C.B a).mulVec r

theorem decode (C : Code) (a b : Addr) (L R : Dec)
    (h : L * C.A a + R * C.A b = 1) (k : L * C.B a + R * C.B b = 0)
    (s : Sec) (r : Pad) : L.mulVec (enc C a s r) + R.mulVec (enc C b s r) = s := by
  simp only [enc, mulVec_add, mulVec_mulVec]
  rw [add_add_add_comm, ← add_mulVec, ← add_mulVec, h, k, one_mulVec, zero_mulVec, add_zero]

theorem translate (C : Code) (a : Addr) (Q : Shift)
    (h : C.B a * Q = C.A a) (s t : Sec) (r : Pad) :
    enc C a s r = enc C a t (r + Q.mulVec (s - t)) := by
  simp only [enc, mulVec_add, mulVec_mulVec, h, mulVec_sub]
  abel

abbrev ns := Fintype.card Sec

theorem cnt : ns = 67^4 := by simp [ns, Sec, I, F, ZMod.card]

theorem pos : 0 < ns := by rw [cnt]; norm_num

def eqv : Sec ≃ Fin ns := Fintype.equivFin Sec
abbrev Words := Addr → Share

def dealers (C : Code) (s : Fin ns) : Dealer Words where
  Seed := Pad
  finiteSeed := inferInstance
  weight _ := 1 / (Fintype.card Pad : ℝ)
  row r a := enc C a (eqv.symm s) r
  nonneg _ := by positivity
  normalized := by
    have ne : (Fintype.card Pad : ℝ) ≠ 0 := by positivity
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp

def policy (C : Code) : Policy where
  Outcome := Σ s, (dealers C s).Seed
  finiteOutcome := inferInstance
  k := ns
  law := Dealer.joint (dealers C) pos
  secret := Sigma.fst
  Alphabet _ := Share
  finiteAlphabet _ := inferInstanceAs (Fintype Share)
  decidableAlphabet _ := inferInstanceAs (DecidableEq Share)
  share a x := (dealers C x.1).row x.2 a

-- Reducing dependent seed and alphabet projections requires more recursion here.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- Lift the edge decoders and triple translations to every coalition. -/
theorem perfect (C : Code) (p : List ℕ) (h : Sound C p) :
    (run (policy C) p).perfect auth := by
  refine ⟨show 2 ≤ ns by rw [cnt]; norm_num, ?_, ?_⟩
  · intro T yes
    obtain ⟨e, he, ha, hb⟩ := edge_cover T yes
    obtain ⟨L, R, hSecret, hPads⟩ := h.1 e he
    refine ⟨fun z => eqv (L.mulVec (z ⟨e.1, ha⟩) + R.mulVec (z ⟨e.2, hb⟩)), ?_⟩
    intro w _
    have hDecode := decode C _ _ L R hSecret hPads (eqv.symm w.1) w.2
    exact (congrArg eqv hDecode).trans (eqv.apply_symm_apply _)
  · intro T no s v
    obtain ⟨g, hg, inc⟩ := group_cover T no
    obtain ⟨Q, hQ⟩ := h.2 g hg
    let f : Words → (T → Share) := fun z i => z (addr p i.val)
    refine Dealer.independence (dealers C) pos f ?_ s v
    -- Match pad vectors by translation to compare the two conditional laws.
    intro u w z
    unfold Dealer.mass
    refine Fintype.sum_equiv (Equiv.addRight (Q.mulVec (eqv.symm u - eqv.symm w))) _ _ ?_
    intro r
    have same : f ((dealers C u).row r) =
        f ((dealers C w).row (r + Q.mulVec (eqv.symm u - eqv.symm w))) := by
      funext i
      exact translate C _ Q (hQ i.val (inc i.val i.property)) _ _ _
    rw [same]
    rfl

-- Unfold the joint law of the dependent dealer family.
set_option maxRecDepth 4000 in
/-- The uniform secret has four field coordinates. -/
theorem policy_entropy (C : Code) :
    (policy C).secretEntropy = 4 * Real.log 67 := by
  have h : (policy C).secretEntropy = Real.log ns := Dealer.joint_secret_entropy (dealers C) pos
  rw [h, cnt, Nat.cast_pow, Real.log_pow]
  norm_num

theorem policy_positive (C : Code) : 0 < (policy C).secretEntropy := by
  rw [policy_entropy]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- A share need not be uniform. Its alphabet alone bounds its entropy. -/
theorem policy_share_bound (C : Code) (p : List ℕ) (i : V) :
    (run (policy C) p).shareEntropy i ≤ 7 / 4 * (policy C).secretEntropy := by
  have h := Dealer.joint_share_entropy (dealers C) pos (fun z => z (addr p i))
  have hcard : Fintype.card Share = 67 ^ 7 := by simp [Share, K, F, ZMod.card]
  rw [hcard, Nat.cast_pow, Real.log_pow] at h
  rw [policy_entropy]
  calc
    _ ≤ _ := h
    _ = _ := by norm_num; ring

theorem upper (C : Code) (h : ∀ p, valid p → Sound C p) : feasible (7 / 4) :=
  ⟨policy C, policy_positive C, fun p hp => ⟨perfect C p (h p hp), policy_share_bound C p⟩⟩

end

end Seven
