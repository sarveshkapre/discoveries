import Sharing.Graph.MaskedPoints

/-! # A finite graph policy

The public report determines which labels are to be read. The alphabet
contains exactly their field values. The secret and the full table of pads
are uniform and independent. No uncharged private metadata is needed.
-/
namespace Frontier
open Arrival Network Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j q : ℕ} [Fact q.Prime]

abbrev Message (q h : ℕ) (a : ℕ × Graph) := plan h a → ZMod q

def send (a : ℕ × Graph) (s : Key q h) (r : Pads q) : Message q h a :=
  fun t ↦ value s r t.val

theorem obs_iff (lt : i < k) (s s' : Key q h) (r r' : Pads q) :
    send (report E i) s r = send (report E i) s' r' ↔
      ∀ t ∈ play E h k i, value s r t = value s' r' t := by
  rw [←issued lt]
  exact ⟨fun e t ht ↦ congrFun e ⟨t,ht⟩,fun f ↦ funext (fun t ↦ f t.val t.property)⟩

def dealer (q h : ℕ) [Fact q.Prime] (s : Fin (Fintype.card (Key q h))) :
    Dealer ((a : ℕ × Graph) → Message q h a) where
  Seed := Pads q
  finiteSeed := inferInstance
  weight _ := 1 / (Fintype.card (Pads q) : ℝ)
  row r a := send a ((Fintype.equivFin (Key q h)).symm s) r
  nonneg _ := by positivity
  normalized := by
    have ne : (Fintype.card (Pads q) : ℝ) ≠ 0 := by positivity
    rw [sum_const,card_univ,nsmul_eq_mul]
    field_simp

def policy (q h : ℕ) [Fact q.Prime] : Policy where
  Outcome := Σ s, (dealer q h s).Seed
  finiteOutcome := inferInstance
  k := Fintype.card (Key q h)
  law := Dealer.joint (dealer q h) Fintype.card_pos
  secret := Sigma.fst
  Alphabet a := Message q h a
  finiteAlphabet a := inferInstanceAs (Fintype (Message q h a))
  decidableAlphabet a := inferInstanceAs (DecidableEq (Message q h a))
  share a x := (dealer q h x.1).row x.2 a

theorem key_entropy (q h : ℕ) [Fact q.Prime] :
    (policy q h).secretEntropy = (2*h:ℝ) * Real.log q := by
  have e : (policy q h).secretEntropy = Real.log (Fintype.card (Key q h)) :=
    Dealer.joint_secret_entropy (dealer q h) Fintype.card_pos
  rw [e]
  simp only [Key,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,
    Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]

theorem load_entropy (q h : ℕ) [Fact q.Prime] (lt : i < k) :
    (run (policy q h) E).shareEntropy i ≤ (#(play E h k i):ℝ) * Real.log q := by
  have e : (run (policy q h) E).shareEntropy i ≤ Real.log (Fintype.card (Message q h (report E i))) :=
    Dealer.joint_share_entropy (dealer q h) Fintype.card_pos (fun z ↦ z (report E i))
  simpa only [Message,Fintype.card_fun,Fintype.card_coe,ZMod.card,Nat.cast_pow,
    Real.log_pow,issued lt] using e

omit [Fact q.Prime] in
theorem ordered (g : Frame E (h+3) 2 (h+3)) {S : Team} (yes : wins E S) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ E i j := by
  obtain ⟨i,hi,j,hj,e⟩ := yes
  rcases lt_trichotomy i j with r|rfl|r
  · exact ⟨i,hi,j,hj,r,e⟩
  · exact (g.loop i e).elim
  · exact ⟨j,hj,i,hi,r,g.symm i j e⟩

theorem perfect (g : Frame E (h+3) 2 (h+3)) (hh : 2 ≤ h) (big : 3 ≤ q)
    (bound : (h+3) * width h ≤ q) : correct (run (policy q h) E) E (h+3) := by
  have z := (strategy g hh (le_refl _)).1
  intro S sub
  constructor
  · intro yes
    obtain ⟨i,hi,j,hj,ij,e⟩ := ordered g yes
    let D := run (policy q h) E
    let view := D.observe S
    have unique (x y : D.Outcome) (f : view x = view y) : D.secret x = D.secret y := by
      apply (Fintype.equivFin (Key q h)).symm.injective
      refine recover z (by omega) big bound ij (mem_range.mp (sub hj)) e (r:=x.2) (r':=y.2) ?_ ?_
      · exact (obs_iff (E:=E) (mem_range.mp (sub hi)) _ _ _ _).mp (congrFun f ⟨i,hi⟩)
      · exact (obs_iff (E:=E) (mem_range.mp (sub hj)) _ _ _ _).mp (congrFun f ⟨j,hj⟩)
    let zero : Fin D.k := ⟨0,Fintype.card_pos (α:=Key q h)⟩
    refine ⟨fun y ↦ if a : ∃ x, view x = y then D.secret a.choose else zero, ?_⟩
    intro x _
    have m : ∃ y, view y = view x := ⟨x,rfl⟩
    change (if a : ∃ y, view y = view x then D.secret a.choose else zero) = D.secret x
    rw [dif_pos m]
    exact unique _ _ m.choose_spec
  · intro no s y0
    let f : ((a : ℕ × Graph) → Message q h a) → ((i : S) → (run (policy q h) E).Alphabet i.val) :=
      fun x i ↦ x (report E i.val)
    refine @Dealer.independence _ _ (dealer q h)
        ((i : S) → (run (policy q h) E).Alphabet i.val) inferInstance Fintype.card_pos f ?_ s y0
    intro u w y
    obtain ⟨d,ht⟩ := hide z bound sub no ((Fintype.equivFin (Key q h)).symm u)
      ((Fintype.equivFin (Key q h)).symm w)
    unfold Dealer.mass
    refine Fintype.sum_equiv (Equiv.addRight d) _ _ ?_
    intro r
    have eq : f ((dealer q h u).row r) = f ((dealer q h w).row (r+d)) := by
      funext i
      exact (obs_iff (E:=E) (mem_range.mp (sub i.property)) _ _ _ _).mpr (ht r _ i.property)
    rw [eq]
    rfl

end
end Frontier
