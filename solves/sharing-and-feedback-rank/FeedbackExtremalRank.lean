import FieldRankThreshold

namespace OrientationRectangles.Deletion.Expansion

variable {I : Type*}

def canonical (D : Diagram I) (p : I → Arms) :=
  ∀ i, ¬ Seen D Set.univ D.outputs p i → p i = .left

/-- Fix the unused arm choices to left. Every visible mask then has one
    representative, independently of the order in which the wires are read. -/
theorem rank_counts_canonical [Fintype I] [DecidableEq I]
    (D : Diagram I) (K : Type*) [Field K] :
    (zeroMatrix D K).rank = Nat.card {p : I → Arms // canonical D p} := by
  classical
  let vis := visible D Set.univ D.outputs
  let key (p : I → Arms) : MaskKeys D :=
    ⟨(vis p).toFinset, ⟨p,(Set.coe_toFinset _).symm⟩⟩
  let f (p : {p : I → Arms // canonical D p}) := key p.val
  have inject : Function.Injective f := by
    intro p q eq
    have same : vis p.val = vis q.val := by
      have h := congrArg (fun x : MaskKeys D => (x.val : Set (I × Bool))) eq
      simpa [f,key] using h
    have agree := (visible_eq_iff D Set.univ D.outputs p.val q.val).1 same
    apply Subtype.ext
    funext i
    by_cases yes : Seen D Set.univ D.outputs p.val i
    · exact agree i yes
    · have no := (seen_congr D Set.univ D.outputs agree i).not.mp yes
      exact (p.property i yes).trans (q.property i no).symm
  have onto : Function.Surjective f := by
    rintro ⟨s,p,hp⟩
    let q := fun i => if Seen D Set.univ D.outputs p i then p i else .left
    have agree : ∀ i, Seen D Set.univ D.outputs p i → p i = q i := by
      intro i hi
      simp [q,hi]
    have normal : canonical D q := by
      intro i no
      have bad := (seen_congr D Set.univ D.outputs agree i).not.mpr no
      simp [q,bad]
    refine ⟨⟨q,normal⟩, Subtype.ext ?_⟩
    apply Finset.coe_injective
    simpa [f,key,vis] using (((visible_eq_iff D Set.univ D.outputs _ _).2 agree).symm.trans hp)
  exact (exact_ternary_rank D K).trans (Nat.card_congr (Equiv.ofBijective f ⟨inject,onto⟩)).symm

namespace TwoWires

abbrev Gate (T : Type*) := Sum Bool T

/-- The two core gates each read the other on their right arm. Each terminal
    reads the first core on its left and the second core on its right. -/
def diagram (T : Type*) : Diagram (Gate T) where
  outputs := {i | ∃ t, i = Sum.inr t}
  reads
    | .inl g, b, .inl h => b = true ∧ h = !g
    | .inr _, b, .inl h => h = b
    | _, _, .inr _ => False

variable {T : Type*}

abbrev reached (p : Gate T → Arms) (i : Gate T) :=
  Seen (diagram T) Set.univ (diagram T).outputs p i

theorem terminal (p : Gate T → Arms) (t : T) : reached p (.inr t) :=
  .root (Set.mem_univ _) ⟨t,rfl⟩

theorem reach_direct (p : Gate T → Arms) (t : T) (b : Bool)
    (h : marked (p (.inr t)) b) : reached p (.inl b) :=
  .read (terminal p t) (Set.mem_univ _) ⟨b,h,rfl⟩

theorem reach_core (p : Gate T → Arms) (b : Bool) (h : reached p (.inl b))
    (next : marked (p (.inl b)) true) : reached p (.inl (!b)) :=
  .read h (Set.mem_univ _) ⟨true,next,rfl,rfl⟩

theorem only_opposite [Nonempty T] (p : Gate T → Arms) (b : Bool)
    (none : ¬ reached p (.inl b)) :
    (∀ t, p (.inr t) = single (!b)) ∧ p (.inl (!b)) = .left := by
  have no t : ¬ marked (p (.inr t)) b := fun h => none (reach_direct p t b h)
  have opts t : p (.inr t) = single (!b) := by
    specialize no t
    cases b <;> cases h : p (.inr t) <;> simp_all [marked,single]
  have seen : reached p (.inl (!b)) := by
    let t : T := Classical.choice ‹Nonempty T›
    apply reach_direct p t
    rw [opts]
    cases b <;> simp [single,marked]
  have fixed : ¬ marked (p (.inl (!b))) true := by
    intro h
    exact none (by simpa using reach_core p (!b) seen h)
  refine ⟨opts,?_⟩
  cases h : p (.inl (!b)) <;> simp_all [marked]

theorem unseen (p : Gate T → Arms) (b : Bool)
    (uniform : ∀ t, p (.inr t) = single (!b)) (avoid : p (.inl (!b)) = .left) :
    ¬ reached p (.inl b) := by
  have excludes (i : Gate T) (si : reached p i) : i ≠ .inl b := by
    induction si with
    | root _ ho =>
      obtain ⟨t,rfl⟩ := ho
      simp
    | @read i j si _ link ih =>
      rintro rfl
      obtain ⟨a,ha,edge⟩ := link
      cases i with
      | inl v =>
        change a = true ∧ b = !v at edge
        obtain ⟨rfl,hb⟩ := edge
        have he : v = !b := by simp [hb]
        simp [he,avoid,marked] at ha
      | inr t =>
        change b = a at edge
        subst a
        rw [uniform] at ha
        cases b <;> simp [single,marked] at ha
  exact fun h => excludes _ h rfl

def exceptional (b z : Bool) : Gate T → Arms
  | .inr _ => single (!b)
  | .inl v => if v = b then (if z then .both else .right) else .left

theorem exceptional_bad (b z : Bool) : ¬ canonical (diagram T) (exceptional b z) := by
  have notseen := unseen (T:=T) (exceptional b z) b (fun _ => rfl)
    (by cases b <;> rfl)
  intro h
  have e := h _ notseen
  cases z <;> simp [exceptional] at e

theorem all_bad [Nonempty T] (p : Gate T → Arms) :
    ¬ canonical (diagram T) p ↔ ∃ b z, p = exceptional b z := by
  classical
  constructor
  · intro h
    simp only [canonical,not_forall] at h
    obtain ⟨i,inview,changed⟩ := h
    cases i with
    | inr t => exact (inview (terminal p t)).elim
    | inl b =>
      obtain ⟨uniform,avoid⟩ := only_opposite p b inview
      have nz : ∃ z : Bool, p (.inl b) = (if z then .both else .right) := by
        cases ht : p (.inl b) with
        | left => exact (changed ht).elim
        | right => exact ⟨false,rfl⟩
        | both => exact ⟨true,rfl⟩
      obtain ⟨z,hz⟩ := nz
      refine ⟨b,z,funext ?_⟩
      rintro (v|t)
      · by_cases e : v = b
        · simpa [exceptional,e] using hz
        · have opp : v = !b := by cases v <;> cases b <;> simp_all
          simpa [exceptional,e,←opp] using avoid
      · exact uniform t
  · rintro ⟨b,z,rfl⟩
    exact exceptional_bad b z

noncomputable def badEquiv [Nonempty T] :
    (Bool × Bool) ≃ {p : Gate T → Arms // ¬ canonical (diagram T) p} := by
  let f : Bool × Bool → {p : Gate T → Arms // ¬ canonical (diagram T) p} :=
    fun x => ⟨exceptional x.1 x.2,exceptional_bad x.1 x.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b,z⟩ ⟨c,w⟩ h
    have hh : exceptional (T:=T) b z = exceptional c w := congrArg Subtype.val h
    let t : T := Classical.choice ‹Nonempty T›
    have same := congrFun hh (.inr t)
    have choice := congrFun hh (.inl b)
    cases b <;> cases c <;> cases z <;> cases w <;> simp_all [exceptional,single]
  · rintro ⟨p,h⟩
    obtain ⟨b,z,hp⟩ := (all_bad p).1 h
    exact ⟨(b,z),Subtype.ext hp.symm⟩

/-- For any positive number of output gates, exactly four assignments are
    lost on passing from raw ternary choices to distinct visible masks. -/
theorem exact_rank (T : Type*) [Nonempty T] [Fintype T] [DecidableEq T]
    (K : Type*) [Field K] :
    (zeroMatrix (diagram T) K).rank + 4 = 3^(Fintype.card T+2) := by
  classical
  rw [rank_counts_canonical]
  have bad := Nat.card_congr (badEquiv (T:=T))
  have h := Fintype.card_subtype_compl (canonical (diagram T))
  have total : Fintype.card (Gate T → Arms) = 3^(Fintype.card T+2) := by
    simp [Gate,arms_card,Nat.add_comm]
  have bound := Fintype.card_subtype_le (canonical (diagram T))
  simp only [Nat.card_eq_fintype_card] at bad ⊢
  simp only [Fintype.card_prod,Fintype.card_bool] at bad
  rw [total] at h bound
  omega

#print axioms exact_rank

end TwoWires
end OrientationRectangles.Deletion.Expansion
