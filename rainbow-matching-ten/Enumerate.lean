module

public import Permute

@[expose] public section

namespace RainbowTen

instance incidentDecidable (e : Edge) (v : Vertex) : Decidable (incident e v) :=
  inferInstanceAs (Decidable (v = e.1 ∨ v = e.2))

def perfectOn (vs : Finset Vertex) (s : Finset Edge) : Prop :=
  s ⊆ validEdges ∧ (∀ ⦃e⦄, e ∈ s → e.1 ∈ vs ∧ e.2 ∈ vs) ∧
    ∀ v ∈ vs, ∃! e, e ∈ s ∧ incident e v

def generate : ℕ → List Vertex → List (List Edge)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _ + 1, [] => [[]]
  | n + 1, a :: vs =>
    vs.flatMap fun b => (generate n (vs.erase b)).map ((orderedEdge a b) :: ·)

def allMatchingsRaw : List (List Edge) := generate 10 (List.finRange 10)

def matchingsChecked (es : List Edge) : Bool :=
  es.all (fun e => decide (e.1 < e.2)) &&
  (List.finRange 10).all (fun v => (es.countP (fun e => decide (incident e v))) == 1)

private theorem other_vertex {vs : Finset Vertex} {s : Finset Edge}
    (hs : perfectOn vs s) {a : Vertex} {e : Edge}
    (he : e ∈ s) (ha : incident e a) :
    ∃ b ∈ vs.erase a, e = orderedEdge a b := by
  have hv := hs.2.1 he
  have hl := mem_validEdges.mp (hs.1 he)
  rcases ha with ha | ha
  · subst a
    exact ⟨e.2, Finset.mem_erase.mpr ⟨(ne_of_lt hl).symm, hv.2⟩, by
      simp [orderedEdge, hl]⟩
  · subst a
    exact ⟨e.1, Finset.mem_erase.mpr ⟨ne_of_lt hl, hv.1⟩, by
      simp [orderedEdge, asymm hl]⟩

private theorem erase_pair_perfect {vs : Finset Vertex} {s : Finset Edge}
    (hs : perfectOn vs s) {a b : Vertex}
    (ha : a ∈ vs) (hb : b ∈ vs.erase a) (he : orderedEdge a b ∈ s) :
    perfectOn ((vs.erase a).erase b) (s.erase (orderedEdge a b)) := by
  let e := orderedEdge a b
  have heA : incident e a := (orderedEdge_incident a b a).2 (Or.inl rfl)
  have heB : incident e b := (orderedEdge_incident a b b).2 (Or.inr rfl)
  have unique (v : Vertex) (hv : v ∈ vs) (hev : incident e v)
      (d : Edge) (hd : d ∈ s) (hdv : incident d v) : d = e := by
    obtain ⟨f, _, hf⟩ := hs.2.2 v hv
    exact (hf d ⟨hd,hdv⟩).trans (hf e ⟨he,hev⟩).symm
  refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hs.1, ?_, ?_⟩
  · intro d hd
    obtain ⟨hne, hdmem⟩ := Finset.mem_erase.mp hd
    have source := hs.2.1 hdmem
    have vertices (v : Vertex) (hv : incident d v) (hmem : v ∈ vs) :
        v ∈ (vs.erase a).erase b := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem⟩⟩
      · intro hvb
        exact hne (unique b (Finset.mem_of_mem_erase hb) heB d hdmem
          (by simpa only [hvb] using hv))
      · intro hva
        exact hne (unique a ha heA d hdmem (by simpa only [hva] using hv))
    exact ⟨vertices d.1 (Or.inl rfl) source.1, vertices d.2 (Or.inr rfl) source.2⟩
  · intro v hv
    obtain ⟨hvb, hvr⟩ := Finset.mem_erase.mp hv
    obtain ⟨hva, hvm⟩ := Finset.mem_erase.mp hvr
    obtain ⟨d, hd, huniq⟩ := hs.2.2 v hvm
    have hde : d ≠ e := by
      intro hd'
      have hine : incident e v := hd' ▸ hd.2
      obtain h | h := (orderedEdge_incident a b v).1 hine
      · exact hva h
      · exact hvb h
    exact ⟨d, ⟨Finset.mem_erase.mpr ⟨hde, hd.1⟩, hd.2⟩,
      fun f hf => huniq f ⟨Finset.mem_of_mem_erase hf.1, hf.2⟩⟩

theorem generate_complete (n : ℕ) {vs : List Vertex} (hv : vs.Nodup)
    (size : vs.toFinset.card ≤ n) {s : Finset Edge} (h : perfectOn vs.toFinset s) :
    ∃ l ∈ generate n vs, l.toFinset = s := by
  induction n generalizing vs s with
  | zero =>
    cases vs with
    | nil =>
      have emptyS : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro e he
        simpa using (h.2.1 he).1
      exact ⟨[], by simp [generate], by simp [emptyS]⟩
    | cons a as =>
      have hne : (a :: as).toFinset.Nonempty := ⟨a, by simp⟩
      have hp := Finset.card_pos.mpr hne
      omega
  | succ n ih =>
    cases vs with
    | nil =>
      have emptyS : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro e he
        simpa using (h.2.1 he).1
      exact ⟨[], by simp [generate], by simp [emptyS]⟩
    | cons a as =>
      have ha : a ∈ (a :: as).toFinset := by simp
      have eraseA : (a :: as).toFinset.erase a = as.toFinset := by
        ext v
        have hnodup := (List.nodup_cons.mp hv).1
        simp only [List.toFinset_cons, Finset.mem_erase, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun h => h.2.resolve_left h.1, fun h =>
          ⟨fun eq => hnodup (eq ▸ h), Or.inr h⟩⟩
      obtain ⟨e, he, _⟩ := h.2.2 a ha
      obtain ⟨b, hb, rfl⟩ := other_vertex h he.1 he.2
      have hb' : b ∈ as := List.mem_toFinset.mp (eraseA ▸ hb)
      have eraseB : (as.erase b).toFinset = as.toFinset.erase b := by
        ext v
        simp only [List.mem_toFinset, Finset.mem_erase]
        exact (List.nodup_cons.mp hv).2.mem_erase_iff
      have hremain := erase_pair_perfect h ha hb he.1
      rw [eraseA, ←eraseB] at hremain
      have hsize : (as.erase b).toFinset.card ≤ n := by
        rw [eraseB, ←eraseA, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
        omega
      obtain ⟨l, hl, heq⟩ := ih ((List.nodup_cons.mp hv).2.erase _) hsize hremain
      refine ⟨orderedEdge a b :: l, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨b, hb', List.mem_map.mpr ⟨l,hl,rfl⟩⟩
      · simp [heq, Finset.insert_erase he.1]

theorem matchingsChecked_sound {l : List Edge} (h : matchingsChecked l = true) :
    Perfect l.toFinset := by
  simp only [matchingsChecked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_finRange, true_implies, beq_iff_eq, List.countP_eq_length_filter] at h
  refine ⟨fun e he => mem_validEdges.mpr (h.1 e (List.mem_toFinset.mp he)), ?_⟩
  intro v
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (h.2 v)
  have hmem : e ∈ l.filter (fun e => decide (incident e v)) := by rw [he]; simp
  simp only [List.mem_filter, decide_eq_true_eq] at hmem
  refine ⟨e, ⟨List.mem_toFinset.mpr hmem.1,hmem.2⟩, ?_⟩
  intro f hf
  have hm : f ∈ l.filter (fun e => decide (incident e v)) :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hf.1, decide_eq_true hf.2⟩
  simpa [he] using hm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allMatchingsRaw_checked : allMatchingsRaw.all matchingsChecked = true := by decide

def allMatchings : List (Finset Edge) := allMatchingsRaw.map List.toFinset

theorem mem_allMatchings {s : Finset Edge} : s ∈ allMatchings ↔ Perfect s := by
  rw [allMatchings, List.mem_map]
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact matchingsChecked_sound (List.all_eq_true.mp allMatchingsRaw_checked l hl)
  · intro h
    apply generate_complete 10 (List.nodup_finRange 10)
    · simp
    · refine ⟨h.1, ?_, ?_⟩
      · intro e _
        simp
      · intro v _
        exact h.2 v

#print axioms mem_allMatchings

end RainbowTen
