import OrbitWeight

namespace Thirteen
theorem point_of_move {p : Perm13} {u : Point} {b : Block} :
    u ∈ moves p b ↔ p.symm u ∈ b := by
  simp [moves]

theorem admissible_change (p : Perm13) {a : ListOfBlocks} (h : admissible a) :
    admissible (change p a) := by
  constructor
  · intro e he f hf u hu hu' v hv hv' ne
    obtain ⟨x,hx,rfl⟩ := mem_change.mp he
    obtain ⟨y,hy,rfl⟩ := mem_change.mp hf
    exact congrArg (moves p) (h.1 x hx y hy _ (point_of_move.mp hu)
      (point_of_move.mp hu') _ (point_of_move.mp hv) (point_of_move.mp hv')
      (p.symm.injective.ne ne))
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_change.mp he
    simpa only [moves,Finset.card_map] using h.2 x hx

theorem link_change (p : Perm13) {a b : ListOfBlocks} {t : ℕ} (h : Link a b t) :
    Link (change p a) (change p b) t := by
  obtain ⟨ha,hb,sz,e,he,least,eq⟩ := h
  refine ⟨admissible_change p ha,admissible_change p hb,?_,moves p e,
    mem_change.mpr ⟨e,he,rfl⟩,?_,?_⟩
  · rw [change,Finset.card_map,sz]
  · intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_change.mp hf
    simpa only [moves,Finset.card_map] using least x hx
  · rw [eq,change,Finset.map_erase]
    rfl

def switchBoth (p : Perm13) (e : Flag) : Flag := (change p e.1,change p e.2)

def IsSide (s : Flag → ListOfBlocks) :=
  ∀ p e, s (switchBoth p e) = change p (s e)

noncomputable def linksAt (s : Flag → ListOfBlocks) (t : ℕ) (a : ListOfBlocks) :=
  (flags t).filter fun e => s e = a

theorem in_links {s : Flag → ListOfBlocks} {t : ℕ} {a : ListOfBlocks} {e : Flag} :
    e ∈ linksAt s t a ↔ Link e.1 e.2 t ∧ s e = a := by
  rw [linksAt,Finset.mem_filter,in_flags]

attribute [local irreducible] flags linksAt
theorem switch_at {s : Flag → ListOfBlocks} (hs : IsSide s) (p : Perm13)
    {t : ℕ} {a : ListOfBlocks} {e : Flag} (h : e ∈ linksAt s t a) :
    switchBoth p e ∈ linksAt s t (change p a) := by
  obtain ⟨hl,he⟩ := (in_links (s:=s) (t:=t) (a:=a) (e:=e)).mp h
  exact in_links.mpr ⟨link_change p hl, by rw [hs p e,he]⟩

theorem same_count {s : Flag → ListOfBlocks} (hs : IsSide s) (t : ℕ)
    {a b : ListOfBlocks} (h : b ∈ copies a) :
    (linksAt s t b).card = (linksAt s t a).card := by
  obtain ⟨p,rfl⟩ := in_copies.mp h
  symm
  refine Finset.card_bij' (fun e _ => switchBoth p e) (fun e _ => switchBoth p.symm e)
    (fun _ he => switch_at hs p he) ?_ ?_ ?_
  · intro e he
    simpa only [change_back] using switch_at hs p.symm he
  · intro e _
    simp only [switchBoth,change_back]
  · intro e _
    have back (a : ListOfBlocks) : change p (change p.symm a) = a := change_back p.symm a
    simp only [switchBoth,back]

end Thirteen
#print axioms Thirteen.link_change
#print axioms Thirteen.same_count
