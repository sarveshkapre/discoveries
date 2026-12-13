import Counting

namespace OMA.Lozenge

open Finset

abbrev PointKey := ℕ ×ₗ (ℕ ×ₗ ℕ)

def pointKey (p : Point) : PointKey := toLex (p.1, toLex p.2)

theorem pointKey_injective : Function.Injective pointKey := by
  intro p q h
  exact Prod.ext (congrArg Prod.fst (toLex.injective h))
    (toLex.injective (congrArg Prod.snd (toLex.injective h)))

def spinPoint (i : Fin 3) (p : Point) : Point :=
  if i.val = 0 then p else if i.val = 1 then rotatePoint p else rotatePoint (rotatePoint p)

@[simp] theorem spinPoint_zero (p : Point) : spinPoint 0 p = p := rfl

theorem spinPoint_add (i j : Fin 3) (p : Point) :
    spinPoint i (spinPoint j p) = spinPoint (i+j) p := by
  fin_cases i <;> fin_cases j <;> rfl

def orbitKey (p : Point) : PointKey :=
  min (pointKey p) (min (pointKey (rotatePoint p)) (pointKey (rotatePoint (rotatePoint p))))

@[simp] theorem orbitKey_rotate (p : Point) : orbitKey (rotatePoint p) = orbitKey p := by
  simp only [orbitKey, rotatePoint_three]
  ac_rfl

@[simp] theorem orbitKey_spin (p : Point) (i : Fin 3) : orbitKey (spinPoint i p) = orbitKey p := by
  fin_cases i <;> simp [spinPoint]

theorem key_in_orbit (p : Point) : ∃ i : Fin 3, orbitKey p = pointKey (spinPoint i p) := by
  unfold orbitKey
  rcases min_choice (pointKey p) (min (pointKey (rotatePoint p)) (pointKey (rotatePoint (rotatePoint p)))) with h | h
  · exact ⟨0, h⟩
  rcases min_choice (pointKey (rotatePoint p)) (pointKey (rotatePoint (rotatePoint p))) with h' | h'
  · exact ⟨1, h.trans h'⟩
  · exact ⟨2, h.trans h'⟩

theorem orbitKey_eq (p q : Point) : orbitKey p = orbitKey q ↔ ∃ i : Fin 3, p = spinPoint i q := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := key_in_orbit p
    obtain ⟨j, hj⟩ := key_in_orbit q
    have hh := pointKey_injective (hi.symm.trans (h.trans hj))
    have he := congrArg (spinPoint (-i)) hh
    rw [spinPoint_add, spinPoint_add, neg_add_cancel, spinPoint_zero] at he
    exact ⟨-i+j, he⟩
  · rintro ⟨i,rfl⟩
    exact orbitKey_spin q i

abbrev Scored (n : ℕ) := Anchor n × PointKey × PointKey

def score (n : ℕ) : Anchor n ↪ Scored n where
  toFun a := (a, orbitKey (down (atDirection a 0)), orbitKey (up (atDirection a 0)))
  inj' := by intro a b h; exact congrArg Prod.fst h

def scoreCompatible {n : ℕ} (a b : Scored n) : Prop := a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2

instance {n : ℕ} (a b : Scored n) : Decidable (scoreCompatible a b) := by
  unfold scoreCompatible
  infer_instance

theorem scoreCompatible_swap {n : ℕ} : Symmetric (@scoreCompatible n) := by
  intro a b h
  exact ⟨h.1.symm, h.2.symm⟩

theorem compatible_key {n : ℕ} (a b : Anchor n) :
    scoreCompatible (score n a) (score n b) ↔ orbitCompatible a b := by
  have hd (e : Fin 3) : down (atDirection b e) = spinPoint e (down (atDirection b 0)) := by
    fin_cases e <;> rfl
  have hu (e : Fin 3) : up (atDirection b e) = spinPoint e (up (atDirection b 0)) := by
    fin_cases e <;> rfl
  unfold scoreCompatible orbitCompatible
  change (orbitKey (down (atDirection a 0)) ≠ orbitKey (down (atDirection b 0)) ∧
    orbitKey (up (atDirection a 0)) ≠ orbitKey (up (atDirection b 0))) ↔ _
  constructor
  · intro h e
    exact ⟨fun he => h.1 ((orbitKey_eq _ _).mpr ⟨e, he.trans (hd e)⟩),
      fun he => h.2 ((orbitKey_eq _ _).mpr ⟨e, he.trans (hu e)⟩)⟩
  · intro h
    constructor
    · intro he
      obtain ⟨e, he⟩ := (orbitKey_eq _ _).mp he
      exact (h e).1 (he.trans (hd e).symm)
    · intro he
      obtain ⟨e, he⟩ := (orbitKey_eq _ _).mp he
      exact (h e).2 (he.trans (hu e).symm)

open Counting in
theorem goodSubsets_map_card {α β : Type*} [LinearOrder α] [LinearOrder β]
    {C : α → α → Prop} {D : β → β → Prop} [DecidableRel C] [DecidableRel D]
    (f : α ↪ β) (hf : ∀ a b, D (f a) (f b) ↔ C a b) (s : Finset α) (r : ℕ) :
    (goodSubsets D (s.map f) r).card = (goodSubsets C s r).card := by
  classical
  symm
  apply card_bij (fun t _ => t.map f)
  · intro t ht
    obtain ⟨hs,hc,hp⟩ := mem_goodSubsets.mp ht
    refine mem_goodSubsets.mpr ⟨map_subset_map.mpr hs, by simpa only [card_map] using hc, ?_⟩
    intro a ha b hb hab
    obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_map.mp hb
    exact (hf _ _).mpr (hp a' ha' b' hb' (fun he => hab (congrArg f he)))
  · intro t _ u _ h
    exact (map_injective f) h
  · intro u hu
    obtain ⟨hs,hc,hp⟩ := mem_goodSubsets.mp hu
    let t := u.preimage f f.injective.injOn
    have htu : t.map f = u := by
      ext x
      constructor
      · rintro hx
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        exact mem_preimage.mp ha
      · intro hx
        obtain ⟨a, _, rfl⟩ := mem_map.mp (hs hx)
        exact mem_map.mpr ⟨a, mem_preimage.mpr hx, rfl⟩
    refine ⟨t, mem_goodSubsets.mpr ⟨map_subset_map.mp (htu ▸ hs), ?_, ?_⟩, htu⟩
    · rwa [← card_map f, htu]
    · intro a ha b hb hab
      exact (hf _ _).mp (hp (f a) (mem_preimage.mp ha) (f b) (mem_preimage.mp hb)
        (fun he => hab (f.injective he)))

end OMA.Lozenge
