import Geometry

namespace OMA.Lozenge

def atDirection {n : ℕ} (p : Anchor n) (d : Fin 3) : Tile n :=
  (if d.val = 0 then p else if d.val = 1 then rotateAnchor p else rotateAnchor (rotateAnchor p), d)

@[simp] theorem atDirection_zero {n : ℕ} (p : Anchor n) : atDirection p 0 = (p, 0) := rfl

@[simp] theorem rotate_atDirection {n : ℕ} (p : Anchor n) (d : Fin 3) :
    rotation n (atDirection p d) = atDirection p (rotateDirection d) := by
  fin_cases d
  · rfl
  · rfl
  · apply Prod.ext
    · exact rotateAnchor_three p
    · rfl

theorem atDirection_injective {n : ℕ} (d : Fin 3) :
    Function.Injective (fun (p : Anchor n) => atDirection p d) := by
  intro p q h
  have hi : Function.Injective (@rotateAnchor n) := by
    intro a b he
    simpa only [Function.comp_apply, rotateAnchor_three] using
      congrArg (rotateAnchor ∘ rotateAnchor) he
  have h' := congrArg Prod.fst h
  fin_cases d
  · exact h'
  · exact hi h'
  · exact hi (hi h')

def orbitEmbedding (n : ℕ) : Anchor n × Fin 3 ↪ Tile n where
  toFun pd := atDirection pd.1 pd.2
  inj' := by
    rintro ⟨p, d⟩ ⟨q, e⟩ h
    have hde : d = e := congrArg Prod.snd h
    subst e
    exact congrArg (fun a => (a, d)) (atDirection_injective d h)

theorem orbit_surj {n : ℕ} (t : Tile n) : ∃ p d, atDirection p d = t := by
  rcases t with ⟨p, d⟩
  fin_cases d
  · exact ⟨p, 0, rfl⟩
  · exact ⟨rotateAnchor (rotateAnchor p), 1, Prod.ext (rotateAnchor_three p) rfl⟩
  · exact ⟨rotateAnchor p, 2, Prod.ext (rotateAnchor_three p) rfl⟩

def expand {n : ℕ} (a : Finset (Anchor n)) : Finset (Tile n) :=
  (a ×ˢ (Finset.univ : Finset (Fin 3))).map (orbitEmbedding n)

@[simp] theorem mem_expand {n : ℕ} (a : Finset (Anchor n)) (p : Anchor n) (d : Fin 3) :
    atDirection p d ∈ expand a ↔ p ∈ a := by
  change orbitEmbedding n (p,d) ∈ _ ↔ _
  simp [expand]

@[simp] theorem card_expand {n : ℕ} (a : Finset (Anchor n)) :
    (expand a).card = a.card * 3 := by simp [expand]

theorem mem_invariant {n k : ℕ} (s : InvariantMatching n k) (t : Tile n) :
    rotation n t ∈ s.val.val ↔ t ∈ s.val.val := by
  have h := congrArg (fun (a : Matching n k) => a.val) s.property
  change s.val.val.map (rotation n).toEmbedding = s.val.val at h
  conv_lhs => rw [← h]
  exact Finset.mem_map' (rotation n).toEmbedding

theorem mem_atDirection {n k : ℕ} (s : InvariantMatching n k) (p : Anchor n) (d : Fin 3) :
    atDirection p d ∈ s.val.val ↔ (p,0) ∈ s.val.val := by
  have h0 := mem_invariant s (atDirection p 0)
  have h1 := mem_invariant s (atDirection p 1)
  rw [rotate_atDirection] at h0 h1
  change atDirection p 1 ∈ _ ↔ _ at h0
  change atDirection p 2 ∈ _ ↔ atDirection p 1 ∈ _ at h1
  fin_cases d
  · rfl
  · exact h0
  · exact h1.trans h0

def orbitInternallyCompatible {n : ℕ} (p : Anchor n) : Prop :=
  ∀ d e : Fin 3, d ≠ e → Compatible (atDirection p d) (atDirection p e)

instance {n : ℕ} (p : Anchor n) : Decidable (orbitInternallyCompatible p) := by
  unfold orbitInternallyCompatible
  infer_instance

def orbitCompatible {n : ℕ} (p q : Anchor n) : Prop :=
  ∀ e : Fin 3, Compatible (atDirection p 0) (atDirection q e)

instance {n : ℕ} (p q : Anchor n) : Decidable (orbitCompatible p q) := by
  unfold orbitCompatible
  infer_instance

theorem orbitCompatible_all {n : ℕ} {p q : Anchor n} (h : orbitCompatible p q) (d e : Fin 3) :
    Compatible (atDirection p d) (atDirection q e) := by
  have h01 : rotateDirection 0 = 1 := by decide
  have h12 : rotateDirection 1 = 2 := by decide
  have h1 (e : Fin 3) : Compatible (atDirection p 1) (atDirection q (rotateDirection e)) := by
    have ht := (compatible_rotation _ _).mpr (h e)
    simpa only [rotate_atDirection, h01] using ht
  have h2 (e : Fin 3) : Compatible (atDirection p 2) (atDirection q (rotateDirection (rotateDirection e))) := by
    have ht := (compatible_rotation _ _).mpr (h1 e)
    simpa only [rotate_atDirection, h12] using ht
  fin_cases d
  · exact h e
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 by decide]
    simpa only [rotateDirection_three] using h1 (rotateDirection (rotateDirection e))
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 by decide]
    simpa only [rotateDirection_three] using h2 (rotateDirection e)

def orbitSetValid {n : ℕ} (s : Finset (Anchor n)) : Prop :=
  (∀ p ∈ s, orbitInternallyCompatible p) ∧ (∀ p ∈ s, ∀ q ∈ s, p ≠ q → orbitCompatible p q)

instance {n : ℕ} (s : Finset (Anchor n)) : Decidable (orbitSetValid s) := by
  unfold orbitSetValid
  exact @instDecidableAnd _ _
    (@Finset.decidableDforallFinset _ s (fun p _ => orbitInternallyCompatible p) (fun _ _ => inferInstance))
    (@Finset.decidableDforallFinset _ s (fun p _ => ∀ q ∈ s, p ≠ q → orbitCompatible p q)
      (fun p _ => @Finset.decidableDforallFinset _ s (fun q _ => p ≠ q → orbitCompatible p q)
        (fun _ _ => inferInstance)))

abbrev OrbitSet (n r : ℕ) := {s : Finset (Anchor n) // s.card = r ∧ orbitSetValid s}

def locate {n : ℕ} (s : Finset (Tile n)) : Finset (Anchor n) :=
  Finset.univ.filter (fun p => (p,0) ∈ s)

@[simp] theorem mem_locate {n : ℕ} (s : Finset (Tile n)) (p : Anchor n) :
    p ∈ locate s ↔ (p,0) ∈ s := by simp [locate]

@[simp] theorem locate_expand {n : ℕ} (s : Finset (Anchor n)) : locate (expand s) = s := by
  ext p
  simpa only [mem_locate, atDirection_zero] using mem_expand s p 0

theorem expand_locate {n k : ℕ} (s : InvariantMatching n k) :
    expand (locate s.val.val) = s.val.val := by
  ext t
  obtain ⟨p,d,rfl⟩ := orbit_surj t
  rw [mem_expand, mem_locate, mem_atDirection]

theorem good_expand_iff {n : ℕ} (s : Finset (Anchor n)) : GoodMatching (expand s) ↔ orbitSetValid s := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp d e hde
      exact h _ ((mem_expand s p d).mpr hp) _ ((mem_expand s p e).mpr hp)
        (fun he => hde (congrArg Prod.snd he))
    · intro p hp q hq hpq e
      apply h _ ((mem_expand s p 0).mpr hp) _ ((mem_expand s q e).mpr hq)
      intro he
      change orbitEmbedding n (p,0) = orbitEmbedding n (q,e) at he
      exact hpq (congrArg Prod.fst ((orbitEmbedding n).injective he))
  · intro h t ht u hu htu
    obtain ⟨p,d,rfl⟩ := orbit_surj t
    obtain ⟨q,e,rfl⟩ := orbit_surj u
    have hp := (mem_expand s p d).mp ht
    have hq := (mem_expand s q e).mp hu
    by_cases he : p = q
    · subst q
      exact h.1 p hp d e (fun hd => htu (by rw [hd]))
    · exact orbitCompatible_all (h.2 p hp q hq he) d e

def matchedOrbits {n r : ℕ} (s : InvariantMatching n (r*3)) : OrbitSet n r :=
  ⟨locate s.val.val, by
    have hc := s.val.property.1
    rw [← expand_locate s, card_expand] at hc
    refine ⟨by omega, (good_expand_iff _).mp ?_⟩
    rw [expand_locate s]
    exact s.val.property.2⟩

def matchedTiles {n r : ℕ} (s : OrbitSet n r) : InvariantMatching n (r*3) :=
  ⟨⟨expand s.val, ⟨by rw [card_expand,s.property.1], (good_expand_iff _).mpr s.property.2⟩⟩, by
    apply Subtype.ext
    change (expand s.val).map (rotation n).toEmbedding = expand s.val
    ext t
    obtain ⟨p,d,rfl⟩ := orbit_surj t
    let e := rotateDirection (rotateDirection d)
    have h : rotation n (atDirection p e) = atDirection p d := by
      rw [rotate_atDirection]
      simp [e]
    conv_lhs => rw [← h]
    rw [← Equiv.toEmbedding_apply, Finset.mem_map', mem_expand, mem_expand]⟩

def orbitEquiv (n r : ℕ) : InvariantMatching n (r*3) ≃ OrbitSet n r where
  toFun := matchedOrbits
  invFun := matchedTiles
  left_inv s := Subtype.ext (Subtype.ext (expand_locate s))
  right_inv s := Subtype.ext (locate_expand s.val)

theorem card_modEq_orbitSet (n r : ℕ) : tilings n (r*3) ≡ Fintype.card (OrbitSet n r) [MOD 3] := by
  rw [← Fintype.card_congr (orbitEquiv n r)]
  exact card_modEq_invariant n (r*3)

end OMA.Lozenge
