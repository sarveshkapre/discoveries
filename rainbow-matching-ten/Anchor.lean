module

public import Encoding
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace RainbowTen

def anchorEdges (t : Triple) : List Edge :=
  t.edges.filter fun e => incident e 0

def RankedAtZero (t : Triple) (x : Edge → Value) : Prop :=
  ∀ e ∈ anchorEdges t, ∀ k : Value, 2 ≤ k.val → x e = k →
    ∃ f ∈ anchorEdges t, edgeCode f < edgeCode e ∧ (x f).val + 1 = k.val

private theorem normalized_value_permutation (q : Equiv.Perm (Fin 5)) :
    ∃ p : Equiv.Perm Value, p 0 = 0 ∧ ∀ i : Fin 5, p i.succ = (q i).succ := by
  let f : Value → Value := fun k =>
    if h : k = 0 then 0 else (q (k.pred h)).succ
  have f₀ : f 0 = 0 := by simp [f]
  have fs (i : Fin 5) : f i.succ = (q i).succ := by
    simp [f, Fin.succ_ne_zero]
  have fi : Function.Injective f := by
    intro a b h
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b =>
        rw [f₀, fs] at h
        exact False.elim (Fin.succ_ne_zero _ h.symm)
    | succ a =>
      cases b using Fin.cases with
      | zero =>
        rw [fs, f₀] at h
        exact False.elim (Fin.succ_ne_zero _ h)
      | succ b =>
        rw [fs, fs, Fin.succ_inj] at h
        rw [q.injective h]
  exact ⟨Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩, f₀, fs⟩

set_option maxHeartbeats 2000000 in
theorem counterexample_ranked {t : Triple} {x : Edge → Value}
    (h : ResidualCounterexample t x) :
    ∃ y : Edge → Value, ResidualCounterexample t y ∧ RankedAtZero t y := by
  let es := anchorEdges t
  have mem (e : Edge) : e ∈ es ↔ e ∈ t.tail validEdges ∧ incident e 0 := by
    simp [es, anchorEdges, mem_tripleEdges]
  let codes (k : Fin 5) : Finset ℕ :=
    ((es.filter fun e => x e == k.succ).map edgeCode).toFinset
  have nonempty (k : Fin 5) : (codes k).Nonempty := by
    obtain ⟨e,he,hi,hc⟩ := h.1 0 k.succ (Fin.succ_ne_zero _)
    refine ⟨edgeCode e, List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,?_,rfl⟩)⟩
    exact List.mem_filter.mpr ⟨(mem e).mpr ⟨he,hi⟩, by simp [hc]⟩
  let first (k : Fin 5) : ℕ := (codes k).min' (nonempty k)
  have firstWitness (k : Fin 5) : ∃ e ∈ es, x e = k.succ ∧ edgeCode e = first k := by
    have fm : first k ∈ codes k := Finset.min'_mem _ _
    obtain ⟨e,he,hval⟩ := List.mem_map.mp (List.mem_toFinset.mp fm)
    exact ⟨e,(List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2,hval⟩
  have firstLower (k : Fin 5) (e : Edge) (he : e ∈ es) (hx : x e = k.succ) :
      first k ≤ edgeCode e := by
    apply Finset.min'_le
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨e,List.mem_filter.mpr ⟨he,by simp [hx]⟩,rfl⟩)
  have firstInj : Function.Injective first := by
    intro a b hcode
    obtain ⟨e,_,he,hex⟩ := firstWitness a
    obtain ⟨f,_,hf,hfx⟩ := firstWitness b
    have same := edgeCode_injective (hex.trans (hcode.trans hfx.symm))
    exact Fin.succ_inj.mp (he.symm.trans (same ▸ hf))
  let cs : Finset ℕ := Finset.univ.image first
  have hc : cs.card = 5 := by
    simp [cs, Finset.card_image_of_injective _ firstInj]
  let toCs : Fin 5 → cs := fun k => ⟨first k,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have toCsBij : Function.Bijective toCs := by
    constructor
    · intro a b h
      exact firstInj (congrArg Subtype.val h)
    · intro n
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp n.property
      exact ⟨k, Subtype.ext hk⟩
  let sorted := cs.orderIsoOfFin hc
  let rank : Equiv.Perm (Fin 5) := (Equiv.ofBijective toCs toCsBij).trans sorted.symm.toEquiv
  have rank_order (a b : Fin 5) (hab : rank a < rank b) : first a < first b := by
    have hw := sorted.strictMono hab
    change sorted (sorted.symm (toCs a)) < sorted (sorted.symm (toCs b)) at hw
    simpa [toCs] using hw
  obtain ⟨p,hp0,hps⟩ := normalized_value_permutation rank
  let y : Edge → Value := p ∘ x
  refine ⟨y, ⟨?_,?_⟩, ?_⟩
  · intro v k hk
    let j := p.symm k
    have hj : j ≠ 0 := by
      intro eq
      exact hk ((p.apply_symm_apply k).symm.trans (by simpa [j,eq] using hp0))
    obtain ⟨e,he,hi,hx⟩ := h.1 v j hj
    exact ⟨e,he,hi,by simp [y,hx,j]⟩
  · intro s sm sa
    rcases h.2 s sm sa with ⟨e,he,hx⟩ | ⟨e,he,f,hf,hd,hx⟩
    · exact Or.inl ⟨e,he, by simp [y,hx,hp0]⟩
    · exact Or.inr ⟨e,he,f,hf,hd,congrArg p hx⟩
  · intro e he k hk hy
    have hk0 : k ≠ 0 := by
      intro eq
      rw [eq] at hk
      exact (show ¬ 2 ≤ (0 : Value).val by decide) hk
    have he0 : x e ≠ 0 := by
      intro eq
      exact hk0 (hy.symm.trans (by simp [y,eq,hp0]))
    let j := (x e).pred he0
    have hje : j.succ = x e := Fin.succ_pred _ _
    have hjs : (rank j).succ = k := by
      rw [←hps j, hje]
      exact hy
    have hkval : (rank j).val + 1 = k.val := by
      have hvals := congrArg (fun i : Value => i.val) hjs
      simpa only [Fin.val_succ] using hvals
    let predRank : Fin 5 := ⟨(rank j).val - 1, by have := (rank j).isLt; omega⟩
    let j' := rank.symm predRank
    have hlt : rank j' < rank j := by
      rw [Equiv.apply_symm_apply]
      change (rank j).val - 1 < (rank j).val
      omega
    obtain ⟨f,hf,hfx,hcode⟩ := firstWitness j'
    refine ⟨f,hf, hcode ▸ lt_of_lt_of_le (rank_order _ _ hlt) (firstLower j e he hje.symm), ?_⟩
    change (p (x f)).val + 1 = k.val
    rw [hfx,hps,Equiv.apply_symm_apply]
    change ((rank j).val - 1 + 1) + 1 = k.val
    omega

#print axioms counterexample_ranked

end RainbowTen
