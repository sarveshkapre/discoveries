module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/strongly-monotone-partition-masks/PartitionSplit.lean

public import Mathlib

@[expose] public section

namespace KurkovA092920

open scoped BigOperators

/-- Assign each element of a partition the least element of its block. -/
def RootForm {n : ℕ} (f : Fin n → Fin n) : Prop :=
  (∀ i, f i ≤ i) ∧ (∀ i, f (f i) = f i)

/-- Minima and maxima of distinct blocks have the same order. -/
def Strong {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ i r, f i < r → f r = r → ∃ j, i < j ∧ f j = r

def Partition {n : ℕ} (M : Fin n → Prop) :=
  {f : Fin n → Fin n // RootForm f ∧ Strong f ∧ ∀ i, f i = i ↔ M i}

noncomputable instance {n : ℕ} (M : Fin n → Prop) : Fintype (Partition M) := by
  classical
  unfold Partition
  infer_instance

def Padded {p : ℕ} (M : Fin p → Prop) (j : ℕ) (i : Fin (p+j)) : Prop :=
  ∃ h : i.val < p, M ⟨i.val,h⟩

def Extended {p : ℕ} (M : Fin p → Prop) (t : ℕ) (i : Fin (p+1+t)) : Prop :=
  Padded M (1+t) ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_assoc p 1 t)⟩ ∨ i.val = p

def newRoot (p t : ℕ) : Fin (p+1+t) := ⟨p, by omega⟩

def lastPoint (p t : ℕ) : Fin (p+1+t) := ⟨p+t, by omega⟩

def keptTail {t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j) :
    Fin j ↪o Fin (t-1) := S.val.orderEmbOfFin S.prop

def keep {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j) (i : Fin (p+j)) :
    Fin (p+1+t) :=
  if hi : i.val < p then ⟨i.val, by omega⟩
  else
    let k : Fin j := ⟨i.val-p, by omega⟩
    ⟨p+1+(keptTail S k).val, by have := (keptTail S k).isLt; omega⟩

theorem keep_head {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j)
    (i : Fin (p+j)) (h : i.val < p) : (keep S i).val = i.val := by
  simp [keep,h]

theorem keep_tail {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j)
    (i : Fin (p+j)) (h : p ≤ i.val) :
    (keep S i).val = p+1+(keptTail S ⟨i.val-p,by omega⟩).val := by
  simp [keep,not_lt_of_ge h]

theorem keep_strict {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j) :
    StrictMono (keep (p:=p) S) := by
  intro i k hik
  have hv : i.val < k.val := hik
  change (keep S i).val < (keep S k).val
  by_cases hk : k.val < p
  · rw [keep_head S k hk, keep_head S i (by omega)]
    exact hv
  · rw [keep_tail S k (by omega)]
    by_cases hi : i.val < p
    · rw [keep_head S i hi]
      omega
    · rw [keep_tail S i (by omega)]
      have h' : (⟨i.val-p,by omega⟩ : Fin j) < ⟨k.val-p,by omega⟩ := by
        change i.val-p < k.val-p
        omega
      have h'' := (keptTail S).strictMono h'
      exact Nat.add_lt_add_left h'' _

theorem keep_head_iff {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j) (i : Fin (p+j)) :
    (keep S i).val < p ↔ i.val < p := by
  by_cases hi : i.val < p
  · simp [keep_head S i hi,hi]
  · rw [keep_tail S i (by omega)]
    omega

theorem keep_ne_root {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j) (i : Fin (p+j)) :
    keep S i ≠ newRoot p t := by
  intro he
  have hval : (keep S i).val = p := congrArg Fin.val he
  by_cases hi : i.val < p
  · rw [keep_head S i hi] at hval
    omega
  · rw [keep_tail S i (by omega)] at hval
    omega

theorem keep_ne_last {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j) (i : Fin (p+j)) :
    keep S i ≠ lastPoint p t := by
  intro he
  have hval : (keep S i).val = p+t := congrArg Fin.val he
  by_cases hi : i.val < p
  · rw [keep_head S i hi] at hval
    omega
  · rw [keep_tail S i (by omega)] at hval
    have := (keptTail S (⟨i.val-p,by omega⟩ : Fin j)).isLt
    omega

theorem keep_contains_head {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j)
    (i : Fin (p+1+t)) (hi : i.val < p) : ∃ u, keep S u = i := by
  let u : Fin (p+j) := ⟨i.val, by omega⟩
  exact ⟨u,Fin.ext (keep_head S u hi)⟩

theorem keep_contains_tail {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j)
    (s : Fin (t-1)) (hs : s ∈ S.val) :
    ∃ i, keep (p:=p) S i = ⟨p+1+s.val, by omega⟩ := by
  let a := (S.val.orderIsoOfFin S.prop).symm ⟨s,hs⟩
  have ha : keptTail S a = s := by
    change ((S.val.orderIsoOfFin S.prop) a).val = s
    dsimp [a]
    rw [OrderIso.apply_symm_apply]
  let i : Fin (p+j) := ⟨p+a.val, by have := a.isLt; omega⟩
  refine ⟨i, Fin.ext ?_⟩
  have hi : p ≤ i.val := by dsimp [i]; omega
  rw [keep_tail S i hi]
  have hia : (⟨i.val-p,by omega⟩ : Fin j) = a := by
    apply Fin.ext
    simp [i]
  rw [hia,ha]

theorem keep_tail_member {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j)
    (i : Fin (p+j)) (h : p ≤ i.val) :
    ∃ s : Fin (t-1), s ∈ S.val ∧ (keep S i).val = p+1+s.val := by
  let v : Fin j := ⟨i.val-p, by omega⟩
  exact ⟨keptTail S v, Finset.orderEmbOfFin_mem _ _ _, keep_tail S i h⟩

theorem root_le_new {p t : ℕ} {M : Fin p → Prop}
    (f : Partition (Extended M t)) (x : Fin (p+1+t)) : (f.1 x).val ≤ p := by
  have hfx := (f.2.2.2 (f.1 x)).mp (f.2.1.2 x)
  rcases hfx with ⟨h, _⟩ | h
  · exact le_of_lt h
  · exact le_of_eq h

theorem new_is_root {p t : ℕ} {M : Fin p → Prop}
    (f : Partition (Extended M t)) : f.1 (newRoot p t) = newRoot p t :=
  (f.2.2.2 _).2 (Or.inr rfl)

theorem last_in_new {p t : ℕ} {M : Fin p → Prop}
    (f : Partition (Extended M t)) : f.1 (lastPoint p t) = newRoot p t := by
  apply Fin.ext
  have hle := root_le_new f (lastPoint p t)
  by_contra! hne
  have hlt : f.1 (lastPoint p t) < newRoot p t := by
    change (f.1 (lastPoint p t)).val < p
    change (f.1 (lastPoint p t)).val ≠ p at hne
    omega
  obtain ⟨y,hy,_⟩ := f.2.2.1 (lastPoint p t) (newRoot p t) hlt (new_is_root f)
  have hy' : p+t < y.val := hy
  omega


theorem keep_extended_iff {p t j : ℕ} {M : Fin p → Prop}
    (S : Set.powersetCard (Fin (t-1)) j) (i : Fin (p+j)) :
    Extended M t (keep S i) ↔ Padded M j i := by
  by_cases hi : i.val < p
  · have hv := keep_head S i hi
    simp only [Extended, Padded, hv]
    constructor
    · rintro (⟨hh,hm⟩ | hh)
      · exact ⟨hh,hm⟩
      · omega
    · exact Or.inl
  · have hq : ¬(keep S i).val < p := fun h => hi ((keep_head_iff S i).1 h)
    have hr : (keep S i).val ≠ p := fun h => keep_ne_root S i (Fin.ext h)
    simp [Extended,Padded,hi,hq,hr]

noncomputable def insertFun {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j)
    (g : Fin (p+j) → Fin (p+j)) (x : Fin (p+1+t)) : Fin (p+1+t) := by
  classical
  exact if h : ∃ i, keep S i = x then keep S (g (Classical.choose h)) else newRoot p t

@[simp] theorem insert_on_keep {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j)
    (g : Fin (p+j) → Fin (p+j)) (i : Fin (p+j)) :
    insertFun S g (keep S i) = keep S (g i) := by
  classical
  have h : ∃ k, keep S k = keep S i := ⟨i,rfl⟩
  unfold insertFun
  rw [dif_pos h, (keep_strict S).injective (Classical.choose_spec h)]

theorem insert_off_keep {p t j : ℕ} (S : Set.powersetCard (Fin (t-1)) j)
    (g : Fin (p+j) → Fin (p+j)) (x : Fin (p+1+t)) (h : ¬∃ i, keep S i = x) :
    insertFun S g x = newRoot p t := by simp [insertFun,h]

noncomputable def insertBlock {p t j : ℕ} {M : Fin p → Prop}
    (S : Set.powersetCard (Fin (t-1)) j) (g : Partition (Padded M j)) :
    Partition (Extended M t) := by
  classical
  let f := insertFun S g.1
  have hx (x : Fin (p+1+t)) (h : ¬∃ i, keep S i = x) : p ≤ x.val := by
    exact le_of_not_gt (fun hh => h (keep_contains_head S x hh))
  have hfroot : f (newRoot p t) = newRoot p t :=
    insert_off_keep S g.1 _ (by rintro ⟨i,hi⟩; exact keep_ne_root S i hi)
  have hflast : f (lastPoint p t) = newRoot p t :=
    insert_off_keep S g.1 _ (by rintro ⟨i,hi⟩; exact keep_ne_last S i hi)
  have hfkeep (i : Fin (p+j)) : f (keep S i) = keep S (g.1 i) := insert_on_keep S _ _
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases h : ∃ i, keep S i = x
    · obtain ⟨i,rfl⟩ := h
      rw [hfkeep i]
      exact (keep_strict S).monotone (g.2.1.1 i)
    · rw [show f x = newRoot p t from insert_off_keep S g.1 x h]
      exact hx x h
  · intro x
    by_cases h : ∃ i, keep S i = x
    · obtain ⟨i,rfl⟩ := h
      rw [hfkeep i, hfkeep (g.1 i), g.2.1.2 i]
    · rw [show f x = newRoot p t from insert_off_keep S g.1 x h, hfroot]
  · intro x r hxr hfr
    by_cases hxx : ∃ i, keep S i = x
    · obtain ⟨i,rfl⟩ := hxx
      by_cases hrr : ∃ k, keep S k = r
      · obtain ⟨k,rfl⟩ := hrr
        rw [hfkeep i] at hxr
        rw [hfkeep k] at hfr
        obtain ⟨u,hiu,hu⟩ := g.2.2.1 i k ((keep_strict S).lt_iff_lt.mp hxr)
          ((keep_strict S).injective hfr)
        exact ⟨keep S u,keep_strict S hiu,(hfkeep u).trans (congrArg (keep S) hu)⟩
      · have hr : newRoot p t = r := (insert_off_keep S g.1 r hrr).symm.trans hfr
        refine ⟨lastPoint p t, ?_, hflast.trans hr⟩
        have hval : (keep S i).val < p+1+t := (keep S i).isLt
        have hneq : (keep S i).val ≠ p+t := fun heq => keep_ne_last S i (Fin.ext heq)
        change (keep S i).val < p+t
        omega
    · rw [show f x = newRoot p t from insert_off_keep S g.1 x hxx] at hxr
      have hreg : p < r.val := hxr
      by_cases hrr : ∃ k, keep S k = r
      · obtain ⟨k,rfl⟩ := hrr
        have hg := (keep_strict S).injective ((hfkeep k).symm.trans hfr)
        have hmk := (g.2.2.2 k).mp hg
        exact (Nat.not_lt_of_ge (le_of_lt ((keep_head_iff S k).2 hmk.1)) hreg).elim
      · have hr : newRoot p t = r := (insert_off_keep S g.1 r hrr).symm.trans hfr
        exact (ne_of_lt hxr hr).elim
  · intro x
    by_cases h : ∃ i, keep S i = x
    · obtain ⟨i,rfl⟩ := h
      rw [hfkeep i, keep_extended_iff S i, ← g.2.2.2 i]
      exact (keep_strict S).injective.eq_iff
    · rw [show f x = newRoot p t from insert_off_keep S g.1 x h]
      have hpx := hx x h
      constructor
      · intro hxr
        exact Or.inr (congrArg Fin.val hxr.symm)
      · intro hm
        rcases hm with ⟨hh,_⟩ | hh
        · change x.val < p at hh
          omega
        · exact Fin.ext hh.symm


def tailPoint (p t : ℕ) (s : Fin (t-1)) : Fin (p+1+t) :=
  ⟨p+1+s.val, by omega⟩

def retained {p t : ℕ} {M : Fin p → Prop} (f : Partition (Extended M t)) :
    Finset (Fin (t-1)) :=
  Finset.univ.filter fun s => f.1 (tailPoint p t s) ≠ newRoot p t

@[simp] theorem retained_iff {p t : ℕ} {M : Fin p → Prop}
    (f : Partition (Extended M t)) (s : Fin (t-1)) :
    s ∈ retained f ↔ f.1 (tailPoint p t s) ≠ newRoot p t := by
  simp [retained]

theorem kept_iff {p t j : ℕ} {M : Fin p → Prop}
    (f : Partition (Extended M t)) (S : Set.powersetCard (Fin (t-1)) j)
    (hS : S.val = retained f) (x : Fin (p+1+t)) :
    (∃ i, keep S i = x) ↔ f.1 x ≠ newRoot p t := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i.val < p
    · have hlt := (keep_head_iff S i).2 hi
      have hle : (f.1 (keep S i)).val ≤ (keep S i).val := f.2.1.1 (keep S i)
      intro he
      have hv : (f.1 (keep S i)).val = p := congrArg Fin.val he
      omega
    · obtain ⟨s,hs,hval⟩ := keep_tail_member S i (le_of_not_gt hi)
      rw [show keep S i = tailPoint p t s from Fin.ext hval]
      exact (retained_iff f s).1 (hS ▸ hs)
  · intro hx
    by_cases hhead : x.val < p
    · exact keep_contains_head S x hhead
    have hxne : x.val ≠ p := by
      intro hp
      have he : x = newRoot p t := Fin.ext hp
      exact hx (he.symm ▸ new_is_root f)
    have hxlast : x.val ≠ p+t := by
      intro hp
      have he : x = lastPoint p t := Fin.ext hp
      exact hx (he.symm ▸ last_in_new f)
    let s : Fin (t-1) := ⟨x.val-(p+1), by omega⟩
    have hxs : tailPoint p t s = x := by
      apply Fin.ext
      change p+1+(x.val-(p+1))=x.val
      omega
    have hs : s ∈ S.val := hS.symm ▸ (retained_iff f s).2 (hxs.symm ▸ hx)
    obtain ⟨i,hi⟩ := keep_contains_tail (p:=p) S s hs
    exact ⟨i,(show keep S i = tailPoint p t s from hi).trans hxs⟩

noncomputable def restrictFun {p t j : ℕ} {M : Fin p → Prop}
    (f : Partition (Extended M t)) (S : Set.powersetCard (Fin (t-1)) j)
    (hS : S.val = retained f) (i : Fin (p+j)) : Fin (p+j) :=
  Classical.choose <| (kept_iff f S hS (f.1 (keep S i))).2 <| by
    rw [f.2.1.2]
    exact (kept_iff f S hS _).1 ⟨i,rfl⟩

@[simp] theorem kept_restrict {p t j : ℕ} {M : Fin p → Prop}
    (f : Partition (Extended M t)) (S : Set.powersetCard (Fin (t-1)) j)
    (hS : S.val = retained f) (i : Fin (p+j)) :
    keep S (restrictFun f S hS i) = f.1 (keep S i) := by
  unfold restrictFun
  exact Classical.choose_spec (p := fun x => keep S x = f.1 (keep S i)) _

noncomputable def restrictPartition {p t j : ℕ} {M : Fin p → Prop}
    (f : Partition (Extended M t)) (S : Set.powersetCard (Fin (t-1)) j)
    (hS : S.val = retained f) : Partition (Padded M j) := by
  let g := restrictFun f S hS
  have hg (i : Fin (p+j)) : keep S (g i) = f.1 (keep S i) := kept_restrict f S hS i
  refine ⟨g, ⟨?_,?_⟩, ?_, ?_⟩
  · intro i
    apply (keep_strict S).le_iff_le.mp
    rw [hg]
    exact f.2.1.1 _
  · intro i
    apply (keep_strict S).injective
    rw [hg, hg, f.2.1.2]
  · intro i r hir hr
    have h1 : f.1 (keep S i) < keep S r := hg i ▸ keep_strict S hir
    have h2 : f.1 (keep S r) = keep S r := (hg r).symm.trans (congrArg (keep S) hr)
    obtain ⟨u,hu,hfu⟩ := f.2.2.1 _ _ h1 h2
    have hrefu : f.1 u ≠ newRoot p t := hfu ▸ keep_ne_root S r
    obtain ⟨v,rfl⟩ := (kept_iff f S hS _).2 hrefu
    exact ⟨v,(keep_strict S).lt_iff_lt.mp hu,(keep_strict S).injective ((hg v).trans hfu)⟩
  · intro i
    rw [← keep_extended_iff S i, ← f.2.2.2 (keep S i), ← hg i]
    exact (keep_strict S).injective.eq_iff.symm

theorem insert_restrict {p t j : ℕ} {M : Fin p → Prop}
    (f : Partition (Extended M t)) (S : Set.powersetCard (Fin (t-1)) j)
    (hS : S.val = retained f) :
    insertBlock S (restrictPartition f S hS) = f := by
  apply Subtype.ext
  funext x
  change insertFun S (restrictFun f S hS) x = f.1 x
  by_cases hx : ∃ i, keep S i = x
  · obtain ⟨i,rfl⟩ := hx
    rw [insert_on_keep,kept_restrict]
  · rw [insert_off_keep S _ x hx]
    exact Classical.not_not.mp (fun hn => hx ((kept_iff f S hS x).2 hn)) |>.symm

theorem retained_insert {p t j : ℕ} {M : Fin p → Prop}
    (S : Set.powersetCard (Fin (t-1)) j) (g : Partition (Padded M j)) :
    retained (insertBlock S g) = S.val := by
  ext s
  rw [retained_iff]
  change insertFun S g.1 (tailPoint p t s) ≠ newRoot p t ↔ s ∈ S.val
  constructor
  · intro h
    have hkept : ∃ i, keep S i = tailPoint p t s := by
      by_contra hk
      exact h (insert_off_keep S _ _ hk)
    obtain ⟨i,hi⟩ := hkept
    have hval : (keep S i).val = p+1+s.val := congrArg Fin.val hi
    have hlt : ¬i.val < p := by
      intro hlt
      rw [keep_head S i hlt] at hval
      omega
    obtain ⟨u,hu,hh⟩ := keep_tail_member S i (le_of_not_gt hlt)
    have he : u = s := Fin.ext (by omega)
    exact he ▸ hu
  · intro hs
    obtain ⟨i,hi⟩ := keep_contains_tail (p:=p) S s hs
    rw [show tailPoint p t s = keep S i from hi.symm, insert_on_keep]
    exact keep_ne_root S (g.1 i)

abbrev SplitData {p : ℕ} (M : Fin p → Prop) (t : ℕ) :=
  Σ j : Fin ((t-1)+1), Set.powersetCard (Fin (t-1)) j.val × Partition (Padded M j.val)

noncomputable def fromSplit {p t : ℕ} {M : Fin p → Prop}
    (data : SplitData M t) : Partition (Extended M t) := insertBlock data.2.1 data.2.2

theorem fromSplit_bijective {p t : ℕ} (M : Fin p → Prop) :
    Function.Bijective (fromSplit (M:=M) (t:=t)) := by
  constructor
  · rintro ⟨j,S,g⟩ ⟨k,T,h⟩ heq
    change insertBlock S g = insertBlock T h at heq
    have hS : S.val = T.val := by
      simpa only [retained_insert] using congrArg retained heq
    have hcard : j.val = k.val :=
      S.prop.symm.trans ((congrArg Finset.card hS).trans T.prop)
    have hfin := Fin.ext hcard (a:=j) (b:=k)
    subst k
    have hsets : S = T := Subtype.ext hS
    subst T
    have hpart : g = h := by
      apply Subtype.ext
      funext i
      apply (keep_strict S).injective
      have hval := congrArg (fun f : Partition (Extended M t) => f.1 (keep S i)) heq
      change insertFun S g.1 (keep S i) = insertFun S h.1 (keep S i) at hval
      simpa only [insert_on_keep] using hval
    subst h
    rfl
  · intro f
    let P := retained f
    have hp : P.card ≤ t-1 := by simpa [P] using Finset.card_le_univ P
    let j : Fin ((t-1)+1) := ⟨P.card,by omega⟩
    let S : Set.powersetCard (Fin (t-1)) j.val := ⟨P,rfl⟩
    exact ⟨⟨j,S,restrictPartition f S rfl⟩,insert_restrict f S rfl⟩

noncomputable def splitEquiv {p t : ℕ} (M : Fin p → Prop) :
    SplitData M t ≃ Partition (Extended M t) :=
  Equiv.ofBijective fromSplit (fromSplit_bijective M)

theorem card_partition_split {p t : ℕ} (M : Fin p → Prop) :
    Fintype.card (Partition (Extended M t)) =
      ∑ j ∈ Finset.range ((t-1)+1), (t-1).choose j * Fintype.card (Partition (Padded M j)) := by
  rw [← Fintype.card_congr (splitEquiv M)]
  simp only [SplitData,Fintype.card_sigma,Fintype.card_prod]
  have hcard (j : ℕ) : Fintype.card (Set.powersetCard (Fin (t-1)) j) = (t-1).choose j := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Set.powersetCard.card (Fin (t-1)) j
  simp only [hcard]
  exact Fin.sum_univ_eq_sum_range (fun j => (t-1).choose j * Fintype.card (Partition (Padded M j))) _

end KurkovA092920

#print axioms KurkovA092920.card_partition_split
