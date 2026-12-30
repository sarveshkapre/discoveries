module

public import SquareShelves

@[expose] public section

/-!
# The first two geometric obstructions

If five tiles have no three sides which fit along one axis, their axis
projections have no chain of length three. Each tile then has a distinct
pair of bits, one for each axis, which is impossible.
-/

namespace SquareLists

def shortFive (n : ℕ) (xs : List ℕ) : Prop :=
  ∀ a x b y c zs, xs = a :: x :: b :: y :: c :: zs → b+y+c < n

def broad (n : ℕ) (D : ℤ) : Prop :=
  240 ≤ n ∧ 75*(D+6)+50*n < 42*(n:ℤ)^2

lemma broad.grow {n : ℕ} {D : ℤ} (h : broad n D) : broad (n+1) D := by
  refine ⟨by have := h.1; omega, ?_⟩
  push_cast
  nlinarith [h.2,show (240:ℤ) ≤ n by exact_mod_cast h.1]

lemma broad.relax {n : ℕ} {D : ℤ} (h : broad n D) :
    25*(D+6) < 14*(n:ℤ)^2 := by linarith [h.2,Int.natCast_nonneg n]

private lemma triple_bound {a x b y c p q r : Tile}
    (hax : a.side ≥ x.side) (hxb : x.side ≥ b.side) (hby : b.side ≥ y.side)
    (hyc : y.side ≥ c.side) (hp : p ∈ [a,x,b,y,c]) (hq : q ∈ [a,x,b,y,c])
    (hr : r ∈ [a,x,b,y,c]) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    b.side+y.side+c.side ≤ p.side+q.side+r.side := by
  have lim (t : Tile) (ht : t ∈ [a,x,b,y,c]) :
      c.side ≤ t.side ∧ (y.side ≤ t.side ∨ t = c) ∧ (b.side ≤ t.side ∨ t = c ∨ t = y) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · refine ⟨?_,.inl ?_,.inl ?_⟩ <;> omega
    · refine ⟨?_,.inl ?_,.inl ?_⟩ <;> omega
    · refine ⟨?_,.inl ?_,.inl ?_⟩ <;> omega
    · exact ⟨hyc,.inl le_rfl,.inr (.inr rfl)⟩
    · exact ⟨le_rfl,.inr rfl,.inr (.inl rfl)⟩
  obtain ⟨hp₁,hp₂,hp₃⟩ := lim p hp
  obtain ⟨hq₁,hq₂,hq₃⟩ := lim q hq
  obtain ⟨hr₁,hr₂,hr₃⟩ := lim r hr
  have h₁ : b.side ≤ p.side ∨ b.side ≤ q.side ∨ b.side ≤ r.side := by
    by_contra! h
    have ep := hp₃.resolve_left (not_le.mpr h.1)
    have eq := hq₃.resolve_left (not_le.mpr h.2.1)
    have er := hr₃.resolve_left (not_le.mpr h.2.2)
    rcases ep with rfl|rfl <;> rcases eq with hq'|hq' <;> rcases er with hr'|hr' <;> grind
  have aux (i j : Tile) (hi : y.side ≤ i.side ∨ i = c)
      (hj : y.side ≤ j.side ∨ j = c) (hij : i ≠ j) : y.side ≤ i.side ∨ y.side ≤ j.side := by
    by_contra! h
    exact hij ((hi.resolve_left (not_le.mpr h.1)).trans
      (hj.resolve_left (not_le.mpr h.2)).symm)
  have h₂ := aux p q hp₂ hq₂ hpq
  have h₃ := aux p r hp₂ hr₂ hpr
  have h₄ := aux q r hq₂ hr₂ hqr
  omega

private lemma four_colors :
    ∀ a b c d e : Bool × Bool, ¬ [a,b,c,d,e].Pairwise (· ≠ ·) := by decide +kernel

private lemma no_five {n : ℕ} {a x b y c : Tile} (hi : ∀ t ∈ [a,x,b,y,c], inside (n-1) (n-1) t)
    (hp : [a,x,b,y,c].Pairwise separate) (hc : 2 ≤ c.side)
    (hax : a.side ≥ x.side) (hxb : x.side ≥ b.side) (hby : b.side ≥ y.side)
    (hyc : y.side ≥ c.side) : b.side+y.side+c.side < n := by
  classical
  let L := [a,x,b,y,c]
  have pos (p : Tile) (h : p ∈ L) : 0 < p.side := by
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> omega
  by_contra! h
  let bit := fun (u : Tile → ℕ) (p : Tile) => decide (∃ t ∈ L, u t+t.side ≤ u p)
  have diff (u : Tile → ℕ) (hu : ∀ t ∈ L, u t + t.side ≤ n-1)
      {p q : Tile} (h₁ : p ∈ L) (h₂ : q ∈ L) (hs : u p+p.side ≤ u q) :
      bit u p ≠ bit u q := by
    have he : ∃ t ∈ L, u t+t.side ≤ u q := ⟨p,h₁,hs⟩
    intro heq
    have e₁ : ∃ t ∈ L, u t+t.side ≤ u p :=
      of_decide_eq_true (heq.trans (decide_eq_true he))
    obtain ⟨r,hr,he'⟩ := e₁
    have hpp := pos p h₁
    have hpr := pos r hr
    have hq := hu q h₂
    have hlt := triple_bound hax hxb hby hyc h₁ h₂ hr
      (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
    omega
  let tag := fun t => (bit Tile.x t, bit Tile.y t)
  have hd : (L.map tag).Pairwise (· ≠ ·) := by
    rw [List.pairwise_map]
    have hx : ∀ t ∈ L, t.x+t.side ≤ n-1 := fun t ht => (hi t ht).1
    have hy : ∀ t ∈ L, t.y+t.side ≤ n-1 := fun t ht => (hi t ht).2
    refine List.Pairwise.imp_of_mem ?_ hp
    intro p q h₁ h₂ hs he
    have ex : bit Tile.x p = bit Tile.x q := congrArg Prod.fst he
    have ey : bit Tile.y p = bit Tile.y q := congrArg Prod.snd he
    rcases hs with h'|h'|h'|h'
    · exact diff _ hx h₁ h₂ h' ex
    · exact diff _ hx h₂ h₁ h' ex.symm
    · exact diff _ hy h₁ h₂ h' ey
    · exact diff _ hy h₂ h₁ h' ey.symm
  exact four_colors (tag a) (tag x) (tag b) (tag y) (tag c) hd

theorem five_necessary {n : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· ≥ ·))
    (hu : ∀ x ∈ xs, 2 ≤ x) (hf : fits (n-1) (n-1) xs) : shortFive n xs := by
  intro a x b y c zs he
  subst xs
  obtain ⟨ts,he,hi,hp⟩ := hf
  obtain ⟨p,ts,rfl,rfl,he1⟩ := List.map_eq_cons_iff.mp he
  obtain ⟨q,ts,rfl,rfl,he2⟩ := List.map_eq_cons_iff.mp he1
  obtain ⟨r,ts,rfl,rfl,he3⟩ := List.map_eq_cons_iff.mp he2
  obtain ⟨s,ts,rfl,rfl,he4⟩ := List.map_eq_cons_iff.mp he3
  obtain ⟨t,ts,rfl,rfl,he5⟩ := List.map_eq_cons_iff.mp he4
  have ht : ∀ u ∈ [p,q,r,s,t], inside (n-1) (n-1) u := by
    intro u hm
    apply hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm ⊢
    tauto
  have ht' : [p,q,r,s,t].Pairwise separate :=
    (List.pairwise_append.mp (show ([p,q,r,s,t] ++ ts).Pairwise separate from hp)).1
  simp only [List.pairwise_cons,List.forall_mem_cons] at hs hu
  exact no_five ht ht' hu.2.2.2.2.1 hs.1.1 hs.2.1.1 hs.2.2.1.1 hs.2.2.2.1.1

private lemma later {n a b y c : ℕ} {us zs : List ℕ}
    (hs : (a :: (us ++ b :: y :: c :: zs)).Pairwise (· ≥ ·))
    (hf : shortFive n (a :: (us ++ b :: y :: c :: zs))) (hne : us ≠ []) :
    b+y+c < n := by
  obtain _ | ⟨x,us⟩ := us
  · contradiction
  simp only [List.cons_append,List.pairwise_cons] at hs
  have aux (ts : List ℕ) (ht : (ts ++ b :: y :: c :: zs).Pairwise (· ≥ ·)) :
      ∀ i j k rs, ts ++ b :: y :: c :: zs = i :: j :: k :: rs → b+y+c ≤ i+j+k := by
    induction ts with
    | nil => simp; intros; omega
    | cons w ts ih =>
      rw [List.cons_append,List.pairwise_cons] at ht
      intro i j k rs he
      rw [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain _|⟨r,rr⟩ := rs
      · have hh := congrArg List.length he
        simp at hh; omega
      have hr := ht.1 r (by rw [he]; simp)
      have := ih ht.2 j k r rr he
      omega
  obtain ⟨i,j,k,rs,he⟩ : ∃ i j k rs, us ++ b :: y :: c :: zs = i :: j :: k :: rs := by
    cases us with
    | nil => exact ⟨_,_,_,_,rfl⟩
    | cons t ts =>
      cases ts with
      | nil => exact ⟨_,_,_,_,rfl⟩
      | cons p ps => cases ps <;> exact ⟨_,_,_,_,rfl⟩
  exact (aux us hs.2.2 i j k rs he).trans_lt (hf a x i j k rs (by rw [List.cons_append,he]))

/-- No obstruction other than a pair or a set of five in the broad band. -/
theorem five_test {n : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· ≥ ·))
    (hu : ∀ x ∈ xs, 2 ≤ x) (hd : broad n (deficit xs)) :
    fits (n-1) (n-1) xs ↔ shortPair n xs ∧ shortFive n xs := by
  constructor
  · intro hf
    exact ⟨fun a b ys he => by have := pair_necessary hf a b ys he; have := hd.1; omega,
      five_necessary hs hu hf⟩
  rintro ⟨h₂,h₅⟩
  obtain _|⟨a,xs⟩ := xs
  · exact ⟨[],by simp⟩
  rw [List.forall_mem_cons] at hu
  obtain ⟨hn,hd⟩ := hd
  have ha : 4*a < 3*n := by
    by_contra! h
    have hk : 3*(n:ℤ) ≤ 4*a := by omega
    rw [deficit] at hd
    nlinarith only [Shelf.positive hu.2,hd,sq_nonneg (n:ℤ),Int.natCast_nonneg n,
      pow_le_pow_left₀ (show (0:ℤ) ≤ 3*n by omega) hk 2]
  by_contra hf
  obtain ⟨us,b,ys,rfl,hcut,hf'⟩ := Shelf.peel hs (by omega) (by omega) hf
  obtain ⟨hba,hb,hbu,hys,hy⟩ := Shelf.ordered hs hu.2
  have hab : a+b < n := by
    cases us with
    | nil => exact h₂ a b ys rfl
    | cons x us =>
      have := hbu x (by simp)
      have := h₂ a x (us ++ b :: ys) rfl
      omega
  have hne : us ≠ [] := by intro he; rw [he,List.sum_nil] at hcut; omega
  by_cases hsmall : ∀ y ∈ ys, a+b+y < n
  · exact hd.not_ge (Shelf.turned hn (by omega) hb hbu hcut hys hy hsmall hab hf')
  obtain ⟨vs,c,zs,rfl,hcut',hf''⟩ := Shelf.peel hys (by omega) (by omega) hf'
  obtain ⟨hcb,hc,hcv,hzs,hz⟩ := Shelf.ordered hys hy
  obtain _ | ⟨y,vs⟩ := vs
  · rw [List.sum_nil] at hcut'
    omega
  have hgap : n ≤ a+b+y := by
    by_contra! h
    apply hsmall
    rw [List.cons_append,List.forall_mem_cons]
    refine ⟨h,?_⟩
    intro t ht
    have ht' := (List.pairwise_cons.mp (List.pairwise_cons.mp hys).2).1 t ht
    omega
  have hne' : vs ≠ [] := by
    rintro rfl
    have := later (us:=us) (b:=b) (y:=y) (c:=c) (zs:=zs) hs h₅ hne
    rw [List.sum_cons,List.sum_nil] at hcut'
    omega
  exact hd.not_ge (Shelf.across hn hab hgap hba hcb hc hbu hne hcv hne' hcut' hzs hz hf'')

end SquareLists
