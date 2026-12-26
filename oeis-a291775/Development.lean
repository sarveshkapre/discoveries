module

public import ProblemData

@[expose] public section

-- Sarvesh Kapre, 2026. Licensed under the Apache License, Version 2.0.
-- Lean 4.36 module port of a separately authored proof. The proposition replaces the reference to the upstream placeholder.

namespace Carpet

open Finset

abbrev Tile := ℤ × ℤ

inductive Site
  | nw | n | ne | e | se | s | sw | w
  deriving DecidableEq

instance : Fintype Site :=
  ⟨{.nw,.n,.ne,.e,.se,.s,.sw,.w}, by intro i; cases i <;> decide⟩

def Site.x : Site → ℤ
  | .nw | .sw | .w => 0
  | .n | .s => 1
  | .ne | .e | .se => 2

def Site.y : Site → ℤ
  | .nw | .n | .ne => 0
  | .w | .e => 1
  | .sw | .s | .se => 2

abbrev Vertex := Tile × Site

def point (p : Vertex) : Tile :=
  (3*p.1.1+p.2.x,3*p.1.2+p.2.y)

def tiles : ℕ → Finset Tile
  | 0 => {(0,0)}
  | n+1 => ((tiles n) ×ˢ (univ : Finset Site)).image point

def width (n : ℕ) : ℤ := 3^n

def vertices (S : Finset Tile) : Finset Vertex := S ×ˢ (univ : Finset Site)

@[simp] theorem mem_vertices {S : Finset Tile} {p : Vertex} :
    p ∈ vertices S ↔ p.1 ∈ S := by simp [vertices]

def adj (p q : Vertex) : Prop :=
  let a := point p
  let b := point q
  (a.2=b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1)) ∨
  (a.1=b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2))

def closed (p q : Vertex) : Prop := p=q ∨ adj p q

def Dominates (S : Finset Tile) (D : Finset Vertex) : Prop :=
  ∀ p ∈ vertices S, ∃ q ∈ D, closed p q

def Independent (D : Finset Vertex) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ¬ adj p q

theorem point_injective : Function.Injective point := by
  rintro ⟨⟨x,y⟩,i⟩ ⟨⟨a,b⟩,j⟩ h
  cases i <;> cases j <;> simp [point,Site.x,Site.y,Prod.mk.injEq] at h ⊢ <;> omega

@[simp] theorem tile_card (n : ℕ) : (tiles n).card=8^n := by
  induction n with
  | zero => simp [tiles]
  | succ n ih =>
      have hS : (univ : Finset Site).card = 8 := by decide
      rw [tiles,card_image_of_injective _ point_injective,card_product,ih,hS,pow_succ]

theorem fine_membership (n : ℕ) (x y : ℤ) :
    (x,y) ∈ tiles (n+1) ↔ (x/3,y/3) ∈ tiles n ∧ (x%3 ≠ 1 ∨ y%3 ≠ 1) := by
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,i⟩,hpi,he⟩ := mem_image.mp h
    have hp := (mem_product.mp hpi).1
    cases i <;> simp [point,Site.x,Site.y,Prod.mk.injEq] at he
    all_goals
      obtain ⟨hx,hy⟩ := he
      have hxd : x/3=a := by omega
      have hyd : y/3=b := by omega
      exact ⟨by rwa [hxd,hyd], by omega⟩
  · rintro ⟨hp,hnot⟩
    have hx : 0 ≤ x%3 ∧ x%3 < 3 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
    have hy : 0 ≤ y%3 ∧ y%3 < 3 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
    obtain ⟨i,hi,hj⟩ : ∃ i : Site, i.x=x%3 ∧ i.y=y%3 := by
      have px : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
      have py : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
      rcases px with hx'|hx'|hx' <;> rcases py with hy'|hy'|hy'
      · exact ⟨.nw,hx'.symm,hy'.symm⟩
      · exact ⟨.w,hx'.symm,hy'.symm⟩
      · exact ⟨.sw,hx'.symm,hy'.symm⟩
      · exact ⟨.n,hx'.symm,hy'.symm⟩
      · omega
      · exact ⟨.s,hx'.symm,hy'.symm⟩
      · exact ⟨.ne,hx'.symm,hy'.symm⟩
      · exact ⟨.e,hx'.symm,hy'.symm⟩
      · exact ⟨.se,hx'.symm,hy'.symm⟩
    refine mem_image.mpr ⟨((x/3,y/3),i),mem_product.mpr ⟨hp,mem_univ _⟩,?_⟩
    simp only [point,Prod.mk.injEq,hi,hj]
    omega

@[simp] theorem width_zero : width 0 = 1 := rfl

theorem width_succ (n : ℕ) : width (n+1) = 3*width n := by simp [width,pow_succ,mul_comm]

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem tile_bounds {n : ℕ} {p : Tile} (hp : p ∈ tiles n) :
    0 ≤ p.1 ∧ p.1 < width n ∧ 0 ≤ p.2 ∧ p.2 < width n := by
  obtain ⟨x,y⟩ := p
  induction n generalizing x y with
  | zero =>
      simp [tiles,Prod.mk.injEq] at hp
      simp [hp.1,hp.2]
  | succ n ih =>
      have hh := (fine_membership n x y).mp hp
      obtain ⟨a,b,c,d⟩ := ih (x/3) (y/3) hh.1
      change 0 ≤ x/3 at a
      change x/3 < width n at b
      change 0 ≤ y/3 at c
      change y/3 < width n at d
      simp only [width_succ]
      omega

theorem north_row (n : ℕ) (x : ℤ) (hx : 0 ≤ x ∧ x < width n) :
    (x,0)∈tiles n := by
  induction n generalizing x with
  | zero => simp [tiles,show x=0 by simp at hx; omega]
  | succ n ih =>
      rw [width_succ] at hx
      rw [fine_membership]
      exact ⟨by simpa using ih (x/3) (by omega), by simp⟩

theorem west_col (n : ℕ) (y : ℤ) (hy : 0 ≤ y ∧ y < width n) :
    (0,y)∈tiles n := by
  induction n generalizing y with
  | zero => simp [tiles,show y=0 by simp at hy; omega]
  | succ n ih =>
      rw [width_succ] at hy
      rw [fine_membership]
      exact ⟨by simpa using ih (y/3) (by omega), by simp⟩

def rotateTile (L : ℤ) (p : Tile) : Tile := (L-1-p.2,p.1)

def rotateSite : Site → Site
  | .nw => .ne | .n => .e | .ne => .se | .e => .s
  | .se => .sw | .s => .w | .sw => .nw | .w => .n

def rotate (L : ℤ) (p : Vertex) : Vertex := (rotateTile L p.1,rotateSite p.2)

theorem rotateTile_iff (n : ℕ) (x y : ℤ) :
    rotateTile (width n) (x,y) ∈ tiles n ↔ (x,y) ∈ tiles n := by
  induction n generalizing x y with
  | zero =>
      simp [rotateTile,tiles,Prod.mk.injEq]
      omega
  | succ n ih =>
      simp only [rotateTile, width_succ]
      rw [fine_membership,fine_membership]
      have hdiv : (3*width n-1-y)/3 = width n-1-y/3 := by omega
      have hmod : (3*width n-1-y)%3 = 2-y%3 := by omega
      rw [hdiv,hmod,← show rotateTile (width n) (x/3,y/3) = (_,_) from rfl,ih]
      exact ⟨fun h => ⟨h.1, by have := h.2; omega⟩, fun h => ⟨h.1, by have := h.2; omega⟩⟩

theorem point_rotate (L : ℤ) (p : Vertex) :
    point (rotate L p) = rotateTile (3*L) (point p) := by
  obtain ⟨⟨x,y⟩,site⟩ := p
  cases site <;> simp [point,rotate,rotateTile,rotateSite,Site.x,Site.y] <;> omega

theorem rotate_injective (L : ℤ) : Function.Injective (rotate L) := by
  intro p q h
  apply point_injective
  have hp := congrArg point h
  rw [point_rotate,point_rotate] at hp
  unfold rotateTile at hp
  exact Prod.ext (congrArg Prod.snd hp) (by have := congrArg Prod.fst hp; dsimp at this; omega)

theorem rotate_adj (L : ℤ) (p q : Vertex) : adj (rotate L p) (rotate L q) ↔ adj p q := by
  unfold adj
  simp only [point_rotate,rotateTile]
  omega

theorem rotate_closed (L : ℤ) (p q : Vertex) : closed (rotate L p) (rotate L q) ↔ closed p q := by
  simp only [closed,rotate_adj,(rotate_injective L).eq_iff]

end Carpet

namespace Carpet

open Finset

def star : Vertex → Finset Vertex
  | ((x,y),.nw) => {((x,y),.nw),((x,y),.n),((x,y),.w),((x-1,y),.ne),((x,y-1),.sw)}
  | ((x,y),.n) => {((x,y),.n),((x,y),.nw),((x,y),.ne),((x,y-1),.s)}
  | ((x,y),.ne) => {((x,y),.ne),((x,y),.n),((x,y),.e),((x+1,y),.nw),((x,y-1),.se)}
  | ((x,y),.e) => {((x,y),.e),((x,y),.ne),((x,y),.se),((x+1,y),.w)}
  | ((x,y),.se) => {((x,y),.se),((x,y),.e),((x,y),.s),((x+1,y),.sw),((x,y+1),.ne)}
  | ((x,y),.s) => {((x,y),.s),((x,y),.se),((x,y),.sw),((x,y+1),.n)}
  | ((x,y),.sw) => {((x,y),.sw),((x,y),.s),((x,y),.w),((x-1,y),.se),((x,y+1),.nw)}
  | ((x,y),.w) => {((x,y),.w),((x,y),.sw),((x,y),.nw),((x-1,y),.e)}

set_option maxHeartbeats 5000000 in
theorem mem_star {p q : Vertex} : q ∈ star p ↔ closed p q := by
  obtain ⟨⟨x,y⟩,i⟩ := p
  obtain ⟨⟨a,b⟩,j⟩ := q
  cases i <;> cases j <;>
    simp [star,closed,adj,point,Site.x,Site.y,Prod.mk.injEq] <;> omega

theorem closed_comm (p q : Vertex) : closed p q ↔ closed q p := by
  simp only [closed,adj]
  constructor <;> intro h <;> rcases h with h|h <;>
    first | exact Or.inl h.symm | exact Or.inr (by omega)

def midSides : Finset Site := {.n,.e,.s,.w}

def midpoints (S : Finset Tile) : Finset Vertex := S ×ˢ midSides

theorem mem_midpoints {S : Finset Tile} {p : Vertex} :
    p ∈ midpoints S ↔ p.1 ∈ S ∧ p.2 ∈ midSides := mem_product

theorem midpoints_subset (S : Finset Tile) : midpoints S ⊆ vertices S := by
  intro p hp
  exact mem_vertices.mpr (mem_midpoints.mp hp).1

theorem midpoint_card (S : Finset Tile) : (midpoints S).card = 4*S.card := by
  have h : midSides.card=4 := by decide
  rw [midpoints,card_product,h,mul_comm]

def mate : Vertex → Vertex
  | ((x,y),.n) => ((x,y-1),.s)
  | ((x,y),.e) => ((x+1,y),.w)
  | ((x,y),.s) => ((x,y+1),.n)
  | ((x,y),.w) => ((x-1,y),.e)
  | p => p

def candidates : Vertex → Finset Vertex
  | ((x,y),.nw) => {((x,y),.n),((x,y),.w)}
  | ((x,y),.ne) => {((x,y),.n),((x,y),.e)}
  | ((x,y),.se) => {((x,y),.s),((x,y),.e)}
  | ((x,y),.sw) => {((x,y),.s),((x,y),.w)}
  | p => {p,mate p}

theorem mem_candidate {p q : Vertex} (hq : q.2 ∈ midSides) :
    q ∈ candidates p ↔ q ∈ star p := by
  obtain ⟨⟨x,y⟩,i⟩ := p
  obtain ⟨⟨a,b⟩,j⟩ := q
  cases i <;> cases j <;>
    simp [star,candidates,midSides,mate,Prod.mk.injEq] at hq ⊢

def coverers (D : Finset Vertex) (p : Vertex) : Finset Vertex :=
  D.filter (fun q => q ∈ star p)

def coversM (S : Finset Tile) (q : Vertex) : Finset Vertex :=
  (midpoints S).filter (fun p => p ∈ star q)

theorem mem_coverers {D : Finset Vertex} {p q : Vertex} :
    q ∈ coverers D p ↔ q ∈ D ∧ closed p q :=
  mem_filter.trans (and_congr_right fun _ => mem_star)

theorem mem_coversM {S : Finset Tile} {p q : Vertex} :
    p ∈ coversM S q ↔ p ∈ midpoints S ∧ closed q p :=
  mem_filter.trans (and_congr_right fun _ => mem_star)

def short (S : Finset Tile) (D : Finset Vertex) : Finset Vertex :=
  D.filter (fun p => p.2 ∈ midSides ∧ mate p ∉ vertices S)

def excess (S : Finset Tile) (D : Finset Vertex) : Finset Vertex :=
  (midpoints S).filter (fun p => 2 ≤ (coverers D p).card)

theorem mem_short {S : Finset Tile} {D : Finset Vertex} {p : Vertex} :
    p ∈ short S D ↔ p ∈ D ∧ p.2 ∈ midSides ∧ mate p ∉ vertices S := mem_filter

theorem mem_excess {S : Finset Tile} {D : Finset Vertex} {p : Vertex} :
    p ∈ excess S D ↔ p ∈ midpoints S ∧ 2 ≤ (coverers D p).card := mem_filter

theorem short_subset {S : Finset Tile} {D : Finset Vertex} : short S D ⊆ D :=
  filter_subset _ _

theorem excess_of_two {S : Finset Tile} {D : Finset Vertex} {p q r : Vertex}
    (hp : p ∈ midpoints S) (hq : q ∈ D) (hr : r ∈ D)
    (hq' : closed p q) (hr' : closed p r) (hne : q ≠ r) : p ∈ excess S D := by
  apply mem_excess.mpr
  refine ⟨hp,?_⟩
  have hsub : ({q,r} : Finset Vertex) ⊆ coverers D p := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hr0
    · exact mem_coverers.mpr ⟨hq,hq'⟩
    · obtain rfl := mem_singleton.mp hr0
      exact mem_coverers.mpr ⟨hr,hr'⟩
  simpa [hne] using card_le_card hsub

theorem two_of_not_excess {S : Finset Tile} {D : Finset Vertex} {p q r : Vertex}
    (hp : p ∈ midpoints S) (h : p ∉ excess S D)
    (hq : q ∈ D) (hr : r ∈ D) (hq' : closed p q) (hr' : closed p r) : q=r := by
  by_contra! hh
  exact h (excess_of_two hp hq hr hq' hr' hh)

private theorem coversM_le_two (S : Finset Tile) (q : Vertex) : (coversM S q).card ≤ 2 := by
  have hsub : coversM S q ⊆ candidates q := by
    intro p hp
    obtain ⟨hm,hstar⟩ := mem_filter.mp hp
    exact (mem_candidate (mem_midpoints.mp hm).2).mpr hstar
  apply (card_le_card hsub).trans
  obtain ⟨⟨x,y⟩,i⟩ := q
  cases i <;> exact card_le_two

private theorem coversM_le_one {S : Finset Tile} {D : Finset Vertex} {q : Vertex}
    (hq : q∈short S D) : (coversM S q).card ≤ 1 := by
  obtain ⟨_,hMid,hNo⟩ := mem_short.mp hq
  have hc : candidates q = {q,mate q} := by
    obtain ⟨⟨x,y⟩,i⟩ := q
    cases i <;> simp [midSides,candidates] at hMid ⊢
  have hSub : coversM S q ⊆ {q} := by
    intro p hp
    obtain ⟨hpm,hps⟩ := mem_filter.mp hp
    have hpc := (mem_candidate (mem_midpoints.mp hpm).2).mpr hps
    rw [hc,mem_insert,mem_singleton] at hpc
    rcases hpc with rfl|rfl
    · exact mem_singleton_self _
    · exact False.elim (hNo (midpoints_subset S hpm))
  exact (card_le_card hSub).trans (by simp)

theorem defect_budget {S : Finset Tile} {D : Finset Vertex}
    (hD : Dominates S D) : 4*S.card + (short S D).card + (excess S D).card ≤ 2*D.card := by
  classical
  let M := midpoints S
  have hCnt : ∑ p ∈ M, (coverers D p).card = ∑ q ∈ D, (coversM S q).card := by
    simp only [coverers,coversM,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro p _
    simp only [mem_star, closed_comm p q]
  have hLower : M.card+(excess S D).card ≤ ∑ p ∈ M, (coverers D p).card := by
    have hM : M.card = ∑ _ ∈ M, 1 := by simp
    rw [hM,excess,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    obtain ⟨q,hq,hclose⟩ := hD p (midpoints_subset S hp)
    have hm : 1 ≤ (coverers D p).card := card_pos.mpr ⟨q,mem_coverers.mpr ⟨hq,hclose⟩⟩
    split_ifs <;> omega
  have hUpper : (∑ q ∈ D, (coversM S q).card)+(short S D).card ≤ 2*D.card := by
    have hD' : 2*D.card = ∑ _ ∈ D, 2 := by simp [mul_comm]
    rw [hD',short,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    split_ifs with h
    · have h1 := coversM_le_one (mem_short.mpr ⟨hq,h⟩)
      omega
    · have h2 := coversM_le_two S q
      omega
  change (midpoints S).card + (excess S D).card ≤ _ at hLower
  rw [midpoint_card,hCnt] at hLower
  omega


end Carpet

namespace Carpet

open Finset

def northShort (L : ℤ) (p : Vertex) : Prop :=
  (p.1.2 = 0 ∧ p.2 = .n) ∨ p = ((0,0),.w) ∨ p = ((L-1,0),.e)

def northExcess (L : ℤ) (p : Vertex) : Prop :=
  p.1.2 = 0 ∧
    (p.2 = .n ∨ (p.2 = .e ∧ p.1.1 < L-1) ∨ (p.2 = .w ∧ 0 < p.1.1))

private theorem north_contradiction (n : ℕ) {D : Finset Vertex}
    (hSub : D ⊆ vertices (tiles n)) (hDom : Dominates (tiles n) D)
    (noS : ∀ p ∈ short (tiles n) D, ¬ northShort (width n) p)
    (noE : ∀ p ∈ excess (tiles n) D, ¬ northExcess (width n) p) : False := by
  let L := width n
  have hL : 0 < L := width_pos n
  have above (x : ℤ) (site : Site) : ((x,-1),site) ∉ vertices (tiles n) := by
    intro h
    have h0 := (tile_bounds (mem_vertices.mp h)).2.2.1
    change 0 ≤ (-1:ℤ) at h0
    omega
  have left (y : ℤ) (site : Site) : ((-1,y),site) ∉ vertices (tiles n) := by
    intro h
    have h0 := (tile_bounds (mem_vertices.mp h)).1
    change 0 ≤ (-1:ℤ) at h0
    omega
  have right (y : ℤ) (site : Site) : ((L,y),site) ∉ vertices (tiles n) := by
    intro h
    have h0 := (tile_bounds (mem_vertices.mp h)).2.1
    change L < L at h0
    omega
  have shortN (x : ℤ) : ((x,0),.n) ∉ D := by
    intro h
    apply noS _ (mem_short.mpr ⟨h, by simp [midSides], ?_⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact above x .s
  have shortW : ((0,0),.w) ∉ D := by
    intro h
    apply noS _ (mem_short.mpr ⟨h, by simp [midSides], ?_⟩)
    · exact Or.inr (Or.inl rfl)
    · exact left 0 .e
  have shortE : ((L-1,0),.e) ∉ D := by
    intro h
    apply noS _ (mem_short.mpr ⟨h, by simp [midSides], ?_⟩)
    · exact Or.inr (Or.inr rfl)
    · simpa [mate] using right 0 .w
  have row (x : ℤ) (hx : 0 ≤ x ∧ x < L) (site : Site) :
      ((x,0),site) ∈ vertices (tiles n) := mem_vertices.mpr (north_row n x hx)
  have notBoth (x : ℤ) (hx : 0 ≤ x ∧ x < L) (hnw : ((x,0),.nw) ∈ D) :
      ((x,0),.ne) ∉ D := by
    intro hne
    have hMid : ((x,0),.n) ∈ midpoints (tiles n) :=
      mem_midpoints.mpr ⟨north_row n x hx,by simp [midSides]⟩
    apply noE _ (excess_of_two hMid hnw hne (mem_star.mp ?_) (mem_star.mp ?_) (by simp))
    · exact ⟨rfl,Or.inl rfl⟩
    · simp [star]
    · simp [star]
  have firstNW : ((0,0),.nw) ∈ D := by
    obtain ⟨q,hq,h⟩ := hDom _ (row 0 ⟨by omega,hL⟩ .nw)
    have hh := mem_star.mpr h
    simp only [star,mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (shortN 0 hq).elim
    · exact (shortW hq).elim
    · exact (left 0 .ne (hSub hq)).elim
    · exact (above 0 .sw (hSub hq)).elim
  have lastNE : ((L-1,0),.ne) ∈ D := by
    obtain ⟨q,hq,h⟩ := hDom _ (row (L-1) ⟨by omega,by omega⟩ .ne)
    have hh := mem_star.mpr h
    simp only [star,mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (shortN (L-1) hq).elim
    · exact (shortE hq).elim
    · apply (right 0 .nw).elim
      simpa using hSub hq
    · exact (above (L-1) .se (hSub hq)).elim
  have nextNW (x : ℤ) (hx : 0 ≤ x) (hxl : x+1 < L) (hw : ((x,0),.nw) ∈ D) :
      ((x+1,0),.nw) ∈ D := by
    by_contra hnw
    have hne := notBoth x ⟨hx,by omega⟩ hw
    have he : ((x,0),.e) ∈ D := by
      obtain ⟨q,hq,h⟩ := hDom _ (row x ⟨hx,by omega⟩ .ne)
      have hh := mem_star.mpr h
      simp only [star,mem_insert,mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl
      · exact (hne hq).elim
      · exact (shortN x hq).elim
      · exact hq
      · exact (hnw hq).elim
      · exact (above x .se (hSub hq)).elim
    have hw' : ((x+1,0),.w) ∈ D := by
      obtain ⟨q,hq,h⟩ := hDom _ (row (x+1) ⟨by omega,hxl⟩ .nw)
      have hh := mem_star.mpr h
      simp only [star,mem_insert,mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl
      · exact (hnw hq).elim
      · exact (shortN (x+1) hq).elim
      · exact hq
      · apply hne.elim
        simpa using hq
      · exact (above (x+1) .sw (hSub hq)).elim
    have hMid : ((x,0),.e) ∈ midpoints (tiles n) :=
      mem_midpoints.mpr ⟨north_row n x ⟨hx,by omega⟩,by simp [midSides]⟩
    apply noE _ (excess_of_two hMid he hw' (Or.inl rfl) (mem_star.mp ?_) (by simp))
    · exact ⟨rfl,Or.inr (Or.inl ⟨rfl,by change x < L-1; omega⟩)⟩
    · simp [star]
  have allNW (i : ℕ) (hi : (i:ℤ) < L) : (((i:ℤ),0),.nw) ∈ D := by
    induction i with
    | zero => exact firstNW
    | succ i ih =>
      have ih0 := ih (by omega)
      exact nextNW i (by omega) (by omega) ih0
  have hLast : ((L-1,0),.nw) ∈ D := by
    have h := allNW (L-1).toNat (by omega)
    have hcast : ↑(L-1).toNat = L-1 := Int.toNat_of_nonneg (by omega)
    simpa only [hcast] using h
  exact notBoth (L-1) ⟨by omega,by omega⟩ hLast lastNE

theorem north_needs_defect (n : ℕ) {D : Finset Vertex}
    (hSub : D ⊆ vertices (tiles n)) (hDom : Dominates (tiles n) D) :
    (∃ p ∈ short (tiles n) D, northShort (width n) p) ∨
    (∃ p ∈ excess (tiles n) D, northExcess (width n) p) := by
  classical
  by_contra! h
  exact north_contradiction n hSub hDom h.1 h.2


end Carpet

namespace Carpet

open Finset

theorem rotate_surj (L : ℤ) : Function.Surjective (rotate L) := by
  rintro ⟨⟨x,y⟩,i⟩
  refine ⟨rotate L (rotate L (rotate L ((x,y),i))),?_⟩
  cases i <;> simp [rotate,rotateTile,rotateSite]

@[simp] theorem rotate_vertices (n : ℕ) (p : Vertex) :
    rotate (width n) p ∈ vertices (tiles n) ↔ p ∈ vertices (tiles n) := by
  obtain ⟨⟨x,y⟩,i⟩ := p
  simpa only [mem_vertices,rotate] using rotateTile_iff n x y

@[simp] theorem rotate_midSides (L : ℤ) (p : Vertex) :
    (rotate L p).2 ∈ midSides ↔ p.2 ∈ midSides := by
  obtain ⟨⟨x,y⟩,i⟩ := p
  cases i <;> simp [rotate,rotateSite,midSides]

@[simp] theorem rotate_midpoints (n : ℕ) (p : Vertex) :
    rotate (width n) p ∈ midpoints (tiles n) ↔ p ∈ midpoints (tiles n) := by
  rw [mem_midpoints,mem_midpoints,rotate_midSides]
  obtain ⟨⟨x,y⟩,i⟩ := p
  exact and_congr (rotateTile_iff n x y) Iff.rfl

theorem mate_rotate (L : ℤ) (p : Vertex) : mate (rotate L p) = rotate L (mate p) := by
  obtain ⟨⟨x,y⟩,i⟩ := p
  cases i <;> simp [mate,rotate,rotateSite,rotateTile,Prod.mk.injEq] <;> omega

def turnSet (n : ℕ) (D : Finset Vertex) : ℕ → Finset Vertex
  | 0 => D
  | k+1 => (turnSet n D k).image (rotate (width n))

def turn (L : ℤ) : ℕ → Vertex → Vertex
  | 0,p => p
  | k+1,p => rotate L (turn L k p)

@[simp] theorem in_rotate_image (L : ℤ) (D : Finset Vertex) (p : Vertex) :
    rotate L p ∈ D.image (rotate L) ↔ p ∈ D := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    rwa [(rotate_injective L) he] at hq
  · intro h
    exact mem_image.mpr ⟨p,h,rfl⟩

theorem coverers_rotate (n : ℕ) (D : Finset Vertex) (p : Vertex) :
    coverers (D.image (rotate (width n))) (rotate (width n) p) =
      (coverers D p).image (rotate (width n)) := by
  ext q
  obtain ⟨r,rfl⟩ := rotate_surj (width n) q
  simp only [mem_coverers,in_rotate_image,rotate_closed]

theorem turn_surj (L : ℤ) (k : ℕ) : Function.Surjective (turn L k) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih => exact (rotate_surj L).comp ih

@[simp] theorem turn_mem (n : ℕ) (D : Finset Vertex) (k : ℕ) (p : Vertex) :
    turn (width n) k p ∈ turnSet n D k ↔ p ∈ D := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [turn,turnSet,in_rotate_image,ih]

@[simp] theorem turn_short (n : ℕ) (D : Finset Vertex) (k : ℕ) (p : Vertex) :
    turn (width n) k p ∈ short (tiles n) (turnSet n D k) ↔ p ∈ short (tiles n) D := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [turn,turnSet,mem_short,mem_short] at *
      simp only [in_rotate_image,rotate_midSides,mate_rotate,rotate_vertices]
      exact ih

@[simp] theorem turn_excess (n : ℕ) (D : Finset Vertex) (k : ℕ) (p : Vertex) :
    turn (width n) k p ∈ excess (tiles n) (turnSet n D k) ↔ p ∈ excess (tiles n) D := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [turn,turnSet,mem_excess,mem_excess] at *
      simp only [rotate_midpoints,coverers_rotate,card_image_of_injective _ (rotate_injective _)]
      exact ih

@[simp] theorem turn_card (n : ℕ) (D : Finset Vertex) (k : ℕ) :
    (turnSet n D k).card=D.card := by
  induction k with
  | zero => rfl
  | succ k ih => simp [turnSet,card_image_of_injective _ (rotate_injective _),ih]

theorem turn_subset (n : ℕ) {D : Finset Vertex} (k : ℕ) (h : D ⊆ vertices (tiles n)) :
    turnSet n D k ⊆ vertices (tiles n) := by
  induction k with
  | zero => exact h
  | succ k ih =>
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact (rotate_vertices n p).mpr (ih hp)

theorem turn_dom (n : ℕ) {D : Finset Vertex} (k : ℕ) (h : Dominates (tiles n) D) :
    Dominates (tiles n) (turnSet n D k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
      intro q hq
      obtain ⟨p,rfl⟩ := rotate_surj (width n) q
      obtain ⟨r,hr,hpr⟩ := ih p ((rotate_vertices n p).mp hq)
      refine ⟨rotate (width n) r, mem_image.mpr ⟨r,hr,rfl⟩,?_⟩
      exact (rotate_closed _ _ _).mpr hpr


end Carpet

namespace Carpet

open Finset

noncomputable def shortSides (L : ℤ) (p : Vertex) : Finset (Fin 4) := by
  classical
  exact univ.filter (fun i => northShort L (turn L i.val p))

noncomputable def excessSides (L : ℤ) (p : Vertex) : Finset (Fin 4) := by
  classical
  exact univ.filter (fun i => northExcess L (turn L i.val p))

theorem mem_shortSides (L : ℤ) (p : Vertex) (i : Fin 4) :
    i ∈ shortSides L p ↔ northShort L (turn L i.val p) := by
  classical
  simp [shortSides]

theorem mem_excessSides (L : ℤ) (p : Vertex) (i : Fin 4) :
    i ∈ excessSides L p ↔ northExcess L (turn L i.val p) := by
  classical
  simp [excessSides]

def cornerTile (L : ℤ) (p : Tile) : Prop :=
  (p.1 = 0 ∨ p.1 = L-1) ∧ (p.2 = 0 ∨ p.2 = L-1)

private theorem short_card_at (L : ℤ) (p : Vertex) :
    (shortSides L p).card =
      (if (0 : Fin 4) ∈ shortSides L p then 1 else 0) +
      (if (1 : Fin 4) ∈ shortSides L p then 1 else 0) +
      (if (2 : Fin 4) ∈ shortSides L p then 1 else 0) +
      (if (3 : Fin 4) ∈ shortSides L p then 1 else 0) := by
  classical
  simp only [shortSides,card_filter,Fin.sum_univ_succ,Fin.sum_univ_zero,
    mem_filter,mem_univ,true_and,add_zero,add_assoc]
  rfl

private theorem excess_card_at (L : ℤ) (p : Vertex) :
    (excessSides L p).card =
      (if (0 : Fin 4) ∈ excessSides L p then 1 else 0) +
      (if (1 : Fin 4) ∈ excessSides L p then 1 else 0) +
      (if (2 : Fin 4) ∈ excessSides L p then 1 else 0) +
      (if (3 : Fin 4) ∈ excessSides L p then 1 else 0) := by
  classical
  simp only [excessSides,card_filter,Fin.sum_univ_succ,Fin.sum_univ_zero,
    mem_filter,mem_univ,true_and,add_zero,add_assoc]
  rfl

set_option maxHeartbeats 2500000 in
theorem short_sides_geometry (L : ℤ) (x y : ℤ) (i : Site) (hL : 3 ≤ L)
    (_hx : 0 ≤ x) (_hx' : x < L) (_hy : 0 ≤ y) (_hy' : y < L) :
    (shortSides L ((x,y),i)).card ≤ 2 ∧
    ((shortSides L ((x,y),i)).card = 2 → cornerTile L (x,y)) := by
  classical
  rw [short_card_at]
  cases i <;> simp [mem_shortSides,turn,rotate,rotateTile,rotateSite,northShort,
    cornerTile,Prod.mk.injEq] <;> split_ifs <;> omega

set_option maxHeartbeats 2500000 in
theorem excess_sides_geometry (L : ℤ) (x y : ℤ) (i : Site) (hL : 3 ≤ L)
    (_hx : 0 ≤ x) (_hx' : x < L) (_hy : 0 ≤ y) (_hy' : y < L) :
    (excessSides L ((x,y),i)).card ≤ 1 := by
  classical
  rw [excess_card_at]
  cases i <;> simp [mem_excessSides,turn,rotate,rotateTile,rotateSite,northExcess] <;>
    split_ifs <;> omega

theorem nw_short_sides (L : ℤ) (hL : 3 ≤ L) :
    shortSides L ((0,0),.n) = ({0,1} : Finset (Fin 4)) ∧
    shortSides L ((0,0),.w) = ({0,1} : Finset (Fin 4)) := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [mem_shortSides,turn,rotate,rotateTile,rotateSite,northShort,Prod.mk.injEq] <;>
    omega

end Carpet

namespace Carpet

open Finset

abbrev corner (site : Site) : Vertex := ((0,0),site)
abbrev eastTile (site : Site) : Vertex := ((1,0),site)
abbrev southTile (site : Site) : Vertex := ((0,1),site)

private theorem width_at_least_three (n : ℕ) (hn : 1 ≤ n) : 3 ≤ width n := by
  cases n with
  | zero => omega
  | succ n =>
      rw [width_succ]
      have := width_pos n
      omega

private theorem notch_absent (n : ℕ) (hn : 1 ≤ n) : (1,1) ∉ tiles n := by
  cases n with
  | zero => omega
  | succ n => simp [fine_membership]

private theorem no_outside {n : ℕ} {D : Finset Vertex}
    (hsub : D ⊆ vertices (tiles n)) {p : Vertex}
    (h : p.1.1 < 0 ∨ p.1.2 < 0) : p ∉ D := by
  intro hp
  have hb := tile_bounds (mem_vertices.mp (hsub hp))
  omega

private theorem no_second_coverer {n : ℕ} {D : Finset Vertex}
    (hex : excess (tiles n) D = ∅) {p q r : Vertex}
    (htile : p.1 ∈ tiles n) (hmid : p.2 ∈ midSides)
    (hq : q ∈ D) (hq' : q ∈ star p) (hr' : r ∈ star p)
    (hne : q ≠ r) : r ∉ D := by
  intro hr
  have h := excess_of_two (mem_midpoints.mpr ⟨htile,hmid⟩) hq hr
    (mem_star.mp hq') (mem_star.mp hr') hne
  simp [hex] at h

private theorem corner_coverer {n : ℕ} {D : Finset Vertex} {p : Vertex}
    (hdom : Dominates (tiles n) D) (hp : p.1 ∈ tiles n) :
    ∃ q ∈ D, q ∈ star p := by
  obtain ⟨q,hq,hclosed⟩ := hdom p (mem_vertices.mpr hp)
  exact ⟨q,hq,mem_star.mpr hclosed⟩

theorem corner_north_contradiction (n : ℕ) (hn : 1 ≤ n) {D : Finset Vertex}
    (hsub : D ⊆ vertices (tiles n)) (hdom : Dominates (tiles n) D)
    (hex : excess (tiles n) D = ∅)
    (hN : corner .n ∈ D) (hW : corner .w ∉ D)
    (hNextN : eastTile .n ∉ D) (hNextS : eastTile .s ∉ D) : False := by
  have hcorner : ((0,0) : Tile) ∈ tiles n := north_row n 0 ⟨le_rfl,width_pos n⟩
  have hnext : ((1,0) : Tile) ∈ tiles n :=
    north_row n 1 ⟨by decide,by have := width_at_least_three n hn; omega⟩
  have hNW : corner .nw ∉ D :=
    no_second_coverer (p := corner .n) hex hcorner (by decide)
      hN (by decide) (by decide) (by decide)
  have hNE : corner .ne ∉ D :=
    no_second_coverer (p := corner .n) hex hcorner (by decide)
      hN (by decide) (by decide) (by decide)
  have hSW : corner .sw ∈ D := by
    obtain ⟨q,hq,hstar⟩ := corner_coverer (p := corner .w) hdom hcorner
    simp only [star,mem_insert,mem_singleton] at hstar
    rcases hstar with rfl | rfl | rfl | rfl
    · exact (hW hq).elim
    · exact hq
    · exact (hNW hq).elim
    · exact (no_outside hsub (by decide) hq).elim
  have hSE : corner .se ∉ D :=
    no_second_coverer (p := corner .s) hex hcorner (by decide)
      hSW (by decide) (by decide) (by decide)
  obtain ⟨q,hq,hstar⟩ := corner_coverer (p := corner .e) hdom hcorner
  have hpair : q = corner .e ∨ q = eastTile .w := by
    simp only [star,mem_insert,mem_singleton] at hstar
    rcases hstar with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hNE hq).elim
    · exact (hSE hq).elim
    · exact Or.inr rfl
  have hNextNW : eastTile .nw ∉ D := by
    rcases hpair with rfl | rfl <;>
      exact no_second_coverer (p := eastTile .w) hex hnext (by decide)
        hq (by decide) (by decide) (by decide)
  have hNextSW : eastTile .sw ∉ D := by
    rcases hpair with rfl | rfl <;>
      exact no_second_coverer (p := eastTile .w) hex hnext (by decide)
        hq (by decide) (by decide) (by decide)
  have hNextNE : eastTile .ne ∈ D := by
    obtain ⟨r,hr,hstar⟩ := corner_coverer (p := eastTile .n) hdom hnext
    simp only [star,mem_insert,mem_singleton] at hstar
    rcases hstar with rfl | rfl | rfl | rfl
    · exact (hNextN hr).elim
    · exact (hNextNW hr).elim
    · exact hr
    · exact (no_outside hsub (by decide) hr).elim
  have hNextSE : eastTile .se ∈ D := by
    obtain ⟨r,hr,hstar⟩ := corner_coverer (p := eastTile .s) hdom hnext
    simp only [star,mem_insert,mem_singleton] at hstar
    rcases hstar with rfl | rfl | rfl | rfl
    · exact (hNextS hr).elim
    · exact hr
    · exact (hNextSW hr).elim
    · exact (notch_absent n hn (mem_vertices.mp (hsub hr))).elim
  exact no_second_coverer (p := eastTile .e) hex hnext (by decide)
    hNextNE (by decide) (by decide) (by decide) hNextSE

theorem corner_west_contradiction (n : ℕ) (hn : 1 ≤ n) {D : Finset Vertex}
    (hsub : D ⊆ vertices (tiles n)) (hdom : Dominates (tiles n) D)
    (hex : excess (tiles n) D = ∅)
    (hW : corner .w ∈ D) (hN : corner .n ∉ D)
    (hNextW : southTile .w ∉ D) (hNextE : southTile .e ∉ D) : False := by
  have hcorner : ((0,0) : Tile) ∈ tiles n := north_row n 0 ⟨le_rfl,width_pos n⟩
  have hnext : ((0,1) : Tile) ∈ tiles n :=
    west_col n 1 ⟨by decide,by have := width_at_least_three n hn; omega⟩
  have hNW : corner .nw ∉ D :=
    no_second_coverer (p := corner .w) hex hcorner (by decide)
      hW (by decide) (by decide) (by decide)
  have hSW : corner .sw ∉ D :=
    no_second_coverer (p := corner .w) hex hcorner (by decide)
      hW (by decide) (by decide) (by decide)
  have hNE : corner .ne ∈ D := by
    obtain ⟨q,hq,hstar⟩ := corner_coverer (p := corner .n) hdom hcorner
    simp only [star,mem_insert,mem_singleton] at hstar
    rcases hstar with rfl | rfl | rfl | rfl
    · exact (hN hq).elim
    · exact (hNW hq).elim
    · exact hq
    · exact (no_outside hsub (by decide) hq).elim
  have hSE : corner .se ∉ D :=
    no_second_coverer (p := corner .e) hex hcorner (by decide)
      hNE (by decide) (by decide) (by decide)
  obtain ⟨q,hq,hstar⟩ := corner_coverer (p := corner .s) hdom hcorner
  have hpair : q = corner .s ∨ q = southTile .n := by
    simp only [star,mem_insert,mem_singleton] at hstar
    rcases hstar with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hSE hq).elim
    · exact (hSW hq).elim
    · exact Or.inr rfl
  have hNextNW : southTile .nw ∉ D := by
    rcases hpair with rfl | rfl <;>
      exact no_second_coverer (p := southTile .n) hex hnext (by decide)
        hq (by decide) (by decide) (by decide)
  have hNextNE : southTile .ne ∉ D := by
    rcases hpair with rfl | rfl <;>
      exact no_second_coverer (p := southTile .n) hex hnext (by decide)
        hq (by decide) (by decide) (by decide)
  have hNextSW : southTile .sw ∈ D := by
    obtain ⟨r,hr,hstar⟩ := corner_coverer (p := southTile .w) hdom hnext
    simp only [star,mem_insert,mem_singleton] at hstar
    rcases hstar with rfl | rfl | rfl | rfl
    · exact (hNextW hr).elim
    · exact hr
    · exact (hNextNW hr).elim
    · exact (no_outside hsub (by decide) hr).elim
  have hNextSE : southTile .se ∈ D := by
    obtain ⟨r,hr,hstar⟩ := corner_coverer (p := southTile .e) hdom hnext
    simp only [star,mem_insert,mem_singleton] at hstar
    rcases hstar with rfl | rfl | rfl | rfl
    · exact (hNextE hr).elim
    · exact (hNextNE hr).elim
    · exact hr
    · exact (notch_absent n hn (mem_vertices.mp (hsub hr))).elim
  exact no_second_coverer (p := southTile .s) hex hnext (by decide)
    hNextSW (by decide) (by decide) (by decide) hNextSE

end Carpet

namespace Carpet

open Finset

private theorem width_ge_three (n : ℕ) (hn : 1 ≤ n) : 3 ≤ width n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [width_succ]
    have := width_pos n
    omega

noncomputable def coveredSides (L : ℤ) : Sum Vertex Vertex → Finset (Fin 4)
  | .inl p => shortSides L p
  | .inr p => excessSides L p

private theorem all_sides (n : ℕ) {D : Finset Vertex}
    (hSub : D ⊆ vertices (tiles n)) (hDom : Dominates (tiles n) D) :
    ((short (tiles n) D).disjSum (excess (tiles n) D)).biUnion
      (coveredSides (width n)) = univ := by
  ext i
  simp only [mem_univ,iff_true]
  rcases north_needs_defect n (turn_subset n i.val hSub) (turn_dom n i.val hDom) with
    ⟨q,hq,hNorth⟩ | ⟨q,hq,hNorth⟩
  · obtain ⟨p,rfl⟩ := turn_surj (width n) i.val q
    exact mem_biUnion.mpr ⟨Sum.inl p,inl_mem_disjSum.mpr ((turn_short n D i.val p).mp hq),
      (mem_shortSides _ _ _).mpr hNorth⟩
  · obtain ⟨p,rfl⟩ := turn_surj (width n) i.val q
    exact mem_biUnion.mpr ⟨Sum.inr p,inr_mem_disjSum.mpr ((turn_excess n D i.val p).mp hq),
      (mem_excessSides _ _ _).mpr hNorth⟩

private theorem small_geometry (n : ℕ) (hn : 1 ≤ n) {D : Finset Vertex}
    (hSub : D ⊆ vertices (tiles n)) (hDom : Dominates (tiles n) D)
    (hSmall : D.card ≤ 2*(tiles n).card+1) :
    (short (tiles n) D).card = 2 ∧ excess (tiles n) D = ∅ ∧
      ∀ p ∈ short (tiles n) D, cornerTile (width n) p.1 := by
  classical
  let A := short (tiles n) D
  let B := excess (tiles n) D
  let defects := A.disjSum B
  let sides := coveredSides (width n)
  have hL := width_ge_three n hn
  have hA (p : Vertex) (hp : p ∈ A) :
      (shortSides (width n) p).card ≤ 2 ∧
        ((shortSides (width n) p).card = 2 → cornerTile (width n) p.1) := by
    obtain ⟨⟨x,y⟩,i⟩ := p
    obtain ⟨hx,hx',hy,hy'⟩ := tile_bounds (mem_vertices.mp (hSub (short_subset hp)))
    exact short_sides_geometry _ _ _ _ hL hx hx' hy hy'
  have hB (p : Vertex) (hp : p ∈ B) : (excessSides (width n) p).card ≤ 1 := by
    obtain ⟨⟨x,y⟩,i⟩ := p
    obtain ⟨hx,hx',hy,hy'⟩ := tile_bounds (mem_midpoints.mp (mem_excess.mp hp).1).1
    exact excess_sides_geometry _ _ _ _ hL hx hx' hy hy'
  have hBound (x : Sum Vertex Vertex) (hx : x ∈ defects) : (sides x).card ≤ 2 := by
    cases x with
    | inl p => exact (hA p (inl_mem_disjSum.mp hx)).1
    | inr p => exact (hB p (inr_mem_disjSum.mp hx)).trans (by decide)
  have hDef : defects.card ≤ 2 := by
    have h := defect_budget hDom
    change 4*(tiles n).card+A.card+B.card ≤ 2*D.card at h
    change (A.disjSum B).card ≤ _
    rw [card_disjSum]
    omega
  have hSum : 4 ≤ ∑ x ∈ defects, (sides x).card := by
    have h := card_biUnion_le (s := defects) (t := sides)
    change ((A.disjSum B).biUnion (coveredSides (width n))).card ≤ _ at h
    rw [all_sides n hSub hDom] at h
    simpa using h
  have hFull (x : Sum Vertex Vertex) (hx : x ∈ defects) : (sides x).card = 2 := by
    have hs := sum_erase_add defects (fun y => (sides y).card) hx
    have hr := sum_le_card_nsmul (defects.erase x) (fun y => (sides y).card) 2
      (fun y hy => hBound y (mem_of_mem_erase hy))
    simp only [card_erase_of_mem hx,nsmul_eq_mul,Nat.cast_id] at hr
    have := hBound x hx
    omega
  have hEmpty : B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have he := hFull (.inr p) (inr_mem_disjSum.mpr hp)
    change (excessSides (width n) p).card = 2 at he
    have := hB p hp
    omega
  refine ⟨?_,hEmpty,?_⟩
  · have h := sum_le_card_nsmul defects (fun x => (sides x).card) 2 hBound
    simp only [nsmul_eq_mul,Nat.cast_id] at h
    have hc : defects.card = 2 := by omega
    simpa [defects,hEmpty] using hc
  · intro p hp
    exact (hA p hp).2 (hFull (.inl p) (inl_mem_disjSum.mpr hp))

private theorem outside_absent (n : ℕ) (p : Vertex) (h : p.1.1 < 0 ∨ p.1.2 < 0) :
    p ∉ vertices (tiles n) := by
  intro hp
  have ht := tile_bounds (mem_vertices.mp hp)
  omega

private theorem no_nw_defect (n : ℕ) (hn : 1 ≤ n) {D : Finset Vertex}
    (hSub : D ⊆ vertices (tiles n)) (hDom : Dominates (tiles n) D)
    (hSmall : D.card ≤ 2*(tiles n).card+1) :
    ((0,0),.n) ∉ D ∧ ((0,0),.w) ∉ D := by
  classical
  let N : Vertex := ((0,0),.n)
  let W : Vertex := ((0,0),.w)
  let A := short (tiles n) D
  let B := excess (tiles n) D
  obtain ⟨hCard,hEx,hAtCorner⟩ := small_geometry n hn hSub hDom hSmall
  have hL := width_ge_three n hn
  have hN (h : N ∈ D) : N ∈ A :=
    mem_short.mpr ⟨h,by decide,outside_absent n _ (Or.inr (by decide))⟩
  have hW (h : W ∈ D) : W ∈ A :=
    mem_short.mpr ⟨h,by decide,outside_absent n _ (Or.inl (by decide))⟩
  have notBoth (h : N ∈ D) (h' : W ∈ D) : False := by
    have h2 : ({Sum.inl N,Sum.inl W} : Finset (Sum Vertex Vertex)) = A.disjSum B := by
      apply eq_of_subset_of_card_le
      · intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact inl_mem_disjSum.mpr (hN h)
        · obtain rfl := mem_singleton.mp hq
          exact inl_mem_disjSum.mpr (hW h')
      · rw [card_disjSum]
        change (short (tiles n) D).card + (excess (tiles n) D).card ≤ _
        rw [hCard,hEx]
        decide
    have hAll := all_sides n hSub hDom
    change (A.disjSum B).biUnion (coveredSides (width n)) = univ at hAll
    obtain ⟨hsN,hsW⟩ := nw_short_sides (width n) hL
    change shortSides (width n) N = _ at hsN
    change shortSides (width n) W = _ at hsW
    rw [← h2] at hAll
    simp [coveredSides,hsN,hsW] at hAll
    have hb : (2:Fin 4) ∈ (univ : Finset (Fin 4)) := mem_univ _
    rw [← hAll] at hb
    exact (by decide : (2:Fin 4) ∉ ({0,1} : Finset (Fin 4))) hb
  have hole : (1,1) ∉ tiles n := by
    cases n with
    | zero => omega
    | succ n => simp [fine_membership]
  have notCorner (p : Vertex) (hp : ¬ cornerTile (width n) p.1)
      (hm : p.2 ∈ midSides) (ho : mate p ∉ vertices (tiles n)) : p ∉ D := by
    intro h
    exact hp (hAtCorner p (mem_short.mpr ⟨h,hm,ho⟩))
  have eastNot : ¬ cornerTile (width n) (1,0) := by
    simp [cornerTile]
    omega
  have southNot : ¬ cornerTile (width n) (0,1) := by
    simp [cornerTile]
    omega
  constructor
  · intro h
    apply corner_north_contradiction n hn hSub hDom hEx h (notBoth h)
    · exact notCorner ((1,0),.n) eastNot (by decide) (outside_absent n _ (Or.inr (by decide)))
    · exact notCorner ((1,0),.s) eastNot (by decide) (fun hp => hole (mem_vertices.mp hp))
  · intro h
    apply corner_west_contradiction n hn hSub hDom hEx h (fun h' => notBoth h' h)
    · exact notCorner ((0,1),.w) southNot (by decide) (outside_absent n _ (Or.inl (by decide)))
    · exact notCorner ((0,1),.e) southNot (by decide) (fun hp => hole (mem_vertices.mp hp))

theorem domination_lower (n : ℕ) (hn : 1 ≤ n) {D : Finset Vertex}
    (hSub : D ⊆ vertices (tiles n)) (hDom : Dominates (tiles n) D) :
    2*8^n+2 ≤ D.card := by
  classical
  by_contra! h
  have hSmall : D.card ≤ 2*(tiles n).card+1 := by rw [tile_card]; omega
  obtain ⟨_,hEx,hCorner⟩ := small_geometry n hn hSub hDom hSmall
  rcases north_needs_defect n hSub hDom with ⟨p,hp,hSide⟩ | ⟨p,hp,_⟩
  · have hD := short_subset hp
    have hRot : (turnSet n D 3).card ≤ 2*(tiles n).card+1 := by rwa [turn_card]
    have h0 := no_nw_defect n hn hSub hDom hSmall
    have h3 := no_nw_defect n hn (turn_subset n 3 hSub) (turn_dom n 3 hDom) hRot
    rcases hSide with hN | hW | hE
    · obtain ⟨⟨x,y⟩,i⟩ := p
      obtain ⟨rfl,rfl⟩ : y = 0 ∧ i = .n := hN
      have hx : x=0 ∨ x=width n-1 := (hCorner _ hp).1
      rcases hx with rfl|rfl
      · exact h0.1 hD
      · have hr := (turn_mem n D 3 ((width n-1,0),.n)).mpr hD
        exact h3.2 (by simpa [turn,rotate,rotateTile,rotateSite] using hr)
    · exact h0.2 (hW ▸ hD)
    · have hr := (turn_mem n D 3 ((width n-1,0),.e)).mpr (hE ▸ hD)
      exact h3.1 (by simpa [turn,rotate,rotateTile,rotateSite] using hr)
  · simp [hEx] at hp


end Carpet

namespace Carpet

open Finset

private theorem west_or_north (n : ℕ) (x y : ℤ) (hp : (x,y) ∈ tiles n)
    (hne : (x,y) ≠ ((0,0) : Tile)) :
    (x-1,y) ∈ tiles n ∨ (x,y-1) ∈ tiles n := by
  induction n generalizing x y with
  | zero => exact (hne (by simpa [tiles] using hp)).elim
  | succ n ih =>
      obtain ⟨hcoarse,hsite⟩ := (fine_membership n x y).mp hp
      rw [fine_membership, fine_membership]
      by_cases hx : x % 3 = 0
      · by_cases hy : y % 3 = 0
        · have hcoarse_ne : (x/3,y/3) ≠ ((0,0) : Tile) := by
            intro heq
            simp only [Prod.mk.injEq] at heq
            apply hne
            exact Prod.ext (by omega) (by omega)
          rcases ih (x/3) (y/3) hcoarse hcoarse_ne with hwest | hnorth
          · left
            rw [show (x-1)/3 = x/3-1 by omega]
            exact ⟨hwest, by omega⟩
          · right
            rw [show (y-1)/3 = y/3-1 by omega]
            exact ⟨hnorth, by omega⟩
        · right
          rw [show (y-1)/3 = y/3 by omega]
          exact ⟨hcoarse, by omega⟩
      · by_cases hhole : x % 3 = 2 ∧ y % 3 = 1
        · right
          rw [show (y-1)/3 = y/3 by omega]
          exact ⟨hcoarse, by omega⟩
        · left
          rw [show (x-1)/3 = x/3 by omega]
          exact ⟨hcoarse, by omega⟩

private theorem halfturn_mem (n : ℕ) (x y : ℤ) :
    (width n-1-x,width n-1-y) ∈ tiles n ↔ (x,y) ∈ tiles n :=
  (rotateTile_iff n (width n-1-y) x).trans (rotateTile_iff n x y)

private theorem east_or_south (n : ℕ) (x y : ℤ) (hp : (x,y) ∈ tiles n)
    (hne : (x,y) ≠ (width n-1,width n-1)) :
    (x+1,y) ∈ tiles n ∨ (x,y+1) ∈ tiles n := by
  have hturned := (halfturn_mem n x y).mpr hp
  have hturned_ne : (width n-1-x,width n-1-y) ≠ ((0,0) : Tile) := by
    intro heq
    simp only [Prod.mk.injEq] at heq
    apply hne
    exact Prod.ext (by omega) (by omega)
  rcases west_or_north n _ _ hturned hturned_ne with hwest | hnorth
  · left
    apply (halfturn_mem n (x+1) y).mp
    rwa [show width n-1-(x+1) = width n-1-x-1 by omega]
  · right
    apply (halfturn_mem n x (y+1)).mp
    rwa [show width n-1-(y+1) = width n-1-y-1 by omega]

private theorem origin_mem (n : ℕ) : ((0,0) : Tile) ∈ tiles n :=
  north_row n 0 ⟨le_rfl,width_pos n⟩

private theorem far_corner_mem (n : ℕ) : (width n-1,width n-1) ∈ tiles n := by
  simpa using (halfturn_mem n 0 0).mpr (origin_mem n)

/-- Select opposite corners of each small tile and the two exposed outer corners. -/
def upperSet (n : ℕ) : Finset Vertex :=
  insert ((0,0),.nw) (insert ((width n-1,width n-1),.se) (tiles n ×ˢ {Site.ne,Site.sw}))

@[simp] theorem upper_card (n : ℕ) : (upperSet n).card = 2 * 8^n + 2 := by
  have hse : ((width n-1,width n-1),Site.se) ∉ tiles n ×ˢ {Site.ne,Site.sw} := by
    simp
  have hnw : (((0,0),Site.nw) : Vertex) ∉
      insert ((width n-1,width n-1),Site.se) (tiles n ×ˢ {Site.ne,Site.sw}) := by
    simp
  have hs : ({Site.ne,Site.sw} : Finset Site).card = 2 := by decide
  rw [upperSet, card_insert_of_notMem hnw, card_insert_of_notMem hse, card_product, tile_card, hs]
  omega

theorem upper_subset (n : ℕ) : upperSet n ⊆ vertices (tiles n) := by
  intro p hp
  rw [mem_vertices]
  simp only [upperSet,mem_insert] at hp
  rcases hp with rfl | rfl | hp
  · exact origin_mem n
  · exact far_corner_mem n
  · exact (mem_product.mp hp).1

private theorem upper_ne {n : ℕ} {t : Tile} (ht : t ∈ tiles n) :
    (t,Site.ne) ∈ upperSet n := by simp [upperSet,ht]

private theorem upper_sw {n : ℕ} {t : Tile} (ht : t ∈ tiles n) :
    (t,Site.sw) ∈ upperSet n := by simp [upperSet,ht]

theorem upper_dominates (n : ℕ) : Dominates (tiles n) (upperSet n) := by
  rintro ⟨⟨x,y⟩,site⟩ hp
  have htile : (x,y) ∈ tiles n := mem_vertices.mp hp
  cases site with
  | nw =>
      by_cases ht : (x,y) = ((0,0) : Tile)
      · exact ⟨((0,0),.nw), by simp [upperSet],
          Or.inl (congrArg (fun p => (p,Site.nw)) ht)⟩
      · rcases west_or_north n x y htile ht with hwest | hnorth
        · exact ⟨((x-1,y),.ne), upper_ne hwest,
            Or.inr (by simp [adj,point,Site.x,Site.y]; omega)⟩
        · exact ⟨((x,y-1),.sw), upper_sw hnorth,
            Or.inr (by simp [adj,point,Site.x,Site.y]; omega)⟩
  | n =>
      exact ⟨((x,y),.ne), upper_ne htile, Or.inr (by simp [adj,point,Site.x,Site.y]; omega)⟩
  | ne => exact ⟨((x,y),.ne), upper_ne htile, Or.inl rfl⟩
  | e =>
      exact ⟨((x,y),.ne), upper_ne htile, Or.inr (by simp [adj,point,Site.x,Site.y])⟩
  | se =>
      by_cases ht : (x,y) = (width n-1,width n-1)
      · exact ⟨((width n-1,width n-1),.se), by simp [upperSet],
          Or.inl (congrArg (fun p => (p,Site.se)) ht)⟩
      · rcases east_or_south n x y htile ht with heast | hsouth
        · exact ⟨((x+1,y),.sw), upper_sw heast,
            Or.inr (by simp [adj,point,Site.x,Site.y]; omega)⟩
        · exact ⟨((x,y+1),.ne), upper_ne hsouth,
            Or.inr (by simp [adj,point,Site.x,Site.y]; omega)⟩
  | s =>
      exact ⟨((x,y),.sw), upper_sw htile, Or.inr (by simp [adj,point,Site.x,Site.y])⟩
  | sw => exact ⟨((x,y),.sw), upper_sw htile, Or.inl rfl⟩
  | w =>
      exact ⟨((x,y),.sw), upper_sw htile, Or.inr (by simp [adj,point,Site.x,Site.y]; omega)⟩

theorem upper_independent (n : ℕ) : Independent (upperSet n) := by
  rintro ⟨⟨x,y⟩,firstSite⟩ hp ⟨⟨a,b⟩,secondSite⟩ hq hadj
  have hfirst : (x,y) ∈ tiles n := mem_vertices.mp (upper_subset n hp)
  have hsecond : (a,b) ∈ tiles n := mem_vertices.mp (upper_subset n hq)
  have hb₁ := tile_bounds hfirst
  have hb₂ := tile_bounds hsecond
  simp only [upperSet,mem_insert,mem_product,mem_singleton,Prod.mk.injEq] at hp hq
  rcases hp with ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨_,rfl | rfl⟩ <;>
    rcases hq with ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨_,rfl | rfl⟩ <;>
    simp [adj,point,Site.x,Site.y] at hadj <;>
    dsimp at hb₁ hb₂ <;> omega

end Carpet

namespace Carpet

open Finset OMA.S_oeis_a291775

private theorem cells_tiles (n : ℕ) : cells n = tiles n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cells,ih,tiles]
    ext q
    constructor
    · intro h
      obtain ⟨⟨p,d⟩,hd,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hd⟩ := mem_product.mp hd
      simp only [offsets,mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact mem_image.mpr ⟨(p,.nw),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨(p,.n),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨(p,.ne),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨(p,.e),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨(p,.se),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨(p,.s),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨(p,.sw),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨(p,.w),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩
    · intro h
      obtain ⟨⟨p,i⟩,hp,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(p,(i.x,i.y)),
        mem_product.mpr ⟨(mem_product.mp hp).1,by
          change (i.x,i.y) ∈ offsets
          cases i <;> decide⟩,rfl⟩

private theorem cells_map (n : ℕ) : cells (n+1) = (vertices (tiles n)).image point := by
  rw [cells_tiles,tiles,vertices]

private theorem closed_of_cells {p q : Vertex} (h : point p = point q ∨
    adjacent (point p) (point q)) : closed p q :=
  h.imp (fun he => point_injective he) id

private theorem cells_of_closed {p q : Vertex} (h : closed p q) :
    point p = point q ∨ adjacent (point p) (point q) :=
  h.imp (congrArg point) id

theorem exact_carpet_minimum (level : ℕ) (h : 2 ≤ level) :
    exactMinimum level (2^(3*level-2)+2) := by
  classical
  have hl : level-1+1 = level := by omega
  let n := level-1
  change n+1 = level at hl
  have hn : 1 ≤ n := by omega
  have size : 2^(3*level-2)+2 = 2*8^n+2 := by
    rw [← hl,show 3*(n+1)-2 = 3*n+1 by omega,pow_succ,pow_mul]
    norm_num [Nat.mul_comm]
  rw [size,← hl]
  constructor
  · intro D hSub hDom
    rw [cells_map] at hSub
    let P := (vertices (tiles n)).filter (fun p => point p ∈ D)
    have hMap : P.image point = D := by
      ext q
      constructor
      · intro hq
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
        exact (mem_filter.mp hp).2
      · intro hq
        obtain ⟨p,hp,rfl⟩ := mem_image.mp (hSub hq)
        exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hq⟩,rfl⟩
    have hP : Dominates (tiles n) P := by
      intro p hp
      obtain ⟨c,hc,hAdj⟩ := hDom _ (by rw [cells_map]; exact mem_image.mpr ⟨p,hp,rfl⟩)
      rw [← hMap] at hc
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
      exact ⟨q,hq,closed_of_cells hAdj⟩
    rw [← hMap,card_image_of_injective _ point_injective]
    exact domination_lower n hn (filter_subset _ _) hP
  · refine ⟨(upperSet n).image point,?_,?_,?_,?_⟩
    · rw [cells_map]
      exact image_subset_image (upper_subset n)
    · intro c hc
      rw [cells_map] at hc
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
      obtain ⟨q,hq,hAdj⟩ := upper_dominates n p hp
      exact ⟨point q,mem_image.mpr ⟨q,hq,rfl⟩,cells_of_closed hAdj⟩
    · intro a ha b hb hab
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
      exact upper_independent n p hp q hq hab
    · rw [card_image_of_injective _ point_injective,upper_card]

end Carpet

theorem OMA.solution : OMA.S_oeis_a291775.RegistryClaim :=
  Carpet.exact_carpet_minimum

