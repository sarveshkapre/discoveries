import Guard

namespace FactorPoset.Filter
open Multiset
variable {x y z s t : Bag} {w a b : ℕ} {D E : Finset Bag}

/-- Keep w separate (a = 1) or attach it to one distinct value a. -/
def ports (x : Bag) := insert 1 x.toFinset
def plug (w : ℕ) (x : Bag) (a : ℕ) : Bag := w*a ::ₘ x.erase a
def fan (w : ℕ) (x : Bag) : Finset Bag := (ports x).image (plug w x)
def spanW (w : ℕ) (D : Finset Bag) : Finset Bag := D.biUnion (fan w)
def score (w : ℕ) (x : Bag) : ℤ := ∑ t ∈ fan w x, value t

lemma no_one (h : High 1 x) : 1 ∉ x := fun d => (lt_irrefl _) (h _ d)
lemma start_port (h : High 1 x) : plug w x 1 = w ::ₘ x := by
  rw [plug,erase_of_notMem (no_one h),mul_one]

lemma through (hx : High 1 x) (z : Bag) (w : ℕ) :
    up (w ::ₘ x) z ↔ ∃ y, up x y ∧ z ∈ fan w y := by
  constructor
  · intro e
    rcases peel e with ⟨y,g,rfl⟩ | ⟨a,y,g,rfl⟩
    · exact ⟨y,g,Finset.mem_image.mpr ⟨1,Finset.mem_insert_self ..,start_port (high_mono hx g)⟩⟩
    · exact ⟨_,g,Finset.mem_image.mpr ⟨a,by simp [ports],by simp [plug]⟩⟩
  · rintro ⟨y,g,h⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_insert.mp ha with rfl | hm
    · rw [start_port (high_mono hx g)]
      exact stay g _
    obtain ⟨u,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp hm)
    rw [plug,erase_cons_head]
    exact (stay g w).tail (join _ _ _)

lemma span_cone (hx : High 1 x) (w : ℕ) :
    spanW w (cone x) = cone (w ::ₘ x) := by
  ext z
  simp only [spanW,Finset.mem_biUnion,mem_cone,through hx z w]

lemma undo_port (hx : High 1 x) (h : a ∈ ports x) :
    (if a = 1 then x.erase a else a ::ₘ x.erase a) = x := by
  split
  · subst a; exact erase_of_notMem (no_one hx)
  · exact cons_erase (mem_toFinset.mp ((Finset.mem_insert.mp h).resolve_left (by assumption)))

lemma unique_port (hw : 1<w) (hx : High 1 x) (hy : High 1 y) (f : Free w x)
    (ha : a ∈ ports x) (hb : b ∈ ports y) (he : plug w x a = plug w y b) :
    a = b ∧ x = y := by
  rcases cons_eq_cons.mp he with ⟨p,q⟩ | ⟨_,u,q,_⟩
  · have e := Nat.eq_of_mul_eq_mul_left (show 0<w by omega) p
    subst b
    refine ⟨rfl,?_⟩
    exact (undo_port hx ha).symm.trans (by rw [q, undo_port hy hb])
  · have mem : w*b ∈ x.erase a := by rw [q]; simp
    exact (f _ (mem_of_mem_erase mem) (dvd_mul_right _ _)).elim

lemma fan_unique (hw : 1<w) (hx : High 1 x) (hy : High 1 y) (f : Free w x)
    (hz : z ∈ fan w x) (hz' : z ∈ fan w y) : x = y := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hz'
  exact (unique_port hw hx hy f ha hb he.symm).2

theorem score_sum (hw : 1<w) (hd : ∀ y ∈ D, High 1 y ∧ Free w y) :
    ∑ y ∈ D, score w y = ∑ z ∈ spanW w D, value z := by
  unfold score spanW
  symm
  apply Finset.sum_biUnion
  intro x hx y hy hn
  exact Finset.disjoint_left.mpr fun _ hz ht =>
    hn (fan_unique hw (hd x hx).1 (hd y hy).1 (hd x hx).2 hz ht)

lemma score_eq (hw : 1<w) (hx : High 1 x) (hf : Free w x) :
    score w x = value (w ::ₘ x) + ∑ a ∈ x.toFinset, value (plug w x a) := by
  have hin : Set.InjOn (plug w x) ↑(ports x) :=
    fun _ ha _ hb he => (unique_port hw hx hx hf ha hb he).1
  simp only [score,fan,Finset.sum_image hin]
  rw [ports,Finset.sum_insert (by simpa using no_one hx), start_port hx]

theorem span_diff (hw : 1<w) (hd : ∀ y ∈ D, High 1 y) (he : ∀ y ∈ E, High 1 y)
    (hf : ∀ y ∈ D \ E, Free w y) :
    spanW w (D \ E) = spanW w D \ spanW w E := by
  ext z
  simp only [spanW, Finset.mem_biUnion,Finset.mem_sdiff]
  constructor
  · rintro ⟨x,⟨hx,hne⟩,hz⟩
    refine ⟨⟨x,hx,hz⟩,?_⟩
    rintro ⟨y,hy,hzy⟩
    exact hne ((fan_unique hw (hd _ hx) (he _ hy) (hf x (Finset.mem_sdiff.mpr ⟨hx,hne⟩)) hz hzy).symm ▸ hy)
  · rintro ⟨⟨x,hx,hz⟩,hn⟩
    exact ⟨x,⟨hx,fun hy => hn ⟨x,hy,hz⟩⟩,hz⟩

#print axioms score_sum
#print axioms span_diff
end FactorPoset.Filter
