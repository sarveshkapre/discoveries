module

public import ShiftProjection

@[expose] public section

/-! A forward census with one copy for each legal sequence of box additions.
Words encode strict partitions from shortest row to longest, offset by one. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}

instance instDecidableGood (v : Word) : Decidable (Good v) := by unfold Good; infer_instance

def bumps : Word → List Word
  | [] => []
  | a::t => ((a+1)::t) :: (bumps t).map (List.cons a)

def kids (v : Word) : List Word :=
  ((0::v)::bumps v).filter (fun u => decide (Good u))

def layer : ℕ → Word → List Word
  | 0, v => [v]
  | k+1, v => (kids v).flatMap (layer k)

def census (v : Word) (k : ℕ) := (layer k v).length
def total (q : Weight) (l : List Word) : ℤ := (l.map (fun t => q t.length)).sum

variable {u v : Word}

theorem mem_bumps : v ∈ bumps w ↔
    ∃ (t : Word) (x : ℕ) (r : Word), w=t++x::r ∧ v=t++(x+1)::r := by
  induction w generalizing v with
  | nil =>
    constructor
    · simp [bumps]
    · rintro ⟨t,x,r,h,_⟩
      simp at h
  | cons a w ih =>
    simp only [bumps, List.mem_cons,List.mem_map]
    constructor
    · rintro (rfl|⟨y,hy,rfl⟩)
      · exact ⟨[],a,w,rfl,rfl⟩
      · obtain ⟨t,x,r,rfl,rfl⟩ := ih.mp hy
        exact ⟨a::t,x,r,rfl,rfl⟩
    · rintro ⟨(_|⟨b,t⟩),x,r,h,rfl⟩
      · cases h
        exact .inl rfl
      · simp only [List.cons_append,List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .inr ⟨_,ih.mpr ⟨t,x,r,rfl,rfl⟩,rfl⟩

theorem mem_kids : v ∈ kids w ↔ (v=0::w ∨ v ∈ bumps w) ∧ Good v := by
  simp [kids]

theorem small_kid (s : Small m w) (e : v ∈ kids w) : Small (m+1) v := by
  rcases (mem_kids.mp e).1 with rfl|hh
  · exact small_cons.mpr ⟨Nat.zero_lt_succ m,s.weaken (by omega)⟩
  obtain ⟨t,x,r,rfl,rfl⟩ := mem_bumps.mp hh
  intro j hj
  rcases List.mem_append.mp hj with h|h
  · have := s j (by simp [h])
    omega
  rcases List.mem_cons.mp h with rfl|h
  · have := s x (by simp)
    omega
  · have := s j (by simp [h])
    omega

theorem layer_bound (g : Good w) (s : Small m w) (e : v ∈ layer n w) :
    Good v ∧ Small (m+n) v := by
  induction n generalizing w m with
  | zero =>
    simp only [layer,List.mem_singleton] at e
    subst v
    exact ⟨g,s⟩
  | succ n ih =>
    obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp e
    rw [show m+n.succ=m+1+n by omega]
    exact ih (mem_kids.mp ht).2 (small_kid s ht) hh

theorem bump_sum (v : Word) (f : Obs) : ((bumps v).map f).sum = adv 1 f v := by
  induction v generalizing f with
  | nil => simp [bumps,adv]
  | cons a t ih =>
    simp only [bumps,List.map_cons,List.sum_cons,List.map_map,adv]
    rw [ih]
    rfl

theorem bump_alt (h : Alt f) (g : Good w) (e : v ∈ bumps w) :
    Good v ∨ f v = 0 := by
  obtain ⟨t,x,r,rfl,rfl⟩ := mem_bumps.mp e
  obtain ⟨gt,gxr,c⟩ := List.pairwise_append.mp g
  obtain ⟨l,gr⟩ := List.pairwise_cons.mp gxr
  by_cases h0 : x+1 ∈ r
  · right
    have alt : Alt (fun v => f (t++v)) := by
      intro a b d u
      simpa only [List.append_assoc] using h (t++a) b d u
    exact alt.repeated h0
  · left
    apply List.pairwise_append.mpr
    refine ⟨gt,List.pairwise_cons.mpr ⟨?_,gr⟩,?_⟩
    · intro j hj
      have l' := l j hj
      have ne : j ≠ x+1 := fun e => h0 (e ▸ hj)
      omega
    · intro j hj k hk
      have := c j hj x (by simp)
      rcases List.mem_cons.mp hk with rfl|hr
      · exact Nat.lt_succ_of_lt this
      · exact c j hj k (by simp [hr])

theorem new_alt (h : Alt f) (g : Good w) : Good (0::w) ∨ f (0::w)=0 := by
  by_cases e : 0 ∈ w
  · exact .inr (h.repeated e)
  · refine .inl (good_cons.mpr ⟨?_,g⟩)
    intro i hi
    exact Nat.pos_of_ne_zero (fun eq => e (eq ▸ hi))

theorem legal_sum (h : Alt f) (g : Good w) : ((kids w).map f).sum = up f w := by
  have aux (l : List Word) (e : ∀ v ∈ l, Good v ∨ f v=0) :
      ((l.filter (fun t => decide (Good t))).map f).sum = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have r := ih (fun v hv => e _ (.tail _ hv))
      by_cases b : Good a
      · simp [b,r]
      · have z := (e a (by simp)).resolve_left b
        simp [b,z,r]
  unfold kids
  rw [aux _ (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · exact new_alt h g
    · exact bump_alt h g e)]
  rw [List.map_cons,List.sum_cons,bump_sum]
  rfl

@[simp] theorem total_nil (q : Weight) : total q [] = 0 := rfl
@[simp] theorem total_cons (q : Weight) (w : Word) (l : List Word) :
    total q (w::l) = q w.length + total q l := by simp [total]
theorem total_append (q : Weight) (l l' : List Word) :
    total q (l++l') = total q l + total q l' := by simp [total]

theorem along_layer (h : Alt f) (g : Good w) (k : ℕ) :
    walk k f w = ((layer k w).map f).sum := by
  induction k generalizing w with
  | zero => simp [walk,layer]
  | succ k ih =>
    rw [walk,← legal_sum (h.walk k) g,layer]
    have aux (l : List Word) (e : ∀ v ∈ l, Good v) :
        (l.map (walk k f)).sum = ((l.flatMap (layer k)).map f).sum := by
      induction l with
      | nil => simp
      | cons v l hh =>
        have hh' := hh (fun a ha => e a (.tail _ ha))
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append,ih (e v (by simp)),hh']
    exact aux _ (fun _ he => (mem_kids.mp he).2)

theorem census_sum (q : Weight) (g : Good w) (n : ℕ) :
    walk n (obs q) w = total q (layer n w) := by
  rw [along_layer (obs_alt q) g]
  unfold total
  congr 1
  apply List.map_congr_left
  intro v hv
  obtain ⟨d,s⟩ := bound w
  exact obs_inc _ (layer_bound g s hv).1

theorem total_one (l : List Word) : total (fun _ => 1) l = l.length := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [total_cons, ih,List.length_cons]; push_cast; ring

end Shift
