import FactorPoset

/-! Removing a principal filter from the top Möbius recurrence.
The unordered formulation is proved equivalent to the original list implementation. -/
namespace FactorPoset.Filter
open Relation Finset Multiset
abbrev Bag := Multiset ℕ
variable {x y z : Bag} {l : State}

def line (x : Bag) : State := x.sort (· ≤ ·)
def value (x : Bag) : ℤ := mobiusTop (line x)
def step (x y : Bag) : Prop :=
  ∃ a b : ℕ, ∃ r : Bag, x = a ::ₘ b ::ₘ r ∧ y = a*b ::ₘ r

abbrev up := ReflTransGen step
lemma join (a b : ℕ) (r : Bag) : step (a ::ₘ b ::ₘ r) (a*b ::ₘ r) :=
  ⟨a,b,r,rfl,rfl⟩

@[simp] theorem lined (x : Bag) : (↑(line x) : Bag) = x := sort_eq _ _
@[simp] theorem len_line (x : Bag) : (line x).length = Multiset.card x := Multiset.length_sort _
theorem line_coe (h : l.Pairwise (· ≤ ·)) : line l = l :=
  List.Perm.eq_of_pairwise' (pairwise_sort _ _) h (coe_eq_coe.mp (lined _))

lemma as_pair {i j : ℕ} (hi : i < j) (hj : j < l.length) :
    (l : Bag) = l[i] ::ₘ l[j] ::ₘ (↑((l.eraseIdx j).eraseIdx i) : Bag) := by
  have hh : i < (l.eraseIdx j).length := by rw [List.length_eraseIdx_of_lt hj]; omega
  have h : (l : Bag) = l[j] ::ₘ (↑(l.eraseIdx j) : Bag) :=
    coe_eq_coe.mpr (List.getElem_cons_eraseIdx_perm hj).symm
  have g : (↑(l.eraseIdx j) : Bag) = (l.eraseIdx j)[i] ::ₘ (↑((l.eraseIdx j).eraseIdx i) : Bag) :=
    coe_eq_coe.mpr (List.getElem_cons_eraseIdx_perm hh).symm
  rw [h,g,List.getElem_eraseIdx_of_lt hh hi,Multiset.cons_swap]

lemma read_merge {i j : ℕ} (hi : i < j) (hj : j < l.length) :
    (↑(mergeAt l i j) : Bag) = l[i]*l[j] ::ₘ (↑((l.eraseIdx j).eraseIdx i) : Bag) := by
  unfold mergeAt
  rw [coe_eq_coe.mpr (List.perm_insertionSort _ _)]
  simp [List.getElem?_eq_getElem (hi.trans hj), List.getElem?_eq_getElem hj]

theorem of_merge {w : State} (h : OneMerge l w) :
    step l w ∧ line w = w := by
  obtain ⟨i,j,hi,hj,rfl⟩ := oneMerge_iff.mp h
  exact ⟨⟨_,_,_,as_pair hi hj,read_merge hi hj⟩,
    line_coe (List.pairwise_insertionSort _ _)⟩

theorem to_merge (h : step l y) : OneMerge l (line y) := by
  obtain ⟨a,b,r,e,rfl⟩ := h
  have ha : a ∈ l := by rw [←Multiset.mem_coe,e]; simp
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp ha
  have rem : (↑(l.eraseIdx i) : Bag) = b ::ₘ r := by
    apply (cons_inj_right a).mp
    rw [←e,←ei]
    exact coe_eq_coe.mpr (List.getElem_cons_eraseIdx_perm hi)
  have hb : b ∈ l.eraseIdx i := by rw [←Multiset.mem_coe,rem]; simp
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hb
  apply oneMerge_iff.mpr
  have goal (s t : ℕ) (u : s < t) (v : t < l.length)
      (he : l[s] ::ₘ l[t] ::ₘ r = a ::ₘ b ::ₘ r)
      (hm : l[s]*l[t] = a*b) :
      mergeAt l s t = line (a*b ::ₘ r) := by
    have g := as_pair u v
    rw [e,← he,cons_inj_right,cons_inj_right] at g
    have h' := read_merge u v
    rw [hm,←g] at h'
    exact (line_coe (l := mergeAt l s t) (List.pairwise_insertionSort _ _)).symm.trans
      (congrArg line h')
  by_cases hj' : j < i
  · rw [List.getElem_eraseIdx_of_lt hj hj'] at ej
    exact ⟨j,i,hj',hi,goal j i hj' hi (by rw [ej,ei,Multiset.cons_swap]) (by rw [ej,ei,mul_comm])⟩
  · have hle := not_lt.mp hj'
    have lt : j+1 < l.length := by rw [List.length_eraseIdx_of_lt hi] at hj; omega
    rw [List.getElem_eraseIdx_of_ge hj hle] at ej
    exact ⟨i,j+1,by omega,lt,goal i (j+1) (by omega) lt (by rw [ei,ej]) (by rw [ei,ej])⟩

theorem to_up (h : up x y) : Coarsens (line x) (line y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (to_merge (by rw [lined]; exact e))

theorem of_up (h : Coarsens (line x) l) : up x l ∧ line l = l := by
  induction h with
  | refl => simp; exact .refl
  | tail _ e ih => exact ⟨ih.1.tail (of_merge e).1,(of_merge e).2⟩

def cone (x : Bag) : Finset Bag :=
  (depth (line x).length (line x)).image (fun w : State => (w : Bag))

@[simp] theorem mem_cone : y ∈ cone x ↔ up x y := by
  constructor
  · rintro h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    exact (of_up (mem_depth_sound hl)).1
  · exact fun h => mem_image.mpr ⟨line y,mem_depth_complete le_rfl (to_up h),lined y⟩

lemma fuel_stable (l : State) (f : ℕ) (hf : l.length ≤ f) :
    mobiusFuel f l = mobiusTop l := by
  induction l using (measure List.length).wf.induction generalizing f with
  | h l ih =>
    have go (g : ℕ) (hg : l.length ≤ g) :
        mobiusFuel g l = if l.length = 1 then 1 else -∑ w ∈ strictCoarsenings l, mobiusTop w := by
      cases g with
      | zero =>
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst l
        simp [mobiusFuel,strictCoarsenings,depth]
      | succ g =>
        rw [mobiusFuel]
        split
        · rfl
        congr 1
        apply sum_congr rfl
        intro w hw
        obtain ⟨hne,hc⟩ := mem_strictCoarsenings.mp hw
        have hs := coarsens_length_lt hc hne
        exact ih w hs g (by omega)
    exact (go f hf).trans (go _ le_rfl).symm

theorem cone_zero (hx : 2 ≤ Multiset.card x) : ∑ y ∈ cone x, value y = 0 := by
  let l := line x
  have hl : 2 ≤ l.length := by simpa [l] using hx
  have hmain : mobiusTop l = -∑ w ∈ strictCoarsenings l, mobiusTop w := by
    rw [←fuel_stable l (l.length+1) (by omega),mobiusFuel,if_neg (by omega : l.length ≠ 1)]
    congr 1
    apply sum_congr rfl
    exact fun w hw => fuel_stable w _ (coarsens_length_le (mem_strictCoarsenings.mp hw).2)
  let s := depth l.length l
  have canon (w : State) (h : w ∈ s) := (of_up (x:=x) (l:=w) (mem_depth_sound h)).2
  have inj : Set.InjOn (fun w : State => (w : Bag)) s := by
    intro a ha b hb e
    exact (canon a ha).symm.trans ((congrArg line e).trans (canon b hb))
  unfold cone
  rw [Finset.sum_image inj]
  calc
    _ = ∑ w ∈ s, mobiusTop w := sum_congr rfl (fun w hw => by unfold value; rw [canon w hw])
    _ = 0 := by
      rw [←Finset.add_sum_erase s mobiusTop (mem_depth_complete le_rfl (.refl : Coarsens l l)),hmain]
      exact neg_add_cancel _

theorem difference_zero (h : up x y) (hx : 2 ≤ Multiset.card x)
    (hy : 2 ≤ Multiset.card y) : ∑ z ∈ cone x \ cone y, value z = 0 := by
  have hs : cone y ⊆ cone x := fun _ hz => mem_cone.mpr (h.trans (mem_cone.mp hz))
  simpa [cone_zero hx,cone_zero hy] using (Finset.sum_sdiff (f:=value) hs)

#print axioms difference_zero
end FactorPoset.Filter
