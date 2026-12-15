import BagBridge
import GeneralDegree

namespace BoundedGreedy

variable {G h k x : ℕ}

theorem support_push (x : ℕ) (w : VectorN k) :
    support (push x w) = insert x (support w) := by
  ext y
  simp only [support,Finset.mem_image,Finset.mem_insert,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl (push_zero w)
    | succ i => exact Or.inr ⟨i,(push_succ w i).symm⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨0,push_zero w⟩
    · exact ⟨i.succ,push_succ w i⟩

def Regular (w : VectorN k) : Prop := Function.Injective w ∧ ∀ i, 0 < w i

theorem Regular.extend {w : VectorN k} (hw : Regular w) (hx : last w < x) :
    Regular (push x w) := by
  have hlt (i : Fin k) : w i < x :=
    (Finset.le_sup (f:=w) (Finset.mem_univ i)).trans_lt hx
  constructor
  · intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ j => simp [(hlt j).ne']
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [(hlt i).ne]
      | succ j => simp [hw.1.eq_iff]
  · intro i
    cases i using Fin.cases with
    | zero => simpa using Nat.lt_of_le_of_lt (Nat.zero_le _) hx
    | succ i => simpa using hw.2 i

theorem regular_weights (hG : 1 ≤ G) (hh : 1 ≤ h) (k : ℕ) :
    Regular (weights G h k) := by
  induction k with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih => exact ih.extend (next_good hh (prefix_good hG hh k)).1.1

theorem less_iff (w : VectorN k) (x : ℕ) :
    (∀ y ∈ insert 0 (support w), y < x) ↔ last w < x := by
  constructor
  · intro ht
    have h0 := ht 0 (Finset.mem_insert_self _ _)
    refine Nat.lt_of_le_of_lt ?_ (show x-1 < x by omega)
    apply Finset.sup_le
    intro i hi
    have := ht (w i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    omega
  · rintro hx y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · omega
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.le_sup (f:=w) hi).trans_lt hx

/-- The greedy rule stated solely in terms of cardinality-h multisets. -/
noncomputable def chooseBag (G h : ℕ) (L : List ℕ) :=
  sInf {x : ℕ | (∀ y ∈ L, y < x) ∧ BagGood G h (insert x L.toFinset)}

noncomputable def literal (G h : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k+1 => literal G h k ++ [chooseBag G h (literal G h k)]

theorem choose_eq {L : List ℕ} {w : VectorN k} (hw : Regular w)
    (hL : L.toFinset = insert 0 (support w)) : chooseBag G h L = next G h w := by
  unfold chooseBag next
  congr 1
  ext x
  have hs : (∀ y ∈ L, y < x) ↔ ∀ y ∈ L.toFinset, y < x := by simp
  simp only [Set.mem_ofPred_eq,hs,hL,less_iff,Allowed]
  by_cases hx : last w < x
  · have hr := hw.extend hx
    rw [good_iff_bag hr.1 hr.2,support_push,Finset.insert_comm x 0]
  · simp [hx]

theorem literal_spec (hG : 1 ≤ G) (hh : 1 ≤ h) (k : ℕ) :
    (literal G h k).toFinset = insert 0 (support (weights G h k)) ∧
    (literal G h k).getLastD 0 = gamma G h k := by
  induction k with
  | zero => simp [literal,support,weights]
  | succ k ih =>
    rw [literal,choose_eq (regular_weights hG hh k) ih.1,gamma_succ hG hh,
      weights,support_push,List.toFinset_append,ih.1]
    simp

theorem one_literal (h k : ℕ) : literal 1 h k = A369818.greedy h (k+1) := by
  induction k with
  | zero =>
    symm
    apply A369818.greedy_step (k:=0) (L:=[]) rfl (by simp)
    · simpa using (A369818.multiset_iff_signed h ∅ (by simp)).mpr (by simp)
    · omega
  | succ k ih =>
    rw [literal,ih]
    conv_rhs => rw [A369818.greedy]
    simp only [chooseBag,one_bag]

theorem gamma_one_eq (hh : 1 ≤ h) (k : ℕ) :
    gamma 1 h k = (A369818.greedy h (k+1)).getLastD 0 := by
  rw [← one_literal]
  exact (literal_spec (G:=1) le_rfl hh k).2.symm

theorem literal_exact_degree (hG : 1 ≤ G) (k : ℕ) :
    ∃ m > 0, ∃ N : ℕ, ∀ r : Fin m, ∃ P : Polynomial ℚ, P.natDegree=k ∧
      ∀ n ≥ N, n%m=r.val → ((literal G n (k+1)).getLastD 0:ℚ)=P.eval (n:ℚ) := by
  obtain ⟨m,hm,N,hP⟩ := exact_degree hG k
  refine ⟨m,hm,max N 1,?_⟩
  intro r
  obtain ⟨P,hdeg,hpoly⟩ := hP r
  refine ⟨P,hdeg,?_⟩
  intro n hn hr
  rw [(literal_spec hG ((le_max_right N 1).trans hn) (k+1)).2]
  exact hpoly n ((le_max_left N 1).trans hn) hr

end BoundedGreedy

#print axioms BoundedGreedy.gamma_one_eq
#print axioms BoundedGreedy.literal_exact_degree
