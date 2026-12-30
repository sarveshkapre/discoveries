module

public import QuetNewton

@[expose] public section

/-!
# Access at an arbitrary index, with proof

'seek' moves through the outermost blocks until one contains the target.
'descend' takes one binary search per level. Every comparison uses the
interpolated jump; no real-number estimates enter the algorithm.
-/

namespace Quet.Fast

/-- Binary search on a bracket. The last argument is a bound on its width. -/
def bisect (f : Inputs) (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | l, _, 0 => l
  | l, h, r+1 =>
    if h ≤ l+1 then l else
      let m := (l+h)/2
      if n < f m then bisect f n l m r else bisect f n m h r

lemma bisect_spec (f : Inputs) {l h r n : ℕ} (hw : h ≤ l+r+1)
    (hl : l < h) (h₁ : f l ≤ n) (h₂ : n < f h) :
    let t := bisect f n l h r
    t < h ∧ f t ≤ n ∧ n < f (t+1) := by
  induction r generalizing l h with
  | zero =>
    have : h = l+1 := by omega
    subst h
    exact ⟨hl,h₁,h₂⟩
  | succ r ih =>
    rw [bisect]
    split
    · have : h = l+1 := by omega
      subst h
      exact ⟨hl,h₁,h₂⟩
    dsimp only
    split
    · rename_i hm
      obtain ⟨ht,he⟩ := ih (l:=l) (h:=(l+h)/2) (by omega) (by omega) h₁ hm
      exact ⟨ht.trans (by omega),he⟩
    · rename_i hm
      exact ih (by omega) (by omega) (le_of_not_gt hm) h₂

/-- A block at level k contains the target. X supplies one extra iterate,
so the terminal coordinate gives the value at that target. -/
structure Frame (k n p : ℕ) (x : Inputs) : Prop where
  pos : 1 ≤ p
  known : ∀ i ≤ k, x i = tower (i+1) p
  lower : tower k p ≤ n

def into (j t : ℕ) (x : Inputs) : Array ℕ :=
  table (j+1) fun i => x (i+1) + fastJump (i+1) t x

def level (j : ℕ) (x : Inputs) (t : ℕ) : ℕ := x j + fastJump j t x

lemma Frame.level_eq {k n p : ℕ} {x : Inputs} (h : Frame k n p x)
    {j t : ℕ} (hj : j ≤ k) (ht : t ≤ inc p) :
    level j x t = tower j (a p+t) := by
  rw [level,h.known j hj,fastJump_eq,
    jump_correct j h.pos ht x (fun i hi => h.known i (by omega))]

def descend (n : ℕ) : ℕ → ℕ → Inputs → ℕ
  | 0, _, x => x 0
  | j+1, d, x =>
    let t := bisect (level j x) n 0 d d
    descend n j (x 0) (readAt (into j t x))

theorem descend_eq {k n p : ℕ} {x : Inputs} (h : Frame k n p x)
    (hu : n < tower k (p+1)) : descend n k (inc p) x = a n := by
  induction k generalizing p x with
  | zero =>
    have hl := h.lower
    simp only [tower] at hu hl
    have he : p = n := by omega
    rw [descend,h.known 0 le_rfl,he]
    rfl
  | succ j ih =>
    let t := bisect (level j x) n 0 (inc p) (inc p)
    have h₁ : level j x 0 ≤ n := by
      rw [h.level_eq (by omega) (Nat.zero_le _),Nat.add_zero]
      exact h.lower
    have h₂ : n < level j x (inc p) := by
      rw [h.level_eq (by omega) le_rfl,← step h.pos]
      exact hu
    have hp : 0 < inc p := (greatest h.pos).2 ⟨1,le_rfl,one.symm,h.pos⟩
    obtain ⟨ht,hlo,hhi⟩ := bisect_spec (level j x) (r:=inc p) (by omega) hp h₁ h₂
    change t < inc p at ht
    change level j x t ≤ n at hlo
    change n < level j x (t+1) at hhi
    rw [h.level_eq (by omega) ht.le] at hlo
    rw [h.level_eq (by omega) ht] at hhi
    have hv : Frame j n (a p+t) (readAt (into j t x)) := by
      refine ⟨h.pos.trans ((increasing.id_le _).trans (Nat.le_add_right _ _)),?_,hlo⟩
      intro i hi
      rw [into,table_lt (Nat.lt_succ_of_le hi)]
      exact h.level_eq (Nat.succ_le_succ hi) ht.le
    have hb := ih hv hhi
    rw [plateau_at h.pos ht] at hb
    rw [descend,h.known 0 (Nat.zero_le _)]
    exact hb

def previous (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => if v ≤ p then max v (previous p vs) else previous p vs

lemma previous_le {c p : ℕ} {vs : List ℕ} (h : ∀ v ∈ vs, v ≤ p → v ≤ c) :
    previous p vs ≤ c := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [previous]
    split
    · exact max_le (h _ (List.mem_cons_self ..) (by assumption)) ht
    · exact ht

lemma le_previous {v p : ℕ} {vs : List ℕ} (h : v ∈ vs) (hv : v ≤ p) :
    v ≤ previous p vs := by
  induction vs with
  | nil => simp at h
  | cons w vs ih =>
    rw [previous]
    rcases List.mem_cons.mp h with rfl|h
    · rw [ite_eq_left hv]
      exact le_max_left _ _
    · split
      · exact le_trans (ih h) (le_max_right _ _)
      · exact ih h

def History (p : ℕ) (vs : List ℕ) : Prop :=
  ∀ v, v ∈ vs ↔ ∃ i, 1 ≤ i ∧ i ≤ p ∧ v = a i

lemma History.previous_eq {p : ℕ} {vs : List ℕ} (h : History p vs) (hp : 1 ≤ p) :
    previous p vs = inc p := by
  apply le_antisymm
  · apply previous_le
    intro v hv hl
    obtain ⟨i,hi,_,he⟩ := (h v).mp hv
    exact (greatest hp).2 ⟨i,hi,he,hl⟩
  obtain ⟨i,hi,he,hl⟩ := (greatest hp).1
  exact le_previous ((h _).mpr ⟨i,hi,(increasing.id_le i).trans (he ▸ hl),he⟩) hl

lemma History.extend {p : ℕ} {vs : List ℕ} (h : History p vs) :
    History (p+1) (a (p+1) :: vs) := by
  intro v
  rw [List.mem_cons,h]
  constructor
  · rintro (he|⟨i,hi,hl,he⟩)
    · exact ⟨p+1,by omega,le_rfl,he⟩
    · exact ⟨i,hi,by omega,he⟩
  rintro ⟨i,hi,hl,he⟩
  by_cases ht : i = p+1
  · exact .inl (ht ▸ he)
  · exact .inr ⟨i,hi,by omega,he⟩

def advance (k d : ℕ) (x : Inputs) : Array ℕ := table (k+1) (fun i => level i x d)

def left (k p : ℕ) (x : Inputs) := if k = 0 then p else x (k-1)

def seek (k n : ℕ) : ℕ → ℕ → List ℕ → Inputs → ℕ
  | 0, _, _, _ => 0
  | r+1, p, vs, x =>
    let d := previous p vs
    let y := advance k d x
    if n < left k (p+1) (readAt y) then descend n k d x
    else seek k n r (p+1) (readAt y 0 :: vs) (readAt y)

lemma tower_id (k p : ℕ) : p ≤ tower k p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih => exact (increasing.id_le p).trans (ih (a p))

lemma Frame.advance_eq {k n p : ℕ} {x : Inputs} (h : Frame k n p x)
    (i : ℕ) (hi : i ≤ k) :
    readAt (advance k (inc p) x) i = tower (i+1) (p+1) := by
  rw [advance,table_lt (Nat.lt_succ_of_le hi)]
  rw [tower,step h.pos]
  exact h.level_eq hi le_rfl

theorem seek_eq {k n r p : ℕ} {vs : List ℕ} {x : Inputs} (h : Frame k n p x)
    (hv : History p vs) (hr : n < p+r) : seek k n r p vs x = a n := by
  induction r generalizing p vs x with
  | zero => have := (tower_id k p).trans h.lower; omega
  | succ r ih =>
    let y := readAt (advance k (inc p) x)
    have hs : left k (p+1) y = tower k (p+1) := by
      cases k with
      | zero => rfl
      | succ j => exact h.advance_eq j (Nat.le_succ j)
    have hy : y 0 = a (p+1) := h.advance_eq _ (Nat.zero_le _)
    rw [seek,hv.previous_eq h.pos]
    rw [hs]
    split
    · exact descend_eq h (by assumption)
    · rename_i hlo
      apply ih (x:=y) (p:=p+1) (vs:=y 0 :: vs)
      · exact ⟨by omega,h.advance_eq,le_of_not_gt hlo⟩
      · rw [hy]; exact hv.extend
      · omega

/-- A depth of zero gives an ordinary prefix computation. Any larger depth
performs a descent with the same exact result. -/
def value (n k : ℕ) := seek k n n 1 [1] (fun _ => 1)

@[simp] lemma tower_one (k : ℕ) : tower k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tower,one,ih]

theorem value_eq (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : value n k = a n := by
  apply seek_eq (by exact ⟨le_rfl,fun _ _ => (tower_one _).symm,by simpa using hn⟩) _ (by omega)
  intro v
  rw [List.mem_singleton]
  constructor
  · exact fun he => ⟨1,le_rfl,le_rfl,he.trans one.symm⟩
  rintro ⟨i,h₁,h₂,he⟩
  have : i = 1 := by omega
  rwa [this,one] at he

theorem value_of_rule {b : ℕ → ℕ} (hb : FollowsRule b) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) : value n k = b n := (value_eq k hn).trans (hb.unique hn).symm

end Quet.Fast
