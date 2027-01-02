import Sharing.Model.Arrival

/-! # One visible edge with two kinds of future

In arrival coordinates let Q = range m, C = m, D = m+1, X = m+2 and Y = m+3.
The dealer sees Q, then C, then D, and only the edge CD is visible.
The final four-path can be X-C-D-Y, D-C-X-a or C-D-X-a for any a in Q.
-/
namespace Arrival
open Finset

def edge (a b : ℕ) : Graph := fun i j ↦ (i = a ∧ j = b) ∨ (i = b ∧ j = a)

def chain (a b c d : ℕ) : Graph := fun i j ↦
  edge a b i j ∨ edge b c i j ∨ edge c d i j

theorem chain_wins (a b c d : ℕ) (S : Team) :
    wins (chain a b c d) S ↔
      (a ∈ S ∧ b ∈ S) ∨ (b ∈ S ∧ c ∈ S) ∨ (c ∈ S ∧ d ∈ S) := by
  constructor
  · rintro ⟨i,hi,j,hj,ee⟩
    rcases ee with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
    all_goals tauto
  · rintro (⟨ha,hb⟩|⟨hb,hc⟩|⟨hc,hd⟩)
    · exact ⟨a,ha,b,hb,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨b,hb,c,hc,Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩))⟩
    · exact ⟨c,hc,d,hd,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩

/-- On m+4 vertices, this is a four-vertex path plus m isolated vertices. -/
def block (m : ℕ) := chain (m+2) m (m+1) (m+3)

def path : Graph := fun i j ↦ i+1 = j ∨ j+1 = i

def cycle (n : ℕ) : Graph := fun i j ↦
  path i j ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)

theorem Fits.refl (G : Graph) (n : ℕ) : Fits G n G n :=
  ⟨id,fun _ h ↦ h,fun _ _ _ _ h ↦ h,fun _ _ _ _ ↦ Iff.rfl⟩

theorem path_in_cycle (n : ℕ) : Fits (cycle (n+1)) (n+1) path n := by
  refine ⟨id,fun _ h ↦ Nat.lt_succ_of_lt h,fun _ _ _ _ h ↦ h,?_⟩
  intro i j hi hj
  simp only [id, cycle]
  unfold path
  omega

/-- Use positions 0,1,2,3, then 5,7,...,2m+3. -/
theorem block_in_path {m n : ℕ} (h : 2*m+4 ≤ n) :
    Fits path n (block m) (m+4) := by
  let f i := if i < m then 2*i+5 else if i = m then 1 else
    if i = m+1 then 2 else if i = m+2 then 0 else 3
  have place (i) (hi : i < m+4) :
      (i < m ∧ f i = 2*i+5) ∨ (i = m ∧ f i = 1) ∨ (i = m+1 ∧ f i = 2) ∨
      (i = m+2 ∧ f i = 0) ∨ (i = m+3 ∧ f i = 3) := by
    unfold f
    split_ifs <;> omega
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    have := place i hi
    omega
  · intro i j hi hj eq
    have u := place i hi
    have v := place j hj
    omega
  · intro i j hi hj
    have u := place i hi
    have v := place j hj
    unfold path block chain edge
    omega

/-- p is a chosen endpoint of the first edge, r the other one. -/
def ends (m p r : ℕ) := (p = m ∧ r = m+1) ∨ (p = m+1 ∧ r = m)

theorem same_start {m p r a : ℕ} (hr : ends m p r) (ha : a < m) :
    agrees (chain r p (m+2) a) (block m) (m+2) := by
  intro i j hi hj
  unfold ends at hr
  unfold chain edge block
  unfold chain edge
  omega

/-- Realize r-p-X-a inside the same block. Only m+3 arrivals are needed.
The unused position becomes an isolate when the order is completed. -/
theorem connect {m p r a : ℕ} (hr : ends m p r) (ha : a < m) :
    Fits (block m) (m+4) (chain r p (m+2) a) (m+3) := by
  let f i := if i = r then m+2 else if i = p then m else
    if i = m+2 then m+1 else if i = a then m+3 else i
  unfold ends at hr
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    unfold f
    split_ifs <;> omega
  · intro i j hi hj eq
    unfold f at eq
    split_ifs at eq <;> omega
  · have pos (i) (hi : i < m+3) :
        (f i = m+2 ↔ i = r) ∧ (f i = m ↔ i = p) ∧
        (f i = m+1 ↔ i = m+2) ∧ (f i = m+3 ↔ i = a) := by
      unfold f
      split_ifs <;> omega
    intro i j hi hj
    rcases pos i hi with ⟨u,v,w,x⟩
    rcases pos j hj with ⟨u',v',w',x'⟩
    simp only [block, chain, edge, u,v,w,x,u',v',w',x']

end Arrival
