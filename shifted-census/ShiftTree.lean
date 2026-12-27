module

public import ShiftDistance
public import ShiftBinary

@[expose] public section

/-! A truncation is compared up to arbitrary permutations of the children
at each vertex. There are no labels on edges or vertices. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

def Twin : ℕ → Word → Word → Prop
  | 0, _, _ => True
  | n+1, u, v => ∃ l, l.Perm (kids v) ∧ List.Forall₂ (Twin n) (kids u) l

theorem Twin.trim (h : Twin n u v) (b : k ≤ n) : Twin k u v := by
  induction k generalizing n u v with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨l,p,m⟩ := h
      exact ⟨l,p,m.imp (fun _ _ e => ih e (by omega))⟩

theorem Twin.eval (h : Twin (n+1) u v) (f g : Obs)
    (e : ∀ t ∈ kids u, ∀ z ∈ kids v, Twin n t z → f t = g z) :
    ((kids u).map f).sum = ((kids v).map g).sum := by
  have aux {a b : List Word} (m : List.Forall₂ (Twin n) a b)
      (x : a ⊆ kids u) (y : b ⊆ kids v) : (a.map f).sum = (b.map g).sum := by
    induction m with
    | nil => rfl
    | cons h _ ih =>
      have r := ih (fun _ ht => x (.tail _ ht)) (fun _ ht => y (.tail _ ht))
      simp only [List.map_cons,List.sum_cons,r,
        e _ (x (.head _)) _ (y (.head _)) h]
  obtain ⟨l,p,m⟩ := h
  exact (aux m (fun _ ht => ht) (fun _ ht => p.mem_iff.mp ht)).trans
    (p.map g).sum_eq

theorem Twin.walk_eq (h : Twin n u v) (gu : Good u) (gv : Good v)
    (a : Alt f) (one : ∀ w, Good w → f w=1) :
    walk n f u = walk n f v := by
  induction n generalizing u v with
  | zero => rw [walk,one u gu,one v gv]
  | succ n ih =>
    rw [walk,←legal_sum (a.walk n) gu,←legal_sum (a.walk n) gv]
    exact h.eval _ _ (fun _ ht _ hz e => ih e (mem_kids.mp ht).2 (mem_kids.mp hz).2)

theorem Twin.census_eq (h : Twin n u v) (gu : Good u) (gv : Good v) :
    census u n = census v n := by
  have r := h.walk_eq gu gv (obs_alt (fun _ => 1)) (fun _ g => obs_inc _ g)
  rw [census_sum _ gu,census_sum _ gv,total_one,total_one] at r
  exact Int.ofNat_inj.mp r

theorem Twin.parity (h : Twin (2^k) u v) (gu : Good u) (gv : Good v)
    (su : Small (2^k-1) u) (sv : Small (2^k-1) v) : oddI u.length = oddI v.length := by
  have x := parity_layer k gu su
  have y := parity_layer k gv sv
  rw [h.census_eq gu gv] at x
  have z := x.symm.trans y
  unfold Int.ModEq oddI at z
  unfold oddI
  split <;> split <;> omega

def mask (i : ℤ) (f : Obs) : Obs := fun t => if oddI t.length = i then 0 else f t

theorem Alt.mask_sum (a : Alt f) (gu : Good u) :
    ((kids u).map (mask (oddI u.length) f)).sum = f (0::u) := by
  have e (l : List Word) (h : ∀ t ∈ l, t.length=u.length) :
      (l.map (mask (oddI u.length) f)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      have r := ih (fun _ he => h _ (.tail _ he))
      rw [List.map_cons,List.sum_cons,r,mask,h _ (by simp),if_pos rfl,add_zero]
  have z := e ((bumps u).filter (fun t => decide (Good t)))
    (fun _ h => bumps_length (List.mem_of_mem_filter h))
  have o : oddI (0::u).length ≠ oddI u.length := by
    rw [List.length_cons,odd_next]
    omega
  unfold kids
  by_cases g : Good (0::u)
  · rw [List.filter_cons_of_pos (by simp [g]), List.map_cons,List.sum_cons,z,mask,
        if_neg o,add_zero]
  · rw [List.filter_cons_of_neg (by simp [g]),z]
    exact ((new_alt a gu).resolve_left g).symm

end Shift
