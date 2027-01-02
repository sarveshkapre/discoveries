import Sharing.Graph.Invariant

/-! # A single plan on every reported graph

The invariant is extensional in the revealed edges. Applying a fixed
choice function to the admissible packets therefore specifies the same
packet on every continuation of the same prefix. This also avoids any
convention about the order in which a dealer breaks ties.
-/
namespace Frontier
open Arrival Network Finset
noncomputable section
open scoped Classical
variable {P : Book} {E G : Graph} {h k i j : ℕ}

theorem Ready.transfer (z : Ready E P k h) (eq : agrees E G k) : Ready G P k h := by
  have same (i) (hi : i < k) : rank G i k = rank E i k := by
    unfold rank
    congr 1
    ext j
    rw [mem_before,mem_before]
    exact and_congr_right fun hj ↦ (eq i j hi hj).symm
  refine ⟨⟨z.1.budget,z.1.bound,z.1.simple,?_,?_⟩,fun lt ↦ ?_⟩
  · intro i hi j hj t ht u hu a b
    exact (eq i j hi hj).mp (z.1.safe i hi j hj t ht u hu a b)
  · intro i j ij hj e
    exact z.1.enough i j ij hj ((eq i j (ij.trans hj) hj).mpr e)
  have s := z.2 lt
  constructor
  · intro i hi
    rw [same _ hi]
    exact s.alone _ hi
  · intro i hi j hj
    rw [same _ hi,same _ hj,←eq i j hi hj]
    exact s.short _ hi _ hj
  · intro i hi j hj
    rw [same _ hi,same _ hj,←eq i j hi hj]
    exact s.long _ hi _ hj
  · intro i hi j hj
    rw [same _ hi,same _ hj,←eq i j hi hj]
    exact s.pair _ hi _ hj

def select (p : Packet → Prop) := if b : ∃ S, p S then b.choose else ∅

theorem selected {p : Packet → Prop} (b : ∃ S, p S) : p (select p) := by
  rw [select,dif_pos b]
  exact b.choose_spec

def play (E : Graph) (h : ℕ) : ℕ → Book
  | 0 => fun _ ↦ ∅
  | k+1 => let P := play E h k
           append P k (select fun S ↦ Ready E (append P k S) (k+1) h)

theorem strategy (g : Frame E (h+3) 2 (h+3)) (hh : 2 ≤ h)
    (bound : k ≤ h+3) : Ready E (play E h k) k h := by
  induction k with
  | zero =>
    exact ⟨⟨by simp,by simp,by simp,by simp,by simp⟩,fun _ ↦
      ⟨by simp,by simp,by simp,by simp⟩⟩
  | succ k ih =>
    have z := ih (by omega)
    obtain ⟨V,S,c,a⟩ := fill g z hh bound
    rw [play]
    exact selected (p:=fun W ↦ Ready E (append (play E h k) k W) (k+1) h)
      ⟨S,a.next g z hh bound⟩

theorem prefix_eq (eq : agrees E G k) : play E h k = play G h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev : agrees E G k :=
      fun i j hi hj ↦ eq i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
    rw [play,play,ih prev]
    have same : (fun S ↦ Ready E (append (play G h k) k S) (k+1) h) =
        (fun S ↦ Ready G (append (play G h k) k S) (k+1) h) := by
      funext S
      exact propext ⟨fun z ↦ z.transfer eq,
        fun z ↦ z.transfer (fun i j hi hj ↦ (eq i j hi hj).symm)⟩
    exact congrArg (append (play G h k) k) (congrArg select same)

theorem irrevocable (lt : i < k) : play E h k i = play E h (i+1) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl|u
    · rfl
    rw [play, previous u]
    exact ih u

def plan (h : ℕ) (r : ℕ × Graph) : Packet := play r.2 h (r.1+1) r.1

theorem issued (lt : i < k) : plan h (report E i) = play E h k i := by
  have eq : agrees (report E i).2 E (i+1) := by
    intro j l hj hl
    exact ⟨fun p ↦ p.2.2, fun e ↦ ⟨Nat.lt_succ_iff.mp hj,Nat.lt_succ_iff.mp hl,e⟩⟩
  exact (congrFun (prefix_eq (h:=h) eq) i).trans (irrevocable lt).symm

end
end Frontier
