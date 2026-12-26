import Graph
namespace AtlasPartitions.Higher
open Pat
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def matchesP : Pat → Nat → Prop
  | lit a,n => n=a
  | odd p,n => ∃ t, matchesP p t ∧ n=2*t+1
  | sh k p,n => ∃ t, matchesP p t ∧ n=2^k*t
  | star k p,n => ∃ j t : Nat, matchesP p t ∧ n=2^((k+1)*j)*t

def Matches (L : Language) (n : Nat) := ∃ p ∈ L, matchesP p n

theorem skipOK (k : Nat) (p : Pat) (n : Nat) :
    matchesP (skip k p) n ↔ ∃ t, matchesP p t ∧ n=2^k*t := by
  by_cases h : k=0
  · simp [skip,h]
  · simp [skip,h,matchesP]

theorem baseOdd {k : Nat} {p : Pat} (ok : valid (star k p) = true) (n : Nat)
    (a : matchesP p n) : n%2=1 := by
  cases p with
  | lit i => cases i with
    | zero => simp [valid] at ok
    | succ i => cases i with
      | zero => simp [matchesP] at a; omega
      | succ i => simp [valid] at ok
  | odd p => obtain ⟨t,_,e⟩ := a; omega
  | _ => simp [valid] at ok

theorem shiftStar {k : Nat} {p : Pat} (ok : valid (star k p) = true) (v : Nat) :
    matchesP (star k p) (2*v) ↔ matchesP (skip k (star k p)) v := by
  rw [skipOK]
  constructor
  · rintro ⟨j,t,h,e⟩
    cases j with
    | zero => simp at e; have := baseOdd ok t h; omega
    | succ j =>
      rw [Nat.mul_succ,Nat.add_comm ((k+1)*j),Nat.pow_add,Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc,Nat.mul_assoc] at e
      exact ⟨_,⟨j,t,h,rfl⟩,by omega⟩
  · rintro ⟨s,⟨j,t,h,rfl⟩,rfl⟩
    exact ⟨j+1,t,h,by rw [Nat.mul_succ,Nat.pow_add,Nat.pow_succ];ac_rfl⟩

theorem oddStar (k : Nat) (p : Pat) (v : Nat) :
    matchesP (star k p) (2*v+1) ↔ matchesP p (2*v+1) := by
  constructor
  · rintro ⟨j,t,h,e⟩
    cases j with
    | zero => simp at e; rwa [e]
    | succ j =>
      rw [Nat.mul_succ,Nat.add_comm ((k+1)*j),Nat.pow_add,Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc,Nat.mul_assoc] at e
      omega
  · exact fun h => ⟨0,_,h,by simp⟩

theorem skipValid (k : Nat) (p : Pat) (h : valid p = true) : valid (skip k p) = true := by
  unfold skip; split <;> simp [valid,h]

theorem derValid (p : Pat) (b : Nat) (ok : valid p = true) :
    ∀ q, derive b p = some q → valid q = true := by
  induction p with
  | lit i => simp [derive,valid]
  | odd p => simp_all [derive,valid]
  | sh k p ih =>
    cases k with
    | zero => exact ih ok
    | succ k =>
      rw [derive]; split
      · intro q h; cases h; exact skipValid k _ ok
      · simp
  | star k p ih =>
    rw [derive]; split
    · intro q h; cases h; exact skipValid k _ ok
    · exact ih (Bool.and_eq_true_iff.mp ok).2

theorem oneBit (b v : Nat) (hb : b<2) (p : Pat) (ok : valid p = true) :
    matchesP p (2*v+b) ↔ ∃ q, derive b p = some q ∧ matchesP q v := by
  induction p with
  | lit i =>
    rw [derive,matchesP]; split <;> simp [matchesP] <;> omega
  | odd p =>
    rw [derive,matchesP]; split
    · simp_all [show ∀ t : Nat, 2*v=2*t ↔ t=v by omega]
    · simp; intro a h; omega
  | sh k p ih =>
    cases k with
    | zero => simpa [matchesP,derive] using ih ok
    | succ k =>
      rw [derive,matchesP]; split
      · rename_i e
        simp [skipOK]
        apply exists_congr
        intro t; rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]; constructor <;> rintro ⟨g,a⟩ <;> exact ⟨g,by omega⟩
      · simp; intro a h; rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]; omega
  | star k p ih =>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · simpa [derive] using shiftStar ok v
    · rw [oddStar]; simpa [derive] using ih (Bool.and_eq_true_iff.mp ok).2

theorem atZero (p : Pat) : matchesP p 0 ↔ ends p = true := by
  induction p with
  | lit a => simp [matchesP,ends]; exact eq_comm
  | odd p => simp [matchesP,ends]
  | sh k p ih =>
    rw [ends,← ih,matchesP]
    constructor
    · rintro ⟨t,h,e⟩
      have : t=0 := ((Nat.mul_eq_zero.mp e.symm).resolve_left (Nat.ne_of_gt (Nat.pow_pos (by decide))))
      rwa [← this]
    · exact fun h => ⟨0,h,by simp⟩
  | star k p ih =>
    rw [ends,← ih,matchesP]
    constructor
    · rintro ⟨j,t,h,e⟩
      have : t=0 := ((Nat.mul_eq_zero.mp e.symm).resolve_left (Nat.ne_of_gt (Nat.pow_pos (by decide))))
      rwa [← this]
    · intro h; exact ⟨0,0,h,by simp⟩
theorem endSpec (L : Language) : Matches L 0 ↔ accepts L = true := by
  simp [accepts,List.any_eq_true,Matches,atZero]
theorem advanceValid {L : Language} (v : L.all valid = true) (b : Nat) :
    (advance b L).all valid = true := by
  apply List.all_eq_true.mpr
  intro q h
  obtain ⟨p,t,g⟩ := List.mem_filterMap.mp h
  exact derValid p b (List.all_eq_true.mp v p t) q g
theorem advanceSpec {L : Language} (v : L.all valid = true) (b i : Nat) (hb : b<2) :
    Matches L (2*i+b) ↔ Matches (advance b L) i := by
  constructor
  · rintro ⟨p,t,h⟩
    obtain ⟨q,g,e⟩ := (oneBit b i hb p (List.all_eq_true.mp v p t)).mp h
    exact ⟨q,List.mem_filterMap.mpr ⟨p,t,g⟩,e⟩
  · rintro ⟨q,t,e⟩
    obtain ⟨p,s,g⟩ := List.mem_filterMap.mp t
    exact ⟨p,s,(oneBit b i hb p (List.all_eq_true.mp v p s)).mpr ⟨q,g,e⟩⟩
end AtlasPartitions.Higher
