import Transition
import Patterns
import Tables
import Eval
namespace AtlasPartitions.Higher
open General
set_option maxHeartbeats 460000
set_option maxRecDepth 15000
variable {N m d r : Nat} [NeZero N] {Q : Table N} {I : Array Nat} {A : Array (Node N)}
  {L : Language} {H : Index N}
omit [NeZero N] in
theorem member {s : Node N} (h : fetch A H s = true) : s ∈ A :=
  Array.mem_of_getElem? (eq_of_beq h)
theorem proceed (cert : certify m d r Q I L A H = true)
    {s : Node N} (mem : s ∈ A) (b : Nat) (hb : b<2) :
    turn m r Q I b s ∈ A := by
  have v := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 s (Array.mem_def.mp mem)
  simp only [Bool.and_eq_true] at v
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · exact member v.1.1
  · exact member v.1.2

theorem read (p : Precision N m 0) (ev : m%2=0) (f : factorCheck m d Q = true)
    (c x k : Nat) (s : Node N) (w : s.2.1=x%m) (v : x/2≤c) :
    OK c d x (k+1) s.1 ↔ OK c d (x/2) k (turn m (c%m) Q I (x/m%2) s).1 := by
  obtain ⟨a,b⟩ := window m x p.pos ev
  simp only [turn,w,a,b,minusWindow m c _ p.pos v]
  conv => lhs; arg 3; rw [← Nat.div_add_mod x 2]
  exact reduce p f _ _ _ _ _ v _

theorem repeatFlip {α : Type} (f : α → α) (k : Nat) (x : α) :
    Nat.repeat f (k+1) x = Nat.repeat f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.repeat, ih];rfl

theorem pad (p : Precision N m 0) (ev : m%2=0) (f : factorCheck m d Q = true)
    (c k j : Nat) (s : Node N) (w : s.2.1=0) (x : OK c d 0 k s.1) (hj : j≤k) :
    (Nat.repeat (turn m (c%m) Q I 0) j s).1 ≠ [] := by
  induction j generalizing s k with
  | zero => exact x.1
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [repeatFlip]
      apply ih k _ (by simp [turn,w]) _ (by omega)
      have l := (read (I:=I) p ev f c 0 k s (by simp [w]) (by omega)).mp x
      simpa using l

theorem endCase (p : Precision N m 0) (ev : m%2=0) (f : factorCheck m d Q = true)
    (c : Nat) (cert : certify m d (c%m) Q I L A H = true)
    (s : Node N) (mem : s ∈ A) (w : s.2.1=0) (val : s.2.2.all valid = true)
    (k : Nat) (hk : 11≤k) :
    OK c d 0 k s.1 ↔ Matches s.2.2 0 := by
  have last (s : Node N) (h : s ∈ A) (e : s.2.1=0) :=
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp cert).2 s (Array.mem_def.mp h))).2
  constructor
  · intro a
    rw [endSpec]
    have b := last s mem w
    cases eq : accepts s.2.2
    · have no := pad (I:=I) p ev f c k 11 s w a hk
      simp [w,eq,List.isEmpty_iff] at b
      contradiction
    · rfl
  · clear hk
    induction k generalizing s with
    | zero =>
      intro a
      have e := (endSpec s.2.2).mp a
      have b := last s mem w
      simp [w,e] at b
      exact ⟨b.1,fun P hp j hj => by
        have : j=0 := by simp at hj;omega
        rw [this,head]
        simpa using List.all_eq_true.mp b.2 P hp⟩
    | succ k ih =>
      intro a
      have l := read (I:=I) p ev f c 0 k s (by simp [w]) (by omega)
      simp only [Nat.zero_div,Nat.zero_mod] at l
      apply l.mpr
      apply ih _ (proceed cert mem 0 (by decide)) (by simp [turn,w]) (advanceValid val _)
      simp only [turn,w,Nat.zero_mod]
      exact (advanceSpec val 0 0 (by decide)).mp a

theorem finite (p : Precision N m 0) (ev : m%2=0) (f : factorCheck m d Q = true)
    (c : Nat) (cert : certify m d (c%m) Q I L A H = true)
    (i x : Nat) (le : x/2 ≤ c) (ht : x<2^i) (s : Node N) (mem : s ∈ A)
    (w : s.2.1=x%m) (val : s.2.2.all valid=true) :
    OK c d x (i+11) s.1 ↔ Matches s.2.2 x := by
  induction i generalizing x s with
  | zero =>
    have : x=0 := by simp at ht; omega
    subst x
    exact endCase p ev f c cert s mem (by simpa using w) val _ (by omega)
  | succ i ih =>
    rw [Nat.pow_succ] at ht
    have b := Nat.mod_lt (x/m) (by decide : 0<2)
    obtain ⟨h1,h2⟩ := window m x p.pos ev
    rw [show i+1+11=i+11+1 by omega,read (I:=I) p ev f c x _ s w le]
    rw [ih (x/2) (by omega) (by omega) _ (proceed cert mem _ b)
       (by simp only [turn,w,h2]) (advanceValid val _)]
    simp only [turn,w,h1]
    have g := advanceSpec val (x%2) (x/2) (by omega)
    rw [Nat.div_add_mod] at g
    exact g.symm

def misses (N c : Nat) := ∀ n, ¬ N ∣ uniform 2 c n

theorem rule (p : Precision N m 0) (ev : m%2=0) (hd : d>0)
    (check : test m d Q L = true) (validL : L.all valid = true) (c : Nat) :
    misses N c ↔ Matches L (c+1) := by
  simp only [test,Bool.and_eq_true] at check
  obtain ⟨f,a⟩ := check
  have g := List.all_eq_true.mp a (c%m) (List.mem_range.mpr (Nat.mod_lt c p.pos))
  have exist : ∃ (I : Array Nat) (A : Array (Node N)) (H : Index N), certify m d (c%m) Q I L A H = true := by
    unfold runRow at g
    exact ⟨_,_,_,g⟩
  obtain ⟨I,A,H,cert⟩ := exist
  have rootMem : root N m d (c%m) L ∈ A := by
    simp only [certify,Bool.and_eq_true] at cert
    exact member cert.1
  have t (i : Nat) (ht : c+1<2^i) :
      (∀ n < 2^(i+11), ¬N ∣ uniform 2 c n) ↔ Matches L (c+1) := by
    have z := finite p ev f c cert i (c+1) (by omega) ht _ rootMem
      (by simp only [root,Nat.mod_add_mod]) validL
    have rediff (n : Nat) : red N (uniform 2 c) n ≠ 0 ↔ ¬ N ∣ uniform 2 c n := by
      simp only [red,ne_eq,Fin.ext_iff,Fin.val_ofNat,Fin.val_zero,Nat.dvd_iff_mod_eq_zero]
    simpa only [root,OK,List.mem_singleton,forall_eq,represented c d hd,rediff,
      ne_eq,List.cons_ne_nil,not_false_eq_true,true_and] using z
  constructor
  · intro s
    exact (t (c+1) (Nat.lt_pow_self (by decide))).mp (fun n _ => s n)
  · intro h n
    have v := Nat.lt_pow_self (n:=c+1+n) (by decide : 1<2)
    exact (t (c+1+n) (by omega)).mpr h n (by rw [Nat.pow_add]; simp;omega)

theorem classify128 (c : Nat) : misses 128 c ↔ Matches rules128 (c+1) := by
  have a := checked128
  unfold pass128 at a
  exact rule (Q:=q128) (L:=rules128) (m:=64) (d:=6) ⟨by decide,by decide,⟨6,rfl⟩,rfl⟩
    (by decide) (by decide) a (by decide) c
theorem classify256 (c : Nat) : misses 256 c ↔ Matches rules256 (c+1) := by
  have a := checked256
  unfold pass256 at a
  exact rule (Q:=q256) (L:=rules256) (m:=128) (d:=7) ⟨by decide,by decide,⟨7,rfl⟩,rfl⟩
    (by decide) (by decide) a (by decide) c
#print axioms rule
#print axioms classify128
#print axioms classify256
end AtlasPartitions.Higher
