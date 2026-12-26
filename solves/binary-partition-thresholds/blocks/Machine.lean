import Bridge
namespace AtlasPartitions
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable {N : Nat} [NeZero N]

abbrev Bag (N : Nat) := List (Poly N)
def child (m h b d : Nat) (P : Poly N) := pick 2 d (mul P (diffs N (h+m*b)))
def raw (m h b : Nat) (S : Bag N) : Bag N :=
  S.flatMap fun P => [child m h b 0 P, child m h b 1 P]
def clean (S : Bag N) : Bool := S.all fun P => (P.headD 0 != 0)
def insertP (P : Poly N) : Bag N → Bag N
  | [] => [P]
  | Q::T => if P=Q then Q::T else if compare P Q == .lt then P::Q::T else Q::insertP P T

def sortedP : Bag N → Bag N
  | [] => []
  | P::T => insertP P (sortedP T)
omit [NeZero N] in
theorem ins_mem (P Q : Poly N) (S : Bag N) :
    Q ∈ insertP P S ↔ Q=P ∨ Q ∈ S := by
  induction S with
  | nil => simp [insertP]
  | cons R S ih =>
    rw [insertP]
    split
    · subst R; simp
    · split
      · simp
      · simp only [List.mem_cons,ih]; exact or_left_comm
omit [NeZero N] in
theorem sorted_mem (P : Poly N) (S : Bag N) :
    P ∈ sortedP S ↔ P ∈ S := by
  induction S with
  | nil => simp [sortedP]
  | cons Q S ih => rw [sortedP,ins_mem,ih,List.mem_cons]
-- Odd unit representatives keep the finite table small. Each product
-- is checked locally, so the lookup table is not a trusted assumption.
def invPair (k : Nat) : Nat × Nat :=
  [(1,1),(1,1),(1,1),(3,11),(1,1),(5,13),(3,11),(7,23),(1,1),(9,25),(5,13),(11,3),(3,11),(13,5),(7,23),(15,15),(1,1),(17,17),(9,25),(19,27),(5,13),(21,29),(11,3),(23,7),(3,11),(25,9),(13,5),(27,19),(7,23),(29,21),(15,15),(31,31)].getD k (1,1)
def normalize (P : Poly N) : Poly N :=
  let t := invPair (P.headD 0).val
  let x := Fin.ofNat N t.1
  let y := Fin.ofNat N t.2
  if x*y=1 then P.map (y*·) else P
theorem normNe (P : Poly N) (s : Sq N) (n : Nat) :
    filt (normalize P) s n ≠ 0 ↔ filt P s n ≠ 0 := by
  unfold normalize
  dsimp only
  split
  · rename_i eq
    rw [filt_scale]
    constructor
    · intro h e; rw [e,Fin.mul_zero] at h; contradiction
    · intro h e
      apply h
      generalize (invPair (P.headD 0).val).1 = a at *
      have t := congrArg (fun z => Fin.ofNat N a * z) e
      simpa only [← Fin.mul_assoc,eq,Fin.one_mul,Fin.mul_zero] using t
  · rfl
def nextS (m h b : Nat) (S : Bag N) : Bag N :=
  let T := raw m h b S
  if clean T then sortedP (T.map normalize) else [[]]
def Good (m h u k : Nat) (S : Bag N) :=
  ∀ P ∈ S, ∀ n < k, filt P (Z N m h u) n ≠ 0

theorem headVal (m h u : Nat) (P : Poly N) :
    filt P (Z N m h u) 0 = P.headD 0 := by
  cases P <;> simp [filt,zeroZ,Fin.mul_one,List.headD]

theorem goodOne (m h u : Nat) (S : Bag N) :
    Good m h u 1 S ↔ clean S = true := by
  simp [Good,clean,List.all_eq_true,Nat.lt_one_iff,headVal]

theorem goodNorm (m h u b k : Nat) (S : Bag N) (hk : 0<k) :
    Good m h u k (nextS m h b S) ↔ Good m h u k (raw m h b S) := by
  unfold nextS
  dsimp only
  split
  · simp only [Good,sorted_mem,List.forall_mem_map,normNe]
  · rename_i bad
    constructor
    · intro a
      exact (a [] (by simp) 0 hk rfl).elim
    · intro a
      exact (bad ((goodOne m h u _).mp (fun P hp n hn => a P hp n (by omega)))).elim

theorem readBit (m h u b d n : Nat) (P : Poly N) (ok : basis N m h = true) (hd : d<2) :
    filt P (Z N m h (2*u+b)) (2*n+d) =
    filt (child m h b d P) (Z N m h u) n := by
  rw [splitZ _ _ _ _ ok,D,← filt_mul,digit_step 2 d n hd]
  rfl

theorem goodStep (m h u b k : Nat) (S : Bag N) (ok : basis N m h = true) (hk : 0<k) :
    Good m h (2*u+b) (2*k) S ↔ Good m h u k (nextS m h b S) := by
  rw [goodNorm _ _ _ _ _ _ hk]
  constructor
  · intro a P hp n hn
    obtain ⟨Q,hq,hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · rw [← readBit _ _ _ _ _ _ _ ok (by decide)]
      exact a _ hq _ (by omega)
    · rw [← readBit _ _ _ _ _ _ _ ok (by decide)]
      exact a _ hq _ (by omega)
  · intro a P hp n hn
    have aux (d i : Nat) (hd : d<2) (hi : i<k) :
        filt P (Z N m h (2*u+b)) (2*i+d) ≠ 0 := by
      rw [readBit _ _ _ _ _ _ _ ok hd]
      apply a _ _ i hi
      apply List.mem_flatMap.mpr
      refine ⟨P,hp,?_⟩
      rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> simp
    conv => lhs; arg 3; rw [← Nat.div_add_mod n 2]
    exact aux _ _ (by omega) (by omega)

inductive Tag | L | B | A | E | Dd | I | J | H deriving DecidableEq, Repr
open Tag
def go (t : Tag) (b : Nat) : Tag :=
  match t with
  | L => if b=0 then L else B
  | B => if b=0 then A else Dd
  | A => if b=0 then B else E
  | E | H => if b=0 then t else if t=H then E else Dd
  | Dd => Dd
  | I => if b=0 then Dd else E
  | J => if b=0 then Dd else A
def yes : Tag → Bool
  | L | B | A | E | H => true
  | _ => false
def initT (m h : Nat) : Tag :=
  if m=8 then match h with | 1 => H | 5 | 7 => I | _ => Dd
  else match h with | 1 => L | 5 | 13 => I | 9 | 15 => J | _ => Dd
abbrev Row (N : Nat) := Bag N × Tag
def nextR (m h b : Nat) (r : Row N) : Row N := (nextS m h b r.1,go r.2 b)
def seed (N : Nat) [NeZero N] (m h : Nat) : Row N := ([[1]],initT m h)
def zeros (m h : Nat) : Nat → Bag N → Bag N
  | 0,S => S
  | i+1,S => zeros m h i (nextS m h 0 S)
def audit (m h : Nat) (rs : List (Row N)) : Bool :=
  basis N m h && rs.contains (seed N m h) &&
  rs.all fun r => (if yes r.2 then clean r.1 else !(clean (zeros m h 5 r.1))) &&
    rs.contains (nextR m h 0 r) && rs.contains (nextR m h 1 r)

-- The enumerator may overapproximate. Soundness uses only audit.
def grow (m h : Nat) : Nat → List (Row N) → List (Row N) → List (Row N)
  | 0,_,seen => seen
  | _+1,[],seen => seen
  | n+1,r::todo,seen =>
    let r0 := nextR m h 0 r
    let r1 := nextR m h 1 r
    let a := if seen.contains r0 then [] else [r0]
    let b := if seen.contains r1 || r1 == r0 then [] else [r1]
    grow m h n (a++b++todo) (a++b++seen)
def run (N : Nat) [NeZero N] (m h : Nat) :=
  let root := [seed N m h]
  audit m h (grow m h 400 root root)
end AtlasPartitions
