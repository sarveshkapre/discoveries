import Machine
namespace AtlasPartitions.Higher
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
inductive Pat
| lit (n : Nat)
| odd (p : Pat)
| sh (k : Nat) (p : Pat)
| star (k : Nat) (p : Pat)
deriving DecidableEq, Hashable, Repr
open Pat
abbrev Language := List Pat
def skip (k : Nat) (p : Pat) := if k=0 then p else sh k p
def derive (b : Nat) : Pat → Option Pat
  | lit n => if n%2=b then some (lit (n/2)) else none
  | odd p => if b=1 then some p else none
  | sh 0 p => derive b p
  | sh (k+1) p => if b=0 then some (skip k p) else none
  | star k p => if b=0 then some (skip k (star k p)) else derive b p
def advance (b : Nat) (L : Language) := L.filterMap (derive b)
def ends : Pat → Bool
  | lit n => n==0
  | odd _ => false
  | sh _ p | star _ p => ends p
def accepts (L : Language) := L.any ends
-- Star may consume zeros only when every nonzero base word starts in 1.
def valid : Pat → Bool
  | lit _ => true
  | odd p | sh _ p => valid p
  | star _ p => (match p with | odd _ => true | lit 1 => true | _ => false) && valid p
def rules64 : Language :=
  [lit 0, sh 1 (star 0 (lit 1)), lit 12, sh 1 (odd (sh 3 (star 1 (lit 1)))),
    sh 3 (star 0 (odd (sh 1 (star 1 (lit 1))))), lit 138]
def rules128 : Language := rules64 ++
  [lit 24, lit 48, lit 522, sh 1 (odd (sh 3 (star 1 (odd (sh 3 (lit 1)))))),
   sh 4 (star 0 (odd (lit 10))), sh 4 (star 0 (odd (lit 40)))]
def rules256 : Language := rules128 ++
  [lit 96, sh 5 (star 0 (odd (sh 5 (star 1 (odd (sh 1 (lit 1)))))))]
variable {N : Nat} [NeZero N]
abbrev Table (N : Nat) := Array (Poly N)
abbrev Node (N : Nat) := Bag N × Nat × Language

def root (N : Nat) [NeZero N] (m d r : Nat) (L : Language) : Node N :=
  ([diffs N (d-1)],(r+1)%m,L)
def invAux (N : Nat) (a : Nat) := (List.range N).find? fun x => (x*a)%N == 1
def inverse (N : Nat) := ((List.range N).map fun a => (invAux N a).getD 1).toArray
def unitPart : Nat → Nat → Nat
  | 0,a => a
  | k+1,a => if a==0 then 0 else if a%2==1 then a else unitPart k (a/2)
def power (a : Nat) := if a==0 then 1024 else a &&& ((a-1) ^^^ a)
def scale (I : Array Nat) (P : Poly N) : Poly N :=
  let a := P.foldl (fun t x => if power x.val < power t then x.val else t) 0
  let z := unitPart 10 a
  let i := Fin.ofNat N (I[z]?.getD 1)
  if Fin.ofNat N z * i = 1 then P.map (i*·) else P

def branches (q : Poly N) (P : Poly N) : Bag N :=
  let J := mul P q
  [pick 2 0 J,pick 2 1 J]
def buildSet (I : Array Nat) (q : Poly N) (S : Bag N) :=
  let T := S.flatMap (branches q)
  if clean T then sortedP (T.map (scale I)) else []
def stepQ (Q : Table N) (t b : Nat) :=
  if b=0 then Q[t]?.getD [] else mul (diffs N b) (Q[t]?.getD [])
def turn (m r : Nat) (Q : Table N) (I : Array Nat) (a : Nat) (s : Node N) : Node N :=
  let w := s.2.1
  let v := (w+m*a)/2
  let q := stepQ Q ((r+m-v)%m) (w%2)
  (buildSet I q s.1,v,advance (w%2) s.2.2)

abbrev Index (N : Nat) := Std.HashMap (Node N) Nat
def fetch (A : Array (Node N)) (H : Index N) (s : Node N) : Bool :=
  A[H.getD s A.size]? == some s
def certify (m d r : Nat) (Q : Table N) (I : Array Nat) (L : Language)
    (A : Array (Node N)) (H : Index N) : Bool :=
  fetch A H (root N m d r L) &&
  A.toList.all fun s =>
    fetch A H (turn m r Q I 0 s) && fetch A H (turn m r Q I 1 s) &&
    (s.2.1 != 0 || (if accepts s.2.2 then !s.1.isEmpty && clean s.1
     else (Nat.repeat (turn m r Q I 0) 11 s).1.isEmpty))

def addNode (g : Array (Node N) × Index N) (s : Node N) :=
  if g.2.contains s then g else (g.1.push s,g.2.insert s g.1.size)
def explore (m r : Nat) (Q : Table N) (I : Array Nat) :
    Nat → Nat → (Array (Node N) × Index N) → (Array (Node N) × Index N)
  | 0,_,g => g
  | k+1,i,g => match g.1[i]? with
    | none => g
    | some s => explore m r Q I k (i+1)
        (addNode (addNode g (turn m r Q I 0 s)) (turn m r Q I 1 s))
def runRow (m d r : Nat) (Q : Table N) (I : Array Nat) (L : Language) :=
  let g := explore m r Q I 20000 0 (addNode (#[],∅) (root N m d r L))
  certify m d r Q I L g.1 g.2
def factorCheck (m d : Nat) (Q : Table N) :=
  (List.range m).all fun t => numeratorOK 2 t (t+d) (Q[t]?.getD [])
def test (m d : Nat) (Q : Table N) (L : Language) :=
  let I := inverse N
  factorCheck m d Q && (List.range m).all fun r => runRow m d r Q I L
end AtlasPartitions.Higher
