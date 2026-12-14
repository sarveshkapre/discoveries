import Assignment

namespace ReviewerAssignment

/-- Bank order, columns 0 (ResNet50) and 2 (DINO). Missing vote rows are explicit. -/
structure BankPhoto where
  filename : String
  resnetClass : Nat
  dinoClass : Nat
  resnetGrades : Option (Row Nat)
  dinoGrades : Option (Row Nat)

def contrastOf (p : BankPhoto) : Option (Bool × Row Int) :=
  if p.resnetClass = p.dinoClass then some (true, #v[0, 0, 0, 0, 0])
  else do
    let a ← p.resnetGrades
    let b ← p.dinoGrades
    return (false, a.zipWith (fun l r => ((l / 2 : Nat) : Int) - ((r / 2 : Nat) : Int)) b)

def selectPanel (bank : List BankPhoto) : List Photo :=
  (bank.filterMap contrastOf).mapIdx fun i (agrees, d) => ⟨i, agrees, d⟩

structure Move where
  photo : Nat
  reviewer : Reviewer
  delta : Int
  deriving DecidableEq, Repr

/-- Each listed cell changes once from 1 to 1 + delta. -/
def ValidMoves (n : Nat) (ms : List Move) : Prop :=
  (ms.map (fun m => (m.photo, m.reviewer))).Nodup ∧
  ∀ m ∈ ms, m.photo < n ∧ -1 ≤ m.delta ∧ m.delta ≠ 0

def uniform : Assignment := fun _ => #v[1, 1, 1, 1, 1]

def fromMoves (n : Nat) (ms : List Move) : Assignment :=
  let rows := ms.foldl (fun (rows : Array (Row Nat)) m =>
    rows.modify m.photo (fun row => row.set m.reviewer (1 + m.delta).toNat))
    (Array.replicate n (uniform 0))
  fun i => rows[i]?.getD (uniform i)

def stratumSlots (ps : List Photo) (x : Assignment) (agrees : Bool) : Int :=
  total ps fun p => if p.agrees = agrees then sum5 (count x p) else 0

end ReviewerAssignment
