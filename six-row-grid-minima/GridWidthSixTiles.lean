module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Bitwise
public import GridWidthSixData

@[expose] public section

namespace GridWidthSix

def rows : List ℕ := List.range 6

def incident (pairs : List (ℕ × ℕ)) (row : ℕ) : Bool :=
  pairs.any fun p => p.1 == row || p.2 == row

def localDegree (pairs : List (ℕ × ℕ)) (vertical row : ℕ) : ℕ :=
  (incident pairs row).toNat + (vertical.testBit row).toNat +
    (row != 0 && vertical.testBit (row - 1)).toNat

def touch (pairs : List (ℕ × ℕ)) (vertical a b : ℕ) : Bool :=
  (a + 1 == b && vertical.testBit a) || (b + 1 == a && vertical.testBit b) ||
    pairs.any (fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))

def component (pairs : List (ℕ × ℕ)) (vertical root : ℕ) : ℕ :=
  rows.foldl (fun reached _ =>
    rows.foldl (fun acc v =>
      if rows.any (fun u => reached.testBit u && touch pairs vertical u v)
      then acc ||| (1 <<< v) else acc) reached) (1 <<< root)

/-- Interpret one vertical-edge mask and report its frontier state. Horizontal
stubs are determined by the degree-two condition. -/
def columnResult (present vertical : ℕ) (pairs : List (ℕ × ℕ)) : Option ℕ :=
  let degree := localDegree pairs vertical
  let ok := rows.all fun r =>
    if present.testBit r then degree r == 1 || degree r == 2 else degree r == 0
  if !ok then none else
    let endpoints := rows.filter fun r => present.testBit r && degree r == 1
    let reached := component pairs vertical
    if endpoints.isEmpty then
      match rows.find? present.testBit with
      | none => none
      | some r => if reached r == present then some 1 else none
    else
      let within := fun r => endpoints.filter fun s => (reached r).testBit s
      if rows.all (fun r => !present.testBit r || (within r).length == 2) then
        let outgoing := endpoints.filterMap fun r =>
          ((within r).find? fun s => r < s).map fun s => (r, s)
        some ((frontierData.toList.idxOf? outgoing).getD 52)
      else none

def addMultiplicity (counts : ℕ × ℕ) (target : ℕ) : ℕ × ℕ :=
  let bit := (1 : ℕ) <<< target
  let repeated := counts.2 ||| (counts.1 &&& bit)
  let union := counts.1 ||| bit
  (union ^^^ (union &&& repeated), repeated)

/-- The two masks mark respectively the next frontiers with one filling and
with two or more fillings for a fixed incoming frontier. -/
def computeTile (present incoming : ℕ) : ℕ × ℕ :=
  if present == 0 then
    if incoming == 0 || incoming == 1 then (1 <<< incoming, 0) else (0, 0)
  else if incoming == 1 then (0, 0)
  else
    let pairs := frontierData[incoming]?.getD []
    (List.range 32).foldl (fun counts vertical =>
      match columnResult present vertical pairs with
      | none => counts
      | some target => addMultiplicity counts target) (0, 0)

def tile (present incoming : ℕ) : ℕ × ℕ :=
  if present < 64 && incoming < 52 then fastTile present incoming else (0, 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem all_tiles_checked : ∀ present : Fin 64, ∀ incoming : Fin 52,
    tile present.val incoming.val = computeTile present.val incoming.val := by
  decide +kernel

def applyColumnIn (sources : List (Fin 52)) (read : Fin 52 → ℕ × ℕ)
    (counts : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let outgoing := sources.foldl (fun total incoming =>
    let transitions := read incoming
    if counts.1.testBit incoming.val then
      let repeated := total.2 ||| transitions.2 ||| (total.1 &&& transitions.1)
      let union := total.1 ||| transitions.1
      (union ^^^ (union &&& repeated), repeated)
    else if counts.2.testBit incoming.val then
      let repeated := total.2 ||| transitions.1 ||| transitions.2
      (total.1 ^^^ (total.1 &&& repeated), repeated)
    else total) (0, 0)
  if outgoing.1 == 0 then none else some outgoing

def nonzeroTiles (read : Fin 52 → ℕ × ℕ) : List (Fin 52) :=
  (List.finRange 52).filter (fun source => read source != (0, 0))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem all_tile_sources_checked : ∀ present : Fin 64,
    tileSources present.val = nonzeroTiles (fun i => tile present.val i.val) := by
  decide +kernel

def geometryStep (present : Fin 64) (counts : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let read := fun i : Fin 52 => computeTile present.val i.val
  applyColumnIn (nonzeroTiles read) read counts

/-- Sum the capped multiplicities when applying a column to the entire
frontier vector. A vector with no multiplicity-one entry is dead. -/
def concreteStep (present : Fin 64) (counts : ℕ × ℕ) : Option (ℕ × ℕ) :=
  applyColumnIn (tileSources present.val) (fun i => tile present.val i.val) counts

theorem concrete_eq_geometry (present : Fin 64) (counts : ℕ × ℕ) :
    concreteStep present counts = geometryStep present counts := by
  have hRead : (fun i : Fin 52 => tile present.val i.val) =
      (fun i : Fin 52 => computeTile present.val i.val) :=
    funext (all_tiles_checked present)
  unfold concreteStep geometryStep
  rw [all_tile_sources_checked present, hRead]

#print axioms all_tiles_checked

end GridWidthSix
