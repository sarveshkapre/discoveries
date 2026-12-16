import MovingTriangles

/- Adapted from the ProofMesh geometry engine.
Copyright (c) 2026 ProofMesh contributors. See ProofMesh-license.txt. -/

/-! Geometry-only binary little-endian PLY 1.0. This relation consumes the
entire file and relates its stored binary32 coordinates and uint32 face indices
to a particular rational mesh. Header counts come from that same mesh. -/
namespace ProofMesh.PLY

private def ascii (s : String) : List Nat := s.toList.map Char.toNat

private def header (comments : List (List Nat)) (mesh : Mesh) : List Nat :=
  ascii "ply\nformat binary_little_endian 1.0\n" ++
  comments.flatMap (fun c => ascii "comment " ++ c ++ [10]) ++
  ascii ("element vertex " ++ toString mesh.vertices.size ++
         "\nproperty float x\nproperty float y\nproperty float z\nelement face " ++
         toString mesh.faces.length ++ "\nproperty list uchar uint vertex_indices\nend_header\n")

private def word (a b c d : Nat) := a + 256 * (b + 256 * (c + 256 * d))

/-- Exact finite IEEE binary32 value multiplied by 2^149, including subnormals. -/
def scaledBinary32 (w : Nat) : Option Int := do
  let exponent := (w / 2^23) % 256
  guard (exponent < 255)
  let fraction : Nat := w % 2^23
  let magnitude : Nat := if exponent = 0 then fraction else (2^23 + fraction) * 2^(exponent - 1)
  return if w < 2^31 then (magnitude : Int) else -(magnitude : Int)

private def coordMatches (w denominator : Nat) (numerator : Int) : Bool :=
  match scaledBinary32 w with
  | none => false
  | some value => value * (denominator : Int) == numerator * (2^149 : Int)

private def vertices (denominator : Nat) : List V3 → List Nat → Option (List Nat)
  | [], bytes => some bytes
  | p :: ps, a::b::c::d::e::f::g::h::i::j::k::l::rest => do
    guard (coordMatches (word a b c d) denominator p.x &&
           coordMatches (word e f g h) denominator p.y &&
           coordMatches (word i j k l) denominator p.z)
    vertices denominator ps rest
  | _, _ => none

private def faces : List Face → List Nat → Bool
  | [], bytes => bytes.isEmpty
  | p :: ps, 3::a::b::c::d::e::f::g::h::i::j::k::l::rest =>
    word a b c d == p.a && word e f g h == p.b && word i j k l == p.c && faces ps rest
  | _, _ => false

/-- True exactly when the given byte sequence has this profile's header and
the sequential vertex and face records represent the supplied mesh. -/
def matchesFile (bytes : List Nat) (comments : List (List Nat)) (mesh : Mesh) : Bool := Id.run do
  if mesh.denominator == 0 || !(bytes.all (· < 256)) then return false
  if !(comments.all fun c => c.all fun b => 32 ≤ b && b ≤ 126) then return false
  let preamble := header comments mesh
  if !(preamble.isPrefixOf bytes) then return false
  match vertices mesh.denominator mesh.vertices.toList (bytes.drop preamble.length) with
  | none => return false
  | some remaining => return faces mesh.faces remaining

end ProofMesh.PLY

namespace ProofMesh.Tetra
open Spec

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def faces : List Face := [⟨0,2,1⟩,⟨0,1,3⟩,⟨0,3,2⟩,⟨1,2,3⟩]

def thin (x : Int) : Mesh :=
  ⟨1073741824, #[⟨x,0,0⟩,⟨x+1,0,0⟩,⟨x,1073741824,0⟩,⟨x,0,1073741824⟩], faces⟩

def control := thin 0
def shifted := thin 1073741824
def collapsed : Mesh := ⟨1, #[⟨1,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,0,1⟩], faces⟩

def controlBytes : List Nat := [112,108,121,10,102,111,114,109,97,116,32,98,105,110,97,114,121,95,108,105,116,116,108,101,95,101,110,100,105,97,110,32,49,46,48,10,99,111,109,109,101,110,116,32,67,114,101,97,116,101,100,32,105,110,32,66,108,101,110,100,101,114,32,118,101,114,115,105,111,110,32,53,46,51,46,48,10,101,108,101,109,101,110,116,32,118,101,114,116,101,120,32,52,10,112,114,111,112,101,114,116,121,32,102,108,111,97,116,32,120,10,112,114,111,112,101,114,116,121,32,102,108,111,97,116,32,121,10,112,114,111,112,101,114,116,121,32,102,108,111,97,116,32,122,10,101,108,101,109,101,110,116,32,102,97,99,101,32,52,10,112,114,111,112,101,114,116,121,32,108,105,115,116,32,117,99,104,97,114,32,117,105,110,116,32,118,101,114,116,101,120,95,105,110,100,105,99,101,115,10,101,110,100,95,104,101,97,100,101,114,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,63,3,0,0,0,0,2,0,0,0,1,0,0,0,3,0,0,0,0,1,0,0,0,3,0,0,0,3,0,0,0,0,3,0,0,0,2,0,0,0,3,1,0,0,0,2,0,0,0,3,0,0,0]
def translatedBytes : List Nat := [112,108,121,10,102,111,114,109,97,116,32,98,105,110,97,114,121,95,108,105,116,116,108,101,95,101,110,100,105,97,110,32,49,46,48,10,99,111,109,109,101,110,116,32,67,114,101,97,116,101,100,32,105,110,32,66,108,101,110,100,101,114,32,118,101,114,115,105,111,110,32,53,46,51,46,48,10,101,108,101,109,101,110,116,32,118,101,114,116,101,120,32,52,10,112,114,111,112,101,114,116,121,32,102,108,111,97,116,32,120,10,112,114,111,112,101,114,116,121,32,102,108,111,97,116,32,121,10,112,114,111,112,101,114,116,121,32,102,108,111,97,116,32,122,10,101,108,101,109,101,110,116,32,102,97,99,101,32,52,10,112,114,111,112,101,114,116,121,32,108,105,115,116,32,117,99,104,97,114,32,117,105,110,116,32,118,101,114,116,101,120,95,105,110,100,105,99,101,115,10,101,110,100,95,104,101,97,100,101,114,10,0,0,128,63,0,0,0,0,0,0,0,0,0,0,128,63,0,0,0,0,0,0,0,0,0,0,128,63,0,0,128,63,0,0,0,0,0,0,128,63,0,0,0,0,0,0,128,63,3,0,0,0,0,2,0,0,0,1,0,0,0,3,0,0,0,0,1,0,0,0,3,0,0,0,3,0,0,0,0,3,0,0,0,2,0,0,0,3,1,0,0,0,2,0,0,0,3,0,0,0]

def comments := ["Created in Blender version 5.3.0".toList.map Char.toNat]

theorem control_file : PLY.matchesFile controlBytes comments control = true := by
  with_unfolding_all rfl

theorem translated_file : PLY.matchesFile translatedBytes comments collapsed = true := by
  with_unfolding_all rfl

theorem mismatched_file : PLY.matchesFile translatedBytes comments shifted = false := by
  with_unfolding_all rfl

def displacement (a b : V3) : V3 := ⟨b.x-a.x,b.y-a.y,b.z-a.z⟩

def det (p q r : V3) : Int :=
  p.x * (q.y*r.z - q.z*r.y) + p.y * (q.z*r.x - q.x*r.z) + p.z * (q.x*r.y - q.y*r.x)

/-- Oriented volume of the simplex in vertex order. -/
def volume (m : Mesh) : Rat :=
  let v := fun i => displacement (m.point 0) (m.point i)
  (det (v 1) (v 2) (v 3) : Rat) / (6 * (m.denominator : Rat)^3)

def flat (m : Mesh) : List Nat :=
  m.faces.zipIdx.filterMap fun (f,i) =>
    if independent (m.point f.a) (m.point f.b) (m.point f.c) then none else some i

theorem thin_volume (x : Int) : volume (thin x) = 1/6442450944 := by
  norm_num [volume,thin,Mesh.point,displacement,det]

theorem file_geometry :
    volume control = 1/6442450944 ∧ volume shifted = 1/6442450944 ∧
    volume collapsed = 0 ∧ flat control = [] ∧ flat shifted = [] ∧ flat collapsed = [0,1] := by
  decide +kernel

end ProofMesh.Tetra

#print axioms ProofMesh.Tetra.control_file
#print axioms ProofMesh.Tetra.translated_file
#print axioms ProofMesh.Tetra.mismatched_file
#print axioms ProofMesh.Tetra.thin_volume
#print axioms ProofMesh.Tetra.file_geometry
