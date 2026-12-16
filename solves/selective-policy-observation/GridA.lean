-- Derived from CedarBench and AutoCedar. Converted to weighted fibers. See NOTICE.txt.
import GridCut

namespace GridCut
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def sample0 : Packet :=
  ⟨[
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [0,1]],
    [0],4,0⟩

theorem pass0 : verify sample0 = true := by decide +kernel

def sample3 : Packet :=
  ⟨[
    plain [1,0],
    plain [1,0],
    plain [1,1],
    plain [1,1,1],
    plain [0,0,1]],
    [0],7,0⟩

theorem pass3 : verify sample3 = true := by decide +kernel

def sample6 : Packet :=
  ⟨[
    plain [2,12],
    plain [0,0],
    plain [0,0],
    plain [0,0],
    plain [1,1],
    plain [3,13],
    plain [0,0],
    plain [0,0],
    plain [0,0],
    plain [1,1],
    plain [4,14],
    plain [5,15],
    plain [6,16],
    plain [7,17],
    plain [1,1],
    ⟨[8,18],[18,18],[8,8]⟩,
    ⟨[9,19],[19],[9]⟩,
    plain [10,20],
    plain [11,21],
    plain [1,0],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [2,4,0,1],
    plain [0,5,1,1],
    plain [0,6,1,1],
    plain [0,7,1,1],
    plain [1,1,1,1],
    plain [3,8,0,1],
    plain [0,9,1,1],
    plain [0,10,1,1],
    plain [0,11,1,1],
    plain [1,1,1,1],
    plain [12,14,0,1],
    plain [0,15,1,1],
    plain [0,16,1,1],
    plain [0,17,1,1],
    plain [1,1,1,1],
    plain [13,18,0,1],
    plain [0,19,1,1],
    plain [0,20,1,1],
    plain [0,21,1,1],
    plain [1,0,1,1],
    plain [2,3],
    plain [0,0],
    plain [0,0],
    plain [0,0],
    plain [1,1],
    plain [4,8],
    plain [5,9],
    plain [6,10],
    plain [7,11],
    plain [1,1],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [12,13],
    plain [0,0],
    plain [0,0],
    plain [0,0],
    plain [1,1],
    ⟨[14,18],[18,18],[14,14]⟩,
    plain [15,19],
    plain [16,20],
    plain [17,21],
    plain [1,0],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [2,0,0,0,1],
    plain [3,0,0,0,1],
    plain [4,5,6,7,1],
    ⟨[8,9,10,11,1],[8,8,9],[1,1,1]⟩,
    plain [0,1,1,1,1],
    plain [0,1,1,1,1],
    plain [1,1,1,1,1],
    plain [1,1,1,1,1],
    plain [12,0,0,0,1],
    plain [13,0,0,0,1],
    ⟨[14,15,16,17,1],[14,14],[1,1]⟩,
    ⟨[18,19,20,21,0],[0,0,0,0,0],[18,18,18,18,19]⟩,
    plain [0,1,1,1,1],
    plain [0,1,1,1,1],
    plain [1,1,1,1,1],
    plain [1,1,1,1,1]],
    [0],112,5⟩

theorem pass6 : verify sample6 = true := by decide +kernel

def sample9 : Packet :=
  ⟨[
    plain [2,0,3,1]],
    [0],4,0⟩

theorem pass9 : verify sample9 = true := by decide +kernel

def sample12 : Packet :=
  ⟨[
    plain [1,0,0]],
    [0],3,0⟩

theorem pass12 : verify sample12 = true := by decide +kernel

def sample15 : Packet :=
  ⟨[
    plain [0,2,3,1]],
    [0],4,0⟩

theorem pass15 : verify sample15 = true := by decide +kernel

def sample18 : Packet :=
  ⟨[
    plain [0,0,1],
    plain [0,0,1],
    plain [0,0,1],
    plain [0,0,1],
    plain [0,1,1],
    plain [0,0,0,0,0],
    plain [0,0,0,0,1],
    plain [1,1,1,1,1]],
    [0],20,0⟩

theorem pass18 : verify sample18 = true := by decide +kernel

def sample21 : Packet :=
  ⟨[
    plain [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]],
    [0],51,0⟩

theorem pass21 : verify sample21 = true := by decide +kernel

def sample24 : Packet :=
  ⟨[
    plain [1,1,2,4,6],
    plain [1,1,0,0,7],
    plain [1,0,3,5,8],
    plain [1,1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,0,1],
    plain [2,0,3,1],
    plain [4,0,5,1],
    plain [6,7,8,1]],
    [0],22,0⟩

theorem pass24 : verify sample24 = true := by decide +kernel

def sample27 : Packet :=
  ⟨[
    plain [0,0,0,0,1],
    plain [1,1,1,1,1],
    plain [0,1],
    plain [0,1],
    plain [0,1],
    plain [0,1],
    plain [1,1]],
    [0],13,0⟩

theorem pass27 : verify sample27 = true := by decide +kernel

def sample30 : Packet :=
  ⟨[
    plain [0,0,0,1],
    plain [1,1,1,1],
    plain [0,1],
    plain [0,1],
    plain [0,1],
    plain [1,1]],
    [0],10,0⟩

theorem pass30 : verify sample30 = true := by decide +kernel

def sample33 : Packet :=
  ⟨[
    plain [1,1,1,1,1],
    plain [1,1,1,1,1],
    plain [1,1,1,1,1],
    plain [1,1,1,1,1],
    plain [1,1,1,0,0],
    plain [1,1,0,0,0],
    plain [1,2,3,4,5],
    plain [1,1,1,1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,2],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,3],
    plain [1,1],
    plain [1,0],
    plain [1,0],
    plain [1,4],
    plain [1,1],
    plain [1,0],
    plain [1,0],
    plain [1,5],
    plain [1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,2,1],
    plain [1,1,1,1],
    plain [1,0,3,1],
    plain [1,1,1,1],
    plain [0,0,4,1],
    plain [1,1,1,1],
    plain [0,0,5,1]],
    [0],32,0⟩

theorem pass33 : verify sample33 = true := by decide +kernel

def sample36 : Packet :=
  ⟨[
    ⟨[2,0,6,8],[0,0,0,0],[8,8,8,8]⟩,
    plain [3,1,0,1],
    ⟨[4,1,7,1],[7,7,7,7],[1,1,1,1]⟩,
    plain [5,1,0,1],
    plain [2,4],
    plain [3,5],
    plain [0,1],
    plain [1,1],
    ⟨[6,7],[6,6],[7,7]⟩,
    plain [0,0],
    ⟨[8,1],[8,8],[1,1]⟩,
    plain [1,1],
    plain [2,3],
    plain [4,5],
    plain [0,1],
    plain [1,1],
    ⟨[6,0],[0,0],[6,6]⟩,
    ⟨[7,0],[0,0],[7,7]⟩,
    ⟨[8,1],[8,8],[1,1]⟩,
    plain [1,1]],
    [0],12,8⟩

theorem pass36 : verify sample36 = true := by decide +kernel

def sample39 : Packet :=
  ⟨[
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1]],
    [0],6,0⟩

theorem pass39 : verify sample39 = true := by decide +kernel

def sample42 : Packet :=
  ⟨[
    plain [0,0],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [0,0],
    plain [1,0],
    plain [0,0],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [0,1],
    plain [0,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [0,1],
    plain [0,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,0],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,0],
    plain [0,0],
    plain [1,0],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [0,1],
    plain [0,0],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [0,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,0],
    plain [1,1],
    plain [0,0],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1]],
    [0],60,0⟩

theorem pass42 : verify sample42 = true := by decide +kernel

def sample45 : Packet :=
  ⟨[
    plain [0,0],
    plain [1,1],
    plain [0,0],
    plain [1,1],
    plain [0,0],
    plain [1,0],
    plain [0,0],
    plain [1,1],
    plain [0,0],
    plain [1,1],
    plain [0,0],
    plain [1,1],
    plain [0,0],
    plain [1,0],
    plain [0,0],
    plain [1,1],
    plain [0,1,0,1],
    plain [0,1,0,1],
    plain [0,1,0,1],
    plain [0,0,0,1]],
    [0],20,0⟩

theorem pass45 : verify sample45 = true := by decide +kernel

def sample48 : Packet :=
  ⟨[
    plain [2,4,1,1],
    plain [3,5,0,1],
    plain [2,3],
    plain [4,5],
    plain [1,0],
    plain [1,1]],
    [0],6,0⟩

theorem pass48 : verify sample48 = true := by decide +kernel

def sample51 : Packet :=
  ⟨[
    plain [0,0,0,0,0],
    plain [0,1,1,1,1],
    plain [2,3,4,1,1],
    plain [1,1,1,1,1],
    plain [0,0,2,1],
    plain [0,1,3,1],
    plain [0,1,4,1],
    plain [0,1,1,1],
    plain [0,1,1,1]],
    [0],25,0⟩

theorem pass51 : verify sample51 = true := by decide +kernel

def sample54 : Packet :=
  ⟨[
    plain [0,0,0,1]],
    [0],4,0⟩

theorem pass54 : verify sample54 = true := by decide +kernel

def sample57 : Packet :=
  ⟨[
    plain [2,3,4,0,5,1]],
    [0],6,0⟩

theorem pass57 : verify sample57 = true := by decide +kernel

def sample60 : Packet :=
  ⟨[
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [0,0],
    plain [1,0],
    plain [1,1],
    plain [1,1,1],
    plain [1,0,1],
    plain [0,1,1],
    plain [0,0,1]],
    [0],17,0⟩

theorem pass60 : verify sample60 = true := by decide +kernel

end GridCut

#print axioms GridCut.pass60
