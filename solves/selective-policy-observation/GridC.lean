-- Derived from CedarBench and AutoCedar. Converted to weighted fibers. See NOTICE.txt.
import GridCut

namespace GridCut
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def sample2 : Packet :=
  ⟨[
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,0]],
    [0],4,0⟩

theorem pass2 : verify sample2 = true := by decide +kernel

def sample5 : Packet :=
  ⟨[
    plain [0,0],
    plain [0,0],
    plain [0,0],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [2,6],
    ⟨[3,7],[7,7],[3,3]⟩,
    plain [4,8],
    plain [5,9],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,2,1],
    plain [0,3,1],
    plain [0,4,1],
    plain [0,5,1],
    plain [1,1,1],
    plain [1,1,1],
    plain [0,6,1],
    plain [0,7,1],
    plain [0,8,1],
    plain [0,9,1],
    plain [1,1,1],
    plain [1,0,1],
    plain [0,0,1],
    plain [0,0,1],
    plain [2,4,1],
    ⟨[3,5,1],[3,3],[1,1]⟩,
    plain [1,1,1],
    plain [1,1,1],
    plain [0,0,1],
    plain [0,0,1],
    ⟨[6,8,1],[6],[1]⟩,
    ⟨[7,9,0],[0,0,0],[7,7,7]⟩,
    plain [1,1,1],
    plain [1,1,1],
    plain [0,0],
    plain [0,0],
    plain [1,1],
    plain [2,3],
    plain [4,5],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,0],
    plain [0,0],
    plain [1,1],
    ⟨[6,7],[7],[6]⟩,
    plain [8,9],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1]],
    [0],43,3⟩

theorem pass5 : verify sample5 = true := by decide +kernel

def sample8 : Packet :=
  ⟨[
    plain [0,1]],
    [0],2,0⟩

theorem pass8 : verify sample8 = true := by decide +kernel

def sample11 : Packet :=
  ⟨[
    plain [1,1,1,1],
    ⟨[0,2,3,5],[0,0,0,0],[2,2,3,3]⟩,
    plain [1,1,1,1],
    plain [1,1,0,1],
    plain [1,1,1,1],
    plain [1,0,4,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [0,1,1,1],
    plain [1,1,1,1],
    plain [2,1,0,1],
    plain [1,1,1,1],
    plain [3,0,4,1],
    plain [1,1,1,1],
    plain [5,1,1,1],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    ⟨[1,2],[2,2],[1,1]⟩,
    plain [1,1],
    plain [1,0],
    plain [1,1],
    ⟨[1,3],[3,3],[1,1]⟩,
    plain [1,0],
    plain [1,4],
    plain [1,1],
    plain [1,5],
    plain [1,1],
    plain [1,1],
    plain [1,1]],
    [0],26,4⟩

theorem pass11 : verify sample11 = true := by decide +kernel

def sample14 : Packet :=
  ⟨[
    plain [0,0,1]],
    [0],3,0⟩

theorem pass14 : verify sample14 = true := by decide +kernel

def sample17 : Packet :=
  ⟨[
    plain [2,3,1],
    plain [0,0,0],
    plain [1,4,1],
    plain [1,1,1],
    plain [2,0,1,1],
    plain [3,0,4,1],
    plain [1,0,1,1]],
    [0],12,0⟩

theorem pass17 : verify sample17 = true := by decide +kernel

def sample20 : Packet :=
  ⟨[
    plain [2,0,1]],
    [0],3,0⟩

theorem pass20 : verify sample20 = true := by decide +kernel

def sample23 : Packet :=
  ⟨[
    plain [1,1,0,3,5],
    plain [1,1,1,0,6],
    plain [1,0,2,4,7],
    plain [1,1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,0,1],
    plain [0,1,2,1],
    plain [3,0,4,1],
    plain [5,6,7,1]],
    [0],27,0⟩

theorem pass23 : verify sample23 = true := by decide +kernel

def sample26 : Packet :=
  ⟨[
    plain [0,0,1],
    plain [0,0,1],
    plain [0,0,1],
    plain [0,0,1],
    plain [0,0,1],
    ⟨[2,3,1],[2,2,2],[1,1,1]⟩,
    ⟨[0,0,0,0,0,2],[0,0,0],[2,2,2]⟩,
    plain [0,0,0,0,0,3],
    plain [1,1,1,1,1,1]],
    [0,2,3],15,3⟩

theorem pass26 : verify sample26 = true := by decide +kernel

def sample29 : Packet :=
  ⟨[
    plain [0,0,1],
    plain [1,1,1],
    plain [0,1],
    plain [0,1],
    plain [1,1]],
    [0],7,0⟩

theorem pass29 : verify sample29 = true := by decide +kernel

def sample32 : Packet :=
  ⟨[
    plain [1,1],
    plain [0,1],
    plain [1,0],
    plain [1,1]],
    [0],4,0⟩

theorem pass32 : verify sample32 = true := by decide +kernel

def sample35 : Packet :=
  ⟨[
    plain [1,1],
    plain [2,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1,1],
    plain [2,0,1],
    plain [1,1,1],
    plain [1,1,1],
    plain [1,2],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1]],
    [0],7,0⟩

theorem pass35 : verify sample35 = true := by decide +kernel

def sample38 : Packet :=
  ⟨[
    plain [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]],
    [0],26,0⟩

theorem pass38 : verify sample38 = true := by decide +kernel

def sample41 : Packet :=
  ⟨[
    plain [1,1],
    plain [0,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,0],
    plain [2,3],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [0,0],
    plain [1,2],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,0],
    plain [1,3],
    plain [1,0],
    plain [1,1],
    plain [1,0,1,1,1],
    plain [1,0,2,1,1],
    plain [1,0,1,1,1],
    plain [1,0,3,0,1]],
    [0],24,0⟩

theorem pass41 : verify sample41 = true := by decide +kernel

def sample44 : Packet :=
  ⟨[
    ⟨[1,3],[3,3],[1,1]⟩,
    plain [0,0],
    plain [2,4],
    plain [1,0,2],
    ⟨[3,0,4],[0,0],[3,3]⟩],
    [0,2,3,4],3,2⟩

theorem pass44 : verify sample44 = true := by decide +kernel

def sample47 : Packet :=
  ⟨[
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,3],
    plain [1,4],
    plain [0,1],
    plain [1,1],
    plain [1,5],
    plain [1,6],
    plain [0,1],
    plain [1,0],
    plain [2,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,2],
    plain [1,0],
    plain [0,1],
    plain [1,1],
    plain [1,5],
    plain [1,6],
    plain [0,1],
    plain [1,0],
    plain [3,1],
    plain [4,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,2],
    plain [1,0],
    plain [0,1],
    plain [1,1],
    plain [1,3],
    plain [1,4],
    plain [0,1],
    plain [1,0],
    plain [5,1],
    plain [6,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,0],
    plain [1,0],
    plain [2,1],
    plain [1,1],
    plain [1,0],
    plain [1,4],
    plain [3,1],
    plain [1,6],
    plain [5,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,0],
    plain [1,2],
    plain [0,1],
    plain [1,1],
    plain [1,0],
    plain [1,3],
    plain [4,1],
    plain [1,5],
    plain [6,1],
    plain [0,1],
    plain [1,1]],
    [0],50,0⟩

theorem pass47 : verify sample47 = true := by decide +kernel

def sample50 : Packet :=
  ⟨[
    plain [0,1,1],
    plain [1,1,1],
    plain [0,1],
    plain [1,1],
    plain [1,1]],
    [0],5,0⟩

theorem pass50 : verify sample50 = true := by decide +kernel

def sample53 : Packet :=
  ⟨[
    plain [1,2],
    plain [1,3],
    plain [1,1],
    plain [1,1],
    ⟨[1,4],[4,4],[1,1]⟩,
    ⟨[1,5],[5,5],[1,1]⟩,
    ⟨[1,6],[6,6],[1,1]⟩,
    ⟨[1,7],[7,7],[1,1]⟩,
    plain [1,1],
    ⟨[1,8],[8,8],[1,1]⟩,
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,0],
    plain [1,0],
    plain [1,0],
    plain [1,9],
    plain [1,10],
    plain [1,0],
    plain [1,1],
    ⟨[1,11],[11,11],[1,1]⟩,
    ⟨[1,12],[12,12],[1,1]⟩,
    ⟨[1,13],[13,13],[1,1]⟩,
    plain [1,14],
    plain [1,1],
    plain [1,15],
    plain [1,1],
    plain [1,1],
    plain [1,16],
    plain [1,17],
    plain [1,18],
    plain [1,19],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [2,1,9,1],
    plain [3,8,10,15],
    plain [1,1,0,1],
    plain [1,1,1,1],
    ⟨[4,0,11,16],[0,0,0,0],[4,4,11,11]⟩,
    ⟨[5,0,12,17],[0,0,0,0],[5,5,12,12]⟩,
    ⟨[6,0,13,18],[0,0,0,0],[6,6,6,6]⟩,
    ⟨[7,0,14,19],[0,0,0,0],[7,7,7,7]⟩,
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
    plain [2,4],
    plain [3,5],
    ⟨[1,6],[6,6],[1,1]⟩,
    ⟨[1,7],[7,7],[1,1]⟩,
    plain [1,0],
    ⟨[8,0],[0,0],[8,8]⟩,
    plain [1,0],
    plain [1,0],
    plain [9,11],
    plain [10,12],
    ⟨[0,13],[0,0],[13,13]⟩,
    plain [1,14],
    plain [1,16],
    plain [15,17],
    plain [1,18],
    plain [1,19],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [1,1,1,1],
    plain [2,3,1,1],
    plain [4,5,6,7],
    plain [1,8,1,1],
    plain [0,0,0,0],
    plain [9,10,0,1],
    plain [11,12,13,14],
    plain [1,15,1,1],
    plain [16,17,18,19]],
    [0],24,20⟩

theorem pass53 : verify sample53 = true := by decide +kernel

def sample56 : Packet :=
  ⟨[
    plain [0,1,1,0,0],
    plain [1,1,1,1,1],
    plain [0,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [0,1]],
    [0],11,0⟩

theorem pass56 : verify sample56 = true := by decide +kernel

def sample59 : Packet :=
  ⟨[
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [0,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,1],
    plain [1,1],
    plain [1,0],
    plain [1,1],
    plain [1,1]],
    [0],6,0⟩

theorem pass59 : verify sample59 = true := by decide +kernel

end GridCut

#print axioms GridCut.pass59
