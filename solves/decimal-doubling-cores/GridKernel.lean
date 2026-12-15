import Std

/- Boolean operations on natural numbers represent sets of cells.
   All shifts and all counts below are on nonnegative integers. -/
namespace DecimalGrid

def ones (w : Nat) := 2^w - 1

def tile (gap : Nat) (base : Nat) : Nat → Nat
  | 0 => base
  | h+1 => let x := tile gap base h
           x ||| (x <<< (gap*2^h))

def mask (m a h : Nat) := tile (2*m*a) (ones a) h

def scatter (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | j+1, h, x =>
    let a := 2^j
    let k := mask m a h
    scatter m j (h+1) ((x &&& k) ||| ((x <<< ((m-1)*a)) &&& (k <<< (m*a))))

def collect (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | j+1, h, x =>
    let a := 2^j
    let k := mask m a h
    let y := collect m j (h+1) x
    (y &&& k) ||| ((y >>> ((m-1)*a)) &&& (k <<< a))

def copies (x step : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => copies x step k ||| (x <<< (k*step))

def foldBlocks (x step : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => foldBlocks x step k ||| (x >>> (k*step))

def pass (m w depth x : Nat) :=
  let left := collect m depth 0 (foldBlocks x 1 m) &&& ones w
  let right := scatter m depth 0 (foldBlocks x w m &&& ones w)
  x &&& copies left w m &&& copies right 1 m

def D : Nat := 819200
def start : Nat := copies (ones 81920 <<< 8192) 90112 9

def sieve : Nat → Nat
  | 0 => start
  | k+1 => pass 5 163840 18 (pass 2 409600 19 (sieve k))


/-- Rows store a denominator and a bitmap of its surviving numerators. -/
def rows : List (Nat × Nat) :=
  [(7, 0x7e),
   (11, 0x7fe),
   (13, 0x1ffe),
   (19, 0x7fffe),
   (21, 0x1b2d36),
   (23, 0x7ffffe),
   (27, 0x6db6db6),
   (33, 0x1b69b65b6),
   (37, 0x1ffffffffe),
   (39, 0x6db2db4db6),
   (41, 0x1fffffffffe),
   (51, 0x6db69b6d96db6),
   (63, 0x6cb4db65a6db2d36),
   (73, 0x1fffffffffffffffffe),
   (81, 0x1b6db6db6db6db6db6db6),
   (91, 0x7ef9fbd7eedfb77ebdf9f7e),
   (99, 0x6da6d96db6d36cb6db69b65b6),
   (129, 0x4494c20d92c165029a0d26c10ca4880),
   (251, 0x4420204c14080061a10224019401402802980244085860010283204042200),
   (381, 0x41804a4400822094c040021160341209868045800144240908a00068805864120b01a2100080ca4110400894806080),
   (399, 0x44024240008304860040001940a4120906804112004414002822004882016090482502980002006120c10002424022000),
   (641, 0x448082040204644080106500c0a180841200000c11e0c810128002211a400240810d20154040050280080aa012c2040900096211000520204c1e20c00001208406140c0298200408988100810404880),
   (1923, 0x40040000160004020000000000329000000204008000000000004000001000a0882000000000004180420000080000400000014000100000024110000010002000000880080800800000000000000000000002002900020180010000010900000000020010000000400022000000406004100000000082006020000004400020000000800400000000090800000800180400094004000000000000000000000010010100110000004000800000882400000080002800000020000100000420182000000000004110500080000020000000000010020400000094c00000000004020006800002002000000000)]

def numerators (q bits : Nat) := (List.range q).filter (Nat.testBit bits)
def entries : List (Nat × Nat) :=
  rows.flatMap fun p => (numerators p.1 p.2).map (fun a => (a,p.1))

def atGrid (a q : Nat) := D*a / q

def encode : List (Nat × Nat) → Nat
  | [] => 0
  | (a,q) :: tail => (1 <<< atGrid a q) ||| encode tail

def branchOK (q bits a m : Nat) : Bool :=
  bits.testBit (m*a % q) &&
  (List.range m).any fun k =>
    let b := (k*q+a)/m
    decide (b < q) && bits.testBit b && decide (m*b%q = a)

def rowOK (p : Nat × Nat) : Bool :=
  (numerators p.1 p.2).all fun a =>
    decide ((100*a / p.1)%11 ≠ 0) && decide (a.gcd p.1 = 1) &&
    branchOK p.1 p.2 a 2 && branchOK p.1 p.2 a 5

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem rows_ok : rows.all rowOK = true := by decide +kernel
theorem row_keys : (rows.map Prod.fst).Nodup := by decide +kernel
theorem size : entries.length = 1048 := by decide +kernel
theorem exact_bits : sieve 33 = encode entries := by decide +kernel
theorem separated : sieve 33 &&& (sieve 33 >>> 1) = 0 := by decide +kernel

end DecimalGrid
#print axioms DecimalGrid.rows_ok
#print axioms DecimalGrid.row_keys
#print axioms DecimalGrid.size
#print axioms DecimalGrid.exact_bits
#print axioms DecimalGrid.separated
