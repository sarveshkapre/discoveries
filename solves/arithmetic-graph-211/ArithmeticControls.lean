import Mathlib.Data.List.Nodup

/-! Two cyclic valuation maps on 1,...,211. A missing value records a
number with a prime factor outside the given table. Every number in the
range is a product of at most seven primes, counting multiplicity. -/
namespace ArithmeticControls
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev Table := List (ℕ × ℕ)

def evaluate (m : ℕ) (t : Table) : ℕ → ℕ → Option ℕ
  | 0, n => if n = 1 then some 0 else none
  | fuel + 1, n =>
    if n = 1 then some 0 else do
      let (p, v) ← t.find? (fun z => n % z.1 == 0)
      let u ← evaluate m t fuel (n / p)
      return (u + v) % m

def labels (m : ℕ) (t : Table) : List ℕ :=
  (List.range 211).filterMap fun i => evaluate m t 7 (i+1)

def to59 : Table :=
  [(2, 1), (3, 187), (5, 37), (7, 147), (11, 117), (13, 58),
   (17, 131), (19, 195), (23, 207), (29, 89), (31, 43), (37, 103),
   (41, 202), (43, 54), (47, 178), (53, 127), (59, 135)]

def allPrimes : Table :=
  [(2, 1), (3, 122), (5, 140), (7, 81), (11, 11), (13, 55),
   (17, 118), (19, 180), (23, 16), (29, 36), (31, 167), (37, 72),
   (41, 114), (43, 200), (47, 186), (53, 25), (59, 192), (61, 53),
   (67, 87), (71, 39), (73, 64), (79, 78), (83, 98), (89, 102),
   (97, 105), (101, 160), (103, 165), (107, 20), (109, 24), (113, 30),
   (127, 44), (131, 61), (137, 75), (139, 91), (149, 96), (151, 100),
   (157, 111), (163, 132), (167, 146), (173, 150), (179, 157), (181, 170),
   (191, 174), (193, 184), (197, 185), (199, 197), (211, 198)]

theorem partial212 : (labels 212 to59).length = 169 ∧ (labels 212 to59).Nodup := by
  decide +kernel

theorem positive213 : (labels 213 allPrimes).length = 211 ∧ (labels 213 allPrimes).Nodup := by
  decide +kernel

#print axioms partial212
#print axioms positive213
end ArithmeticControls
