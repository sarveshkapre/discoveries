module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! An explicit perfect U-FASS construction with two 24-bit seeds.
    The field elements are the three coefficient bits in F₂[t]/(t³+t+1). -/
namespace PerfectAnonymous

abbrev K := Fin 8
abbrev Seat := Fin 5
abbrev Coord := Fin 8
abbrev Share := Coord → K
abbrev Seed := Share × Share

def add (x y : K) : K := Fin.ofNat 8 (x.val ^^^ y.val)

def step (x : Nat) : Nat := (x <<< 1) ^^^ (if x &&& 4 = 0 then 0 else 11)

def mul (x y : K) : K :=
  let a := x.val
  let b := step a
  let c := step b
  Fin.ofNat 8 ((if y.val &&& 1 = 0 then 0 else a) ^^^
              (if y.val &&& 2 = 0 then 0 else b) ^^^
              (if y.val &&& 4 = 0 then 0 else c))

def square (x : K) : K := mul x x
def scalar (s : Bool) (m a d : K) : K :=
  add (add a (mul m d)) (if s then square m else 0)

def rows : Coord → Seat → K :=
  ![![0,1,7,2,5], ![0,1,2,3,7], ![0,1,6,4,3], ![0,1,3,6,2],
    ![0,1,4,5,7], ![0,1,5,7,2], ![0,1,5,6,4], ![0,1,4,3,6]]

def base : Seat → K := ![0,1,2,3,4]
def slope (s : Bool) (c : Coord) (i : Seat) : K :=
  if s then rows c i else base i

def deal (s : Bool) (r : Seed) (i : Seat) : Share :=
  fun c => scalar s (slope s c i) (r.1 c) (r.2 c)

def relation (x y z coeff : K) : Prop := add y x = mul coeff (add z x)
instance (x y z coeff : K) : Decidable (relation x y z coeff) := by
  unfold relation
  infer_instance

def reconstruct (x y z : Share) : Bool :=
  !(decide (∃ coeff : K, 2 ≤ coeff.val ∧ ∀ c, relation (x c) (y c) (z c) coeff))

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem base_matches :
    ∀ i j k : Seat, i ≠ j → i ≠ k → j ≠ k →
      ∃ coeff : K, 2 ≤ coeff.val ∧ relation (base i) (base j) (base k) coeff := by decide +kernel

private theorem all_ratios :
    ∀ i j k : Seat, i ≠ j → i ≠ k → j ≠ k → ∀ coeff : K, 2 ≤ coeff.val →
      ∃ c : Coord, relation (rows c i) (rows c j) (rows c k) coeff := by decide +kernel

private theorem relation_zero :
    ∀ x y z coeff a d : K, relation x y z coeff →
      relation (scalar false x a d) (scalar false y a d) (scalar false z a d) coeff := by
  decide +kernel

private theorem relation_one :
    ∀ x y z coeff a d : K, x ≠ z → 2 ≤ coeff.val → relation x y z coeff →
      ¬ relation (scalar true x a d) (scalar true y a d) (scalar true z a d) coeff := by
  decide +kernel

private theorem slope_inj :
    ∀ s c (i j : Seat), i ≠ j → slope s c i ≠ slope s c j := by decide +kernel

/-- Every three distinct seats decode, in every ordering of their shares. -/
theorem correct (s : Bool) (r : Seed) (i j k : Seat)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    reconstruct (deal s r i) (deal s r j) (deal s r k) = s := by
  cases s
  · obtain ⟨coeff, hcoeff, match₀⟩ := base_matches i j k ij ik jk
    have found : ∃ μ : K, 2 ≤ μ.val ∧ ∀ c,
         relation (deal false r i c) (deal false r j c) (deal false r k c) μ :=
      ⟨coeff, hcoeff, fun c => relation_zero _ _ _ _ (r.1 c) (r.2 c) match₀⟩
    simp [reconstruct, found]
  · have absent : ¬ ∃ μ : K, 2 ≤ μ.val ∧ ∀ c,
         relation (deal true r i c) (deal true r j c) (deal true r k c) μ := by
      rintro ⟨coeff, hcoeff, allCoordinates⟩
      obtain ⟨c, hc⟩ := all_ratios i j k ij ik jk coeff hcoeff
      exact relation_one _ _ _ _ (r.1 c) (r.2 c) (slope_inj true c i k ik) hcoeff hc (allCoordinates c)
    simp [reconstruct, absent]

def inverse : K → K := ![0,1,5,6,7,2,3,4]

def localPair (s : Bool) (m n : K) (p : K × K) : K × K :=
  (scalar s m p.1 p.2, scalar s n p.1 p.2)

def recoverSeed (s : Bool) (m n : K) (pair : K × K) : K × K :=
  let x := add pair.1 (if s then square m else 0)
  let y := add pair.2 (if s then square n else 0)
  let d := mul (inverse (add m n)) (add x y)
  (add x (mul m d), d)

private theorem inverse_check :
    ∀ s (m n : K), m ≠ n → ∀ a d : K,
      recoverSeed s m n (localPair s m n (a,d)) = (a,d) := by decide +kernel

private theorem local_bijective (s : Bool) (m n : K) (h : m ≠ n) :
    Function.Bijective (localPair s m n) := by
  apply Finite.injective_iff_bijective.mp
  exact (show Function.LeftInverse (recoverSeed s m n) (localPair s m n) from
    fun ⟨a,d⟩ => inverse_check s m n h a d).injective

/-- Each pair output arises from exactly one seed. Uniform finite seeds
    therefore give two independent uniform shares, for either secret. -/
theorem pair_bijective (s : Bool) {i j : Seat} (ij : i ≠ j) :
    Function.Bijective (fun r : Seed => (deal s r i, deal s r j)) := by
  apply Finite.injective_iff_bijective.mp
  intro r r' eq
  have point_eq (c : Coord) :
      (r.1 c, r.2 c) = (r'.1 c, r'.2 c) :=
    (local_bijective s _ _ (slope_inj s c i j ij)).1
      (congrArg (fun p : Share × Share => (p.1 c,p.2 c)) eq)
  exact Prod.ext (funext fun c => congrArg Prod.fst (point_eq c))
    (funext fun c => congrArg Prod.snd (point_eq c))

theorem share_card : Fintype.card Share = 2^24 := by
  change Fintype.card (Fin 8 → Fin 8) = 2^24
  rw [Fintype.card_pi_const, Fintype.card_fin]
  decide

theorem seed_card : Fintype.card Seed = 2^48 := by
  rw [Fintype.card_prod, share_card]
  decide

#print axioms correct
#print axioms pair_bijective
#print axioms share_card

end PerfectAnonymous
