import Init

/-!
# Base-five test for the first 58 strictly increasing denominators

The block test is adapted from the base-five approach in ryamauchi's
proof for the sequence allowing repeated entries (Apache-2.0).
Source: https://github.com/lefttosolve2/open-math-agents/blob/774e403dca8351c9e2a857e7a828f9081b70b9e5/proofs/oeis-a218976.lean

The numbers, direction of the scan and strict test exploiting divisibility
by four are specific to this certificate. See Soundness.lean for the proof.
-/

namespace StrictFactorial

/-- Fixed-point denominator. -/
def scale : Nat := 4611686018427387904

/-- Denominators in order of selection. -/
def choices : List Nat := [
  6, 16, 116, 241, 242,
  491, 991, 2491, 3331, 14966,
  15556, 62491, 78116, 83331, 249991,
  264866, 546841, 1109366, 2265491, 4999861,
  4999991, 5837041, 12499996, 25249861, 26011861,
  36249091, 80070866, 190999991, 242090611, 365038621,
  976562241, 1210466866, 1830622801, 5126859361, 10986168741,
  10986249241, 17040234241, 36365078066, 40526633831, 121581934081,
  225800388121, 451600777441, 528515537491, 1825389809366, 1827148011841,
  2728025311861, 5493163530241, 11349990156241, 11351009667361, 12890622187441,
  13427728356241, 56915033184241, 56915283084361, 72478515218116, 121217770171831,
  363653310546241, 376696523328116, 533792964192497]

/-- Descending denominators paired with upward-rounded slopes. -/
def weights : List (Nat × Nat) := [
  (533792964192497, 34558), (376696523328116, 48970),
  (363653310546241, 50727), (121217770171831, 152179),
  (72478515218116, 254514), (56915283084361, 324109),
  (56915033184241, 324111), (13427728356241, 1373780),
  (12890622187441, 1431021), (11351009667361, 1625120),
  (11349990156241, 1625266), (5493163530241, 3358128),
  (2728025311861, 6761941), (1827148011841, 10095923),
  (1825389809366, 10105647), (528515537491, 34902937),
  (451600777441, 40847459), (225800388121, 81694918),
  (121581934081, 151722740), (40526633831, 455175828),
  (36365078066, 507265351), (17040234241, 1082540523),
  (10986249241, 1679075695), (10986168741, 1679087998),
  (5126859361, 3598059314), (1830622801, 10076758612),
  (1210466866, 15239363086), (976562241, 18889470942),
  (365038621, 50533677843), (242090611, 76197684816),
  (190999991, 96579816456), (80070866, 230380224360),
  (36249091, 508888459402), (26011861, 709166640315),
  (25249861, 730568143473), (12499996, 1475739998134),
  (5837041, 3160290303548), (4999991, 3689355455582),
  (4999861, 3689451381491), (2265491, 8142492763693),
  (1109366, 16628185895106), (546841, 33733286409962),
  (264866, 69645572001350), (249991, 73789632721617),
  (83331, 221367127164076), (78116, 236145528108321),
  (62491, 295190412598768), (15556, 1185828238217380),
  (14966, 1232576778946249), (3331, 5537899751939223),
  (2491, 7405356914375573), (991, 18614272526447580),
  (491, 37569743530976684), (242, 76226215180617982),
  (241, 76542506529915152), (116, 159023655807840963),
  (16, 1152921504606846976), (6, 3074457345618258603)]

/-- Excess of a linear penalty over the digit deficit in a block of width 5^j. -/
def excess : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, slope => 4 * (slope - scale) + excess j (5 * slope)

/-- The growing slope is the part of the unit slope left after the linear floors.
When no multiple lies inside the interval, replace a linear bound with a constant. -/
def scan (lo hi j digits : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], gap, count =>
    excess j gap + scale * (digits + 4 * count) < gap * hi + 5 * scale
  | (d, z) :: tail, gap, count =>
    if d ≤ hi - lo then
      excess j gap + scale * (digits + 4 * count) < gap * hi + 5 * scale
    else
      let q := hi / d
      if q * d ≤ lo then scan lo hi j digits tail (gap + z) (count + q)
      else scan lo hi j digits tail gap count

/-- Cover the numbers N in [u 5^j, (u+1) 5^j), with s equal to the digit sum of u. -/
def cover : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | j + 1, u, s =>
    let b := u * 5^(j+1)
    let hi := b + 5^(j+1) - 10
    if b + 5^(j+1) ≤ 10 then true
    else if b ≥ 10 && scan (b-9) hi (j+1) (s+4*(j+1)) weights 25829 0 then true
    else
      cover j (5*u) s && cover j (5*u+1) (s+1) && cover j (5*u+2) (s+2) &&
        cover j (5*u+3) (s+3) && cover j (5*u+4) (s+4)

end StrictFactorial
