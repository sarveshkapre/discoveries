import Transfer
import SixFifths

/- The only extra trust in these results is the compiled search named in SixFifthsCheck. -/
namespace WitnessDescent
open Filter Topology

theorem six_fifths_dial : Recaman.Dial (6 / 5) :=
  from_count (fun _ _ h => six_fifths h)

theorem reach_eleven : Recaman.ρ ≤ 1 / 11 :=
  (bounds_from_dial six_fifths_dial).1

theorem growth_twenty_two :
    Recaman.EvLe (fun n => Recaman.a n) 2 (1 / 22) :=
  (bounds_from_dial six_fifths_dial).2

theorem subtraction_frequency (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (5 / 11 - ε) * N ≤ (Recaman.S N : ℝ) ∧ (Recaman.S N : ℝ) ≤ (1 / 2) * N :=
  proportion_from_growth growth_twenty_two ε he

#print axioms six_fifths_dial
#print axioms reach_eleven
#print axioms growth_twenty_two
#print axioms subtraction_frequency
end WitnessDescent
