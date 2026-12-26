import All

/-!
# Negative controls for the certificate checker

Each theorem evaluates the real checker on deliberately corrupted data. They test
specific failure modes. Soundness itself is proved separately in `Seven.check_ok`.
-/

namespace Seven

-- If all seven slots of the first share are zero, recovery on an incident edge fails.
def omitFirst : Data := fun a => if a.1 = 0 then 0 else data a
theorem rejectOmission : check omitFirst witness [0, 1, 2, 3, 4, 5] = false := by decide +kernel

-- A correct table with all-zero decoder / translation witnesses must also fail.
theorem rejectEmpty : check data (fun _ => 0) [1, 0, 5, 4, 3, 2] = false := by decide +kernel

-- Delete only the seventh share. The six-path constraints would miss this.
def omitClosing : Data := fun a => if a.1 = 6 then 0 else data a
theorem rejectClosing : check omitClosing witness [0, 1, 4, 2, 3, 5] = false := by decide +kernel

-- Keep the recovery maps intact while destroying all privacy translations.
def recoveryOnly : Witness := fun n => witness n % (2^2744)
theorem rejectBadPrivacy : check data recoveryOnly [0, 1, 4, 2, 3, 5] = false := by decide +kernel

end Seven
