/- Origin: A. Uyar (MIT), published/ES7/LowCatalogue.lean; abstract version (signs with the four-point rule instead of points of the plane). -/
module

public import Heptagon.Signed44.Activation

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
-- Port note: only the catalogue; the part about `Contact` (rejected points) is left out.

noncomputable section
namespace ES7A
open Finset Frame

/-- The nonincreasing tuples from the 3 by 3 rectangle in area order.
Each tuple occupies a byte with the first column in the low two bits. -/
def lowColumn (i r : ℕ) : ℕ := (0x3f2f1f2b0f1b2a0b171a070a1603061502050100 >>> (8*i + 2*r)) &&& 3

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem lowCatalogue_complete :
    ∀ a b c : Fin 4, c ≤ b → b ≤ a → ∃ i : Fin 20,
      lowColumn i 0 = a ∧ lowColumn i 1 = b ∧ lowColumn i 2 = c := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem lowCatalogue_unique :
    ∀ i j : Fin 20, lowColumn i 0 = lowColumn j 0 → lowColumn i 1 = lowColumn j 1 →
      lowColumn i 2 = lowColumn j 2 → i = j := by
  decide +kernel

end ES7A
