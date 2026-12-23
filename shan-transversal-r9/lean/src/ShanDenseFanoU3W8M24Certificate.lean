import ShanDenseFanoU3W8
import ShanDenseFanoU3W8M24R0O0L0
import ShanDenseFanoU3W8M24R0O0L1
import ShanDenseFanoU3W8M24R0O0L2
import ShanDenseFanoU3W8M24R0O0L3
import ShanDenseFanoU3W8M24R0O0L4
import ShanDenseFanoU3W8M24R0O0L5
import ShanDenseFanoU3W8M24R0O1L0
import ShanDenseFanoU3W8M24R0O1L1
import ShanDenseFanoU3W8M24R0O1L2
import ShanDenseFanoU3W8M24R0O1L3
import ShanDenseFanoU3W8M24R0O1L4
import ShanDenseFanoU3W8M24R0O1L5
import ShanDenseFanoU3W8M24R1O0L0
import ShanDenseFanoU3W8M24R1O0L1
import ShanDenseFanoU3W8M24R1O0L2
import ShanDenseFanoU3W8M24R1O0L3
import ShanDenseFanoU3W8M24R1O0L4
import ShanDenseFanoU3W8M24R1O0L5
import ShanDenseFanoU3W8M24R1O1L0
import ShanDenseFanoU3W8M24R1O1L1
import ShanDenseFanoU3W8M24R1O1L2
import ShanDenseFanoU3W8M24R1O1L3
import ShanDenseFanoU3W8M24R1O1L4
import ShanDenseFanoU3W8M24R1O1L5
namespace ShanDenseSearch
theorem rootLen_W348_0 : (canonCutU3W8 24 1536 1).length = 3 := by decide +kernel
theorem skipped_W348_0 : cutAt 4 (canonCutU3W8 24 1536 1) 2 = false := by decide +kernel
theorem ownerLen_W348_0_0 : (ownerCutU3W8 24 1536 0 1).length = 6 := by decide +kernel
theorem ownerClosed_W348_0_0 : cutAt 4 (canonCutU3W8 24 1536 1) 0 = false := by
  apply complete_ownerCutU3W8 1
  intro i hi
  rw [ownerLen_W348_0_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW348_0_0_0
  · exact closedW348_0_0_1
  · exact closedW348_0_0_2
  · exact closedW348_0_0_3
  · exact closedW348_0_0_4
  · exact closedW348_0_0_5
theorem ownerLen_W348_0_1 : (ownerCutU3W8 24 1536 1 1).length = 6 := by decide +kernel
theorem ownerClosed_W348_0_1 : cutAt 4 (canonCutU3W8 24 1536 1) 1 = false := by
  apply complete_ownerCutU3W8 1
  intro i hi
  rw [ownerLen_W348_0_1] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW348_0_1_0
  · exact closedW348_0_1_1
  · exact closedW348_0_1_2
  · exact closedW348_0_1_3
  · exact closedW348_0_1_4
  · exact closedW348_0_1_5
theorem rootClosed_W348_0 : cutEval 4 (canonStateU3W8 24 1536) = false := by
  apply complete_canonCutU3W8 1
  intro j hj
  rw [rootLen_W348_0] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W348_0_0
  · exact ownerClosed_W348_0_1
  · exact skipped_W348_0
theorem rootLen_W348_1 : (canonCutU3W8 24 2560 1).length = 3 := by decide +kernel
theorem skipped_W348_1 : cutAt 4 (canonCutU3W8 24 2560 1) 2 = false := by decide +kernel
theorem ownerLen_W348_1_0 : (ownerCutU3W8 24 2560 0 1).length = 6 := by decide +kernel
theorem ownerClosed_W348_1_0 : cutAt 4 (canonCutU3W8 24 2560 1) 0 = false := by
  apply complete_ownerCutU3W8 1
  intro i hi
  rw [ownerLen_W348_1_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW348_1_0_0
  · exact closedW348_1_0_1
  · exact closedW348_1_0_2
  · exact closedW348_1_0_3
  · exact closedW348_1_0_4
  · exact closedW348_1_0_5
theorem ownerLen_W348_1_1 : (ownerCutU3W8 24 2560 1 1).length = 6 := by decide +kernel
theorem ownerClosed_W348_1_1 : cutAt 4 (canonCutU3W8 24 2560 1) 1 = false := by
  apply complete_ownerCutU3W8 1
  intro i hi
  rw [ownerLen_W348_1_1] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW348_1_1_0
  · exact closedW348_1_1_1
  · exact closedW348_1_1_2
  · exact closedW348_1_1_3
  · exact closedW348_1_1_4
  · exact closedW348_1_1_5
theorem rootClosed_W348_1 : cutEval 4 (canonStateU3W8 24 2560) = false := by
  apply complete_canonCutU3W8 1
  intro j hj
  rw [rootLen_W348_1] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W348_1_0
  · exact ownerClosed_W348_1_1
  · exact skipped_W348_1
theorem normalized_24_3_8_excluded (H E : List Mask) : ¬DataU3W8 24 H E := by
  exact exclude_DataU3W8 rootClosed_W348_0 rootClosed_W348_1
#print axioms normalized_24_3_8_excluded
end ShanDenseSearch
