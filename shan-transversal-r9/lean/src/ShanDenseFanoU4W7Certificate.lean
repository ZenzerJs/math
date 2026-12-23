import ShanDenseFanoU4W7
import ShanDenseFanoU4W7R0O0L0
import ShanDenseFanoU4W7R0O0L1
import ShanDenseFanoU4W7R0O0L2
import ShanDenseFanoU4W7R0O0L3
import ShanDenseFanoU4W7R0O0L4
import ShanDenseFanoU4W7R0O0L5
import ShanDenseFanoU4W7R0O1L0
import ShanDenseFanoU4W7R0O1L1
import ShanDenseFanoU4W7R0O1L2
import ShanDenseFanoU4W7R0O1L3
import ShanDenseFanoU4W7R0O1L4
import ShanDenseFanoU4W7R0O1L5
import ShanDenseFanoU4W7R1O0L0
import ShanDenseFanoU4W7R1O0L1
import ShanDenseFanoU4W7R1O0L2
import ShanDenseFanoU4W7R1O1L0
import ShanDenseFanoU4W7R1O1L1
import ShanDenseFanoU4W7R2O0L0
import ShanDenseFanoU4W7R2O0L1
import ShanDenseFanoU4W7R2O0L2
import ShanDenseFanoU4W7R2O0L3
import ShanDenseFanoU4W7R2O0L4
import ShanDenseFanoU4W7R2O0L5
import ShanDenseFanoU4W7R2O1L0
import ShanDenseFanoU4W7R2O1L1
import ShanDenseFanoU4W7R2O1L2
import ShanDenseFanoU4W7R2O1L3
import ShanDenseFanoU4W7R2O1L4
import ShanDenseFanoU4W7R2O1L5
import ShanDenseFanoU4W7R3O0L0
import ShanDenseFanoU4W7R3O0L1
import ShanDenseFanoU4W7R3O0L2
import ShanDenseFanoU4W7R3O0L3
import ShanDenseFanoU4W7R3O0L4
import ShanDenseFanoU4W7R3O0L5
import ShanDenseFanoU4W7R3O1L0
import ShanDenseFanoU4W7R3O1L1
import ShanDenseFanoU4W7R3O1L2
import ShanDenseFanoU4W7R3O1L3
import ShanDenseFanoU4W7R3O1L4
import ShanDenseFanoU4W7R3O1L5
import ShanDenseFanoU4W7R4O0L0
import ShanDenseFanoU4W7R4O0L1
import ShanDenseFanoU4W7R4O0L2
import ShanDenseFanoU4W7R4O0L3
import ShanDenseFanoU4W7R4O0L4
import ShanDenseFanoU4W7R4O0L5
import ShanDenseFanoU4W7R4O1L0
import ShanDenseFanoU4W7R4O1L1
import ShanDenseFanoU4W7R4O1L2
import ShanDenseFanoU4W7R4O1L3
import ShanDenseFanoU4W7R4O1L4
import ShanDenseFanoU4W7R4O1L5
import ShanDenseFanoU4W7R5O0L0
import ShanDenseFanoU4W7R5O0L1
import ShanDenseFanoU4W7R5O0L2
import ShanDenseFanoU4W7R5O0L3
import ShanDenseFanoU4W7R5O0L4
import ShanDenseFanoU4W7R5O0L5
import ShanDenseFanoU4W7R5O1L0
import ShanDenseFanoU4W7R5O1L1
import ShanDenseFanoU4W7R5O1L2
import ShanDenseFanoU4W7R5O1L3
import ShanDenseFanoU4W7R5O1L4
import ShanDenseFanoU4W7R5O1L5
import ShanDenseFanoU4W7R6O0L0
import ShanDenseFanoU4W7R6O0L1
import ShanDenseFanoU4W7R6O0L2
import ShanDenseFanoU4W7R6O0L3
import ShanDenseFanoU4W7R6O0L4
import ShanDenseFanoU4W7R6O0L5
import ShanDenseFanoU4W7R6O1L0
import ShanDenseFanoU4W7R6O1L1
import ShanDenseFanoU4W7R6O1L2
import ShanDenseFanoU4W7R6O1L3
import ShanDenseFanoU4W7R6O1L4
import ShanDenseFanoU4W7R6O1L5
import ShanDenseFanoU4W7R7O0L0
import ShanDenseFanoU4W7R7O0L1
import ShanDenseFanoU4W7R7O0L2
import ShanDenseFanoU4W7R7O0L3
import ShanDenseFanoU4W7R7O0L4
import ShanDenseFanoU4W7R7O0L5
import ShanDenseFanoU4W7R7O1L0
import ShanDenseFanoU4W7R7O1L1
import ShanDenseFanoU4W7R7O1L2
import ShanDenseFanoU4W7R7O1L3
import ShanDenseFanoU4W7R7O1L4
import ShanDenseFanoU4W7R7O1L5
namespace ShanDenseSearch
theorem rootLen_W7_0 : (canonCutU4W7 24 (1536,9216) 1).length = 3 := by decide +kernel
theorem skipped_W7_0 : cutAt 4 (canonCutU4W7 24 (1536,9216) 1) 2 = false := by decide +kernel
theorem ownerLen_W7_0_0 : (ownerCutU4W7 24 (1536,9216) 0 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_0_0 : cutAt 4 (canonCutU4W7 24 (1536,9216) 1) 0 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_0_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_0_0_0
  · exact closedW7_0_0_1
  · exact closedW7_0_0_2
  · exact closedW7_0_0_3
  · exact closedW7_0_0_4
  · exact closedW7_0_0_5
theorem ownerLen_W7_0_1 : (ownerCutU4W7 24 (1536,9216) 1 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_0_1 : cutAt 4 (canonCutU4W7 24 (1536,9216) 1) 1 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_0_1] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_0_1_0
  · exact closedW7_0_1_1
  · exact closedW7_0_1_2
  · exact closedW7_0_1_3
  · exact closedW7_0_1_4
  · exact closedW7_0_1_5
theorem rootClosed_W7_0 : cutEval 4 (canonStateU4W7 24 (1536,9216)) = false := by
  apply complete_canonCutU4W7 1
  intro j hj
  rw [rootLen_W7_0] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W7_0_0
  · exact ownerClosed_W7_0_1
  · exact skipped_W7_0
theorem rootLen_W7_1 : (canonCutU4W7 24 (4608,8448) 1).length = 3 := by decide +kernel
theorem skipped_W7_1 : cutAt 4 (canonCutU4W7 24 (4608,8448) 1) 2 = false := by decide +kernel
theorem ownerLen_W7_1_0 : (ownerCutU4W7 24 (4608,8448) 0 1).length = 3 := by decide +kernel
theorem ownerClosed_W7_1_0 : cutAt 4 (canonCutU4W7 24 (4608,8448) 1) 0 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_1_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hk with h|h|h <;> subst i
  · exact closedW7_1_0_0
  · exact closedW7_1_0_1
  · exact closedW7_1_0_2
theorem ownerLen_W7_1_1 : (ownerCutU4W7 24 (4608,8448) 1 1).length = 2 := by decide +kernel
theorem ownerClosed_W7_1_1 : cutAt 4 (canonCutU4W7 24 (4608,8448) 1) 1 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_1_1] at hi
  have hk : i = 0 ∨ i = 1 := by omega
  rcases hk with h|h <;> subst i
  · exact closedW7_1_1_0
  · exact closedW7_1_1_1
theorem rootClosed_W7_1 : cutEval 4 (canonStateU4W7 24 (4608,8448)) = false := by
  apply complete_canonCutU4W7 1
  intro j hj
  rw [rootLen_W7_1] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W7_1_0
  · exact ownerClosed_W7_1_1
  · exact skipped_W7_1
theorem rootLen_W7_2 : (canonCutU4W7 24 (1536,2560) 1).length = 3 := by decide +kernel
theorem skipped_W7_2 : cutAt 4 (canonCutU4W7 24 (1536,2560) 1) 2 = false := by decide +kernel
theorem ownerLen_W7_2_0 : (ownerCutU4W7 24 (1536,2560) 0 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_2_0 : cutAt 4 (canonCutU4W7 24 (1536,2560) 1) 0 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_2_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_2_0_0
  · exact closedW7_2_0_1
  · exact closedW7_2_0_2
  · exact closedW7_2_0_3
  · exact closedW7_2_0_4
  · exact closedW7_2_0_5
theorem ownerLen_W7_2_1 : (ownerCutU4W7 24 (1536,2560) 1 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_2_1 : cutAt 4 (canonCutU4W7 24 (1536,2560) 1) 1 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_2_1] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_2_1_0
  · exact closedW7_2_1_1
  · exact closedW7_2_1_2
  · exact closedW7_2_1_3
  · exact closedW7_2_1_4
  · exact closedW7_2_1_5
theorem rootClosed_W7_2 : cutEval 4 (canonStateU4W7 24 (1536,2560)) = false := by
  apply complete_canonCutU4W7 1
  intro j hj
  rw [rootLen_W7_2] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W7_2_0
  · exact ownerClosed_W7_2_1
  · exact skipped_W7_2
theorem rootLen_W7_3 : (canonCutU4W7 24 (1536,6144) 1).length = 3 := by decide +kernel
theorem skipped_W7_3 : cutAt 4 (canonCutU4W7 24 (1536,6144) 1) 2 = false := by decide +kernel
theorem ownerLen_W7_3_0 : (ownerCutU4W7 24 (1536,6144) 0 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_3_0 : cutAt 4 (canonCutU4W7 24 (1536,6144) 1) 0 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_3_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_3_0_0
  · exact closedW7_3_0_1
  · exact closedW7_3_0_2
  · exact closedW7_3_0_3
  · exact closedW7_3_0_4
  · exact closedW7_3_0_5
theorem ownerLen_W7_3_1 : (ownerCutU4W7 24 (1536,6144) 1 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_3_1 : cutAt 4 (canonCutU4W7 24 (1536,6144) 1) 1 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_3_1] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_3_1_0
  · exact closedW7_3_1_1
  · exact closedW7_3_1_2
  · exact closedW7_3_1_3
  · exact closedW7_3_1_4
  · exact closedW7_3_1_5
theorem rootClosed_W7_3 : cutEval 4 (canonStateU4W7 24 (1536,6144)) = false := by
  apply complete_canonCutU4W7 1
  intro j hj
  rw [rootLen_W7_3] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W7_3_0
  · exact ownerClosed_W7_3_1
  · exact skipped_W7_3
theorem rootLen_W7_4 : (canonCutU4W7 24 (1536,10240) 1).length = 3 := by decide +kernel
theorem skipped_W7_4 : cutAt 4 (canonCutU4W7 24 (1536,10240) 1) 2 = false := by decide +kernel
theorem ownerLen_W7_4_0 : (ownerCutU4W7 24 (1536,10240) 0 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_4_0 : cutAt 4 (canonCutU4W7 24 (1536,10240) 1) 0 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_4_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_4_0_0
  · exact closedW7_4_0_1
  · exact closedW7_4_0_2
  · exact closedW7_4_0_3
  · exact closedW7_4_0_4
  · exact closedW7_4_0_5
theorem ownerLen_W7_4_1 : (ownerCutU4W7 24 (1536,10240) 1 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_4_1 : cutAt 4 (canonCutU4W7 24 (1536,10240) 1) 1 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_4_1] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_4_1_0
  · exact closedW7_4_1_1
  · exact closedW7_4_1_2
  · exact closedW7_4_1_3
  · exact closedW7_4_1_4
  · exact closedW7_4_1_5
theorem rootClosed_W7_4 : cutEval 4 (canonStateU4W7 24 (1536,10240)) = false := by
  apply complete_canonCutU4W7 1
  intro j hj
  rw [rootLen_W7_4] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W7_4_0
  · exact ownerClosed_W7_4_1
  · exact skipped_W7_4
theorem rootLen_W7_5 : (canonCutU4W7 24 (1536,4608) 1).length = 3 := by decide +kernel
theorem skipped_W7_5 : cutAt 4 (canonCutU4W7 24 (1536,4608) 1) 2 = false := by decide +kernel
theorem ownerLen_W7_5_0 : (ownerCutU4W7 24 (1536,4608) 0 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_5_0 : cutAt 4 (canonCutU4W7 24 (1536,4608) 1) 0 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_5_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_5_0_0
  · exact closedW7_5_0_1
  · exact closedW7_5_0_2
  · exact closedW7_5_0_3
  · exact closedW7_5_0_4
  · exact closedW7_5_0_5
theorem ownerLen_W7_5_1 : (ownerCutU4W7 24 (1536,4608) 1 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_5_1 : cutAt 4 (canonCutU4W7 24 (1536,4608) 1) 1 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_5_1] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_5_1_0
  · exact closedW7_5_1_1
  · exact closedW7_5_1_2
  · exact closedW7_5_1_3
  · exact closedW7_5_1_4
  · exact closedW7_5_1_5
theorem rootClosed_W7_5 : cutEval 4 (canonStateU4W7 24 (1536,4608)) = false := by
  apply complete_canonCutU4W7 1
  intro j hj
  rw [rootLen_W7_5] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W7_5_0
  · exact ownerClosed_W7_5_1
  · exact skipped_W7_5
theorem rootLen_W7_6 : (canonCutU4W7 24 (1536,8704) 1).length = 3 := by decide +kernel
theorem skipped_W7_6 : cutAt 4 (canonCutU4W7 24 (1536,8704) 1) 2 = false := by decide +kernel
theorem ownerLen_W7_6_0 : (ownerCutU4W7 24 (1536,8704) 0 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_6_0 : cutAt 4 (canonCutU4W7 24 (1536,8704) 1) 0 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_6_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_6_0_0
  · exact closedW7_6_0_1
  · exact closedW7_6_0_2
  · exact closedW7_6_0_3
  · exact closedW7_6_0_4
  · exact closedW7_6_0_5
theorem ownerLen_W7_6_1 : (ownerCutU4W7 24 (1536,8704) 1 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_6_1 : cutAt 4 (canonCutU4W7 24 (1536,8704) 1) 1 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_6_1] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_6_1_0
  · exact closedW7_6_1_1
  · exact closedW7_6_1_2
  · exact closedW7_6_1_3
  · exact closedW7_6_1_4
  · exact closedW7_6_1_5
theorem rootClosed_W7_6 : cutEval 4 (canonStateU4W7 24 (1536,8704)) = false := by
  apply complete_canonCutU4W7 1
  intro j hj
  rw [rootLen_W7_6] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W7_6_0
  · exact ownerClosed_W7_6_1
  · exact skipped_W7_6
theorem rootLen_W7_7 : (canonCutU4W7 24 (2560,8704) 1).length = 3 := by decide +kernel
theorem skipped_W7_7 : cutAt 4 (canonCutU4W7 24 (2560,8704) 1) 2 = false := by decide +kernel
theorem ownerLen_W7_7_0 : (ownerCutU4W7 24 (2560,8704) 0 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_7_0 : cutAt 4 (canonCutU4W7 24 (2560,8704) 1) 0 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_7_0] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_7_0_0
  · exact closedW7_7_0_1
  · exact closedW7_7_0_2
  · exact closedW7_7_0_3
  · exact closedW7_7_0_4
  · exact closedW7_7_0_5
theorem ownerLen_W7_7_1 : (ownerCutU4W7 24 (2560,8704) 1 1).length = 6 := by decide +kernel
theorem ownerClosed_W7_7_1 : cutAt 4 (canonCutU4W7 24 (2560,8704) 1) 1 = false := by
  apply complete_ownerCutU4W7 1
  intro i hi
  rw [ownerLen_W7_7_1] at hi
  have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hk with h|h|h|h|h|h <;> subst i
  · exact closedW7_7_1_0
  · exact closedW7_7_1_1
  · exact closedW7_7_1_2
  · exact closedW7_7_1_3
  · exact closedW7_7_1_4
  · exact closedW7_7_1_5
theorem rootClosed_W7_7 : cutEval 4 (canonStateU4W7 24 (2560,8704)) = false := by
  apply complete_canonCutU4W7 1
  intro j hj
  rw [rootLen_W7_7] at hj
  have hk : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with h|h|h <;> subst j
  · exact ownerClosed_W7_7_0
  · exact ownerClosed_W7_7_1
  · exact skipped_W7_7
theorem normalized_24_4_7_excluded (H E : List Mask) : ¬DataU4W7 24 H E := by
  apply exclude_DataU4W7
  intro rep hr
  simp [repsW7] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rootClosed_W7_0
  · exact rootClosed_W7_1
  · exact rootClosed_W7_2
  · exact rootClosed_W7_3
  · exact rootClosed_W7_4
  · exact rootClosed_W7_5
  · exact rootClosed_W7_6
  · exact rootClosed_W7_7
#print axioms normalized_24_4_7_excluded
end ShanDenseSearch
