import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R0O1L1B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW38_0_1_1 : (ownerCutU3W8 25 1536 1 1)[1]? = some w38s53 := by decide +kernel
theorem closedW38_0_1_1 : cutAt 4 (ownerCutU3W8 25 1536 1 1) 1 = false := by
  unfold cutAt
  rw [exact_closedW38_0_1_1]
  exact w38c53
#print axioms closedW38_0_1_1
end ShanDenseSearch
