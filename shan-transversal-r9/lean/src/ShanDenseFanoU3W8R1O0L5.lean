import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R1O0L5B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW38_1_0_5 : (ownerCutU3W8 25 2560 0 1)[5]? = some w38s120 := by decide +kernel
theorem closedW38_1_0_5 : cutAt 4 (ownerCutU3W8 25 2560 0 1) 5 = false := by
  unfold cutAt
  rw [exact_closedW38_1_0_5]
  exact w38c120
#print axioms closedW38_1_0_5
end ShanDenseSearch
