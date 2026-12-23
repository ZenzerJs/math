import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R1O1L5B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW38_1_1_5 : (ownerCutU3W8 25 2560 1 1)[5]? = some w38s136 := by decide +kernel
theorem closedW38_1_1_5 : cutAt 4 (ownerCutU3W8 25 2560 1 1) 5 = false := by
  unfold cutAt
  rw [exact_closedW38_1_1_5]
  exact w38c136
#print axioms closedW38_1_1_5
end ShanDenseSearch
