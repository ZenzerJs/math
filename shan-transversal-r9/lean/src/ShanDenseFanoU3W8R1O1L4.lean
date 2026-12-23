import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R1O1L4B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW38_1_1_4 : (ownerCutU3W8 25 2560 1 1)[4]? = some w38s135 := by decide +kernel
theorem closedW38_1_1_4 : cutAt 4 (ownerCutU3W8 25 2560 1 1) 4 = false := by
  unfold cutAt
  rw [exact_closedW38_1_1_4]
  exact w38c135
#print axioms closedW38_1_1_4
end ShanDenseSearch
