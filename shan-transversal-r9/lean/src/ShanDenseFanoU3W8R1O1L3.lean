import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R1O1L3B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW38_1_1_3 : (ownerCutU3W8 25 2560 1 1)[3]? = some w38s134 := by decide +kernel
theorem closedW38_1_1_3 : cutAt 4 (ownerCutU3W8 25 2560 1 1) 3 = false := by
  unfold cutAt
  rw [exact_closedW38_1_1_3]
  exact w38c134
#print axioms closedW38_1_1_3
end ShanDenseSearch
