import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R1O1L1B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW348_1_1_1 : (ownerCutU3W8 24 2560 1 1)[1]? = some w348s125 := by decide +kernel
theorem closedW348_1_1_1 : cutAt 4 (ownerCutU3W8 24 2560 1 1) 1 = false := by
  unfold cutAt
  rw [exact_closedW348_1_1_1]
  exact w348c125
#print axioms closedW348_1_1_1
end ShanDenseSearch
