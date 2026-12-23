import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R1O0L5B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW348_1_0_5 : (ownerCutU3W8 24 2560 0 1)[5]? = some w348s120 := by decide +kernel
theorem closedW348_1_0_5 : cutAt 4 (ownerCutU3W8 24 2560 0 1) 5 = false := by
  unfold cutAt
  rw [exact_closedW348_1_0_5]
  exact w348c120
#print axioms closedW348_1_0_5
end ShanDenseSearch
