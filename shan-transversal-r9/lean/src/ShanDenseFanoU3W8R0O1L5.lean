import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R0O1L5B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW38_0_1_5 : (ownerCutU3W8 25 1536 1 1)[5]? = some w38s85 := by decide +kernel
theorem closedW38_0_1_5 : cutAt 4 (ownerCutU3W8 25 1536 1 1) 5 = false := by
  unfold cutAt
  rw [exact_closedW38_0_1_5]
  exact w38c85
#print axioms closedW38_0_1_5
end ShanDenseSearch
