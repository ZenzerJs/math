import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R0O0L5B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW38_0_0_5 : (ownerCutU3W8 25 1536 0 1)[5]? = some w38s45 := by decide +kernel
theorem closedW38_0_0_5 : cutAt 4 (ownerCutU3W8 25 1536 0 1) 5 = false := by
  unfold cutAt
  rw [exact_closedW38_0_0_5]
  exact w38c45
#print axioms closedW38_0_0_5
end ShanDenseSearch
