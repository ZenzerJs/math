import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R0O0L5B0
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem exact_closedW348_0_0_5 : (ownerCutU3W8 24 1536 0 1)[5]? = some w348s45 := by decide +kernel
theorem closedW348_0_0_5 : cutAt 4 (ownerCutU3W8 24 1536 0 1) 5 = false := by
  unfold cutAt
  rw [exact_closedW348_0_0_5]
  exact w348c45
#print axioms closedW348_0_0_5
end ShanDenseSearch
