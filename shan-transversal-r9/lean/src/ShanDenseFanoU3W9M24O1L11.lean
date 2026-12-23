import ShanDenseFanoU3W9CycleHighCoverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u3_24_1_11 : cutAt 4 (ownerCutU3W9 24 1 2) 11 = false := by decide +kernel
#print axioms cut_u3_24_1_11
end ShanDenseSearch
