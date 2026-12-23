import ShanDenseFanoU3W9CycleHighCoverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u3_25_1_8 : cutAt 4 (ownerCutU3W9 25 1 2) 8 = false := by decide +kernel
#print axioms cut_u3_25_1_8
end ShanDenseSearch
