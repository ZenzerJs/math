import ShanDenseFanoU3W9CycleHighCoverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_high_u3_24_13 : cutAt 4 (highCutU3 24 6) 13 = false := by decide +kernel
#print axioms cut_high_u3_24_13
end ShanDenseSearch
