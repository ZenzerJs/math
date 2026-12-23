import ShanDenseFanoU3W9CycleHighCoverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_high_u3_25_10 : cutAt 4 (highCutU3 25 6) 10 = false := by decide +kernel
#print axioms cut_high_u3_25_10
end ShanDenseSearch
