import ShanDenseFanoU3W9CycleBridge
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
theorem highU3Count24 : (highCutU3 24 6).length = 16 := by decide +kernel
set_option maxHeartbeats 0 in
theorem highU3Count25 : (highCutU3 25 6).length = 16 := by decide +kernel
#print axioms highU3Count24
#print axioms highU3Count25
end ShanDenseSearch

