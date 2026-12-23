import ShanDenseFanoU2W9Coverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_25_0_12 :
    cutAt 4 (ownerCutU2W9 25 0 2) 12 = false := by decide +kernel
#print axioms cut_u2_25_0_12
end ShanDenseSearch
