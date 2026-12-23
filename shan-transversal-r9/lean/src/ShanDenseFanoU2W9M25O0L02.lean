import ShanDenseFanoU2W9Coverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_25_0_2 :
    cutAt 4 (ownerCutU2W9 25 0 2) 2 = false := by decide +kernel
#print axioms cut_u2_25_0_2
end ShanDenseSearch
