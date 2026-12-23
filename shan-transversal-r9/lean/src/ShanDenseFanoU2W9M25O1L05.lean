import ShanDenseFanoU2W9Coverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_25_1_5 :
    cutAt 4 (ownerCutU2W9 25 1 2) 5 = false := by decide +kernel
#print axioms cut_u2_25_1_5
end ShanDenseSearch
