import ShanDenseFanoU4W8Coverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_24_2560_0_11 :
    cutAt 4 (ownerCutU4W8 24 2560 0 2) 11 = false := by decide +kernel
#print axioms cut_24_2560_0_11
end ShanDenseSearch
