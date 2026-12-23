import ShanDenseFanoU4W8Coverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_25_2560_1_8 :
    cutAt 4 (ownerCutU4W8 25 2560 1 2) 8 = false := by decide +kernel
#print axioms cut_25_2560_1_8
end ShanDenseSearch
