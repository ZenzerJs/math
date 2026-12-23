import ShanDenseFanoU4W8Coverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_25_2560_0_5 :
    cutAt 4 (ownerCutU4W8 25 2560 0 2) 5 = false := by decide +kernel
#print axioms cut_25_2560_0_5
end ShanDenseSearch
