import ShanDenseFanoU4W8Coverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_24_1536_0_20 :
    cutAt 4 (ownerCutU4W8 24 1536 0 2) 20 = false := by decide +kernel
#print axioms cut_24_1536_0_20
end ShanDenseSearch
