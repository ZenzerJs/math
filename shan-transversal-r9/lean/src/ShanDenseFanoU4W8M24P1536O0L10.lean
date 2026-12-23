import ShanDenseFanoU4W8Coverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_24_1536_0_10 :
    cutAt 4 (ownerCutU4W8 24 1536 0 2) 10 = false := by decide +kernel
#print axioms cut_24_1536_0_10
end ShanDenseSearch
