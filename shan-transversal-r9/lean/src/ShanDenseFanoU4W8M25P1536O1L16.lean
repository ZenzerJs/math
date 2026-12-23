import ShanDenseFanoU4W8Coverage
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_25_1536_1_16 :
    cutAt 4 (ownerCutU4W8 25 1536 1 2) 16 = false := by decide +kernel
#print axioms cut_25_1536_1_16
end ShanDenseSearch
