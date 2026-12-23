import Actual2549Cut
namespace ShanDenseSearch.Split2549
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cell2 : cutAt 4 (cells 1) 2 = false := by decide +kernel
#print axioms cell2
end ShanDenseSearch.Split2549
