import ShanDenseFano2449CanonCut
namespace ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem canon2449Leaf15 : cutAt 4 (canonCut2449 3) 15 = false := by decide +kernel
#print axioms canon2449Leaf15
end ShanDenseSearch
