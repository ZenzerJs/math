import ShanDenseFanoMinusOrbitSemantic
import ShanDenseFanoMinusSix2433
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem closeD_2423_3 : (orbFront 24 2 3 3 0).any (turboEval 6) = false := by decide +kernel
#print axioms closeD_2423_3
end ShanDenseSemantics.FanoMinus
