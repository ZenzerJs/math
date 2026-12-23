import M2425RepresentativePrune
namespace ShanDenseSemantics.FanoMinus.M2425Census
def exBlock17 : List (List Mask) := [[385, 648, 1154, 2240, 3076], [385, 648, 1154, 2240, 3080], [385, 648, 1154, 2240, 3088], [385, 648, 770, 1154, 2240], [385, 648, 772, 1154, 2240], [385, 648, 784, 1154, 2240], [385, 648, 832, 1154, 2240]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem exact17 : (exBlock17.filter (fun W => !hasFourB (seed 5 2 ++ W))) = [] := by decide +kernel
#print axioms exact17
end ShanDenseSemantics.FanoMinus.M2425Census
