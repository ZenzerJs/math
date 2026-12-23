import PaschV15NumericCore
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
open OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem v15_4_1245 : v15Possible [right[1]!, right[2]!, right[4]!, right[5]!] (seed ++ [321, 578, 4225, 8322]) = false := by decide +kernel
#print axioms v15_4_1245
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
