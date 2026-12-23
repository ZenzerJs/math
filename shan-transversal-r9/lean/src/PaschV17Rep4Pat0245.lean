import PaschV17RepAudit
namespace OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem rep4_0245 : searchRight [right[0]!, right[2]!, right[4]!, right[5]!] 4 ([321, 578, 4225, 8322] ++ seed) = false := by
  decide +kernel
#print axioms rep4_0245
end OpenMathLab.PaschV17RepAudit
