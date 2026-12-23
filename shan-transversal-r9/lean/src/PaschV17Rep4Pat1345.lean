import PaschV17RepAudit
namespace OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem rep4_1345 : searchRight [right[1]!, right[3]!, right[4]!, right[5]!] 4 ([321, 578, 4225, 8322] ++ seed) = false := by
  decide +kernel
#print axioms rep4_1345
end OpenMathLab.PaschV17RepAudit
