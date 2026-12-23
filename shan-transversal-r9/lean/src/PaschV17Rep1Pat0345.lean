import PaschV17RepAudit
namespace OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem rep1_0345 : searchRight [right[0]!, right[3]!, right[4]!, right[5]!] 4 ([321, 386, 578, 8260] ++ seed) = false := by
  decide +kernel
#print axioms rep1_0345
end OpenMathLab.PaschV17RepAudit
