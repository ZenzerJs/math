import PaschV17RepAudit
namespace OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem rep2_0123 : searchRight [right[0]!, right[1]!, right[2]!, right[3]!] 4 ([321, 386, 8258, 8321] ++ seed) = false := by
  decide +kernel
#print axioms rep2_0123
end OpenMathLab.PaschV17RepAudit
