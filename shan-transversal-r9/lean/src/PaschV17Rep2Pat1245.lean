import PaschV17RepAudit
namespace OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem rep2_1245 : searchRight [right[1]!, right[2]!, right[4]!, right[5]!] 4 ([321, 386, 8258, 8321] ++ seed) = false := by
  decide +kernel
#print axioms rep2_1245
end OpenMathLab.PaschV17RepAudit
