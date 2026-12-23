import PaschV17RepAudit
namespace OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem rep3_2345 : searchRight [right[2]!, right[3]!, right[4]!, right[5]!] 4 ([321, 386, 8258, 8324] ++ seed) = false := by
  decide +kernel
#print axioms rep3_2345
end OpenMathLab.PaschV17RepAudit
