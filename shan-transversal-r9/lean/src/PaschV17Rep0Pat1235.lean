import PaschV17RepAudit
namespace OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem rejects_first_rep_keep1235 : searchRight (([1,2,3,5] : List Nat).map fun i => right[i]!) 4 ([321,386,578,4225] ++ seed) = false := by
  decide +kernel
#print axioms rejects_first_rep_keep1235
end OpenMathLab.PaschV17RepAudit
