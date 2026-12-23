import PaschV16QuotaCore
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
open OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem v16_rep3_keep2345 : quotaSearch (quotaSearch (fun _ => true) cross 8) [right[2]!,right[3]!,right[4]!,right[5]!] 4 ([321,386,8258,8324] ++ seed) = false := by
  decide +kernel
#print axioms v16_rep3_keep2345
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
