import PaschV16QuotaCore
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
open OpenMathLab.PaschV17RepAudit
set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem v16_rep4_keep0125 : quotaSearch (quotaSearch (fun _ => true) cross 8) [right[0]!,right[1]!,right[2]!,right[5]!] 4 ([321,578,4225,8322] ++ seed) = false := by
  decide +kernel
#print axioms v16_rep4_keep0125
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
