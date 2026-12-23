import F2426Q20T

namespace ShanDenseSearch.Fano2426Numeric.Q20
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def dat912 : Nat := 0x185401853c144b8101d00bcc4083d0046141000000000000000000000000000021206001a
theorem pass912 : Fano2424.Fast.batch 17 E m 24912 2 dat912 = true := by decide +kernel

end ShanDenseSearch.Fano2426Numeric.Q20
