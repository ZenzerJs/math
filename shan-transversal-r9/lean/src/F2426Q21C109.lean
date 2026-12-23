import F2426Q21T
namespace ShanDenseSearch.Fano2426Numeric.Q21
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def dat301 : Nat := 0x10604106000db980c038092b00607003e141000000000000000000000000000021206001a003e10105fc102501024c102480f6700e9783
theorem pass301 : Fano2424.Fast.batch 17 E m 16768 3 dat301 = true := by decide +kernel
end ShanDenseSearch.Fano2426Numeric.Q21
