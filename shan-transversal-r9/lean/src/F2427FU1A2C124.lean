import F2427FU1A2T

namespace ShanDenseSearch.Fano2427FU1.A2
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def dat372 : Nat := 0xbac00babc0a5f4089ac06d2804af8028e01000000000000000000000000000021206001a
theorem pass372 : Fano2424.Fast.batch 16 E m 11952 2 dat372 = true := by decide +kernel

end ShanDenseSearch.Fano2427FU1.A2
