import F2427FU1A7T

namespace ShanDenseSearch.Fano2427FU1.A7
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def dat159 : Nat := 0x6aec06ae805944049b403b0c02b780195c1000000000000000000000000000021206001a00195806ae4063200631c0631805fe005c9c3006ae0067b805a4c014680146405964064a5d000cd406adc05a40013b00147805b94068d1f
theorem pass159 : Fano2424.Fast.batch 16 E m 6840 5 dat159 = true := by decide +kernel

end ShanDenseSearch.Fano2427FU1.A7
