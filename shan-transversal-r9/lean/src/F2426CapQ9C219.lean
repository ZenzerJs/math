import F2426CapQ9Table

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def t657 : Nat := 0x11f7411f700effc0bb940a59c07724043d41000000000000000000000000000021206001a0043d011f6c114481144411440108400fc303
theorem test657 : Fano2425Compress.CapFast.batch 15 E m 18396 3 t657 = true := by decide +kernel
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
