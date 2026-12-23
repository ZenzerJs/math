import Fano2427Join025
import Fano2427Join028
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r29 : List Record := r25++r28
theorem src29 : r29.map raw = (choose 5 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 34]++·) := joinRaw src25 src28
theorem chk29 : r29.all okA=true := joinOK chk25 chk28
end ShanDenseSearch.Fano2427Design
