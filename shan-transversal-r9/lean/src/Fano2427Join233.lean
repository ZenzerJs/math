import Fano2427Join223
import Fano2427Join232
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r233 : List Record := r223++r232
theorem src233 : r233.map raw = (choose 8 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65]++·) := joinRaw src223 src232
theorem chk233 : r233.all okA=true := joinOK chk223 chk232
end ShanDenseSearch.Fano2427Design
