import Fano2427Join215
import Fano2427Join222
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r223 : List Record := r215++r222
theorem src223 : r223.map raw = (choose 7 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10]++·) := joinRaw src215 src222
theorem chk223 : r223.all okA=true := joinOK chk215 chk222
end ShanDenseSearch.Fano2427Design
