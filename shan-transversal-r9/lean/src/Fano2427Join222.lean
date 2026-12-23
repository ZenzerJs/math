import Fano2427Join220
import Fano2427Route221
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r222 : List Record := r220++r221
theorem src222 : r222.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10]++·) := joinRaw src220 src221
theorem chk222 : r222.all okA=true := joinOK chk220 chk221
end ShanDenseSearch.Fano2427Design
