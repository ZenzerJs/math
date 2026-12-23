import Fano2427Join228
import Fano2427Route229
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r230 : List Record := r228++r229
theorem src230 : r230.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 18]++·) := joinRaw src228 src229
theorem chk230 : r230.all okA=true := joinOK chk228 chk229
end ShanDenseSearch.Fano2427Design
