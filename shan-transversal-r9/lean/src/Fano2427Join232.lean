import Fano2427Join230
import Fano2427Route231
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r232 : List Record := r230++r231
theorem src232 : r232.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65]++·) := joinRaw src230 src231
theorem chk232 : r232.all okA=true := joinOK chk230 chk231
end ShanDenseSearch.Fano2427Design
