import Fano2427Join097
import Fano2427Route098
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r99 : List Record := r97++r98
theorem src99 : r99.map raw = (choose 4 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10, 18, 34, 66]++·) := joinRaw src97 src98
theorem chk99 : r99.all okA=true := joinOK chk97 chk98
end ShanDenseSearch.Fano2427Design
