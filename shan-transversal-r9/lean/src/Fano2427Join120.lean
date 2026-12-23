import Fano2427Route118
import Fano2427Route119
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r120 : List Record := r118++r119
theorem src120 : r120.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 18, 34, 66]++·) := joinRaw src118 src119
theorem chk120 : r120.all okA=true := joinOK chk118 chk119
end ShanDenseSearch.Fano2427Design
