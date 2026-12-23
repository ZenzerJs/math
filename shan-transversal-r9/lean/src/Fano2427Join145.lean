import Fano2427Join143
import Fano2427Route144
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r145 : List Record := r143++r144
theorem src145 : r145.map raw = (choose 4 [12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10, 18, 34, 66]++·) := joinRaw src143 src144
theorem chk145 : r145.all okA=true := joinOK chk143 chk144
end ShanDenseSearch.Fano2427Design
