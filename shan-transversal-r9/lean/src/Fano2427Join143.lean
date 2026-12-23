import Fano2427Route141
import Fano2427Route142
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r143 : List Record := r141++r142
theorem src143 : r143.map raw = (choose 3 [20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10, 18, 34, 66, 12]++·) := joinRaw src141 src142
theorem chk143 : r143.all okA=true := joinOK chk141 chk142
end ShanDenseSearch.Fano2427Design
