import Fano2427Join190
import Fano2427Route191
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r192 : List Record := r190++r191
theorem src192 : r192.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 65, 10, 18]++·) := joinRaw src190 src191
theorem chk192 : r192.all okA=true := joinOK chk190 chk191
end ShanDenseSearch.Fano2427Design
