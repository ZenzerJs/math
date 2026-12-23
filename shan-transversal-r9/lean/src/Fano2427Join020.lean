import Fano2427Join010
import Fano2427Join019
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r20 : List Record := r10++r19
theorem src20 : r20.map raw = (choose 5 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18]++·) := joinRaw src10 src19
theorem chk20 : r20.all okA=true := joinOK chk10 chk19
end ShanDenseSearch.Fano2427Design
