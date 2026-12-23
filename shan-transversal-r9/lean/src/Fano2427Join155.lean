import Fano2427Join149
import Fano2427Join154
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r155 : List Record := r149++r154
theorem src155 : r155.map raw = (choose 6 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10, 18]++·) := joinRaw src149 src154
theorem chk155 : r155.all okA=true := joinOK chk149 chk154
end ShanDenseSearch.Fano2427Design
