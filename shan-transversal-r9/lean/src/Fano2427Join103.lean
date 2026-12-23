import Fano2427Join099
import Fano2427Join102
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r103 : List Record := r99++r102
theorem src103 : r103.map raw = (choose 5 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10, 18, 34]++·) := joinRaw src99 src102
theorem chk103 : r103.all okA=true := joinOK chk99 chk102
end ShanDenseSearch.Fano2427Design
