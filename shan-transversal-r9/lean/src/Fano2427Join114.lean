import Fano2427Join112
import Fano2427Route113
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r114 : List Record := r112++r113
theorem src114 : r114.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10, 34]++·) := joinRaw src112 src113
theorem chk114 : r114.all okA=true := joinOK chk112 chk113
end ShanDenseSearch.Fano2427Design
