import Fano2427Join130
import Fano2427Route131
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r132 : List Record := r130++r131
theorem src132 : r132.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 10, 18, 34]++·) := joinRaw src130 src131
theorem chk132 : r132.all okA=true := joinOK chk130 chk131
end ShanDenseSearch.Fano2427Design
