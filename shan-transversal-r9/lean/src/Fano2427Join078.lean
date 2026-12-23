import Fano2427Route076
import Fano2427Route077
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r78 : List Record := r76++r77
theorem src78 : r78.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10, 34, 66]++·) := joinRaw src76 src77
theorem chk78 : r78.all okA=true := joinOK chk76 chk77
end ShanDenseSearch.Fano2427Design
