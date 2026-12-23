import Fano2427Join007
import Fano2427Route008
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r9 : List Record := r7++r8
theorem src9 : r9.map raw = (choose 4 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18, 34]++·) := joinRaw src7 src8
theorem chk9 : r9.all okA=true := joinOK chk7 chk8
end ShanDenseSearch.Fano2427Design
