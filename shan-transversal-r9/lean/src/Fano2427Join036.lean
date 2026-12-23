import Fano2427Join020
import Fano2427Join035
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r36 : List Record := r20++r35
theorem src36 : r36.map raw = (choose 6 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10]++·) := joinRaw src20 src35
theorem chk36 : r36.all okA=true := joinOK chk20 chk35
end ShanDenseSearch.Fano2427Design
