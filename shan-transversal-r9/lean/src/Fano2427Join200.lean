import Fano2427Join140
import Fano2427Join199
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r200 : List Record := r140++r199
theorem src200 : r200.map raw = (choose 10 [17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9]++·) := joinRaw src140 src199
theorem chk200 : r200.all okA=true := joinOK chk140 chk199
end ShanDenseSearch.Fano2427Design
