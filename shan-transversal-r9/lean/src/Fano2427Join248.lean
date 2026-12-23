import Fano2427Route246
import Fano2427Route247
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r248 : List Record := r246++r247
theorem src248 : r248.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([17, 65, 10, 18, 34, 66]++·) := joinRaw src246 src247
theorem chk248 : r248.all okA=true := joinOK chk246 chk247
end ShanDenseSearch.Fano2427Design
