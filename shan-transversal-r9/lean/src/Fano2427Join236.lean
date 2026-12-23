import Fano2427Route234
import Fano2427Route235
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r236 : List Record := r234++r235
theorem src236 : r236.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 10, 18, 34, 66]++·) := joinRaw src234 src235
theorem chk236 : r236.all okA=true := joinOK chk234 chk235
end ShanDenseSearch.Fano2427Design
