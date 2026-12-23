import Fano2427Join270
import Fano2427Route271
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r272 : List Record := r270++r271
theorem src272 : r272.map raw = (choose 10 [65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([33]++·) := joinRaw src270 src271
theorem chk272 : r272.all okA=true := joinOK chk270 chk271
end ShanDenseSearch.Fano2427Design
