import Fano2427Route104
import Fano2427Route105
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r106 : List Record := r104++r105
theorem src106 : r106.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10, 18, 66]++·) := joinRaw src104 src105
theorem chk106 : r106.all okA=true := joinOK chk104 chk105
end ShanDenseSearch.Fano2427Design
