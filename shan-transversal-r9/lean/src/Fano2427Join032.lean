import Fano2427Route030
import Fano2427Route031
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r32 : List Record := r30++r31
theorem src32 : r32.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 66]++·) := joinRaw src30 src31
theorem chk32 : r32.all okA=true := joinOK chk30 chk31
end ShanDenseSearch.Fano2427Design
