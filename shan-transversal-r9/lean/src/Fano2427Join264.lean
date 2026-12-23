import Fano2427Join262
import Fano2427Route263
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r264 : List Record := r262++r263
theorem src264 : r264.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([33, 65, 10, 18, 34]++·) := joinRaw src262 src263
theorem chk264 : r264.all okA=true := joinOK chk262 chk263
end ShanDenseSearch.Fano2427Design
