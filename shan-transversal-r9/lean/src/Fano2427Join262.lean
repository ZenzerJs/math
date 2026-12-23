import Fano2427Route260
import Fano2427Route261
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r262 : List Record := r260++r261
theorem src262 : r262.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([33, 65, 10, 18, 34, 66]++·) := joinRaw src260 src261
theorem chk262 : r262.all okA=true := joinOK chk260 chk261
end ShanDenseSearch.Fano2427Design
