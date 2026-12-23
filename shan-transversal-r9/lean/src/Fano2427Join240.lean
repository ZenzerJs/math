import Fano2427Join238
import Fano2427Route239
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r240 : List Record := r238++r239
theorem src240 : r240.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 10, 18]++·) := joinRaw src238 src239
theorem chk240 : r240.all okA=true := joinOK chk238 chk239
end ShanDenseSearch.Fano2427Design
