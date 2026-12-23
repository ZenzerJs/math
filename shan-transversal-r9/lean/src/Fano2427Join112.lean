import Fano2427Route110
import Fano2427Route111
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r112 : List Record := r110++r111
theorem src112 : r112.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10, 34, 66]++·) := joinRaw src110 src111
theorem chk112 : r112.all okA=true := joinOK chk110 chk111
end ShanDenseSearch.Fano2427Design
