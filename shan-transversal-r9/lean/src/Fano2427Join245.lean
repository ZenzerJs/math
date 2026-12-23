import Fano2427Join233
import Fano2427Join244
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r245 : List Record := r233++r244
theorem src245 : r245.map raw = (choose 9 [65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33]++·) := joinRaw src233 src244
theorem chk245 : r245.all okA=true := joinOK chk233 chk244
end ShanDenseSearch.Fano2427Design
