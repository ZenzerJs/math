import Fano2427Join245
import Fano2427Join258
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r259 : List Record := r245++r258
theorem src259 : r259.map raw = (choose 10 [33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17]++·) := joinRaw src245 src258
theorem chk259 : r259.all okA=true := joinOK chk245 chk258
end ShanDenseSearch.Fano2427Design
