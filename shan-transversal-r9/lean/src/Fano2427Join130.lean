import Fano2427Route128
import Fano2427Route129
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r130 : List Record := r128++r129
theorem src130 : r130.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 10, 18, 34, 66]++·) := joinRaw src128 src129
theorem chk130 : r130.all okA=true := joinOK chk128 chk129
end ShanDenseSearch.Fano2427Design
