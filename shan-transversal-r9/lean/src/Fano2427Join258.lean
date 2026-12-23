import Fano2427Join256
import Fano2427Route257
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r258 : List Record := r256++r257
theorem src258 : r258.map raw = (choose 10 [65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17]++·) := joinRaw src256 src257
theorem chk258 : r258.all okA=true := joinOK chk256 chk257
end ShanDenseSearch.Fano2427Design
