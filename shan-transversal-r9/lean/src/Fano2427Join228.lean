import Fano2427Join226
import Fano2427Route227
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r228 : List Record := r226++r227
theorem src228 : r228.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 18, 34]++·) := joinRaw src226 src227
theorem chk228 : r228.all okA=true := joinOK chk226 chk227
end ShanDenseSearch.Fano2427Design
