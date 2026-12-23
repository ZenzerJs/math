import Fano2427Route037
import Fano2427Route038
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r39 : List Record := r37++r38
theorem src39 : r39.map raw = (choose 3 [20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 18, 34, 66, 12]++·) := joinRaw src37 src38
theorem chk39 : r39.all okA=true := joinOK chk37 chk38
end ShanDenseSearch.Fano2427Design
