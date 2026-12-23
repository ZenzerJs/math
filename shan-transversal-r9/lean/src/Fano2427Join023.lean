import Fano2427Route021
import Fano2427Route022
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r23 : List Record := r21++r22
theorem src23 : r23.map raw = (choose 3 [20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 34, 66, 12]++·) := joinRaw src21 src22
theorem chk23 : r23.all okA=true := joinOK chk21 chk22
end ShanDenseSearch.Fano2427Design
