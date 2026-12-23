import Fano2427Join015
import Fano2427Join018
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r19 : List Record := r15++r18
theorem src19 : r19.map raw = (choose 5 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18]++·) := joinRaw src15 src18
theorem chk19 : r19.all okA=true := joinOK chk15 chk18
end ShanDenseSearch.Fano2427Design
