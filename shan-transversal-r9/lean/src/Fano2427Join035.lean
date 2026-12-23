import Fano2427Join029
import Fano2427Join034
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r35 : List Record := r29++r34
theorem src35 : r35.map raw = (choose 6 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10]++·) := joinRaw src29 src34
theorem chk35 : r35.all okA=true := joinOK chk29 chk34
end ShanDenseSearch.Fano2427Design
