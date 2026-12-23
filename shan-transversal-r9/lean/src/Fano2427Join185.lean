import Fano2427Join173
import Fano2427Join184
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r185 : List Record := r173++r184
theorem src185 : r185.map raw = (choose 9 [65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33]++·) := joinRaw src173 src184
theorem chk185 : r185.all okA=true := joinOK chk173 chk184
end ShanDenseSearch.Fano2427Design
