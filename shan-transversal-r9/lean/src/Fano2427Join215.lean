import Fano2427Join209
import Fano2427Join214
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r215 : List Record := r209++r214
theorem src215 : r215.map raw = (choose 6 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10, 18]++·) := joinRaw src209 src214
theorem chk215 : r215.all okA=true := joinOK chk209 chk214
end ShanDenseSearch.Fano2427Design
