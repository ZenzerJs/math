import Fano2427Join242
import Fano2427Route243
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r244 : List Record := r242++r243
theorem src244 : r244.map raw = (choose 9 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33]++·) := joinRaw src242 src243
theorem chk244 : r244.all okA=true := joinOK chk242 chk243
end ShanDenseSearch.Fano2427Design
