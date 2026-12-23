import Fano2427Join094
import Fano2427Join139
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r140 : List Record := r94++r139
theorem src140 : r140.map raw = (choose 9 [33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17]++·) := joinRaw src94 src139
theorem chk140 : r140.all okA=true := joinOK chk94 chk139
end ShanDenseSearch.Fano2427Design
