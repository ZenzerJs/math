import Fano2427Route150
import Fano2427Route151
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r152 : List Record := r150++r151
theorem src152 : r152.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10, 18, 66]++·) := joinRaw src150 src151
theorem chk152 : r152.all okA=true := joinOK chk150 chk151
end ShanDenseSearch.Fano2427Design
