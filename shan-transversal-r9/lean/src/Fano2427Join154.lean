import Fano2427Join152
import Fano2427Route153
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r154 : List Record := r152++r153
theorem src154 : r154.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10, 18]++·) := joinRaw src152 src153
theorem chk154 : r154.all okA=true := joinOK chk152 chk153
end ShanDenseSearch.Fano2427Design
