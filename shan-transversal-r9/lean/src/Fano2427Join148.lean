import Fano2427Route146
import Fano2427Route147
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r148 : List Record := r146++r147
theorem src148 : r148.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10, 18, 34]++·) := joinRaw src146 src147
theorem chk148 : r148.all okA=true := joinOK chk146 chk147
end ShanDenseSearch.Fano2427Design
