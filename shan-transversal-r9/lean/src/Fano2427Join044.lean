import Fano2427Route042
import Fano2427Route043
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r44 : List Record := r42++r43
theorem src44 : r44.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 18, 34]++·) := joinRaw src42 src43
theorem chk44 : r44.all okA=true := joinOK chk42 chk43
end ShanDenseSearch.Fano2427Design
