import Fano2427Join127
import Fano2427Join138
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r139 : List Record := r127++r138
theorem src139 : r139.map raw = (choose 9 [65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17]++·) := joinRaw src127 src138
theorem chk139 : r139.all okA=true := joinOK chk127 chk138
end ShanDenseSearch.Fano2427Design
