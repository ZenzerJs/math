import Fano2427Join136
import Fano2427Route137
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r138 : List Record := r136++r137
theorem src138 : r138.map raw = (choose 9 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17]++·) := joinRaw src136 src137
theorem chk138 : r138.all okA=true := joinOK chk136 chk137
end ShanDenseSearch.Fano2427Design
