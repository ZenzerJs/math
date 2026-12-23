import Fano2427Join069
import Fano2427Join074
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r75 : List Record := r69++r74
theorem src75 : r75.map raw = (choose 6 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10, 18]++·) := joinRaw src69 src74
theorem chk75 : r75.all okA=true := joinOK chk69 chk74
end ShanDenseSearch.Fano2427Design
