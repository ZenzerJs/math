import Fano2427Join117
import Fano2427Join126
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r127 : List Record := r117++r126
theorem src127 : r127.map raw = (choose 8 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65]++·) := joinRaw src117 src126
theorem chk127 : r127.all okA=true := joinOK chk117 chk126
end ShanDenseSearch.Fano2427Design
