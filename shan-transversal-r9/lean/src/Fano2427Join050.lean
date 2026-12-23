import Fano2427Join048
import Fano2427Route049
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r50 : List Record := r48++r49
theorem src50 : r50.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 18]++·) := joinRaw src48 src49
theorem chk50 : r50.all okA=true := joinOK chk48 chk49
end ShanDenseSearch.Fano2427Design
