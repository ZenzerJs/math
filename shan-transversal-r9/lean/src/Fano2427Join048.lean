import Fano2427Route046
import Fano2427Route047
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r48 : List Record := r46++r47
theorem src48 : r48.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 18, 66]++·) := joinRaw src46 src47
theorem chk48 : r48.all okA=true := joinOK chk46 chk47
end ShanDenseSearch.Fano2427Design
