import Fano2427Route011
import Fano2427Route012
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r13 : List Record := r11++r12
theorem src13 : r13.map raw = (choose 3 [20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18, 66, 12]++·) := joinRaw src11 src12
theorem chk13 : r13.all okA=true := joinOK chk11 chk12
end ShanDenseSearch.Fano2427Design
