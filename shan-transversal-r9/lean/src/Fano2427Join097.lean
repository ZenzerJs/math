import Fano2427Route095
import Fano2427Route096
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r97 : List Record := r95++r96
theorem src97 : r97.map raw = (choose 3 [20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10, 18, 34, 66, 12]++·) := joinRaw src95 src96
theorem chk97 : r97.all okA=true := joinOK chk95 chk96
end ShanDenseSearch.Fano2427Design
