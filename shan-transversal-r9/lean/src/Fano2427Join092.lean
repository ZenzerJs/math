import Fano2427Join090
import Fano2427Route091
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r92 : List Record := r90++r91
theorem src92 : r92.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33]++·) := joinRaw src90 src91
theorem chk92 : r92.all okA=true := joinOK chk90 chk91
end ShanDenseSearch.Fano2427Design
