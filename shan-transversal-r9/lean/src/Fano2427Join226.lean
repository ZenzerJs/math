import Fano2427Route224
import Fano2427Route225
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r226 : List Record := r224++r225
theorem src226 : r226.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 18, 34, 66]++·) := joinRaw src224 src225
theorem chk226 : r226.all okA=true := joinOK chk224 chk225
end ShanDenseSearch.Fano2427Design
