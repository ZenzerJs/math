import Fano2427Join259
import Fano2427Join274
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r275 : List Record := r259++r274
theorem src275 : r275.map raw = (choose 11 [17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([]++·) := joinRaw src259 src274
theorem chk275 : r275.all okA=true := joinOK chk259 chk274
end ShanDenseSearch.Fano2427Design
