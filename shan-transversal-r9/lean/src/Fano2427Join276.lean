import Fano2427Join200
import Fano2427Join275
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r276 : List Record := r200++r275
theorem src276 : r276.map raw = (choose 11 [9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([]++·) := joinRaw src200 src275
theorem chk276 : r276.all okA=true := joinOK chk200 chk275
end ShanDenseSearch.Fano2427Design
