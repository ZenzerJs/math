import W2V15B266L0
import W2V15B266L1
namespace ShanDenseSemantics.Pasch4616Cap15
open ShanDenseSearch PaschSplitCut PaschGenericDegreeTree
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def x266_15 : WTree := .split 2120 x266_16 x266_17
theorem x266_15ok : check [193] 15 x266_15 (8201::(266::pre)) [1096,8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x266_16ok x266_17ok

def x266_13 : WTree := .split 1096 x266_14 x266_15
theorem x266_13ok : check [193] 15 x266_13 (8201::(266::pre)) [8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x266_14ok x266_15ok

def x266_12 : WTree := .split 8201 x266_13 x266_18
theorem x266_12ok : check [193] 15 x266_12 (266::pre) [8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x266_13ok x266_18ok

def x266_10 : WTree := .split 8260 x266_11 x266_12
theorem x266_10ok : check [193] 15 x266_10 (266::pre) [4164,2116,1092,580,324] = true := check_join (by decide +kernel) x266_11ok x266_12ok

def x266_8 : WTree := .split 4164 x266_9 x266_10
theorem x266_8ok : check [193] 15 x266_8 (266::pre) [2116,1092,580,324] = true := check_join (by decide +kernel) x266_9ok x266_10ok

def x266_6 : WTree := .split 2116 x266_7 x266_8
theorem x266_6ok : check [193] 15 x266_6 (266::pre) [1092,580,324] = true := check_join (by decide +kernel) x266_7ok x266_8ok

def x266_4 : WTree := .split 1092 x266_5 x266_6
theorem x266_4ok : check [193] 15 x266_4 (266::pre) [580,324] = true := check_join (by decide +kernel) x266_5ok x266_6ok

def x266_2 : WTree := .split 580 x266_3 x266_4
theorem x266_2ok : check [193] 15 x266_2 (266::pre) [324] = true := check_join (by decide +kernel) x266_3ok x266_4ok

def x266_0 : WTree := .split 324 x266_1 x266_2
theorem x266_0ok : check [193] 15 x266_0 (266::pre) [] = true := check_join (by decide +kernel) x266_1ok x266_2ok
end ShanDenseSemantics.Pasch4616Cap15
