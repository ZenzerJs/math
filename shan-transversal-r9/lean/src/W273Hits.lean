import W273Main
namespace ShanDenseSemantics.PaschW273Cert15
open ShanDenseSearch PaschDegreeCut PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem hits_1 : ((stockA [73] (641::o) (([530, 546, 386, 8322, 4130, 4114, 1154, 2178, 274, 290, 8210, 8226, 4226, 2082, 1042, 1058, 2066, 578, 4162, 8202, 266] : List Mask) ++ [])).filter fun t => t.testBit 1).length < 4 := by decide +kernel
theorem hits_2 : ((stockA [73] (2184::o) (([641, 4225, 385, 8321, 273, 289, 8209, 8225, 529, 545, 4129, 4113] : List Mask) ++ [])).filter fun t => t.testBit 0).length < 4 := by decide +kernel
theorem hits_3 : ((stockA [73] (1160::o) (([641, 4225, 385, 8321, 273, 289, 8209, 8225, 4129, 529, 4113, 545] : List Mask) ++ [])).filter fun t => t.testBit 0).length < 4 := by decide +kernel
theorem hits_4 : ((stockA [73] (4225::o) (([4114, 4130, 386, 8322, 546, 530, 1154, 2178, 274, 290, 8210, 8226, 642, 2066, 2082, 1058, 1042, 4162, 578, 266, 8202] : List Mask) ++ [])).filter fun t => t.testBit 1).length < 4 := by decide +kernel
theorem hits_5 : ((stockA [73] (8321::o) (([274, 290, 8210, 8226, 1042, 1058, 2066, 2082, 2178, 1154, 322, 386, 546, 4114, 4130, 530, 642, 4226, 266, 8258, 1034] : List Mask) ++ [])).filter fun t => t.testBit 1).length < 4 := by decide +kernel
theorem hits_0 : ((stockA [73] (o) (([2180, 656, 4240, 4256, 672, 2178, 1154, 1156, 416, 8336, 400, 8322, 8324, 8352, 388, 386, 644, 1184, 2208, 4228, 1168, 2192, 4226, 642, 641, 2184, 1160, 4225, 8321] : List Mask) ++ [])).filter fun t => t.testBit 7).length < 4 := by decide +kernel
end ShanDenseSemantics.PaschW273Cert15
