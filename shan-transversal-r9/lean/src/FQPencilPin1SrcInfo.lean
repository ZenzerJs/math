import B51FourMaskPool
import FQPencilPin1Table

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
def canon : List Nat := [7,25,97,385]
def pool : List Nat := [7,10,12,18,20,25,34,36,40,48,66,68,72,80,97,130,132,136,144,160,192,258,260,264,272,288,320,385,513,514,516,520,528,544,576,640,768]
def i := 9
def pins : List Pick := [(0,514),(1,516),(2,520),(3,544)]
private theorem slab0x16 : slab canon pool 0 16=true := by decide +kernel
private theorem slab16x16 : slab canon pool 16 16=true := by decide +kernel
private theorem slab0x32 : slab canon pool 0 32=true := slabJoin slab0x16 slab16x16
private theorem slab32x16 : slab canon pool 32 16=true := by decide +kernel
private theorem slab48x16 : slab canon pool 48 16=true := by decide +kernel
private theorem slab32x32 : slab canon pool 32 32=true := slabJoin slab32x16 slab48x16
private theorem slab0x64 : slab canon pool 0 64=true := slabJoin slab0x32 slab32x32
private theorem slab64x16 : slab canon pool 64 16=true := by decide +kernel
private theorem slab80x16 : slab canon pool 80 16=true := by decide +kernel
private theorem slab64x32 : slab canon pool 64 32=true := slabJoin slab64x16 slab80x16
private theorem slab96x16 : slab canon pool 96 16=true := by decide +kernel
private theorem slab112x16 : slab canon pool 112 16=true := by decide +kernel
private theorem slab96x32 : slab canon pool 96 32=true := slabJoin slab96x16 slab112x16
private theorem slab64x64 : slab canon pool 64 64=true := slabJoin slab64x32 slab96x32
private theorem slab0x128 : slab canon pool 0 128=true := slabJoin slab0x64 slab64x64
private theorem slab128x16 : slab canon pool 128 16=true := by decide +kernel
private theorem slab144x16 : slab canon pool 144 16=true := by decide +kernel
private theorem slab128x32 : slab canon pool 128 32=true := slabJoin slab128x16 slab144x16
private theorem slab160x16 : slab canon pool 160 16=true := by decide +kernel
private theorem slab176x16 : slab canon pool 176 16=true := by decide +kernel
private theorem slab160x32 : slab canon pool 160 32=true := slabJoin slab160x16 slab176x16
private theorem slab128x64 : slab canon pool 128 64=true := slabJoin slab128x32 slab160x32
private theorem slab192x16 : slab canon pool 192 16=true := by decide +kernel
private theorem slab208x16 : slab canon pool 208 16=true := by decide +kernel
private theorem slab192x32 : slab canon pool 192 32=true := slabJoin slab192x16 slab208x16
private theorem slab224x16 : slab canon pool 224 16=true := by decide +kernel
private theorem slab240x16 : slab canon pool 240 16=true := by decide +kernel
private theorem slab224x32 : slab canon pool 224 32=true := slabJoin slab224x16 slab240x16
private theorem slab192x64 : slab canon pool 192 64=true := slabJoin slab192x32 slab224x32
private theorem slab128x128 : slab canon pool 128 128=true := slabJoin slab128x64 slab192x64
private theorem slab0x256 : slab canon pool 0 256=true := slabJoin slab0x128 slab128x128
private theorem slab256x16 : slab canon pool 256 16=true := by decide +kernel
private theorem slab272x16 : slab canon pool 272 16=true := by decide +kernel
private theorem slab256x32 : slab canon pool 256 32=true := slabJoin slab256x16 slab272x16
private theorem slab288x16 : slab canon pool 288 16=true := by decide +kernel
private theorem slab304x16 : slab canon pool 304 16=true := by decide +kernel
private theorem slab288x32 : slab canon pool 288 32=true := slabJoin slab288x16 slab304x16
private theorem slab256x64 : slab canon pool 256 64=true := slabJoin slab256x32 slab288x32
private theorem slab320x16 : slab canon pool 320 16=true := by decide +kernel
private theorem slab336x16 : slab canon pool 336 16=true := by decide +kernel
private theorem slab320x32 : slab canon pool 320 32=true := slabJoin slab320x16 slab336x16
private theorem slab352x16 : slab canon pool 352 16=true := by decide +kernel
private theorem slab368x16 : slab canon pool 368 16=true := by decide +kernel
private theorem slab352x32 : slab canon pool 352 32=true := slabJoin slab352x16 slab368x16
private theorem slab320x64 : slab canon pool 320 64=true := slabJoin slab320x32 slab352x32
private theorem slab256x128 : slab canon pool 256 128=true := slabJoin slab256x64 slab320x64
private theorem slab384x16 : slab canon pool 384 16=true := by decide +kernel
private theorem slab400x16 : slab canon pool 400 16=true := by decide +kernel
private theorem slab384x32 : slab canon pool 384 32=true := slabJoin slab384x16 slab400x16
private theorem slab416x16 : slab canon pool 416 16=true := by decide +kernel
private theorem slab432x16 : slab canon pool 432 16=true := by decide +kernel
private theorem slab416x32 : slab canon pool 416 32=true := slabJoin slab416x16 slab432x16
private theorem slab384x64 : slab canon pool 384 64=true := slabJoin slab384x32 slab416x32
private theorem slab448x16 : slab canon pool 448 16=true := by decide +kernel
private theorem slab464x16 : slab canon pool 464 16=true := by decide +kernel
private theorem slab448x32 : slab canon pool 448 32=true := slabJoin slab448x16 slab464x16
private theorem slab480x16 : slab canon pool 480 16=true := by decide +kernel
private theorem slab496x16 : slab canon pool 496 16=true := by decide +kernel
private theorem slab480x32 : slab canon pool 480 32=true := slabJoin slab480x16 slab496x16
private theorem slab448x64 : slab canon pool 448 64=true := slabJoin slab448x32 slab480x32
private theorem slab384x128 : slab canon pool 384 128=true := slabJoin slab384x64 slab448x64
private theorem slab256x256 : slab canon pool 256 256=true := slabJoin slab256x128 slab384x128
private theorem slab0x512 : slab canon pool 0 512=true := slabJoin slab0x256 slab256x256
private theorem slab512x16 : slab canon pool 512 16=true := by decide +kernel
private theorem slab528x16 : slab canon pool 528 16=true := by decide +kernel
private theorem slab512x32 : slab canon pool 512 32=true := slabJoin slab512x16 slab528x16
private theorem slab544x16 : slab canon pool 544 16=true := by decide +kernel
private theorem slab560x16 : slab canon pool 560 16=true := by decide +kernel
private theorem slab544x32 : slab canon pool 544 32=true := slabJoin slab544x16 slab560x16
private theorem slab512x64 : slab canon pool 512 64=true := slabJoin slab512x32 slab544x32
private theorem slab576x16 : slab canon pool 576 16=true := by decide +kernel
private theorem slab592x16 : slab canon pool 592 16=true := by decide +kernel
private theorem slab576x32 : slab canon pool 576 32=true := slabJoin slab576x16 slab592x16
private theorem slab608x16 : slab canon pool 608 16=true := by decide +kernel
private theorem slab624x16 : slab canon pool 624 16=true := by decide +kernel
private theorem slab608x32 : slab canon pool 608 32=true := slabJoin slab608x16 slab624x16
private theorem slab576x64 : slab canon pool 576 64=true := slabJoin slab576x32 slab608x32
private theorem slab512x128 : slab canon pool 512 128=true := slabJoin slab512x64 slab576x64
private theorem slab640x16 : slab canon pool 640 16=true := by decide +kernel
private theorem slab656x16 : slab canon pool 656 16=true := by decide +kernel
private theorem slab640x32 : slab canon pool 640 32=true := slabJoin slab640x16 slab656x16
private theorem slab672x16 : slab canon pool 672 16=true := by decide +kernel
private theorem slab688x16 : slab canon pool 688 16=true := by decide +kernel
private theorem slab672x32 : slab canon pool 672 32=true := slabJoin slab672x16 slab688x16
private theorem slab640x64 : slab canon pool 640 64=true := slabJoin slab640x32 slab672x32
private theorem slab704x16 : slab canon pool 704 16=true := by decide +kernel
private theorem slab720x16 : slab canon pool 720 16=true := by decide +kernel
private theorem slab704x32 : slab canon pool 704 32=true := slabJoin slab704x16 slab720x16
private theorem slab736x16 : slab canon pool 736 16=true := by decide +kernel
private theorem slab752x16 : slab canon pool 752 16=true := by decide +kernel
private theorem slab736x32 : slab canon pool 736 32=true := slabJoin slab736x16 slab752x16
private theorem slab704x64 : slab canon pool 704 64=true := slabJoin slab704x32 slab736x32
private theorem slab640x128 : slab canon pool 640 128=true := slabJoin slab640x64 slab704x64
private theorem slab512x256 : slab canon pool 512 256=true := slabJoin slab512x128 slab640x128
private theorem slab768x16 : slab canon pool 768 16=true := by decide +kernel
private theorem slab784x16 : slab canon pool 784 16=true := by decide +kernel
private theorem slab768x32 : slab canon pool 768 32=true := slabJoin slab768x16 slab784x16
private theorem slab800x16 : slab canon pool 800 16=true := by decide +kernel
private theorem slab816x16 : slab canon pool 816 16=true := by decide +kernel
private theorem slab800x32 : slab canon pool 800 32=true := slabJoin slab800x16 slab816x16
private theorem slab768x64 : slab canon pool 768 64=true := slabJoin slab768x32 slab800x32
private theorem slab832x16 : slab canon pool 832 16=true := by decide +kernel
private theorem slab848x16 : slab canon pool 848 16=true := by decide +kernel
private theorem slab832x32 : slab canon pool 832 32=true := slabJoin slab832x16 slab848x16
private theorem slab864x16 : slab canon pool 864 16=true := by decide +kernel
private theorem slab880x16 : slab canon pool 880 16=true := by decide +kernel
private theorem slab864x32 : slab canon pool 864 32=true := slabJoin slab864x16 slab880x16
private theorem slab832x64 : slab canon pool 832 64=true := slabJoin slab832x32 slab864x32
private theorem slab768x128 : slab canon pool 768 128=true := slabJoin slab768x64 slab832x64
private theorem slab896x16 : slab canon pool 896 16=true := by decide +kernel
private theorem slab912x16 : slab canon pool 912 16=true := by decide +kernel
private theorem slab896x32 : slab canon pool 896 32=true := slabJoin slab896x16 slab912x16
private theorem slab928x16 : slab canon pool 928 16=true := by decide +kernel
private theorem slab944x16 : slab canon pool 944 16=true := by decide +kernel
private theorem slab928x32 : slab canon pool 928 32=true := slabJoin slab928x16 slab944x16
private theorem slab896x64 : slab canon pool 896 64=true := slabJoin slab896x32 slab928x32
private theorem slab960x16 : slab canon pool 960 16=true := by decide +kernel
private theorem slab976x16 : slab canon pool 976 16=true := by decide +kernel
private theorem slab960x32 : slab canon pool 960 32=true := slabJoin slab960x16 slab976x16
private theorem slab992x16 : slab canon pool 992 16=true := by decide +kernel
private theorem slab1008x16 : slab canon pool 1008 16=true := by decide +kernel
private theorem slab992x32 : slab canon pool 992 32=true := slabJoin slab992x16 slab1008x16
private theorem slab960x64 : slab canon pool 960 64=true := slabJoin slab960x32 slab992x32
private theorem slab896x128 : slab canon pool 896 128=true := slabJoin slab896x64 slab960x64
private theorem slab768x256 : slab canon pool 768 256=true := slabJoin slab768x128 slab896x128
private theorem slab512x512 : slab canon pool 512 512=true := slabJoin slab512x256 slab768x256
private theorem slab0x1024 : slab canon pool 0 1024=true := slabJoin slab0x512 slab512x512
theorem actualPool : poolOK canon pool=true := pool_done slab0x1024
theorem src0 {rs} (_h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 0 := by intro z hz; omega
end FQPencilPin1
