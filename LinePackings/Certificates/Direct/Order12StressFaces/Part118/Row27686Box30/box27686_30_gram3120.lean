module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram3120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3064_right.bind (run row27686Orientation.signs 2 0xa273a351))).map Grid.toRows)
private def box27686_30_gram3120_run0 : Option (Grid 12) := box27686_30_gram3120_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3120_run0_eq : (box27686_30_gram3064_right.bind (run row27686Orientation.signs 2 0xa273a351)) = box27686_30_gram3120_run0 := by decide +kernel

private theorem box27686_30_gram3120_run : box27686_30_gram3064_right.bind (run row27686Orientation.signs 2 0xa273a351) = box27686_30_gram3120_run0 :=
  box27686_30_gram3120_run0_eq

private def box27686_30_gram3120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3120_run0 0 0 1 7 (-51781600320115) false).map Grid.toRows)
private def box27686_30_gram3120_left : Option (Grid 12) := box27686_30_gram3120_leftRows.map Grid.ofRows
private theorem box27686_30_gram3120_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3120_run0 0 0 1 7 (-51781600320115) false = box27686_30_gram3120_left := by decide +kernel

private def box27686_30_gram3120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3120_run0 0 0 1 7 (-51781600320115) true).map Grid.toRows)
private def box27686_30_gram3120_right : Option (Grid 12) := box27686_30_gram3120_rightRows.map Grid.ofRows
private theorem box27686_30_gram3120_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3120_run0 0 0 1 7 (-51781600320115) true = box27686_30_gram3120_right := by decide +kernel

private def box27686_30_gram3121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3120_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_30_gram3121_run0 : Option (Grid 12) := box27686_30_gram3121_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3121_run0_eq : (box27686_30_gram3120_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram3121_run0 := by decide +kernel

private theorem box27686_30_gram3121_run : box27686_30_gram3120_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram3121_run0 :=
  box27686_30_gram3121_run0_eq

private def box27686_30_gram3121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3121_run0 0 0 3 7 (103929748701853) false).map Grid.toRows)
private def box27686_30_gram3121_left : Option (Grid 12) := box27686_30_gram3121_leftRows.map Grid.ofRows
private theorem box27686_30_gram3121_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3121_run0 0 0 3 7 (103929748701853) false = box27686_30_gram3121_left := by decide +kernel

private def box27686_30_gram3121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3121_run0 0 0 3 7 (103929748701853) true).map Grid.toRows)
private def box27686_30_gram3121_right : Option (Grid 12) := box27686_30_gram3121_rightRows.map Grid.ofRows
private theorem box27686_30_gram3121_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3121_run0 0 0 3 7 (103929748701853) true = box27686_30_gram3121_right := by decide +kernel

private theorem box27686_30_gram3122_run : box27686_30_gram3121_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3121_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3121_left

private def box27686_30_gram3122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3121_left 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram3122_left : Option (Grid 12) := box27686_30_gram3122_leftRows.map Grid.ofRows
private theorem box27686_30_gram3122_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3121_left 0 0 1 10 (153377337276481) false = box27686_30_gram3122_left := by decide +kernel

private def box27686_30_gram3122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3121_left 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram3122_right : Option (Grid 12) := box27686_30_gram3122_rightRows.map Grid.ofRows
private theorem box27686_30_gram3122_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3121_left 0 0 1 10 (153377337276481) true = box27686_30_gram3122_right := by decide +kernel

private def box27686_30_gram3123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3122_left.bind (run row27686Orientation.signs 5 0x213032a75073705175a1))).map Grid.toRows)
private def box27686_30_gram3123_run0 : Option (Grid 12) := box27686_30_gram3123_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3123_run0_eq : (box27686_30_gram3122_left.bind (run row27686Orientation.signs 5 0x213032a75073705175a1)) = box27686_30_gram3123_run0 := by decide +kernel

private theorem box27686_30_gram3123_run : box27686_30_gram3122_left.bind (run row27686Orientation.signs 5 0x213032a75073705175a1) = box27686_30_gram3123_run0 :=
  box27686_30_gram3123_run0_eq

private def box27686_30_gram3123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3123_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram3123_left : Option (Grid 12) := box27686_30_gram3123_leftRows.map Grid.ofRows
private theorem box27686_30_gram3123_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3123_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram3123_left := by decide +kernel

private def box27686_30_gram3123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3123_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram3123_right : Option (Grid 12) := box27686_30_gram3123_rightRows.map Grid.ofRows
private theorem box27686_30_gram3123_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3123_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram3123_right := by decide +kernel

private def box27686_30_gram3124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3123_left.bind (run row27686Orientation.signs 32 0x1083807380a28162a2718261213086b996b898b69675617582a39753984395438621762132a0213084a732a7617587a382a38193a273827391436152763295715271a451a3514351a051327098402130632084a732a7a375607587a3765391436372607254715371a3517051543150314031327043a7a37580737653637275a1a4716371537170519731753170313210))).map Grid.toRows)
private def box27686_30_gram3124_run0 : Option (Grid 12) := box27686_30_gram3124_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3124_run0_eq : (box27686_30_gram3123_left.bind (run row27686Orientation.signs 32 0x1083807380a28162a2718261213086b996b898b69675617582a39753984395438621762132a0213084a732a7617587a382a38193a273827391436152763295715271a451a3514351a051327098402130632084a732a7a375607587a3765391436372607254715371a3517051543150314031327043a7a37580737653637275a1a4716371537170519731753170313210)) = box27686_30_gram3124_run0 := by decide +kernel

private def box27686_30_gram3124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3124_run0.bind (run row27686Orientation.signs 32 0x1083807380a28162a2718261213086b996b898b69675617582a39753984395438621762132a0213084a732a7617587a382a38193a273827391436152763295715271a451a3514351a051327098402130))).map Grid.toRows)
private def box27686_30_gram3124_run32 : Option (Grid 12) := box27686_30_gram3124_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3124_run32_eq : (box27686_30_gram3124_run0.bind (run row27686Orientation.signs 32 0x1083807380a28162a2718261213086b996b898b69675617582a39753984395438621762132a0213084a732a7617587a382a38193a273827391436152763295715271a451a3514351a051327098402130)) = box27686_30_gram3124_run32 := by decide +kernel

private def box27686_30_gram3124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3124_run32.bind (run row27686Orientation.signs 8 0x1083807380a28162a2718261213086b9))).map Grid.toRows)
private def box27686_30_gram3124_run64 : Option (Grid 12) := box27686_30_gram3124_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3124_run64_eq : (box27686_30_gram3124_run32.bind (run row27686Orientation.signs 8 0x1083807380a28162a2718261213086b9)) = box27686_30_gram3124_run64 := by decide +kernel

private theorem box27686_30_gram3124_run : box27686_30_gram3123_left.bind (run row27686Orientation.signs 72 0x1083807380a28162a2718261213086b996b898b69675617582a39753984395438621762132a0213084a732a7617587a382a38193a273827391436152763295715271a451a3514351a051327098402130632084a732a7a375607587a3765391436372607254715371a3517051543150314031327043a7a37580737653637275a1a4716371537170519731753170313210) = box27686_30_gram3124_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x1083807380a28162a2718261213086b996b898b69675617582a39753984395438621762132a0213084a732a7617587a382a38193a273827391436152763295715271a451a3514351a051327098402130632084a732a7a375607587a3765391436372607254715371a3517051543150314031327043a7a37580737653637275a1a4716371537170519731753170313210 box27686_30_gram3124_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x1083807380a28162a2718261213086b996b898b69675617582a39753984395438621762132a0213084a732a7617587a382a38193a273827391436152763295715271a451a3514351a051327098402130 box27686_30_gram3124_run32_eq (box27686_30_gram3124_run64_eq))

def box27686_30_gram3124 : Tree 12 := .close 72 0x1083807380a28162a2718261213086b996b898b69675617582a39753984395438621762132a0213084a732a7617587a382a38193a273827391436152763295715271a451a3514351a051327098402130632084a732a7a375607587a3765391436372607254715371a3517051543150314031327043a7a37580737653637275a1a4716371537170519731753170313210
private theorem box27686_30_gram3124_checked : box27686_30_gram3124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3123_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3124_run (by decide +kernel)

private def box27686_30_gram3125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3123_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a671762161a570a2a271a621213061a5a621327070a2a27164726152427121305273a051503132705471537170519541423132702130632032a775a154a1a3714371705170313210))).map Grid.toRows)
private def box27686_30_gram3125_run0 : Option (Grid 12) := box27686_30_gram3125_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3125_run0_eq : (box27686_30_gram3123_right.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a671762161a570a2a271a621213061a5a621327070a2a27164726152427121305273a051503132705471537170519541423132702130632032a775a154a1a3714371705170313210)) = box27686_30_gram3125_run0 := by decide +kernel

private def box27686_30_gram3125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3125_run0.bind (run row27686Orientation.signs 14 0x61a5a671762161a5a671762161a5a671762161a5a671762161a570a2))).map Grid.toRows)
private def box27686_30_gram3125_run32 : Option (Grid 12) := box27686_30_gram3125_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3125_run32_eq : (box27686_30_gram3125_run0.bind (run row27686Orientation.signs 14 0x61a5a671762161a5a671762161a5a671762161a5a671762161a570a2)) = box27686_30_gram3125_run32 := by decide +kernel

private theorem box27686_30_gram3125_run : box27686_30_gram3123_right.bind (run row27686Orientation.signs 46 0x61a5a671762161a5a671762161a5a671762161a5a671762161a570a2a271a621213061a5a621327070a2a27164726152427121305273a051503132705471537170519541423132702130632032a775a154a1a3714371705170313210) = box27686_30_gram3125_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a5a671762161a5a671762161a5a671762161a5a671762161a570a2a271a621213061a5a621327070a2a27164726152427121305273a051503132705471537170519541423132702130632032a775a154a1a3714371705170313210 box27686_30_gram3125_run0_eq (box27686_30_gram3125_run32_eq)

private def box27686_30_gram3125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3125_run32 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram3125_left : Option (Grid 12) := box27686_30_gram3125_leftRows.map Grid.ofRows
private theorem box27686_30_gram3125_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3125_run32 0 0 3 7 (98063949202180) false = box27686_30_gram3125_left := by decide +kernel

private def box27686_30_gram3125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3125_run32 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram3125_right : Option (Grid 12) := box27686_30_gram3125_rightRows.map Grid.ofRows
private theorem box27686_30_gram3125_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3125_run32 0 0 3 7 (98063949202180) true = box27686_30_gram3125_right := by decide +kernel

private def box27686_30_gram3126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3125_left.bind (run row27686Orientation.signs 32 0x71b881b6b17661a587a3b193b7838673a372a6716371b761762163212130321021a7b3a661a56375ba65b76487a3b593b493b193a273a372a67164713271a621762163212130321021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270))).map Grid.toRows)
private def box27686_30_gram3126_run0 : Option (Grid 12) := box27686_30_gram3126_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3126_run0_eq : (box27686_30_gram3125_left.bind (run row27686Orientation.signs 32 0x71b881b6b17661a587a3b193b7838673a372a6716371b761762163212130321021a7b3a661a56375ba65b76487a3b593b493b193a273a372a67164713271a621762163212130321021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270)) = box27686_30_gram3126_run0 := by decide +kernel

private def box27686_30_gram3126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3126_run0.bind (run row27686Orientation.signs 29 0x71b881b6b17661a587a3b193b7838673a372a6716371b761762163212130321021a7b3a661a56375ba65b76487a3b593b493b193a273a372a671))).map Grid.toRows)
private def box27686_30_gram3126_run32 : Option (Grid 12) := box27686_30_gram3126_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3126_run32_eq : (box27686_30_gram3126_run0.bind (run row27686Orientation.signs 29 0x71b881b6b17661a587a3b193b7838673a372a6716371b761762163212130321021a7b3a661a56375ba65b76487a3b593b493b193a273a372a671)) = box27686_30_gram3126_run32 := by decide +kernel

private theorem box27686_30_gram3126_run : box27686_30_gram3125_left.bind (run row27686Orientation.signs 61 0x71b881b6b17661a587a3b193b7838673a372a6716371b761762163212130321021a7b3a661a56375ba65b76487a3b593b493b193a273a372a67164713271a621762163212130321021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270) = box27686_30_gram3126_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x71b881b6b17661a587a3b193b7838673a372a6716371b761762163212130321021a7b3a661a56375ba65b76487a3b593b493b193a273a372a67164713271a621762163212130321021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270 box27686_30_gram3126_run0_eq (box27686_30_gram3126_run32_eq)

def box27686_30_gram3126 : Tree 12 := .close 61 0x71b881b6b17661a587a3b193b7838673a372a6716371b761762163212130321021a7b3a661a56375ba65b76487a3b593b493b193a273a372a67164713271a621762163212130321021a7b3a661a56375a273a372a6719571a2713271a62176216321213032a761a5975395439143a671a3715371437176213270
private theorem box27686_30_gram3126_checked : box27686_30_gram3126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3125_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3126_run (by decide +kernel)

private def box27686_30_gram3127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3125_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_30_gram3127_run0 : Option (Grid 12) := box27686_30_gram3127_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3127_run0_eq : (box27686_30_gram3125_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a273a372a2713271213032a7a371)) = box27686_30_gram3127_run0 := by decide +kernel

private theorem box27686_30_gram3127_run : box27686_30_gram3125_right.bind (run row27686Orientation.signs 13 0x10a3a372a2712130321021a7a273a372a2713271213032a7a371) = box27686_30_gram3127_run0 :=
  box27686_30_gram3127_run0_eq

def box27686_30_gram3127 : Tree 12 := .close 13 0x10a3a372a2712130321021a7a273a372a2713271213032a7a371
private theorem box27686_30_gram3127_checked : box27686_30_gram3127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3125_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3127_run (by decide +kernel)

def box27686_30_gram3125 : Tree 12 := .split 46 0x61a5a671762161a5a671762161a5a671762161a5a671762161a570a2a271a621213061a5a621327070a2a27164726152427121305273a051503132705471537170519541423132702130632032a775a154a1a3714371705170313210 3 7 (98063949202180) box27686_30_gram3126 box27686_30_gram3127
private theorem box27686_30_gram3125_checked : box27686_30_gram3125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3123_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3125_run box27686_30_gram3125_left_eq box27686_30_gram3125_right_eq box27686_30_gram3126_checked box27686_30_gram3127_checked

def box27686_30_gram3123 : Tree 12 := .split 5 0x213032a75073705175a1 1 7 (-62734214503372) box27686_30_gram3124 box27686_30_gram3125
private theorem box27686_30_gram3123_checked : box27686_30_gram3123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3122_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3123_run box27686_30_gram3123_left_eq box27686_30_gram3123_right_eq box27686_30_gram3124_checked box27686_30_gram3125_checked

private def box27686_30_gram3128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3122_right.bind (run row27686Orientation.signs 20 0x32a7a27332a0a27332a032a7a27332a032a7a273a351a0515031321050735371213032a775a1a351))).map Grid.toRows)
private def box27686_30_gram3128_run0 : Option (Grid 12) := box27686_30_gram3128_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3128_run0_eq : (box27686_30_gram3122_right.bind (run row27686Orientation.signs 20 0x32a7a27332a0a27332a032a7a27332a032a7a273a351a0515031321050735371213032a775a1a351)) = box27686_30_gram3128_run0 := by decide +kernel

private theorem box27686_30_gram3128_run : box27686_30_gram3122_right.bind (run row27686Orientation.signs 20 0x32a7a27332a0a27332a032a7a27332a032a7a273a351a0515031321050735371213032a775a1a351) = box27686_30_gram3128_run0 :=
  box27686_30_gram3128_run0_eq

private def box27686_30_gram3128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3128_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram3128_left : Option (Grid 12) := box27686_30_gram3128_leftRows.map Grid.ofRows
private theorem box27686_30_gram3128_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3128_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram3128_left := by decide +kernel

private def box27686_30_gram3128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3128_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram3128_right : Option (Grid 12) := box27686_30_gram3128_rightRows.map Grid.ofRows
private theorem box27686_30_gram3128_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3128_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram3128_right := by decide +kernel

private def box27686_30_gram3129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3128_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_30_gram3129_run0 : Option (Grid 12) := box27686_30_gram3129_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3129_run0_eq : (box27686_30_gram3128_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_30_gram3129_run0 := by decide +kernel

private theorem box27686_30_gram3129_run : box27686_30_gram3128_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_30_gram3129_run0 :=
  box27686_30_gram3129_run0_eq

def box27686_30_gram3129 : Tree 12 := .close 2 0x71a57531
private theorem box27686_30_gram3129_checked : box27686_30_gram3129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3128_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3129_run (by decide +kernel)

private def box27686_30_gram3130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3128_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130))).map Grid.toRows)
private def box27686_30_gram3130_run0 : Option (Grid 12) := box27686_30_gram3130_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3130_run0_eq : (box27686_30_gram3128_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130)) = box27686_30_gram3130_run0 := by decide +kernel

private theorem box27686_30_gram3130_run : box27686_30_gram3128_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130) = box27686_30_gram3130_run0 :=
  box27686_30_gram3130_run0_eq

def box27686_30_gram3130 : Tree 12 := .close 6 0x321032a721a7a371a2712130
private theorem box27686_30_gram3130_checked : box27686_30_gram3130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3128_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3130_run (by decide +kernel)

def box27686_30_gram3128 : Tree 12 := .split 20 0x32a7a27332a0a27332a032a7a27332a032a7a273a351a0515031321050735371213032a775a1a351 1 7 (-62734214503372) box27686_30_gram3129 box27686_30_gram3130
private theorem box27686_30_gram3128_checked : box27686_30_gram3128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3122_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3128_run box27686_30_gram3128_left_eq box27686_30_gram3128_right_eq box27686_30_gram3129_checked box27686_30_gram3130_checked

def box27686_30_gram3122 : Tree 12 := .split 0 0x0 1 10 (153377337276481) box27686_30_gram3123 box27686_30_gram3128
private theorem box27686_30_gram3122_checked : box27686_30_gram3122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3121_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3122_run box27686_30_gram3122_left_eq box27686_30_gram3122_right_eq box27686_30_gram3123_checked box27686_30_gram3128_checked

private def box27686_30_gram3131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3121_right.bind (run row27686Orientation.signs 2 0x50737531))).map Grid.toRows)
private def box27686_30_gram3131_run0 : Option (Grid 12) := box27686_30_gram3131_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3131_run0_eq : (box27686_30_gram3121_right.bind (run row27686Orientation.signs 2 0x50737531)) = box27686_30_gram3131_run0 := by decide +kernel

private theorem box27686_30_gram3131_run : box27686_30_gram3121_right.bind (run row27686Orientation.signs 2 0x50737531) = box27686_30_gram3131_run0 :=
  box27686_30_gram3131_run0_eq

private def box27686_30_gram3131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3131_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram3131_left : Option (Grid 12) := box27686_30_gram3131_leftRows.map Grid.ofRows
private theorem box27686_30_gram3131_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3131_run0 0 0 1 10 (153377337276481) false = box27686_30_gram3131_left := by decide +kernel

private def box27686_30_gram3131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3131_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram3131_right : Option (Grid 12) := box27686_30_gram3131_rightRows.map Grid.ofRows
private theorem box27686_30_gram3131_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3131_run0 0 0 1 10 (153377337276481) true = box27686_30_gram3131_right := by decide +kernel

private def box27686_30_gram3132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3131_left.bind (run row27686Orientation.signs 15 0x32a0a2712130321032a7a271a351a0515031213032105371213032a775a1))).map Grid.toRows)
private def box27686_30_gram3132_run0 : Option (Grid 12) := box27686_30_gram3132_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3132_run0_eq : (box27686_30_gram3131_left.bind (run row27686Orientation.signs 15 0x32a0a2712130321032a7a271a351a0515031213032105371213032a775a1)) = box27686_30_gram3132_run0 := by decide +kernel

private theorem box27686_30_gram3132_run : box27686_30_gram3131_left.bind (run row27686Orientation.signs 15 0x32a0a2712130321032a7a271a351a0515031213032105371213032a775a1) = box27686_30_gram3132_run0 :=
  box27686_30_gram3132_run0_eq

private def box27686_30_gram3132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3132_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram3132_left : Option (Grid 12) := box27686_30_gram3132_leftRows.map Grid.ofRows
private theorem box27686_30_gram3132_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3132_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram3132_left := by decide +kernel

private def box27686_30_gram3132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3132_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram3132_right : Option (Grid 12) := box27686_30_gram3132_rightRows.map Grid.ofRows
private theorem box27686_30_gram3132_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3132_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram3132_right := by decide +kernel

private def box27686_30_gram3133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3132_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_30_gram3133_run0 : Option (Grid 12) := box27686_30_gram3133_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3133_run0_eq : (box27686_30_gram3132_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_30_gram3133_run0 := by decide +kernel

private theorem box27686_30_gram3133_run : box27686_30_gram3132_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_30_gram3133_run0 :=
  box27686_30_gram3133_run0_eq

def box27686_30_gram3133 : Tree 12 := .close 2 0xa7517531
private theorem box27686_30_gram3133_checked : box27686_30_gram3133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3132_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3133_run (by decide +kernel)

private def box27686_30_gram3134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3132_right.bind (run row27686Orientation.signs 12 0xa072a032a25170515231a3212130321032a721a7a2712130))).map Grid.toRows)
private def box27686_30_gram3134_run0 : Option (Grid 12) := box27686_30_gram3134_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3134_run0_eq : (box27686_30_gram3132_right.bind (run row27686Orientation.signs 12 0xa072a032a25170515231a3212130321032a721a7a2712130)) = box27686_30_gram3134_run0 := by decide +kernel

private theorem box27686_30_gram3134_run : box27686_30_gram3132_right.bind (run row27686Orientation.signs 12 0xa072a032a25170515231a3212130321032a721a7a2712130) = box27686_30_gram3134_run0 :=
  box27686_30_gram3134_run0_eq

def box27686_30_gram3134 : Tree 12 := .close 12 0xa072a032a25170515231a3212130321032a721a7a2712130
private theorem box27686_30_gram3134_checked : box27686_30_gram3134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3132_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3134_run (by decide +kernel)

def box27686_30_gram3132 : Tree 12 := .split 15 0x32a0a2712130321032a7a271a351a0515031213032105371213032a775a1 1 7 (-62734214503372) box27686_30_gram3133 box27686_30_gram3134
private theorem box27686_30_gram3132_checked : box27686_30_gram3132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3131_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3132_run box27686_30_gram3132_left_eq box27686_30_gram3132_right_eq box27686_30_gram3133_checked box27686_30_gram3134_checked

private def box27686_30_gram3135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3131_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_30_gram3135_run0 : Option (Grid 12) := box27686_30_gram3135_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3135_run0_eq : (box27686_30_gram3131_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_30_gram3135_run0 := by decide +kernel

private theorem box27686_30_gram3135_run : box27686_30_gram3131_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_30_gram3135_run0 :=
  box27686_30_gram3135_run0_eq

def box27686_30_gram3135 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_30_gram3135_checked : box27686_30_gram3135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3131_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3135_run (by decide +kernel)

def box27686_30_gram3131 : Tree 12 := .split 2 0x50737531 1 10 (153377337276481) box27686_30_gram3132 box27686_30_gram3135
private theorem box27686_30_gram3131_checked : box27686_30_gram3131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3121_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3131_run box27686_30_gram3131_left_eq box27686_30_gram3131_right_eq box27686_30_gram3132_checked box27686_30_gram3135_checked

def box27686_30_gram3121 : Tree 12 := .split 1 0x75a1 3 7 (103929748701853) box27686_30_gram3122 box27686_30_gram3131
private theorem box27686_30_gram3121_checked : box27686_30_gram3121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3120_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3121_run box27686_30_gram3121_left_eq box27686_30_gram3121_right_eq box27686_30_gram3122_checked box27686_30_gram3131_checked

private def box27686_30_gram3136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3120_right.bind (run row27686Orientation.signs 8 0x32102130321021303210213032a7a371))).map Grid.toRows)
private def box27686_30_gram3136_run0 : Option (Grid 12) := box27686_30_gram3136_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3136_run0_eq : (box27686_30_gram3120_right.bind (run row27686Orientation.signs 8 0x32102130321021303210213032a7a371)) = box27686_30_gram3136_run0 := by decide +kernel

private theorem box27686_30_gram3136_run : box27686_30_gram3120_right.bind (run row27686Orientation.signs 8 0x32102130321021303210213032a7a371) = box27686_30_gram3136_run0 :=
  box27686_30_gram3136_run0_eq

private def box27686_30_gram3136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3136_run0 0 0 3 7 (103929748701853) false).map Grid.toRows)
private def box27686_30_gram3136_left : Option (Grid 12) := box27686_30_gram3136_leftRows.map Grid.ofRows
private theorem box27686_30_gram3136_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3136_run0 0 0 3 7 (103929748701853) false = box27686_30_gram3136_left := by decide +kernel

private def box27686_30_gram3136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3136_run0 0 0 3 7 (103929748701853) true).map Grid.toRows)
private def box27686_30_gram3136_right : Option (Grid 12) := box27686_30_gram3136_rightRows.map Grid.ofRows
private theorem box27686_30_gram3136_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3136_run0 0 0 3 7 (103929748701853) true = box27686_30_gram3136_right := by decide +kernel

private def box27686_30_gram3137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3136_left.bind (run row27686Orientation.signs 20 0x10a3a372321021a7a273a3722130321021a7a27332712130321021a7a2733271213032a7a3713271))).map Grid.toRows)
private def box27686_30_gram3137_run0 : Option (Grid 12) := box27686_30_gram3137_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3137_run0_eq : (box27686_30_gram3136_left.bind (run row27686Orientation.signs 20 0x10a3a372321021a7a273a3722130321021a7a27332712130321021a7a2733271213032a7a3713271)) = box27686_30_gram3137_run0 := by decide +kernel

private theorem box27686_30_gram3137_run : box27686_30_gram3136_left.bind (run row27686Orientation.signs 20 0x10a3a372321021a7a273a3722130321021a7a27332712130321021a7a2733271213032a7a3713271) = box27686_30_gram3137_run0 :=
  box27686_30_gram3137_run0_eq

def box27686_30_gram3137 : Tree 12 := .close 20 0x10a3a372321021a7a273a3722130321021a7a27332712130321021a7a2733271213032a7a3713271
private theorem box27686_30_gram3137_checked : box27686_30_gram3137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3136_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3137_run (by decide +kernel)

private def box27686_30_gram3138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3136_right.bind (run row27686Orientation.signs 15 0x321021a7a273a37232712130321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_30_gram3138_run0 : Option (Grid 12) := box27686_30_gram3138_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3138_run0_eq : (box27686_30_gram3136_right.bind (run row27686Orientation.signs 15 0x321021a7a273a37232712130321021a7a273a372a2713271213032a7a371)) = box27686_30_gram3138_run0 := by decide +kernel

private theorem box27686_30_gram3138_run : box27686_30_gram3136_right.bind (run row27686Orientation.signs 15 0x321021a7a273a37232712130321021a7a273a372a2713271213032a7a371) = box27686_30_gram3138_run0 :=
  box27686_30_gram3138_run0_eq

def box27686_30_gram3138 : Tree 12 := .close 15 0x321021a7a273a37232712130321021a7a273a372a2713271213032a7a371
private theorem box27686_30_gram3138_checked : box27686_30_gram3138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3136_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3138_run (by decide +kernel)

def box27686_30_gram3136 : Tree 12 := .split 8 0x32102130321021303210213032a7a371 3 7 (103929748701853) box27686_30_gram3137 box27686_30_gram3138
private theorem box27686_30_gram3136_checked : box27686_30_gram3136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3120_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3136_run box27686_30_gram3136_left_eq box27686_30_gram3136_right_eq box27686_30_gram3137_checked box27686_30_gram3138_checked

def box27686_30_gram3120 : Tree 12 := .split 2 0xa273a351 1 7 (-51781600320115) box27686_30_gram3121 box27686_30_gram3136
theorem box27686_30_gram3120_checked : box27686_30_gram3120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3064_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3120_run box27686_30_gram3120_left_eq box27686_30_gram3120_right_eq box27686_30_gram3121_checked box27686_30_gram3136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
