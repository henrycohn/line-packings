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
private def box27686_30_gram2119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2093_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_30_gram2119_run0 : Option (Grid 12) := box27686_30_gram2119_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2119_run0_eq : (box27686_30_gram2093_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_30_gram2119_run0 := by decide +kernel

private theorem box27686_30_gram2119_run : box27686_30_gram2093_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_30_gram2119_run0 :=
  box27686_30_gram2119_run0_eq

private def box27686_30_gram2119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2119_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2119_left : Option (Grid 12) := box27686_30_gram2119_leftRows.map Grid.ofRows
private theorem box27686_30_gram2119_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2119_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2119_left := by decide +kernel

private def box27686_30_gram2119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2119_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2119_right : Option (Grid 12) := box27686_30_gram2119_rightRows.map Grid.ofRows
private theorem box27686_30_gram2119_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2119_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2119_right := by decide +kernel

private def box27686_30_gram2120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2119_left.bind (run row27686Orientation.signs 6 0x43a7504375a1a471a3714371))).map Grid.toRows)
private def box27686_30_gram2120_run0 : Option (Grid 12) := box27686_30_gram2120_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2120_run0_eq : (box27686_30_gram2119_left.bind (run row27686Orientation.signs 6 0x43a7504375a1a471a3714371)) = box27686_30_gram2120_run0 := by decide +kernel

private theorem box27686_30_gram2120_run : box27686_30_gram2119_left.bind (run row27686Orientation.signs 6 0x43a7504375a1a471a3714371) = box27686_30_gram2120_run0 :=
  box27686_30_gram2120_run0_eq

private def box27686_30_gram2120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2120_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram2120_left : Option (Grid 12) := box27686_30_gram2120_leftRows.map Grid.ofRows
private theorem box27686_30_gram2120_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2120_run0 0 0 3 7 (98063949202180) false = box27686_30_gram2120_left := by decide +kernel

private def box27686_30_gram2120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2120_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram2120_right : Option (Grid 12) := box27686_30_gram2120_rightRows.map Grid.ofRows
private theorem box27686_30_gram2120_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2120_run0 0 0 3 7 (98063949202180) true = box27686_30_gram2120_right := by decide +kernel

private def box27686_30_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2120_left.bind (run row27686Orientation.signs 18 0x637298407653637284a08493217380734031327043a787a3a073a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram2121_run0 : Option (Grid 12) := box27686_30_gram2121_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2121_run0_eq : (box27686_30_gram2120_left.bind (run row27686Orientation.signs 18 0x637298407653637284a08493217380734031327043a787a3a073a072a371537143717031)) = box27686_30_gram2121_run0 := by decide +kernel

private theorem box27686_30_gram2121_run : box27686_30_gram2120_left.bind (run row27686Orientation.signs 18 0x637298407653637284a08493217380734031327043a787a3a073a072a371537143717031) = box27686_30_gram2121_run0 :=
  box27686_30_gram2121_run0_eq

private def box27686_30_gram2121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2121_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram2121_left : Option (Grid 12) := box27686_30_gram2121_leftRows.map Grid.ofRows
private theorem box27686_30_gram2121_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2121_run0 0 0 1 10 (114081575582837) false = box27686_30_gram2121_left := by decide +kernel

private def box27686_30_gram2121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2121_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram2121_right : Option (Grid 12) := box27686_30_gram2121_rightRows.map Grid.ofRows
private theorem box27686_30_gram2121_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2121_run0 0 0 1 10 (114081575582837) true = box27686_30_gram2121_right := by decide +kernel

private def box27686_30_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2121_left.bind (run row27686Orientation.signs 14 0x61a5a653765363526372527376536372537132a0a073765375a1a371))).map Grid.toRows)
private def box27686_30_gram2122_run0 : Option (Grid 12) := box27686_30_gram2122_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2122_run0_eq : (box27686_30_gram2121_left.bind (run row27686Orientation.signs 14 0x61a5a653765363526372527376536372537132a0a073765375a1a371)) = box27686_30_gram2122_run0 := by decide +kernel

private theorem box27686_30_gram2122_run : box27686_30_gram2121_left.bind (run row27686Orientation.signs 14 0x61a5a653765363526372527376536372537132a0a073765375a1a371) = box27686_30_gram2122_run0 :=
  box27686_30_gram2122_run0_eq

private def box27686_30_gram2122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2122_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2122_left : Option (Grid 12) := box27686_30_gram2122_leftRows.map Grid.ofRows
private theorem box27686_30_gram2122_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2122_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2122_left := by decide +kernel

private def box27686_30_gram2122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2122_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2122_right : Option (Grid 12) := box27686_30_gram2122_rightRows.map Grid.ofRows
private theorem box27686_30_gram2122_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2122_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2122_right := by decide +kernel

private def box27686_30_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2122_left.bind (run row27686Orientation.signs 26 0x98b6967597839843867197419541762184a021a0617587a38193a273a07380739143763275a154a1a471a3716371437132717031))).map Grid.toRows)
private def box27686_30_gram2123_run0 : Option (Grid 12) := box27686_30_gram2123_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2123_run0_eq : (box27686_30_gram2122_left.bind (run row27686Orientation.signs 26 0x98b6967597839843867197419541762184a021a0617587a38193a273a07380739143763275a154a1a471a3716371437132717031)) = box27686_30_gram2123_run0 := by decide +kernel

private theorem box27686_30_gram2123_run : box27686_30_gram2122_left.bind (run row27686Orientation.signs 26 0x98b6967597839843867197419541762184a021a0617587a38193a273a07380739143763275a154a1a471a3716371437132717031) = box27686_30_gram2123_run0 :=
  box27686_30_gram2123_run0_eq

def box27686_30_gram2123 : Tree 12 := .close 26 0x98b6967597839843867197419541762184a021a0617587a38193a273a07380739143763275a154a1a471a3716371437132717031
private theorem box27686_30_gram2123_checked : box27686_30_gram2123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2122_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2123_run (by decide +kernel)

private def box27686_30_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2122_right.bind (run row27686Orientation.signs 31 0x86b996b898b6967586759783857397539843537195418621762184a082a021a043a761a587a3a273a073a6539143635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_30_gram2124_run0 : Option (Grid 12) := box27686_30_gram2124_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2124_run0_eq : (box27686_30_gram2122_right.bind (run row27686Orientation.signs 31 0x86b996b898b6967586759783857397539843537195418621762184a082a021a043a761a587a3a273a073a6539143635275a1a4715471a371537143717031)) = box27686_30_gram2124_run0 := by decide +kernel

private theorem box27686_30_gram2124_run : box27686_30_gram2122_right.bind (run row27686Orientation.signs 31 0x86b996b898b6967586759783857397539843537195418621762184a082a021a043a761a587a3a273a073a6539143635275a1a4715471a371537143717031) = box27686_30_gram2124_run0 :=
  box27686_30_gram2124_run0_eq

def box27686_30_gram2124 : Tree 12 := .close 31 0x86b996b898b6967586759783857397539843537195418621762184a082a021a043a761a587a3a273a073a6539143635275a1a4715471a371537143717031
private theorem box27686_30_gram2124_checked : box27686_30_gram2124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2122_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2124_run (by decide +kernel)

def box27686_30_gram2122 : Tree 12 := .split 14 0x61a5a653765363526372527376536372537132a0a073765375a1a371 1 7 (-46305293228487) box27686_30_gram2123 box27686_30_gram2124
private theorem box27686_30_gram2122_checked : box27686_30_gram2122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2121_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2122_run box27686_30_gram2122_left_eq box27686_30_gram2122_right_eq box27686_30_gram2123_checked box27686_30_gram2124_checked

private def box27686_30_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2121_right.bind (run row27686Orientation.signs 32 0x98b698a3a38296718671826186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a2738273527391436372537132a775a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2125_run0 : Option (Grid 12) := box27686_30_gram2125_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2125_run0_eq : (box27686_30_gram2121_right.bind (run row27686Orientation.signs 32 0x98b698a3a38296718671826186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a2738273527391436372537132a775a154a1a471a371)) = box27686_30_gram2125_run0 := by decide +kernel

private def box27686_30_gram2125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2125_run0.bind (run row27686Orientation.signs 5 0x98b698a3a38296718671))).map Grid.toRows)
private def box27686_30_gram2125_run32 : Option (Grid 12) := box27686_30_gram2125_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2125_run32_eq : (box27686_30_gram2125_run0.bind (run row27686Orientation.signs 5 0x98b698a3a38296718671)) = box27686_30_gram2125_run32 := by decide +kernel

private theorem box27686_30_gram2125_run : box27686_30_gram2121_right.bind (run row27686Orientation.signs 37 0x98b698a3a38296718671826186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a2738273527391436372537132a775a154a1a471a371) = box27686_30_gram2125_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b698a3a38296718671826186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a2738273527391436372537132a775a154a1a471a371 box27686_30_gram2125_run0_eq (box27686_30_gram2125_run32_eq)

def box27686_30_gram2125 : Tree 12 := .close 37 0x98b698a3a38296718671826186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a2738273527391436372537132a775a154a1a471a371
private theorem box27686_30_gram2125_checked : box27686_30_gram2125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2121_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2125_run (by decide +kernel)

def box27686_30_gram2121 : Tree 12 := .split 18 0x637298407653637284a08493217380734031327043a787a3a073a072a371537143717031 1 10 (114081575582837) box27686_30_gram2122 box27686_30_gram2125
private theorem box27686_30_gram2121_checked : box27686_30_gram2121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2120_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2121_run box27686_30_gram2121_left_eq box27686_30_gram2121_right_eq box27686_30_gram2122_checked box27686_30_gram2125_checked

private def box27686_30_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2120_right.bind (run row27686Orientation.signs 9 0x765391436372327032a7a072a37153717031))).map Grid.toRows)
private def box27686_30_gram2126_run0 : Option (Grid 12) := box27686_30_gram2126_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2126_run0_eq : (box27686_30_gram2120_right.bind (run row27686Orientation.signs 9 0x765391436372327032a7a072a37153717031)) = box27686_30_gram2126_run0 := by decide +kernel

private theorem box27686_30_gram2126_run : box27686_30_gram2120_right.bind (run row27686Orientation.signs 9 0x765391436372327032a7a072a37153717031) = box27686_30_gram2126_run0 :=
  box27686_30_gram2126_run0_eq

private def box27686_30_gram2126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2126_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram2126_left : Option (Grid 12) := box27686_30_gram2126_leftRows.map Grid.ofRows
private theorem box27686_30_gram2126_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2126_run0 0 0 1 10 (114081575582837) false = box27686_30_gram2126_left := by decide +kernel

private def box27686_30_gram2126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2126_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram2126_right : Option (Grid 12) := box27686_30_gram2126_rightRows.map Grid.ofRows
private theorem box27686_30_gram2126_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2126_run0 0 0 1 10 (114081575582837) true = box27686_30_gram2126_right := by decide +kernel

private def box27686_30_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2126_left.bind (run row27686Orientation.signs 17 0x98406372503184a0849352738073765363725371403143a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2127_run0 : Option (Grid 12) := box27686_30_gram2127_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2127_run0_eq : (box27686_30_gram2126_left.bind (run row27686Orientation.signs 17 0x98406372503184a0849352738073765363725371403143a787a3a07375a1a471a371)) = box27686_30_gram2127_run0 := by decide +kernel

private theorem box27686_30_gram2127_run : box27686_30_gram2126_left.bind (run row27686Orientation.signs 17 0x98406372503184a0849352738073765363725371403143a787a3a07375a1a471a371) = box27686_30_gram2127_run0 :=
  box27686_30_gram2127_run0_eq

private def box27686_30_gram2127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2127_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2127_left : Option (Grid 12) := box27686_30_gram2127_leftRows.map Grid.ofRows
private theorem box27686_30_gram2127_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2127_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2127_left := by decide +kernel

private def box27686_30_gram2127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2127_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2127_right : Option (Grid 12) := box27686_30_gram2127_rightRows.map Grid.ofRows
private theorem box27686_30_gram2127_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2127_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2127_right := by decide +kernel

private def box27686_30_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2127_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386738573984353719541762184a021a061a587a3a2732173a073a6539143a072635275a1a4715471a37163715371437132717031))).map Grid.toRows)
private def box27686_30_gram2128_run0 : Option (Grid 12) := box27686_30_gram2128_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2128_run0_eq : (box27686_30_gram2127_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386738573984353719541762184a021a061a587a3a2732173a073a6539143a072635275a1a4715471a37163715371437132717031)) = box27686_30_gram2128_run0 := by decide +kernel

private theorem box27686_30_gram2128_run : box27686_30_gram2127_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386738573984353719541762184a021a061a587a3a2732173a073a6539143a072635275a1a4715471a37163715371437132717031) = box27686_30_gram2128_run0 :=
  box27686_30_gram2128_run0_eq

def box27686_30_gram2128 : Tree 12 := .close 32 0x86b996b898b696758675978386738573984353719541762184a021a061a587a3a2732173a073a6539143a072635275a1a4715471a37163715371437132717031
private theorem box27686_30_gram2128_checked : box27686_30_gram2128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2127_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2128_run (by decide +kernel)

private def box27686_30_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2127_right.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758193978386738573827398437632954184a063703270213043a732a7607587a3a07376539143a072607275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram2129_run0 : Option (Grid 12) := box27686_30_gram2129_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2129_run0_eq : (box27686_30_gram2127_right.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758193978386738573827398437632954184a063703270213043a732a7607587a3a07376539143a072607275a1a4715471a3716371537143717031)) = box27686_30_gram2129_run0 := by decide +kernel

private def box27686_30_gram2129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2129_run0.bind (run row27686Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27686_30_gram2129_run32 : Option (Grid 12) := box27686_30_gram2129_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2129_run32_eq : (box27686_30_gram2129_run0.bind (run row27686Orientation.signs 3 0x826186b996b8)) = box27686_30_gram2129_run32 := by decide +kernel

private theorem box27686_30_gram2129_run : box27686_30_gram2127_right.bind (run row27686Orientation.signs 35 0x826186b996b89675867561758193978386738573827398437632954184a063703270213043a732a7607587a3a07376539143a072607275a1a4715471a3716371537143717031) = box27686_30_gram2129_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x826186b996b89675867561758193978386738573827398437632954184a063703270213043a732a7607587a3a07376539143a072607275a1a4715471a3716371537143717031 box27686_30_gram2129_run0_eq (box27686_30_gram2129_run32_eq)

def box27686_30_gram2129 : Tree 12 := .close 35 0x826186b996b89675867561758193978386738573827398437632954184a063703270213043a732a7607587a3a07376539143a072607275a1a4715471a3716371537143717031
private theorem box27686_30_gram2129_checked : box27686_30_gram2129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2127_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2129_run (by decide +kernel)

def box27686_30_gram2127 : Tree 12 := .split 17 0x98406372503184a0849352738073765363725371403143a787a3a07375a1a471a371 1 7 (-46305293228487) box27686_30_gram2128 box27686_30_gram2129
private theorem box27686_30_gram2127_checked : box27686_30_gram2127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2126_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2127_run box27686_30_gram2127_left_eq box27686_30_gram2127_right_eq box27686_30_gram2128_checked box27686_30_gram2129_checked

private def box27686_30_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2126_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561758671762198406175762184a061a5a653765363529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2130_run0 : Option (Grid 12) := box27686_30_gram2130_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2130_run0_eq : (box27686_30_gram2126_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561758671762198406175762184a061a5a653765363529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371)) = box27686_30_gram2130_run0 := by decide +kernel

private def box27686_30_gram2130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2130_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b898b6967561758671))).map Grid.toRows)
private def box27686_30_gram2130_run32 : Option (Grid 12) := box27686_30_gram2130_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2130_run32_eq : (box27686_30_gram2130_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b898b6967561758671)) = box27686_30_gram2130_run32 := by decide +kernel

private theorem box27686_30_gram2130_run : box27686_30_gram2126_right.bind (run row27686Orientation.signs 41 0x81628132826186b996b898b6967561758671762198406175762184a061a5a653765363529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371) = box27686_30_gram2130_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81628132826186b996b898b6967561758671762198406175762184a061a5a653765363529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371 box27686_30_gram2130_run0_eq (box27686_30_gram2130_run32_eq)

def box27686_30_gram2130 : Tree 12 := .close 41 0x81628132826186b996b898b6967561758671762198406175762184a061a5a653765363529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371
private theorem box27686_30_gram2130_checked : box27686_30_gram2130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2126_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2130_run (by decide +kernel)

def box27686_30_gram2126 : Tree 12 := .split 9 0x765391436372327032a7a072a37153717031 1 10 (114081575582837) box27686_30_gram2127 box27686_30_gram2130
private theorem box27686_30_gram2126_checked : box27686_30_gram2126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2120_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2126_run box27686_30_gram2126_left_eq box27686_30_gram2126_right_eq box27686_30_gram2127_checked box27686_30_gram2130_checked

def box27686_30_gram2120 : Tree 12 := .split 6 0x43a7504375a1a471a3714371 3 7 (98063949202180) box27686_30_gram2121 box27686_30_gram2126
private theorem box27686_30_gram2120_checked : box27686_30_gram2120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2119_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2120_run box27686_30_gram2120_left_eq box27686_30_gram2120_right_eq box27686_30_gram2121_checked box27686_30_gram2126_checked

private def box27686_30_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2119_right.bind (run row27686Orientation.signs 4 0x507375a184715471))).map Grid.toRows)
private def box27686_30_gram2131_run0 : Option (Grid 12) := box27686_30_gram2131_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2131_run0_eq : (box27686_30_gram2119_right.bind (run row27686Orientation.signs 4 0x507375a184715471)) = box27686_30_gram2131_run0 := by decide +kernel

private theorem box27686_30_gram2131_run : box27686_30_gram2119_right.bind (run row27686Orientation.signs 4 0x507375a184715471) = box27686_30_gram2131_run0 :=
  box27686_30_gram2131_run0_eq

private def box27686_30_gram2131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2131_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram2131_left : Option (Grid 12) := box27686_30_gram2131_leftRows.map Grid.ofRows
private theorem box27686_30_gram2131_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2131_run0 0 0 3 7 (98063949202180) false = box27686_30_gram2131_left := by decide +kernel

private def box27686_30_gram2131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2131_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram2131_right : Option (Grid 12) := box27686_30_gram2131_rightRows.map Grid.ofRows
private theorem box27686_30_gram2131_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2131_run0 0 0 3 7 (98063949202180) true = box27686_30_gram2131_right := by decide +kernel

private def box27686_30_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2131_left.bind (run row27686Orientation.signs 11 0x6372217376536372327032a7a073a072a37153717031))).map Grid.toRows)
private def box27686_30_gram2132_run0 : Option (Grid 12) := box27686_30_gram2132_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2132_run0_eq : (box27686_30_gram2131_left.bind (run row27686Orientation.signs 11 0x6372217376536372327032a7a073a072a37153717031)) = box27686_30_gram2132_run0 := by decide +kernel

private theorem box27686_30_gram2132_run : box27686_30_gram2131_left.bind (run row27686Orientation.signs 11 0x6372217376536372327032a7a073a072a37153717031) = box27686_30_gram2132_run0 :=
  box27686_30_gram2132_run0_eq

private def box27686_30_gram2132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2132_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram2132_left : Option (Grid 12) := box27686_30_gram2132_leftRows.map Grid.ofRows
private theorem box27686_30_gram2132_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2132_run0 0 0 1 10 (114081575582837) false = box27686_30_gram2132_left := by decide +kernel

private def box27686_30_gram2132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2132_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram2132_right : Option (Grid 12) := box27686_30_gram2132_rightRows.map Grid.ofRows
private theorem box27686_30_gram2132_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2132_run0 0 0 1 10 (114081575582837) true = box27686_30_gram2132_right := by decide +kernel

private def box27686_30_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2132_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b66175967186717621984096b861758671762184a098409740617581739753405195415031762184a061a582738073a65376539143635287a15371405143a787a3527375a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram2133_run0 : Option (Grid 12) := box27686_30_gram2133_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2133_run0_eq : (box27686_30_gram2132_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b66175967186717621984096b861758671762184a098409740617581739753405195415031762184a061a582738073a65376539143635287a15371405143a787a3527375a154a150a1a471a371)) = box27686_30_gram2133_run0 := by decide +kernel

private def box27686_30_gram2133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2133_run0.bind (run row27686Orientation.signs 15 0x60828072607276816081826186b996b898b66175967186717621984096b8))).map Grid.toRows)
private def box27686_30_gram2133_run32 : Option (Grid 12) := box27686_30_gram2133_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2133_run32_eq : (box27686_30_gram2133_run0.bind (run row27686Orientation.signs 15 0x60828072607276816081826186b996b898b66175967186717621984096b8)) = box27686_30_gram2133_run32 := by decide +kernel

private theorem box27686_30_gram2133_run : box27686_30_gram2132_left.bind (run row27686Orientation.signs 47 0x60828072607276816081826186b996b898b66175967186717621984096b861758671762184a098409740617581739753405195415031762184a061a582738073a65376539143635287a15371405143a787a3527375a154a150a1a471a371) = box27686_30_gram2133_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x60828072607276816081826186b996b898b66175967186717621984096b861758671762184a098409740617581739753405195415031762184a061a582738073a65376539143635287a15371405143a787a3527375a154a150a1a471a371 box27686_30_gram2133_run0_eq (box27686_30_gram2133_run32_eq)

def box27686_30_gram2133 : Tree 12 := .close 47 0x60828072607276816081826186b996b898b66175967186717621984096b861758671762184a098409740617581739753405195415031762184a061a582738073a65376539143635287a15371405143a787a3527375a154a150a1a471a371
private theorem box27686_30_gram2133_checked : box27686_30_gram2133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2132_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2133_run (by decide +kernel)

private def box27686_30_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2132_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984097402130617581738073975387a1405195415031762184a032a021a761a5a27381738073a6539143635252a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram2134_run0 : Option (Grid 12) := box27686_30_gram2134_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2134_run0_eq : (box27686_30_gram2132_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984097402130617581738073975387a1405195415031762184a032a021a761a5a27381738073a6539143635252a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371)) = box27686_30_gram2134_run0 := by decide +kernel

private def box27686_30_gram2134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2134_run0.bind (run row27686Orientation.signs 12 0x86b996b898b6967586717621984097402130617581738073))).map Grid.toRows)
private def box27686_30_gram2134_run32 : Option (Grid 12) := box27686_30_gram2134_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2134_run32_eq : (box27686_30_gram2134_run0.bind (run row27686Orientation.signs 12 0x86b996b898b6967586717621984097402130617581738073)) = box27686_30_gram2134_run32 := by decide +kernel

private theorem box27686_30_gram2134_run : box27686_30_gram2132_right.bind (run row27686Orientation.signs 44 0x86b996b898b6967586717621984097402130617581738073975387a1405195415031762184a032a021a761a5a27381738073a6539143635252a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371) = box27686_30_gram2134_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b6967586717621984097402130617581738073975387a1405195415031762184a032a021a761a5a27381738073a6539143635252a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371 box27686_30_gram2134_run0_eq (box27686_30_gram2134_run32_eq)

def box27686_30_gram2134 : Tree 12 := .close 44 0x86b996b898b6967586717621984097402130617581738073975387a1405195415031762184a032a021a761a5a27381738073a6539143635252a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371
private theorem box27686_30_gram2134_checked : box27686_30_gram2134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2132_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2134_run (by decide +kernel)

def box27686_30_gram2132 : Tree 12 := .split 11 0x6372217376536372327032a7a073a072a37153717031 1 10 (114081575582837) box27686_30_gram2133 box27686_30_gram2134
private theorem box27686_30_gram2132_checked : box27686_30_gram2132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2131_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2132_run box27686_30_gram2132_left_eq box27686_30_gram2132_right_eq box27686_30_gram2133_checked box27686_30_gram2134_checked

private def box27686_30_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2131_right.bind (run row27686Orientation.signs 18 0x632060216152405121305273807350a15031327032a787a35073a0726072a37153717031))).map Grid.toRows)
private def box27686_30_gram2135_run0 : Option (Grid 12) := box27686_30_gram2135_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2135_run0_eq : (box27686_30_gram2131_right.bind (run row27686Orientation.signs 18 0x632060216152405121305273807350a15031327032a787a35073a0726072a37153717031)) = box27686_30_gram2135_run0 := by decide +kernel

private theorem box27686_30_gram2135_run : box27686_30_gram2131_right.bind (run row27686Orientation.signs 18 0x632060216152405121305273807350a15031327032a787a35073a0726072a37153717031) = box27686_30_gram2135_run0 :=
  box27686_30_gram2135_run0_eq

private def box27686_30_gram2135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2135_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram2135_left : Option (Grid 12) := box27686_30_gram2135_leftRows.map Grid.ofRows
private theorem box27686_30_gram2135_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2135_run0 0 0 1 10 (114081575582837) false = box27686_30_gram2135_left := by decide +kernel

private def box27686_30_gram2135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2135_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram2135_right : Option (Grid 12) := box27686_30_gram2135_rightRows.map Grid.ofRows
private theorem box27686_30_gram2135_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2135_run0 0 0 1 10 (114081575582837) true = box27686_30_gram2135_right := by decide +kernel

private def box27686_30_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2135_left.bind (run row27686Orientation.signs 32 0xa09898b696718671762186b996b898b6967561759753867195417621a94098409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram2136_run0 : Option (Grid 12) := box27686_30_gram2136_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2136_run0_eq : (box27686_30_gram2135_left.bind (run row27686Orientation.signs 32 0xa09898b696718671762186b996b898b6967561759753867195417621a94098409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371)) = box27686_30_gram2136_run0 := by decide +kernel

private def box27686_30_gram2136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2136_run0.bind (run row27686Orientation.signs 8 0xa09898b696718671762186b996b898b6))).map Grid.toRows)
private def box27686_30_gram2136_run32 : Option (Grid 12) := box27686_30_gram2136_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2136_run32_eq : (box27686_30_gram2136_run0.bind (run row27686Orientation.signs 8 0xa09898b696718671762186b996b898b6)) = box27686_30_gram2136_run32 := by decide +kernel

private theorem box27686_30_gram2136_run : box27686_30_gram2135_left.bind (run row27686Orientation.signs 40 0xa09898b696718671762186b996b898b6967561759753867195417621a94098409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371) = box27686_30_gram2136_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa09898b696718671762186b996b898b6967561759753867195417621a94098409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371 box27686_30_gram2136_run0_eq (box27686_30_gram2136_run32_eq)

def box27686_30_gram2136 : Tree 12 := .close 40 0xa09898b696718671762186b996b898b6967561759753867195417621a94098409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371
private theorem box27686_30_gram2136_checked : box27686_30_gram2136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2135_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2136_run (by decide +kernel)

private def box27686_30_gram2137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2135_right.bind (run row27686Orientation.signs 32 0x90a898b6967586717621a9402130321086b996b821a798b696758675617585739753a271a05140519541854150318621762184a082a0984097402130321021a761a581738073a65376539143635287a152a15371a271405184a032a0213043a732a721a787a3a27352738173a073807387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram2137_run0 : Option (Grid 12) := box27686_30_gram2137_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2137_run0_eq : (box27686_30_gram2135_right.bind (run row27686Orientation.signs 32 0x90a898b6967586717621a9402130321086b996b821a798b696758675617585739753a271a05140519541854150318621762184a082a0984097402130321021a761a581738073a65376539143635287a152a15371a271405184a032a0213043a732a721a787a3a27352738173a073807387a175a154a150a1a471a371)) = box27686_30_gram2137_run0 := by decide +kernel

private def box27686_30_gram2137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2137_run0.bind (run row27686Orientation.signs 30 0x90a898b6967586717621a9402130321086b996b821a798b696758675617585739753a271a05140519541854150318621762184a082a0984097402130))).map Grid.toRows)
private def box27686_30_gram2137_run32 : Option (Grid 12) := box27686_30_gram2137_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2137_run32_eq : (box27686_30_gram2137_run0.bind (run row27686Orientation.signs 30 0x90a898b6967586717621a9402130321086b996b821a798b696758675617585739753a271a05140519541854150318621762184a082a0984097402130)) = box27686_30_gram2137_run32 := by decide +kernel

private theorem box27686_30_gram2137_run : box27686_30_gram2135_right.bind (run row27686Orientation.signs 62 0x90a898b6967586717621a9402130321086b996b821a798b696758675617585739753a271a05140519541854150318621762184a082a0984097402130321021a761a581738073a65376539143635287a152a15371a271405184a032a0213043a732a721a787a3a27352738173a073807387a175a154a150a1a471a371) = box27686_30_gram2137_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x90a898b6967586717621a9402130321086b996b821a798b696758675617585739753a271a05140519541854150318621762184a082a0984097402130321021a761a581738073a65376539143635287a152a15371a271405184a032a0213043a732a721a787a3a27352738173a073807387a175a154a150a1a471a371 box27686_30_gram2137_run0_eq (box27686_30_gram2137_run32_eq)

def box27686_30_gram2137 : Tree 12 := .close 62 0x90a898b6967586717621a9402130321086b996b821a798b696758675617585739753a271a05140519541854150318621762184a082a0984097402130321021a761a581738073a65376539143635287a152a15371a271405184a032a0213043a732a721a787a3a27352738173a073807387a175a154a150a1a471a371
private theorem box27686_30_gram2137_checked : box27686_30_gram2137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2135_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2137_run (by decide +kernel)

def box27686_30_gram2135 : Tree 12 := .split 18 0x632060216152405121305273807350a15031327032a787a35073a0726072a37153717031 1 10 (114081575582837) box27686_30_gram2136 box27686_30_gram2137
private theorem box27686_30_gram2135_checked : box27686_30_gram2135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2131_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2135_run box27686_30_gram2135_left_eq box27686_30_gram2135_right_eq box27686_30_gram2136_checked box27686_30_gram2137_checked

def box27686_30_gram2131 : Tree 12 := .split 4 0x507375a184715471 3 7 (98063949202180) box27686_30_gram2132 box27686_30_gram2135
private theorem box27686_30_gram2131_checked : box27686_30_gram2131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2119_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2131_run box27686_30_gram2131_left_eq box27686_30_gram2131_right_eq box27686_30_gram2132_checked box27686_30_gram2135_checked

def box27686_30_gram2119 : Tree 12 := .split 1 0x54a1 1 7 (-40828986136859) box27686_30_gram2120 box27686_30_gram2131
theorem box27686_30_gram2119_checked : box27686_30_gram2119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2093_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2119_run box27686_30_gram2119_left_eq box27686_30_gram2119_right_eq box27686_30_gram2120_checked box27686_30_gram2131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
