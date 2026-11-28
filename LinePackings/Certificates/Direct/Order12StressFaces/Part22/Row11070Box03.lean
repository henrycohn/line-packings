module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11070_3_start : Option (Grid 12) := box11070_3_startRows.map Grid.ofRows
private theorem box11070_3_start_eq : (some (angleStart row11070Pattern row11070Cuts (204896190859312, 205265626766245))) = box11070_3_start := by decide +kernel

private def box11070_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_start.bind (run row11070Orientation.signs 3 0xa6b974612140))).map Grid.toRows)
private def box11070_3_gram0_run0 : Option (Grid 12) := box11070_3_gram0_run0Rows.map Grid.ofRows
private theorem box11070_3_gram0_run0_eq : (box11070_3_start.bind (run row11070Orientation.signs 3 0xa6b974612140)) = box11070_3_gram0_run0 := by decide +kernel

private theorem box11070_3_gram0_run : box11070_3_start.bind (run row11070Orientation.signs 3 0xa6b974612140) = box11070_3_gram0_run0 :=
  box11070_3_gram0_run0_eq

private def box11070_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram0_run0 0 0 4 5 (111046945961443) false).map Grid.toRows)
private def box11070_3_gram0_left : Option (Grid 12) := box11070_3_gram0_leftRows.map Grid.ofRows
private theorem box11070_3_gram0_left_eq : splitChild? row11070Orientation.signs box11070_3_gram0_run0 0 0 4 5 (111046945961443) false = box11070_3_gram0_left := by decide +kernel

private def box11070_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram0_run0 0 0 4 5 (111046945961443) true).map Grid.toRows)
private def box11070_3_gram0_right : Option (Grid 12) := box11070_3_gram0_rightRows.map Grid.ofRows
private theorem box11070_3_gram0_right_eq : splitChild? row11070Orientation.signs box11070_3_gram0_run0 0 0 4 5 (111046945961443) true = box11070_3_gram0_right := by decide +kernel

private theorem box11070_3_gram1_run : box11070_3_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_3_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_3_gram0_left

private def box11070_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram0_left 0 0 6 10 (-124132867808171) false).map Grid.toRows)
private def box11070_3_gram1_left : Option (Grid 12) := box11070_3_gram1_leftRows.map Grid.ofRows
private theorem box11070_3_gram1_left_eq : splitChild? row11070Orientation.signs box11070_3_gram0_left 0 0 6 10 (-124132867808171) false = box11070_3_gram1_left := by decide +kernel

private def box11070_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram0_left 0 0 6 10 (-124132867808171) true).map Grid.toRows)
private def box11070_3_gram1_right : Option (Grid 12) := box11070_3_gram1_rightRows.map Grid.ofRows
private theorem box11070_3_gram1_right_eq : splitChild? row11070Orientation.signs box11070_3_gram0_left 0 0 6 10 (-124132867808171) true = box11070_3_gram1_right := by decide +kernel

private theorem box11070_3_gram2_run : box11070_3_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_3_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_3_gram1_left

private def box11070_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram1_left 0 0 4 5 (63937605559042) false).map Grid.toRows)
private def box11070_3_gram2_left : Option (Grid 12) := box11070_3_gram2_leftRows.map Grid.ofRows
private theorem box11070_3_gram2_left_eq : splitChild? row11070Orientation.signs box11070_3_gram1_left 0 0 4 5 (63937605559042) false = box11070_3_gram2_left := by decide +kernel

private def box11070_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram1_left 0 0 4 5 (63937605559042) true).map Grid.toRows)
private def box11070_3_gram2_right : Option (Grid 12) := box11070_3_gram2_rightRows.map Grid.ofRows
private theorem box11070_3_gram2_right_eq : splitChild? row11070Orientation.signs box11070_3_gram1_left 0 0 4 5 (63937605559042) true = box11070_3_gram2_right := by decide +kernel

private def box11070_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram2_left.bind (run row11070Orientation.signs 3 0xa765746565a4))).map Grid.toRows)
private def box11070_3_gram3_run0 : Option (Grid 12) := box11070_3_gram3_run0Rows.map Grid.ofRows
private theorem box11070_3_gram3_run0_eq : (box11070_3_gram2_left.bind (run row11070Orientation.signs 3 0xa765746565a4)) = box11070_3_gram3_run0 := by decide +kernel

private theorem box11070_3_gram3_run : box11070_3_gram2_left.bind (run row11070Orientation.signs 3 0xa765746565a4) = box11070_3_gram3_run0 :=
  box11070_3_gram3_run0_eq

private def box11070_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram3_run0 0 0 6 10 (-164699247287208) false).map Grid.toRows)
private def box11070_3_gram3_left : Option (Grid 12) := box11070_3_gram3_leftRows.map Grid.ofRows
private theorem box11070_3_gram3_left_eq : splitChild? row11070Orientation.signs box11070_3_gram3_run0 0 0 6 10 (-164699247287208) false = box11070_3_gram3_left := by decide +kernel

private def box11070_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram3_run0 0 0 6 10 (-164699247287208) true).map Grid.toRows)
private def box11070_3_gram3_right : Option (Grid 12) := box11070_3_gram3_rightRows.map Grid.ofRows
private theorem box11070_3_gram3_right_eq : splitChild? row11070Orientation.signs box11070_3_gram3_run0 0 0 6 10 (-164699247287208) true = box11070_3_gram3_right := by decide +kernel

private def box11070_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram3_left.bind (run row11070Orientation.signs 7 0x9486869484a2849686a582a5a264))).map Grid.toRows)
private def box11070_3_gram4_run0 : Option (Grid 12) := box11070_3_gram4_run0Rows.map Grid.ofRows
private theorem box11070_3_gram4_run0_eq : (box11070_3_gram3_left.bind (run row11070Orientation.signs 7 0x9486869484a2849686a582a5a264)) = box11070_3_gram4_run0 := by decide +kernel

private theorem box11070_3_gram4_run : box11070_3_gram3_left.bind (run row11070Orientation.signs 7 0x9486869484a2849686a582a5a264) = box11070_3_gram4_run0 :=
  box11070_3_gram4_run0_eq

def box11070_3_gram4 : Tree 12 := .close 7 0x9486869484a2849686a582a5a264
private theorem box11070_3_gram4_checked : box11070_3_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_3_gram4_run (by decide +kernel)

private def box11070_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram3_right.bind (run row11070Orientation.signs 32 0x817687a576a5a7857685a76561a48194917497649754a1727462874276ba95ba74baa7b986a9b5a865a882a7a7b697857685b875a76574658265a86495648742b8a9b5a865a8b8a6b8968496826586a982a58694764274bab8a9b4a984a9b4a6a296a964))).map Grid.toRows)
private def box11070_3_gram5_run0 : Option (Grid 12) := box11070_3_gram5_run0Rows.map Grid.ofRows
private theorem box11070_3_gram5_run0_eq : (box11070_3_gram3_right.bind (run row11070Orientation.signs 32 0x817687a576a5a7857685a76561a48194917497649754a1727462874276ba95ba74baa7b986a9b5a865a882a7a7b697857685b875a76574658265a86495648742b8a9b5a865a8b8a6b8968496826586a982a58694764274bab8a9b4a984a9b4a6a296a964)) = box11070_3_gram5_run0 := by decide +kernel

private def box11070_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram5_run0.bind (run row11070Orientation.signs 18 0x817687a576a5a7857685a76561a48194917497649754a1727462874276ba95ba74baa7b9))).map Grid.toRows)
private def box11070_3_gram5_run32 : Option (Grid 12) := box11070_3_gram5_run32Rows.map Grid.ofRows
private theorem box11070_3_gram5_run32_eq : (box11070_3_gram5_run0.bind (run row11070Orientation.signs 18 0x817687a576a5a7857685a76561a48194917497649754a1727462874276ba95ba74baa7b9)) = box11070_3_gram5_run32 := by decide +kernel

private theorem box11070_3_gram5_run : box11070_3_gram3_right.bind (run row11070Orientation.signs 50 0x817687a576a5a7857685a76561a48194917497649754a1727462874276ba95ba74baa7b986a9b5a865a882a7a7b697857685b875a76574658265a86495648742b8a9b5a865a8b8a6b8968496826586a982a58694764274bab8a9b4a984a9b4a6a296a964) = box11070_3_gram5_run32 :=
  run_from_eq row11070Orientation.signs 32 18 0x817687a576a5a7857685a76561a48194917497649754a1727462874276ba95ba74baa7b986a9b5a865a882a7a7b697857685b875a76574658265a86495648742b8a9b5a865a8b8a6b8968496826586a982a58694764274bab8a9b4a984a9b4a6a296a964 box11070_3_gram5_run0_eq (box11070_3_gram5_run32_eq)

def box11070_3_gram5 : Tree 12 := .close 50 0x817687a576a5a7857685a76561a48194917497649754a1727462874276ba95ba74baa7b986a9b5a865a882a7a7b697857685b875a76574658265a86495648742b8a9b5a865a8b8a6b8968496826586a982a58694764274bab8a9b4a984a9b4a6a296a964
private theorem box11070_3_gram5_checked : box11070_3_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11070_3_gram5_run (by decide +kernel)

def box11070_3_gram3 : Tree 12 := .split 3 0xa765746565a4 6 10 (-164699247287208) box11070_3_gram4 box11070_3_gram5
private theorem box11070_3_gram3_checked : box11070_3_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_3_gram3_run box11070_3_gram3_left_eq box11070_3_gram3_right_eq box11070_3_gram4_checked box11070_3_gram5_checked

private def box11070_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram2_right.bind (run row11070Orientation.signs 32 0x6498849686948654847343724321847087402130321074a584752174a76474327032403143212130321074a5217476544372a742742121304310321074a5a7427421402121303210217474a5a76565a4a2547452))).map Grid.toRows)
private def box11070_3_gram6_run0 : Option (Grid 12) := box11070_3_gram6_run0Rows.map Grid.ofRows
private theorem box11070_3_gram6_run0_eq : (box11070_3_gram2_right.bind (run row11070Orientation.signs 32 0x6498849686948654847343724321847087402130321074a584752174a76474327032403143212130321074a5217476544372a742742121304310321074a5a7427421402121303210217474a5a76565a4a2547452)) = box11070_3_gram6_run0 := by decide +kernel

private def box11070_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram6_run0.bind (run row11070Orientation.signs 10 0x6498849686948654847343724321847087402130))).map Grid.toRows)
private def box11070_3_gram6_run32 : Option (Grid 12) := box11070_3_gram6_run32Rows.map Grid.ofRows
private theorem box11070_3_gram6_run32_eq : (box11070_3_gram6_run0.bind (run row11070Orientation.signs 10 0x6498849686948654847343724321847087402130)) = box11070_3_gram6_run32 := by decide +kernel

private theorem box11070_3_gram6_run : box11070_3_gram2_right.bind (run row11070Orientation.signs 42 0x6498849686948654847343724321847087402130321074a584752174a76474327032403143212130321074a5217476544372a742742121304310321074a5a7427421402121303210217474a5a76565a4a2547452) = box11070_3_gram6_run32 :=
  run_from_eq row11070Orientation.signs 32 10 0x6498849686948654847343724321847087402130321074a584752174a76474327032403143212130321074a5217476544372a742742121304310321074a5a7427421402121303210217474a5a76565a4a2547452 box11070_3_gram6_run0_eq (box11070_3_gram6_run32_eq)

def box11070_3_gram6 : Tree 12 := .close 42 0x6498849686948654847343724321847087402130321074a584752174a76474327032403143212130321074a5217476544372a742742121304310321074a5a7427421402121303210217474a5a76565a4a2547452
private theorem box11070_3_gram6_checked : box11070_3_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box11070_3_gram6_run (by decide +kernel)

def box11070_3_gram2 : Tree 12 := .split 0 0x0 4 5 (63937605559042) box11070_3_gram3 box11070_3_gram6
private theorem box11070_3_gram2_checked : box11070_3_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_3_gram2_run box11070_3_gram2_left_eq box11070_3_gram2_right_eq box11070_3_gram3_checked box11070_3_gram6_checked

private def box11070_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6))).map Grid.toRows)
private def box11070_3_gram7_run0 : Option (Grid 12) := box11070_3_gram7_run0Rows.map Grid.ofRows
private theorem box11070_3_gram7_run0_eq : (box11070_3_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6)) = box11070_3_gram7_run0 := by decide +kernel

private theorem box11070_3_gram7_run : box11070_3_gram1_right.bind (run row11070Orientation.signs 1 0xb4a6) = box11070_3_gram7_run0 :=
  box11070_3_gram7_run0_eq

private def box11070_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram7_run0 0 0 4 5 (63937605559042) false).map Grid.toRows)
private def box11070_3_gram7_left : Option (Grid 12) := box11070_3_gram7_leftRows.map Grid.ofRows
private theorem box11070_3_gram7_left_eq : splitChild? row11070Orientation.signs box11070_3_gram7_run0 0 0 4 5 (63937605559042) false = box11070_3_gram7_left := by decide +kernel

private def box11070_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram7_run0 0 0 4 5 (63937605559042) true).map Grid.toRows)
private def box11070_3_gram7_right : Option (Grid 12) := box11070_3_gram7_rightRows.map Grid.ofRows
private theorem box11070_3_gram7_right_eq : splitChild? row11070Orientation.signs box11070_3_gram7_run0 0 0 4 5 (63937605559042) true = box11070_3_gram7_right := by decide +kernel

private def box11070_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram7_left.bind (run row11070Orientation.signs 1 0x74a5))).map Grid.toRows)
private def box11070_3_gram8_run0 : Option (Grid 12) := box11070_3_gram8_run0Rows.map Grid.ofRows
private theorem box11070_3_gram8_run0_eq : (box11070_3_gram7_left.bind (run row11070Orientation.signs 1 0x74a5)) = box11070_3_gram8_run0 := by decide +kernel

private theorem box11070_3_gram8_run : box11070_3_gram7_left.bind (run row11070Orientation.signs 1 0x74a5) = box11070_3_gram8_run0 :=
  box11070_3_gram8_run0_eq

private def box11070_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram8_run0 0 0 6 10 (-83566488329134) false).map Grid.toRows)
private def box11070_3_gram8_left : Option (Grid 12) := box11070_3_gram8_leftRows.map Grid.ofRows
private theorem box11070_3_gram8_left_eq : splitChild? row11070Orientation.signs box11070_3_gram8_run0 0 0 6 10 (-83566488329134) false = box11070_3_gram8_left := by decide +kernel

private def box11070_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_3_gram8_run0 0 0 6 10 (-83566488329134) true).map Grid.toRows)
private def box11070_3_gram8_right : Option (Grid 12) := box11070_3_gram8_rightRows.map Grid.ofRows
private theorem box11070_3_gram8_right_eq : splitChild? row11070Orientation.signs box11070_3_gram8_run0 0 0 6 10 (-83566488329134) true = box11070_3_gram8_right := by decide +kernel

private def box11070_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram8_left.bind (run row11070Orientation.signs 31 0xb875b5a487baa8b9b8a9b5a8a8b6b486b875a7658742b5a87685b87582548742b8a9b5a865a8b8a684a6b8968496826586a965a88694b8a984a9b4a6a964))).map Grid.toRows)
private def box11070_3_gram9_run0 : Option (Grid 12) := box11070_3_gram9_run0Rows.map Grid.ofRows
private theorem box11070_3_gram9_run0_eq : (box11070_3_gram8_left.bind (run row11070Orientation.signs 31 0xb875b5a487baa8b9b8a9b5a8a8b6b486b875a7658742b5a87685b87582548742b8a9b5a865a8b8a684a6b8968496826586a965a88694b8a984a9b4a6a964)) = box11070_3_gram9_run0 := by decide +kernel

private theorem box11070_3_gram9_run : box11070_3_gram8_left.bind (run row11070Orientation.signs 31 0xb875b5a487baa8b9b8a9b5a8a8b6b486b875a7658742b5a87685b87582548742b8a9b5a865a8b8a684a6b8968496826586a965a88694b8a984a9b4a6a964) = box11070_3_gram9_run0 :=
  box11070_3_gram9_run0_eq

def box11070_3_gram9 : Tree 12 := .close 31 0xb875b5a487baa8b9b8a9b5a8a8b6b486b875a7658742b5a87685b87582548742b8a9b5a865a8b8a684a6b8968496826586a965a88694b8a984a9b4a6a964
private theorem box11070_3_gram9_checked : box11070_3_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box11070_3_gram9_run (by decide +kernel)

private def box11070_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram8_right.bind (run row11070Orientation.signs 32 0x92b8b9a8b29882b7a8b692b6b28682a5b875b5a4a2548254874274b154bab8a986a9b5a8b875b5a4b1a4a96482548761a6b9b8a986a9b5a8b8a6b4a684a681a6b8968496a186b276b8a58265b5a4a9647654a6b986a9b9a6b4a665a4a964))).map Grid.toRows)
private def box11070_3_gram10_run0 : Option (Grid 12) := box11070_3_gram10_run0Rows.map Grid.ofRows
private theorem box11070_3_gram10_run0_eq : (box11070_3_gram8_right.bind (run row11070Orientation.signs 32 0x92b8b9a8b29882b7a8b692b6b28682a5b875b5a4a2548254874274b154bab8a986a9b5a8b875b5a4b1a4a96482548761a6b9b8a986a9b5a8b8a6b4a684a681a6b8968496a186b276b8a58265b5a4a9647654a6b986a9b9a6b4a665a4a964)) = box11070_3_gram10_run0 := by decide +kernel

private def box11070_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram10_run0.bind (run row11070Orientation.signs 15 0x92b8b9a8b29882b7a8b692b6b28682a5b875b5a4a2548254874274b154ba))).map Grid.toRows)
private def box11070_3_gram10_run32 : Option (Grid 12) := box11070_3_gram10_run32Rows.map Grid.ofRows
private theorem box11070_3_gram10_run32_eq : (box11070_3_gram10_run0.bind (run row11070Orientation.signs 15 0x92b8b9a8b29882b7a8b692b6b28682a5b875b5a4a2548254874274b154ba)) = box11070_3_gram10_run32 := by decide +kernel

private theorem box11070_3_gram10_run : box11070_3_gram8_right.bind (run row11070Orientation.signs 47 0x92b8b9a8b29882b7a8b692b6b28682a5b875b5a4a2548254874274b154bab8a986a9b5a8b875b5a4b1a4a96482548761a6b9b8a986a9b5a8b8a6b4a684a681a6b8968496a186b276b8a58265b5a4a9647654a6b986a9b9a6b4a665a4a964) = box11070_3_gram10_run32 :=
  run_from_eq row11070Orientation.signs 32 15 0x92b8b9a8b29882b7a8b692b6b28682a5b875b5a4a2548254874274b154bab8a986a9b5a8b875b5a4b1a4a96482548761a6b9b8a986a9b5a8b8a6b4a684a681a6b8968496a186b276b8a58265b5a4a9647654a6b986a9b9a6b4a665a4a964 box11070_3_gram10_run0_eq (box11070_3_gram10_run32_eq)

def box11070_3_gram10 : Tree 12 := .close 47 0x92b8b9a8b29882b7a8b692b6b28682a5b875b5a4a2548254874274b154bab8a986a9b5a8b875b5a4b1a4a96482548761a6b9b8a986a9b5a8b8a6b4a684a681a6b8968496a186b276b8a58265b5a4a9647654a6b986a9b9a6b4a665a4a964
private theorem box11070_3_gram10_checked : box11070_3_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box11070_3_gram10_run (by decide +kernel)

def box11070_3_gram8 : Tree 12 := .split 1 0x74a5 6 10 (-83566488329134) box11070_3_gram9 box11070_3_gram10
private theorem box11070_3_gram8_checked : box11070_3_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box11070_3_gram8_run box11070_3_gram8_left_eq box11070_3_gram8_right_eq box11070_3_gram9_checked box11070_3_gram10_checked

private def box11070_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram7_right.bind (run row11070Orientation.signs 32 0x94868465869465748654847343724321847087402130321084752174743271327032403143212130321074a521744372a7427432432121304310321074a5a7427421402121303210217474a5a7b5b5a4a2547452))).map Grid.toRows)
private def box11070_3_gram11_run0 : Option (Grid 12) := box11070_3_gram11_run0Rows.map Grid.ofRows
private theorem box11070_3_gram11_run0_eq : (box11070_3_gram7_right.bind (run row11070Orientation.signs 32 0x94868465869465748654847343724321847087402130321084752174743271327032403143212130321074a521744372a7427432432121304310321074a5a7427421402121303210217474a5a7b5b5a4a2547452)) = box11070_3_gram11_run0 := by decide +kernel

private def box11070_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram11_run0.bind (run row11070Orientation.signs 10 0x9486846586946574865484734372432184708740))).map Grid.toRows)
private def box11070_3_gram11_run32 : Option (Grid 12) := box11070_3_gram11_run32Rows.map Grid.ofRows
private theorem box11070_3_gram11_run32_eq : (box11070_3_gram11_run0.bind (run row11070Orientation.signs 10 0x9486846586946574865484734372432184708740)) = box11070_3_gram11_run32 := by decide +kernel

private theorem box11070_3_gram11_run : box11070_3_gram7_right.bind (run row11070Orientation.signs 42 0x94868465869465748654847343724321847087402130321084752174743271327032403143212130321074a521744372a7427432432121304310321074a5a7427421402121303210217474a5a7b5b5a4a2547452) = box11070_3_gram11_run32 :=
  run_from_eq row11070Orientation.signs 32 10 0x94868465869465748654847343724321847087402130321084752174743271327032403143212130321074a521744372a7427432432121304310321074a5a7427421402121303210217474a5a7b5b5a4a2547452 box11070_3_gram11_run0_eq (box11070_3_gram11_run32_eq)

def box11070_3_gram11 : Tree 12 := .close 42 0x94868465869465748654847343724321847087402130321084752174743271327032403143212130321074a521744372a7427432432121304310321074a5a7427421402121303210217474a5a7b5b5a4a2547452
private theorem box11070_3_gram11_checked : box11070_3_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11070_3_gram11_run (by decide +kernel)

def box11070_3_gram7 : Tree 12 := .split 1 0xb4a6 4 5 (63937605559042) box11070_3_gram8 box11070_3_gram11
private theorem box11070_3_gram7_checked : box11070_3_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_3_gram7_run box11070_3_gram7_left_eq box11070_3_gram7_right_eq box11070_3_gram8_checked box11070_3_gram11_checked

def box11070_3_gram1 : Tree 12 := .split 0 0x0 6 10 (-124132867808171) box11070_3_gram2 box11070_3_gram7
private theorem box11070_3_gram1_checked : box11070_3_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_3_gram1_run box11070_3_gram1_left_eq box11070_3_gram1_right_eq box11070_3_gram2_checked box11070_3_gram7_checked

private def box11070_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_3_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_3_gram12_run0 : Option (Grid 12) := box11070_3_gram12_run0Rows.map Grid.ofRows
private theorem box11070_3_gram12_run0_eq : (box11070_3_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_3_gram12_run0 := by decide +kernel

private theorem box11070_3_gram12_run : box11070_3_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_3_gram12_run0 :=
  box11070_3_gram12_run0_eq

def box11070_3_gram12 : Tree 12 := .close 1 0x42a5
private theorem box11070_3_gram12_checked : box11070_3_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_3_gram12_run (by decide +kernel)

def box11070_3_gram0 : Tree 12 := .split 3 0xa6b974612140 4 5 (111046945961443) box11070_3_gram1 box11070_3_gram12
private theorem box11070_3_gram0_checked : box11070_3_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_3_start = true :=
  Tree.checkToFrom_split_eq box11070_3_gram0_run box11070_3_gram0_left_eq box11070_3_gram0_right_eq box11070_3_gram1_checked box11070_3_gram12_checked

def box11070_3 : CoherenceTree 12 := .box box11070_3_gram0

theorem box11070_3_checked : box11070_3.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11070_3_gram0)
    box11070_3_start_eq box11070_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
