module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box9409_7_start : Option (Grid 12) := box9409_7_startRows.map Grid.ofRows
private theorem box9409_7_start_eq : (some (angleStart row9409Pattern row9409Cuts (206373934487043, 206743370393976))) = box9409_7_start := by decide +kernel

private def box9409_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_start.bind (run row9409Orientation.signs 9 0x40314380431040314380b072504240213270))).map Grid.toRows)
private def box9409_7_gram0_run0 : Option (Grid 12) := box9409_7_gram0_run0Rows.map Grid.ofRows
private theorem box9409_7_gram0_run0_eq : (box9409_7_start.bind (run row9409Orientation.signs 9 0x40314380431040314380b072504240213270)) = box9409_7_gram0_run0 := by decide +kernel

private theorem box9409_7_gram0_run : box9409_7_start.bind (run row9409Orientation.signs 9 0x40314380431040314380b072504240213270) = box9409_7_gram0_run0 :=
  box9409_7_gram0_run0_eq

private def box9409_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram0_run0 0 0 5 6 (113944985933378) false).map Grid.toRows)
private def box9409_7_gram0_left : Option (Grid 12) := box9409_7_gram0_leftRows.map Grid.ofRows
private theorem box9409_7_gram0_left_eq : splitChild? row9409Orientation.signs box9409_7_gram0_run0 0 0 5 6 (113944985933378) false = box9409_7_gram0_left := by decide +kernel

private def box9409_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram0_run0 0 0 5 6 (113944985933378) true).map Grid.toRows)
private def box9409_7_gram0_right : Option (Grid 12) := box9409_7_gram0_rightRows.map Grid.ofRows
private theorem box9409_7_gram0_right_eq : splitChild? row9409Orientation.signs box9409_7_gram0_run0 0 0 5 6 (113944985933378) true = box9409_7_gram0_right := by decide +kernel

private def box9409_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram0_left.bind (run row9409Orientation.signs 32 0x814332404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a265403143804310))).map Grid.toRows)
private def box9409_7_gram1_run0 : Option (Grid 12) := box9409_7_gram1_run0Rows.map Grid.ofRows
private theorem box9409_7_gram1_run0_eq : (box9409_7_gram0_left.bind (run row9409Orientation.signs 32 0x814332404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a265403143804310)) = box9409_7_gram1_run0 := by decide +kernel

private def box9409_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram1_run0.bind (run row9409Orientation.signs 5 0x81433240431040314380))).map Grid.toRows)
private def box9409_7_gram1_run32 : Option (Grid 12) := box9409_7_gram1_run32Rows.map Grid.ofRows
private theorem box9409_7_gram1_run32_eq : (box9409_7_gram1_run0.bind (run row9409Orientation.signs 5 0x81433240431040314380)) = box9409_7_gram1_run32 := by decide +kernel

private theorem box9409_7_gram1_run : box9409_7_gram0_left.bind (run row9409Orientation.signs 37 0x814332404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a265403143804310) = box9409_7_gram1_run32 :=
  run_from_eq row9409Orientation.signs 32 5 0x814332404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a265403143804310 box9409_7_gram1_run0_eq (box9409_7_gram1_run32_eq)

private def box9409_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram1_run32 0 0 6 9 (-116139792878994) false).map Grid.toRows)
private def box9409_7_gram1_left : Option (Grid 12) := box9409_7_gram1_leftRows.map Grid.ofRows
private theorem box9409_7_gram1_left_eq : splitChild? row9409Orientation.signs box9409_7_gram1_run32 0 0 6 9 (-116139792878994) false = box9409_7_gram1_left := by decide +kernel

private def box9409_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram1_run32 0 0 6 9 (-116139792878994) true).map Grid.toRows)
private def box9409_7_gram1_right : Option (Grid 12) := box9409_7_gram1_rightRows.map Grid.ofRows
private theorem box9409_7_gram1_right_eq : splitChild? row9409Orientation.signs box9409_7_gram1_run32 0 0 6 9 (-116139792878994) true = box9409_7_gram1_right := by decide +kernel

private def box9409_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram1_left.bind (run row9409Orientation.signs 4 0x82a686a982412130))).map Grid.toRows)
private def box9409_7_gram2_run0 : Option (Grid 12) := box9409_7_gram2_run0Rows.map Grid.ofRows
private theorem box9409_7_gram2_run0_eq : (box9409_7_gram1_left.bind (run row9409Orientation.signs 4 0x82a686a982412130)) = box9409_7_gram2_run0 := by decide +kernel

private theorem box9409_7_gram2_run : box9409_7_gram1_left.bind (run row9409Orientation.signs 4 0x82a686a982412130) = box9409_7_gram2_run0 :=
  box9409_7_gram2_run0_eq

private def box9409_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram2_run0 0 0 5 6 (67545793703079) false).map Grid.toRows)
private def box9409_7_gram2_left : Option (Grid 12) := box9409_7_gram2_leftRows.map Grid.ofRows
private theorem box9409_7_gram2_left_eq : splitChild? row9409Orientation.signs box9409_7_gram2_run0 0 0 5 6 (67545793703079) false = box9409_7_gram2_left := by decide +kernel

private def box9409_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram2_run0 0 0 5 6 (67545793703079) true).map Grid.toRows)
private def box9409_7_gram2_right : Option (Grid 12) := box9409_7_gram2_rightRows.map Grid.ofRows
private theorem box9409_7_gram2_right_eq : splitChild? row9409Orientation.signs box9409_7_gram2_run0 0 0 5 6 (67545793703079) true = box9409_7_gram2_right := by decide +kernel

private def box9409_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram2_left.bind (run row9409Orientation.signs 12 0x408280428231213032102184817282a9a265926565a2a265))).map Grid.toRows)
private def box9409_7_gram3_run0 : Option (Grid 12) := box9409_7_gram3_run0Rows.map Grid.ofRows
private theorem box9409_7_gram3_run0_eq : (box9409_7_gram2_left.bind (run row9409Orientation.signs 12 0x408280428231213032102184817282a9a265926565a2a265)) = box9409_7_gram3_run0 := by decide +kernel

private theorem box9409_7_gram3_run : box9409_7_gram2_left.bind (run row9409Orientation.signs 12 0x408280428231213032102184817282a9a265926565a2a265) = box9409_7_gram3_run0 :=
  box9409_7_gram3_run0_eq

def box9409_7_gram3 : Tree 12 := .close 12 0x408280428231213032102184817282a9a265926565a2a265
private theorem box9409_7_gram3_checked : box9409_7_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_7_gram3_run (by decide +kernel)

private def box9409_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram2_right.bind (run row9409Orientation.signs 32 0x40834382408280428231403143212130321021848172824121303210218487928172824121303210218481728241218487928172824121848792817282a9a2659265))).map Grid.toRows)
private def box9409_7_gram4_run0 : Option (Grid 12) := box9409_7_gram4_run0Rows.map Grid.ofRows
private theorem box9409_7_gram4_run0_eq : (box9409_7_gram2_right.bind (run row9409Orientation.signs 32 0x40834382408280428231403143212130321021848172824121303210218487928172824121303210218481728241218487928172824121848792817282a9a2659265)) = box9409_7_gram4_run0 := by decide +kernel

private def box9409_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram4_run0.bind (run row9409Orientation.signs 1 0x4083))).map Grid.toRows)
private def box9409_7_gram4_run32 : Option (Grid 12) := box9409_7_gram4_run32Rows.map Grid.ofRows
private theorem box9409_7_gram4_run32_eq : (box9409_7_gram4_run0.bind (run row9409Orientation.signs 1 0x4083)) = box9409_7_gram4_run32 := by decide +kernel

private theorem box9409_7_gram4_run : box9409_7_gram2_right.bind (run row9409Orientation.signs 33 0x40834382408280428231403143212130321021848172824121303210218487928172824121303210218481728241218487928172824121848792817282a9a2659265) = box9409_7_gram4_run32 :=
  run_from_eq row9409Orientation.signs 32 1 0x40834382408280428231403143212130321021848172824121303210218487928172824121303210218481728241218487928172824121848792817282a9a2659265 box9409_7_gram4_run0_eq (box9409_7_gram4_run32_eq)

def box9409_7_gram4 : Tree 12 := .close 33 0x40834382408280428231403143212130321021848172824121303210218487928172824121303210218481728241218487928172824121848792817282a9a2659265
private theorem box9409_7_gram4_checked : box9409_7_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box9409_7_gram4_run (by decide +kernel)

def box9409_7_gram2 : Tree 12 := .split 4 0x82a686a982412130 5 6 (67545793703079) box9409_7_gram3 box9409_7_gram4
private theorem box9409_7_gram2_checked : box9409_7_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_7_gram2_run box9409_7_gram2_left_eq box9409_7_gram2_right_eq box9409_7_gram3_checked box9409_7_gram4_checked

private def box9409_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram1_right.bind (run row9409Orientation.signs 5 0x608482a6869482412130))).map Grid.toRows)
private def box9409_7_gram5_run0 : Option (Grid 12) := box9409_7_gram5_run0Rows.map Grid.ofRows
private theorem box9409_7_gram5_run0_eq : (box9409_7_gram1_right.bind (run row9409Orientation.signs 5 0x608482a6869482412130)) = box9409_7_gram5_run0 := by decide +kernel

private theorem box9409_7_gram5_run : box9409_7_gram1_right.bind (run row9409Orientation.signs 5 0x608482a6869482412130) = box9409_7_gram5_run0 :=
  box9409_7_gram5_run0_eq

private def box9409_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram5_run0 0 0 5 6 (67545793703079) false).map Grid.toRows)
private def box9409_7_gram5_left : Option (Grid 12) := box9409_7_gram5_leftRows.map Grid.ofRows
private theorem box9409_7_gram5_left_eq : splitChild? row9409Orientation.signs box9409_7_gram5_run0 0 0 5 6 (67545793703079) false = box9409_7_gram5_left := by decide +kernel

private def box9409_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram5_run0 0 0 5 6 (67545793703079) true).map Grid.toRows)
private def box9409_7_gram5_right : Option (Grid 12) := box9409_7_gram5_rightRows.map Grid.ofRows
private theorem box9409_7_gram5_right_eq : splitChild? row9409Orientation.signs box9409_7_gram5_run0 0 0 5 6 (67545793703079) true = box9409_7_gram5_right := by decide +kernel

private def box9409_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram5_left.bind (run row9409Orientation.signs 5 0xa26565a2a26565a2a265))).map Grid.toRows)
private def box9409_7_gram6_run0 : Option (Grid 12) := box9409_7_gram6_run0Rows.map Grid.ofRows
private theorem box9409_7_gram6_run0_eq : (box9409_7_gram5_left.bind (run row9409Orientation.signs 5 0xa26565a2a26565a2a265)) = box9409_7_gram6_run0 := by decide +kernel

private theorem box9409_7_gram6_run : box9409_7_gram5_left.bind (run row9409Orientation.signs 5 0xa26565a2a26565a2a265) = box9409_7_gram6_run0 :=
  box9409_7_gram6_run0_eq

private def box9409_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram6_run0 0 0 6 9 (-70838004121503) false).map Grid.toRows)
private def box9409_7_gram6_left : Option (Grid 12) := box9409_7_gram6_leftRows.map Grid.ofRows
private theorem box9409_7_gram6_left_eq : splitChild? row9409Orientation.signs box9409_7_gram6_run0 0 0 6 9 (-70838004121503) false = box9409_7_gram6_left := by decide +kernel

private def box9409_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram6_run0 0 0 6 9 (-70838004121503) true).map Grid.toRows)
private def box9409_7_gram6_right : Option (Grid 12) := box9409_7_gram6_rightRows.map Grid.ofRows
private theorem box9409_7_gram6_right_eq : splitChild? row9409Orientation.signs box9409_7_gram6_run0 0 0 6 9 (-70838004121503) true = box9409_7_gram6_right := by decide +kernel

private def box9409_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram6_left.bind (run row9409Orientation.signs 13 0x408280428231213032102184817282a992a6a965a265926565a2))).map Grid.toRows)
private def box9409_7_gram7_run0 : Option (Grid 12) := box9409_7_gram7_run0Rows.map Grid.ofRows
private theorem box9409_7_gram7_run0_eq : (box9409_7_gram6_left.bind (run row9409Orientation.signs 13 0x408280428231213032102184817282a992a6a965a265926565a2)) = box9409_7_gram7_run0 := by decide +kernel

private theorem box9409_7_gram7_run : box9409_7_gram6_left.bind (run row9409Orientation.signs 13 0x408280428231213032102184817282a992a6a965a265926565a2) = box9409_7_gram7_run0 :=
  box9409_7_gram7_run0_eq

def box9409_7_gram7 : Tree 12 := .close 13 0x408280428231213032102184817282a992a6a965a265926565a2
private theorem box9409_7_gram7_checked : box9409_7_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box9409_7_gram7_run (by decide +kernel)

private def box9409_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram6_right.bind (run row9409Orientation.signs 4 0x86a9a965869465a2))).map Grid.toRows)
private def box9409_7_gram8_run0 : Option (Grid 12) := box9409_7_gram8_run0Rows.map Grid.ofRows
private theorem box9409_7_gram8_run0_eq : (box9409_7_gram6_right.bind (run row9409Orientation.signs 4 0x86a9a965869465a2)) = box9409_7_gram8_run0 := by decide +kernel

private theorem box9409_7_gram8_run : box9409_7_gram6_right.bind (run row9409Orientation.signs 4 0x86a9a965869465a2) = box9409_7_gram8_run0 :=
  box9409_7_gram8_run0_eq

def box9409_7_gram8 : Tree 12 := .close 4 0x86a9a965869465a2
private theorem box9409_7_gram8_checked : box9409_7_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box9409_7_gram8_run (by decide +kernel)

def box9409_7_gram6 : Tree 12 := .split 5 0xa26565a2a26565a2a265 6 9 (-70838004121503) box9409_7_gram7 box9409_7_gram8
private theorem box9409_7_gram6_checked : box9409_7_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box9409_7_gram6_run box9409_7_gram6_left_eq box9409_7_gram6_right_eq box9409_7_gram7_checked box9409_7_gram8_checked

private def box9409_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram5_right.bind (run row9409Orientation.signs 1 0xa062))).map Grid.toRows)
private def box9409_7_gram9_run0 : Option (Grid 12) := box9409_7_gram9_run0Rows.map Grid.ofRows
private theorem box9409_7_gram9_run0_eq : (box9409_7_gram5_right.bind (run row9409Orientation.signs 1 0xa062)) = box9409_7_gram9_run0 := by decide +kernel

private theorem box9409_7_gram9_run : box9409_7_gram5_right.bind (run row9409Orientation.signs 1 0xa062) = box9409_7_gram9_run0 :=
  box9409_7_gram9_run0_eq

private def box9409_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram9_run0 0 0 6 9 (-70838004121503) false).map Grid.toRows)
private def box9409_7_gram9_left : Option (Grid 12) := box9409_7_gram9_leftRows.map Grid.ofRows
private theorem box9409_7_gram9_left_eq : splitChild? row9409Orientation.signs box9409_7_gram9_run0 0 0 6 9 (-70838004121503) false = box9409_7_gram9_left := by decide +kernel

private def box9409_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram9_run0 0 0 6 9 (-70838004121503) true).map Grid.toRows)
private def box9409_7_gram9_right : Option (Grid 12) := box9409_7_gram9_rightRows.map Grid.ofRows
private theorem box9409_7_gram9_right_eq : splitChild? row9409Orientation.signs box9409_7_gram9_run0 0 0 6 9 (-70838004121503) true = box9409_7_gram9_right := by decide +kernel

private theorem box9409_7_gram10_run : box9409_7_gram9_left.bind (run row9409Orientation.signs 0 0x0) = box9409_7_gram9_left :=
  run_from_zero row9409Orientation.signs 0 box9409_7_gram9_left

private def box9409_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram9_left 0 0 5 6 (90745389818228) false).map Grid.toRows)
private def box9409_7_gram10_left : Option (Grid 12) := box9409_7_gram10_leftRows.map Grid.ofRows
private theorem box9409_7_gram10_left_eq : splitChild? row9409Orientation.signs box9409_7_gram9_left 0 0 5 6 (90745389818228) false = box9409_7_gram10_left := by decide +kernel

private def box9409_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram9_left 0 0 5 6 (90745389818228) true).map Grid.toRows)
private def box9409_7_gram10_right : Option (Grid 12) := box9409_7_gram10_rightRows.map Grid.ofRows
private theorem box9409_7_gram10_right_eq : splitChild? row9409Orientation.signs box9409_7_gram9_left 0 0 5 6 (90745389818228) true = box9409_7_gram10_right := by decide +kernel

private def box9409_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram10_left.bind (run row9409Orientation.signs 2 0xa062a265))).map Grid.toRows)
private def box9409_7_gram11_run0 : Option (Grid 12) := box9409_7_gram11_run0Rows.map Grid.ofRows
private theorem box9409_7_gram11_run0_eq : (box9409_7_gram10_left.bind (run row9409Orientation.signs 2 0xa062a265)) = box9409_7_gram11_run0 := by decide +kernel

private theorem box9409_7_gram11_run : box9409_7_gram10_left.bind (run row9409Orientation.signs 2 0xa062a265) = box9409_7_gram11_run0 :=
  box9409_7_gram11_run0_eq

private def box9409_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram11_run0 0 0 6 9 (-93488898500249) false).map Grid.toRows)
private def box9409_7_gram11_left : Option (Grid 12) := box9409_7_gram11_leftRows.map Grid.ofRows
private theorem box9409_7_gram11_left_eq : splitChild? row9409Orientation.signs box9409_7_gram11_run0 0 0 6 9 (-93488898500249) false = box9409_7_gram11_left := by decide +kernel

private def box9409_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram11_run0 0 0 6 9 (-93488898500249) true).map Grid.toRows)
private def box9409_7_gram11_right : Option (Grid 12) := box9409_7_gram11_rightRows.map Grid.ofRows
private theorem box9409_7_gram11_right_eq : splitChild? row9409Orientation.signs box9409_7_gram11_run0 0 0 6 9 (-93488898500249) true = box9409_7_gram11_right := by decide +kernel

private def box9409_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram11_left.bind (run row9409Orientation.signs 22 0x4210218481434382408280428231321021848172874282412130321021748172874274b982a9b49697659265))).map Grid.toRows)
private def box9409_7_gram12_run0 : Option (Grid 12) := box9409_7_gram12_run0Rows.map Grid.ofRows
private theorem box9409_7_gram12_run0_eq : (box9409_7_gram11_left.bind (run row9409Orientation.signs 22 0x4210218481434382408280428231321021848172874282412130321021748172874274b982a9b49697659265)) = box9409_7_gram12_run0 := by decide +kernel

private theorem box9409_7_gram12_run : box9409_7_gram11_left.bind (run row9409Orientation.signs 22 0x4210218481434382408280428231321021848172874282412130321021748172874274b982a9b49697659265) = box9409_7_gram12_run0 :=
  box9409_7_gram12_run0_eq

def box9409_7_gram12 : Tree 12 := .close 22 0x4210218481434382408280428231321021848172874282412130321021748172874274b982a9b49697659265
private theorem box9409_7_gram12_checked : box9409_7_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box9409_7_gram12_run (by decide +kernel)

private def box9409_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram11_right.bind (run row9409Orientation.signs 6 0x8430431040a8a496a4b9b496))).map Grid.toRows)
private def box9409_7_gram13_run0 : Option (Grid 12) := box9409_7_gram13_run0Rows.map Grid.ofRows
private theorem box9409_7_gram13_run0_eq : (box9409_7_gram11_right.bind (run row9409Orientation.signs 6 0x8430431040a8a496a4b9b496)) = box9409_7_gram13_run0 := by decide +kernel

private theorem box9409_7_gram13_run : box9409_7_gram11_right.bind (run row9409Orientation.signs 6 0x8430431040a8a496a4b9b496) = box9409_7_gram13_run0 :=
  box9409_7_gram13_run0_eq

def box9409_7_gram13 : Tree 12 := .close 6 0x8430431040a8a496a4b9b496
private theorem box9409_7_gram13_checked : box9409_7_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box9409_7_gram13_run (by decide +kernel)

def box9409_7_gram11 : Tree 12 := .split 2 0xa062a265 6 9 (-93488898500249) box9409_7_gram12 box9409_7_gram13
private theorem box9409_7_gram11_checked : box9409_7_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box9409_7_gram11_run box9409_7_gram11_left_eq box9409_7_gram11_right_eq box9409_7_gram12_checked box9409_7_gram13_checked

private def box9409_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram10_right.bind (run row9409Orientation.signs 18 0x4280824082303210218481434382824140312130321021844382817282a982a6a2659265))).map Grid.toRows)
private def box9409_7_gram14_run0 : Option (Grid 12) := box9409_7_gram14_run0Rows.map Grid.ofRows
private theorem box9409_7_gram14_run0_eq : (box9409_7_gram10_right.bind (run row9409Orientation.signs 18 0x4280824082303210218481434382824140312130321021844382817282a982a6a2659265)) = box9409_7_gram14_run0 := by decide +kernel

private theorem box9409_7_gram14_run : box9409_7_gram10_right.bind (run row9409Orientation.signs 18 0x4280824082303210218481434382824140312130321021844382817282a982a6a2659265) = box9409_7_gram14_run0 :=
  box9409_7_gram14_run0_eq

def box9409_7_gram14 : Tree 12 := .close 18 0x4280824082303210218481434382824140312130321021844382817282a982a6a2659265
private theorem box9409_7_gram14_checked : box9409_7_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box9409_7_gram14_run (by decide +kernel)

def box9409_7_gram10 : Tree 12 := .split 0 0x0 5 6 (90745389818228) box9409_7_gram11 box9409_7_gram14
private theorem box9409_7_gram10_checked : box9409_7_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box9409_7_gram10_run box9409_7_gram10_left_eq box9409_7_gram10_right_eq box9409_7_gram11_checked box9409_7_gram14_checked

private def box9409_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram9_right.bind (run row9409Orientation.signs 13 0x40a8a098a096a986a4869684908460849864904186a986949164))).map Grid.toRows)
private def box9409_7_gram15_run0 : Option (Grid 12) := box9409_7_gram15_run0Rows.map Grid.ofRows
private theorem box9409_7_gram15_run0_eq : (box9409_7_gram9_right.bind (run row9409Orientation.signs 13 0x40a8a098a096a986a4869684908460849864904186a986949164)) = box9409_7_gram15_run0 := by decide +kernel

private theorem box9409_7_gram15_run : box9409_7_gram9_right.bind (run row9409Orientation.signs 13 0x40a8a098a096a986a4869684908460849864904186a986949164) = box9409_7_gram15_run0 :=
  box9409_7_gram15_run0_eq

def box9409_7_gram15 : Tree 12 := .close 13 0x40a8a098a096a986a4869684908460849864904186a986949164
private theorem box9409_7_gram15_checked : box9409_7_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box9409_7_gram15_run (by decide +kernel)

def box9409_7_gram9 : Tree 12 := .split 1 0xa062 6 9 (-70838004121503) box9409_7_gram10 box9409_7_gram15
private theorem box9409_7_gram9_checked : box9409_7_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box9409_7_gram9_run box9409_7_gram9_left_eq box9409_7_gram9_right_eq box9409_7_gram10_checked box9409_7_gram15_checked

def box9409_7_gram5 : Tree 12 := .split 5 0x608482a6869482412130 5 6 (67545793703079) box9409_7_gram6 box9409_7_gram9
private theorem box9409_7_gram5_checked : box9409_7_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box9409_7_gram5_run box9409_7_gram5_left_eq box9409_7_gram5_right_eq box9409_7_gram6_checked box9409_7_gram9_checked

def box9409_7_gram1 : Tree 12 := .split 37 0x814332404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a265403143804310 6 9 (-116139792878994) box9409_7_gram2 box9409_7_gram5
private theorem box9409_7_gram1_checked : box9409_7_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_7_gram1_run box9409_7_gram1_left_eq box9409_7_gram1_right_eq box9409_7_gram2_checked box9409_7_gram5_checked

private def box9409_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram0_right.bind (run row9409Orientation.signs 18 0x3240431074b9a2b6b2769765403143804310403143804310b46596527652605240314310))).map Grid.toRows)
private def box9409_7_gram16_run0 : Option (Grid 12) := box9409_7_gram16_run0Rows.map Grid.ofRows
private theorem box9409_7_gram16_run0_eq : (box9409_7_gram0_right.bind (run row9409Orientation.signs 18 0x3240431074b9a2b6b2769765403143804310403143804310b46596527652605240314310)) = box9409_7_gram16_run0 := by decide +kernel

private theorem box9409_7_gram16_run : box9409_7_gram0_right.bind (run row9409Orientation.signs 18 0x3240431074b9a2b6b2769765403143804310403143804310b46596527652605240314310) = box9409_7_gram16_run0 :=
  box9409_7_gram16_run0_eq

private def box9409_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram16_run0 0 0 6 9 (-83625027065459) false).map Grid.toRows)
private def box9409_7_gram16_left : Option (Grid 12) := box9409_7_gram16_leftRows.map Grid.ofRows
private theorem box9409_7_gram16_left_eq : splitChild? row9409Orientation.signs box9409_7_gram16_run0 0 0 6 9 (-83625027065459) false = box9409_7_gram16_left := by decide +kernel

private def box9409_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_7_gram16_run0 0 0 6 9 (-83625027065459) true).map Grid.toRows)
private def box9409_7_gram16_right : Option (Grid 12) := box9409_7_gram16_rightRows.map Grid.ofRows
private theorem box9409_7_gram16_right_eq : splitChild? row9409Orientation.signs box9409_7_gram16_run0 0 0 6 9 (-83625027065459) true = box9409_7_gram16_right := by decide +kernel

private def box9409_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram16_left.bind (run row9409Orientation.signs 22 0x81328241328082402130321082a982a6217676959675a265926565748654765474b954767695976581432130))).map Grid.toRows)
private def box9409_7_gram17_run0 : Option (Grid 12) := box9409_7_gram17_run0Rows.map Grid.ofRows
private theorem box9409_7_gram17_run0_eq : (box9409_7_gram16_left.bind (run row9409Orientation.signs 22 0x81328241328082402130321082a982a6217676959675a265926565748654765474b954767695976581432130)) = box9409_7_gram17_run0 := by decide +kernel

private theorem box9409_7_gram17_run : box9409_7_gram16_left.bind (run row9409Orientation.signs 22 0x81328241328082402130321082a982a6217676959675a265926565748654765474b954767695976581432130) = box9409_7_gram17_run0 :=
  box9409_7_gram17_run0_eq

def box9409_7_gram17 : Tree 12 := .close 22 0x81328241328082402130321082a982a6217676959675a265926565748654765474b954767695976581432130
private theorem box9409_7_gram17_checked : box9409_7_gram17.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box9409_7_gram17_run (by decide +kernel)

private def box9409_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_7_gram16_right.bind (run row9409Orientation.signs 28 0x8062605282312130321021b850b8b598b09885a682a681969086a265b194968465846084b86498648241904186a9b4968196869491642130))).map Grid.toRows)
private def box9409_7_gram18_run0 : Option (Grid 12) := box9409_7_gram18_run0Rows.map Grid.ofRows
private theorem box9409_7_gram18_run0_eq : (box9409_7_gram16_right.bind (run row9409Orientation.signs 28 0x8062605282312130321021b850b8b598b09885a682a681969086a265b194968465846084b86498648241904186a9b4968196869491642130)) = box9409_7_gram18_run0 := by decide +kernel

private theorem box9409_7_gram18_run : box9409_7_gram16_right.bind (run row9409Orientation.signs 28 0x8062605282312130321021b850b8b598b09885a682a681969086a265b194968465846084b86498648241904186a9b4968196869491642130) = box9409_7_gram18_run0 :=
  box9409_7_gram18_run0_eq

def box9409_7_gram18 : Tree 12 := .close 28 0x8062605282312130321021b850b8b598b09885a682a681969086a265b194968465846084b86498648241904186a9b4968196869491642130
private theorem box9409_7_gram18_checked : box9409_7_gram18.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box9409_7_gram18_run (by decide +kernel)

def box9409_7_gram16 : Tree 12 := .split 18 0x3240431074b9a2b6b2769765403143804310403143804310b46596527652605240314310 6 9 (-83625027065459) box9409_7_gram17 box9409_7_gram18
private theorem box9409_7_gram16_checked : box9409_7_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_7_gram16_run box9409_7_gram16_left_eq box9409_7_gram16_right_eq box9409_7_gram17_checked box9409_7_gram18_checked

def box9409_7_gram0 : Tree 12 := .split 9 0x40314380431040314380b072504240213270 5 6 (113944985933378) box9409_7_gram1 box9409_7_gram16
private theorem box9409_7_gram0_checked : box9409_7_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_7_start = true :=
  Tree.checkToFrom_split_eq box9409_7_gram0_run box9409_7_gram0_left_eq box9409_7_gram0_right_eq box9409_7_gram1_checked box9409_7_gram16_checked

def box9409_7 : CoherenceTree 12 := .box box9409_7_gram0

theorem box9409_7_checked : box9409_7.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box9409_7_gram0)
    box9409_7_start_eq box9409_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
