module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box9409_5_start : Option (Grid 12) := box9409_5_startRows.map Grid.ofRows
private theorem box9409_5_start_eq : (some (angleStart row9409Pattern row9409Cuts (205635062673177, 206004498580110))) = box9409_5_start := by decide +kernel

private def box9409_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_start.bind (run row9409Orientation.signs 1 0x3270))).map Grid.toRows)
private def box9409_5_gram0_run0 : Option (Grid 12) := box9409_5_gram0_run0Rows.map Grid.ofRows
private theorem box9409_5_gram0_run0_eq : (box9409_5_start.bind (run row9409Orientation.signs 1 0x3270)) = box9409_5_gram0_run0 := by decide +kernel

private theorem box9409_5_gram0_run : box9409_5_start.bind (run row9409Orientation.signs 1 0x3270) = box9409_5_gram0_run0 :=
  box9409_5_gram0_run0_eq

private def box9409_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram0_run0 0 0 5 6 (112494026408898) false).map Grid.toRows)
private def box9409_5_gram0_left : Option (Grid 12) := box9409_5_gram0_leftRows.map Grid.ofRows
private theorem box9409_5_gram0_left_eq : splitChild? row9409Orientation.signs box9409_5_gram0_run0 0 0 5 6 (112494026408898) false = box9409_5_gram0_left := by decide +kernel

private def box9409_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram0_run0 0 0 5 6 (112494026408898) true).map Grid.toRows)
private def box9409_5_gram0_right : Option (Grid 12) := box9409_5_gram0_rightRows.map Grid.ofRows
private theorem box9409_5_gram0_right_eq : splitChild? row9409Orientation.signs box9409_5_gram0_run0 0 0 5 6 (112494026408898) true = box9409_5_gram0_right := by decide +kernel

private def box9409_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram0_left.bind (run row9409Orientation.signs 32 0x8143403132404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380))).map Grid.toRows)
private def box9409_5_gram1_run0 : Option (Grid 12) := box9409_5_gram1_run0Rows.map Grid.ofRows
private theorem box9409_5_gram1_run0_eq : (box9409_5_gram0_left.bind (run row9409Orientation.signs 32 0x8143403132404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380)) = box9409_5_gram1_run0 := by decide +kernel

private def box9409_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram1_run0.bind (run row9409Orientation.signs 5 0x81434031324043104031))).map Grid.toRows)
private def box9409_5_gram1_run32 : Option (Grid 12) := box9409_5_gram1_run32Rows.map Grid.ofRows
private theorem box9409_5_gram1_run32_eq : (box9409_5_gram1_run0.bind (run row9409Orientation.signs 5 0x81434031324043104031)) = box9409_5_gram1_run32 := by decide +kernel

private theorem box9409_5_gram1_run : box9409_5_gram0_left.bind (run row9409Orientation.signs 37 0x8143403132404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380) = box9409_5_gram1_run32 :=
  run_from_eq row9409Orientation.signs 32 5 0x8143403132404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380 box9409_5_gram1_run0_eq (box9409_5_gram1_run32_eq)

private def box9409_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram1_run32 0 0 6 9 (-114756288986715) false).map Grid.toRows)
private def box9409_5_gram1_left : Option (Grid 12) := box9409_5_gram1_leftRows.map Grid.ofRows
private theorem box9409_5_gram1_left_eq : splitChild? row9409Orientation.signs box9409_5_gram1_run32 0 0 6 9 (-114756288986715) false = box9409_5_gram1_left := by decide +kernel

private def box9409_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram1_run32 0 0 6 9 (-114756288986715) true).map Grid.toRows)
private def box9409_5_gram1_right : Option (Grid 12) := box9409_5_gram1_rightRows.map Grid.ofRows
private theorem box9409_5_gram1_right_eq : splitChild? row9409Orientation.signs box9409_5_gram1_run32 0 0 6 9 (-114756288986715) true = box9409_5_gram1_right := by decide +kernel

private def box9409_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram1_left.bind (run row9409Orientation.signs 4 0x824182a686a92130))).map Grid.toRows)
private def box9409_5_gram2_run0 : Option (Grid 12) := box9409_5_gram2_run0Rows.map Grid.ofRows
private theorem box9409_5_gram2_run0_eq : (box9409_5_gram1_left.bind (run row9409Orientation.signs 4 0x824182a686a92130)) = box9409_5_gram2_run0 := by decide +kernel

private theorem box9409_5_gram2_run : box9409_5_gram1_left.bind (run row9409Orientation.signs 4 0x824182a686a92130) = box9409_5_gram2_run0 :=
  box9409_5_gram2_run0_eq

private def box9409_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram2_run0 0 0 5 6 (65738790323292) false).map Grid.toRows)
private def box9409_5_gram2_left : Option (Grid 12) := box9409_5_gram2_leftRows.map Grid.ofRows
private theorem box9409_5_gram2_left_eq : splitChild? row9409Orientation.signs box9409_5_gram2_run0 0 0 5 6 (65738790323292) false = box9409_5_gram2_left := by decide +kernel

private def box9409_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram2_run0 0 0 5 6 (65738790323292) true).map Grid.toRows)
private def box9409_5_gram2_right : Option (Grid 12) := box9409_5_gram2_rightRows.map Grid.ofRows
private theorem box9409_5_gram2_right_eq : splitChild? row9409Orientation.signs box9409_5_gram2_run0 0 0 5 6 (65738790323292) true = box9409_5_gram2_right := by decide +kernel

private def box9409_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram2_left.bind (run row9409Orientation.signs 12 0x428082408230321082a99265218465a2817282a9a2659265))).map Grid.toRows)
private def box9409_5_gram3_run0 : Option (Grid 12) := box9409_5_gram3_run0Rows.map Grid.ofRows
private theorem box9409_5_gram3_run0_eq : (box9409_5_gram2_left.bind (run row9409Orientation.signs 12 0x428082408230321082a99265218465a2817282a9a2659265)) = box9409_5_gram3_run0 := by decide +kernel

private theorem box9409_5_gram3_run : box9409_5_gram2_left.bind (run row9409Orientation.signs 12 0x428082408230321082a99265218465a2817282a9a2659265) = box9409_5_gram3_run0 :=
  box9409_5_gram3_run0_eq

def box9409_5_gram3 : Tree 12 := .close 12 0x428082408230321082a99265218465a2817282a9a2659265
private theorem box9409_5_gram3_checked : box9409_5_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_5_gram3_run (by decide +kernel)

private theorem box9409_5_gram4_run : box9409_5_gram2_right.bind (run row9409Orientation.signs 0 0x0) = box9409_5_gram2_right :=
  run_from_zero row9409Orientation.signs 0 box9409_5_gram2_right

private def box9409_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram2_right 0 0 6 9 (-160380393783413) false).map Grid.toRows)
private def box9409_5_gram4_left : Option (Grid 12) := box9409_5_gram4_leftRows.map Grid.ofRows
private theorem box9409_5_gram4_left_eq : splitChild? row9409Orientation.signs box9409_5_gram2_right 0 0 6 9 (-160380393783413) false = box9409_5_gram4_left := by decide +kernel

private def box9409_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram2_right 0 0 6 9 (-160380393783413) true).map Grid.toRows)
private def box9409_5_gram4_right : Option (Grid 12) := box9409_5_gram4_rightRows.map Grid.ofRows
private theorem box9409_5_gram4_right_eq : splitChild? row9409Orientation.signs box9409_5_gram2_right 0 0 6 9 (-160380393783413) true = box9409_5_gram4_right := by decide +kernel

private def box9409_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram4_left.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_5_gram5_run0 : Option (Grid 12) := box9409_5_gram5_run0Rows.map Grid.ofRows
private theorem box9409_5_gram5_run0_eq : (box9409_5_gram4_left.bind (run row9409Orientation.signs 1 0x9065)) = box9409_5_gram5_run0 := by decide +kernel

private theorem box9409_5_gram5_run : box9409_5_gram4_left.bind (run row9409Orientation.signs 1 0x9065) = box9409_5_gram5_run0 :=
  box9409_5_gram5_run0_eq

def box9409_5_gram5 : Tree 12 := .close 1 0x9065
private theorem box9409_5_gram5_checked : box9409_5_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_5_gram5_run (by decide +kernel)

private theorem box9409_5_gram6_run : box9409_5_gram4_right.bind (run row9409Orientation.signs 0 0x0) = box9409_5_gram4_right :=
  run_from_zero row9409Orientation.signs 0 box9409_5_gram4_right

private def box9409_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram4_right 0 0 5 6 (89116408366095) false).map Grid.toRows)
private def box9409_5_gram6_left : Option (Grid 12) := box9409_5_gram6_leftRows.map Grid.ofRows
private theorem box9409_5_gram6_left_eq : splitChild? row9409Orientation.signs box9409_5_gram4_right 0 0 5 6 (89116408366095) false = box9409_5_gram6_left := by decide +kernel

private def box9409_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram4_right 0 0 5 6 (89116408366095) true).map Grid.toRows)
private def box9409_5_gram6_right : Option (Grid 12) := box9409_5_gram6_rightRows.map Grid.ofRows
private theorem box9409_5_gram6_right_eq : splitChild? row9409Orientation.signs box9409_5_gram4_right 0 0 5 6 (89116408366095) true = box9409_5_gram6_right := by decide +kernel

private def box9409_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram6_left.bind (run row9409Orientation.signs 8 0x42808240823032102184817282a99265))).map Grid.toRows)
private def box9409_5_gram7_run0 : Option (Grid 12) := box9409_5_gram7_run0Rows.map Grid.ofRows
private theorem box9409_5_gram7_run0_eq : (box9409_5_gram6_left.bind (run row9409Orientation.signs 8 0x42808240823032102184817282a99265)) = box9409_5_gram7_run0 := by decide +kernel

private theorem box9409_5_gram7_run : box9409_5_gram6_left.bind (run row9409Orientation.signs 8 0x42808240823032102184817282a99265) = box9409_5_gram7_run0 :=
  box9409_5_gram7_run0_eq

def box9409_5_gram7 : Tree 12 := .close 8 0x42808240823032102184817282a99265
private theorem box9409_5_gram7_checked : box9409_5_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box9409_5_gram7_run (by decide +kernel)

private def box9409_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram6_right.bind (run row9409Orientation.signs 9 0x823132808240321082a921767695a2659265))).map Grid.toRows)
private def box9409_5_gram8_run0 : Option (Grid 12) := box9409_5_gram8_run0Rows.map Grid.ofRows
private theorem box9409_5_gram8_run0_eq : (box9409_5_gram6_right.bind (run row9409Orientation.signs 9 0x823132808240321082a921767695a2659265)) = box9409_5_gram8_run0 := by decide +kernel

private theorem box9409_5_gram8_run : box9409_5_gram6_right.bind (run row9409Orientation.signs 9 0x823132808240321082a921767695a2659265) = box9409_5_gram8_run0 :=
  box9409_5_gram8_run0_eq

def box9409_5_gram8 : Tree 12 := .close 9 0x823132808240321082a921767695a2659265
private theorem box9409_5_gram8_checked : box9409_5_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box9409_5_gram8_run (by decide +kernel)

def box9409_5_gram6 : Tree 12 := .split 0 0x0 5 6 (89116408366095) box9409_5_gram7 box9409_5_gram8
private theorem box9409_5_gram6_checked : box9409_5_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box9409_5_gram6_run box9409_5_gram6_left_eq box9409_5_gram6_right_eq box9409_5_gram7_checked box9409_5_gram8_checked

def box9409_5_gram4 : Tree 12 := .split 0 0x0 6 9 (-160380393783413) box9409_5_gram5 box9409_5_gram6
private theorem box9409_5_gram4_checked : box9409_5_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_5_gram4_run box9409_5_gram4_left_eq box9409_5_gram4_right_eq box9409_5_gram5_checked box9409_5_gram6_checked

def box9409_5_gram2 : Tree 12 := .split 4 0x824182a686a92130 5 6 (65738790323292) box9409_5_gram3 box9409_5_gram4
private theorem box9409_5_gram2_checked : box9409_5_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_5_gram2_run box9409_5_gram2_left_eq box9409_5_gram2_right_eq box9409_5_gram3_checked box9409_5_gram4_checked

private def box9409_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram1_right.bind (run row9409Orientation.signs 29 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210b8a921846084b86482a6b496869482412130))).map Grid.toRows)
private def box9409_5_gram9_run0 : Option (Grid 12) := box9409_5_gram9_run0Rows.map Grid.ofRows
private theorem box9409_5_gram9_run0_eq : (box9409_5_gram1_right.bind (run row9409Orientation.signs 29 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210b8a921846084b86482a6b496869482412130)) = box9409_5_gram9_run0 := by decide +kernel

private theorem box9409_5_gram9_run : box9409_5_gram1_right.bind (run row9409Orientation.signs 29 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210b8a921846084b86482a6b496869482412130) = box9409_5_gram9_run0 :=
  box9409_5_gram9_run0_eq

private def box9409_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram9_run0 0 0 5 6 (65738790323292) false).map Grid.toRows)
private def box9409_5_gram9_left : Option (Grid 12) := box9409_5_gram9_leftRows.map Grid.ofRows
private theorem box9409_5_gram9_left_eq : splitChild? row9409Orientation.signs box9409_5_gram9_run0 0 0 5 6 (65738790323292) false = box9409_5_gram9_left := by decide +kernel

private def box9409_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram9_run0 0 0 5 6 (65738790323292) true).map Grid.toRows)
private def box9409_5_gram9_right : Option (Grid 12) := box9409_5_gram9_rightRows.map Grid.ofRows
private theorem box9409_5_gram9_right_eq : splitChild? row9409Orientation.signs box9409_5_gram9_run0 0 0 5 6 (65738790323292) true = box9409_5_gram9_right := by decide +kernel

private def box9409_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram9_left.bind (run row9409Orientation.signs 32 0x428082a99285926585a265a28240a26582412130321085a6218465a282412130321082bab276a265218476a265a282412130321082bab276a2652184824121303210))).map Grid.toRows)
private def box9409_5_gram10_run0 : Option (Grid 12) := box9409_5_gram10_run0Rows.map Grid.ofRows
private theorem box9409_5_gram10_run0_eq : (box9409_5_gram9_left.bind (run row9409Orientation.signs 32 0x428082a99285926585a265a28240a26582412130321085a6218465a282412130321082bab276a265218476a265a282412130321082bab276a2652184824121303210)) = box9409_5_gram10_run0 := by decide +kernel

private def box9409_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram10_run0.bind (run row9409Orientation.signs 1 0x4280))).map Grid.toRows)
private def box9409_5_gram10_run32 : Option (Grid 12) := box9409_5_gram10_run32Rows.map Grid.ofRows
private theorem box9409_5_gram10_run32_eq : (box9409_5_gram10_run0.bind (run row9409Orientation.signs 1 0x4280)) = box9409_5_gram10_run32 := by decide +kernel

private theorem box9409_5_gram10_run : box9409_5_gram9_left.bind (run row9409Orientation.signs 33 0x428082a99285926585a265a28240a26582412130321085a6218465a282412130321082bab276a265218476a265a282412130321082bab276a2652184824121303210) = box9409_5_gram10_run32 :=
  run_from_eq row9409Orientation.signs 32 1 0x428082a99285926585a265a28240a26582412130321085a6218465a282412130321082bab276a265218476a265a282412130321082bab276a2652184824121303210 box9409_5_gram10_run0_eq (box9409_5_gram10_run32_eq)

def box9409_5_gram10 : Tree 12 := .close 33 0x428082a99285926585a265a28240a26582412130321085a6218465a282412130321082bab276a265218476a265a282412130321082bab276a2652184824121303210
private theorem box9409_5_gram10_checked : box9409_5_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box9409_5_gram10_run (by decide +kernel)

private def box9409_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram9_right.bind (run row9409Orientation.signs 32 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184a0628241213032102184824121303210))).map Grid.toRows)
private def box9409_5_gram11_run0 : Option (Grid 12) := box9409_5_gram11_run0Rows.map Grid.ofRows
private theorem box9409_5_gram11_run0_eq : (box9409_5_gram9_right.bind (run row9409Orientation.signs 32 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184a0628241213032102184824121303210)) = box9409_5_gram11_run0 := by decide +kernel

private def box9409_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram11_run0.bind (run row9409Orientation.signs 17 0x21848241213032102184824121303210218482412130321021848241213032102184))).map Grid.toRows)
private def box9409_5_gram11_run32 : Option (Grid 12) := box9409_5_gram11_run32Rows.map Grid.ofRows
private theorem box9409_5_gram11_run32_eq : (box9409_5_gram11_run0.bind (run row9409Orientation.signs 17 0x21848241213032102184824121303210218482412130321021848241213032102184)) = box9409_5_gram11_run32 := by decide +kernel

private theorem box9409_5_gram11_run : box9409_5_gram9_right.bind (run row9409Orientation.signs 49 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184a0628241213032102184824121303210) = box9409_5_gram11_run32 :=
  run_from_eq row9409Orientation.signs 32 17 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184a0628241213032102184824121303210 box9409_5_gram11_run0_eq (box9409_5_gram11_run32_eq)

private def box9409_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram11_run32 0 0 6 9 (-69132184190017) false).map Grid.toRows)
private def box9409_5_gram11_left : Option (Grid 12) := box9409_5_gram11_leftRows.map Grid.ofRows
private theorem box9409_5_gram11_left_eq : splitChild? row9409Orientation.signs box9409_5_gram11_run32 0 0 6 9 (-69132184190017) false = box9409_5_gram11_left := by decide +kernel

private def box9409_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram11_run32 0 0 6 9 (-69132184190017) true).map Grid.toRows)
private def box9409_5_gram11_right : Option (Grid 12) := box9409_5_gram11_rightRows.map Grid.ofRows
private theorem box9409_5_gram11_right_eq : splitChild? row9409Orientation.signs box9409_5_gram11_run32 0 0 6 9 (-69132184190017) true = box9409_5_gram11_right := by decide +kernel

private def box9409_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram11_left.bind (run row9409Orientation.signs 17 0x42808240804282412130321082a68196218482412130321086a92184824121303210))).map Grid.toRows)
private def box9409_5_gram12_run0 : Option (Grid 12) := box9409_5_gram12_run0Rows.map Grid.ofRows
private theorem box9409_5_gram12_run0_eq : (box9409_5_gram11_left.bind (run row9409Orientation.signs 17 0x42808240804282412130321082a68196218482412130321086a92184824121303210)) = box9409_5_gram12_run0 := by decide +kernel

private theorem box9409_5_gram12_run : box9409_5_gram11_left.bind (run row9409Orientation.signs 17 0x42808240804282412130321082a68196218482412130321086a92184824121303210) = box9409_5_gram12_run0 :=
  box9409_5_gram12_run0_eq

def box9409_5_gram12 : Tree 12 := .close 17 0x42808240804282412130321082a68196218482412130321086a92184824121303210
private theorem box9409_5_gram12_checked : box9409_5_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box9409_5_gram12_run (by decide +kernel)

private def box9409_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram11_right.bind (run row9409Orientation.signs 13 0x20a6a086a0846084408280428231a4b986a982a6b49681968694))).map Grid.toRows)
private def box9409_5_gram13_run0 : Option (Grid 12) := box9409_5_gram13_run0Rows.map Grid.ofRows
private theorem box9409_5_gram13_run0_eq : (box9409_5_gram11_right.bind (run row9409Orientation.signs 13 0x20a6a086a0846084408280428231a4b986a982a6b49681968694)) = box9409_5_gram13_run0 := by decide +kernel

private theorem box9409_5_gram13_run : box9409_5_gram11_right.bind (run row9409Orientation.signs 13 0x20a6a086a0846084408280428231a4b986a982a6b49681968694) = box9409_5_gram13_run0 :=
  box9409_5_gram13_run0_eq

def box9409_5_gram13 : Tree 12 := .close 13 0x20a6a086a0846084408280428231a4b986a982a6b49681968694
private theorem box9409_5_gram13_checked : box9409_5_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box9409_5_gram13_run (by decide +kernel)

def box9409_5_gram11 : Tree 12 := .split 49 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184a0628241213032102184824121303210 6 9 (-69132184190017) box9409_5_gram12 box9409_5_gram13
private theorem box9409_5_gram11_checked : box9409_5_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box9409_5_gram11_run box9409_5_gram11_left_eq box9409_5_gram11_right_eq box9409_5_gram12_checked box9409_5_gram13_checked

def box9409_5_gram9 : Tree 12 := .split 29 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210b8a921846084b86482a6b496869482412130 5 6 (65738790323292) box9409_5_gram10 box9409_5_gram11
private theorem box9409_5_gram9_checked : box9409_5_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box9409_5_gram9_run box9409_5_gram9_left_eq box9409_5_gram9_right_eq box9409_5_gram10_checked box9409_5_gram11_checked

def box9409_5_gram1 : Tree 12 := .split 37 0x8143403132404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380 6 9 (-114756288986715) box9409_5_gram2 box9409_5_gram9
private theorem box9409_5_gram1_checked : box9409_5_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_5_gram1_run box9409_5_gram1_left_eq box9409_5_gram1_right_eq box9409_5_gram2_checked box9409_5_gram9_checked

private def box9409_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram0_right.bind (run row9409Orientation.signs 27 0x814340314380324043104031438043104031438043104031438043104031431040314380403143804310a2b6b276b465765240314380))).map Grid.toRows)
private def box9409_5_gram14_run0 : Option (Grid 12) := box9409_5_gram14_run0Rows.map Grid.ofRows
private theorem box9409_5_gram14_run0_eq : (box9409_5_gram0_right.bind (run row9409Orientation.signs 27 0x814340314380324043104031438043104031438043104031438043104031431040314380403143804310a2b6b276b465765240314380)) = box9409_5_gram14_run0 := by decide +kernel

private theorem box9409_5_gram14_run : box9409_5_gram0_right.bind (run row9409Orientation.signs 27 0x814340314380324043104031438043104031438043104031438043104031431040314380403143804310a2b6b276b465765240314380) = box9409_5_gram14_run0 :=
  box9409_5_gram14_run0_eq

private def box9409_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram14_run0 0 0 6 9 (-83930113388329) false).map Grid.toRows)
private def box9409_5_gram14_left : Option (Grid 12) := box9409_5_gram14_leftRows.map Grid.ofRows
private theorem box9409_5_gram14_left_eq : splitChild? row9409Orientation.signs box9409_5_gram14_run0 0 0 6 9 (-83930113388329) false = box9409_5_gram14_left := by decide +kernel

private def box9409_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_5_gram14_run0 0 0 6 9 (-83930113388329) true).map Grid.toRows)
private def box9409_5_gram14_right : Option (Grid 12) := box9409_5_gram14_rightRows.map Grid.ofRows
private theorem box9409_5_gram14_right_eq : splitChild? row9409Orientation.signs box9409_5_gram14_run0 0 0 6 9 (-83930113388329) true = box9409_5_gram14_right := by decide +kernel

private def box9409_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram14_left.bind (run row9409Orientation.signs 19 0x82318240812082a9a29882a686548241213032105476a265926565742174765474b997652130))).map Grid.toRows)
private def box9409_5_gram15_run0 : Option (Grid 12) := box9409_5_gram15_run0Rows.map Grid.ofRows
private theorem box9409_5_gram15_run0_eq : (box9409_5_gram14_left.bind (run row9409Orientation.signs 19 0x82318240812082a9a29882a686548241213032105476a265926565742174765474b997652130)) = box9409_5_gram15_run0 := by decide +kernel

private theorem box9409_5_gram15_run : box9409_5_gram14_left.bind (run row9409Orientation.signs 19 0x82318240812082a9a29882a686548241213032105476a265926565742174765474b997652130) = box9409_5_gram15_run0 :=
  box9409_5_gram15_run0_eq

def box9409_5_gram15 : Tree 12 := .close 19 0x82318240812082a9a29882a686548241213032105476a265926565742174765474b997652130
private theorem box9409_5_gram15_checked : box9409_5_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box9409_5_gram15_run (by decide +kernel)

private def box9409_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_5_gram14_right.bind (run row9409Orientation.signs 19 0x8042823142802130321082a68196a2659684658421849864824186a982a68196869491642130))).map Grid.toRows)
private def box9409_5_gram16_run0 : Option (Grid 12) := box9409_5_gram16_run0Rows.map Grid.ofRows
private theorem box9409_5_gram16_run0_eq : (box9409_5_gram14_right.bind (run row9409Orientation.signs 19 0x8042823142802130321082a68196a2659684658421849864824186a982a68196869491642130)) = box9409_5_gram16_run0 := by decide +kernel

private theorem box9409_5_gram16_run : box9409_5_gram14_right.bind (run row9409Orientation.signs 19 0x8042823142802130321082a68196a2659684658421849864824186a982a68196869491642130) = box9409_5_gram16_run0 :=
  box9409_5_gram16_run0_eq

def box9409_5_gram16 : Tree 12 := .close 19 0x8042823142802130321082a68196a2659684658421849864824186a982a68196869491642130
private theorem box9409_5_gram16_checked : box9409_5_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box9409_5_gram16_run (by decide +kernel)

def box9409_5_gram14 : Tree 12 := .split 27 0x814340314380324043104031438043104031438043104031438043104031431040314380403143804310a2b6b276b465765240314380 6 9 (-83930113388329) box9409_5_gram15 box9409_5_gram16
private theorem box9409_5_gram14_checked : box9409_5_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_5_gram14_run box9409_5_gram14_left_eq box9409_5_gram14_right_eq box9409_5_gram15_checked box9409_5_gram16_checked

def box9409_5_gram0 : Tree 12 := .split 1 0x3270 5 6 (112494026408898) box9409_5_gram1 box9409_5_gram14
private theorem box9409_5_gram0_checked : box9409_5_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_5_start = true :=
  Tree.checkToFrom_split_eq box9409_5_gram0_run box9409_5_gram0_left_eq box9409_5_gram0_right_eq box9409_5_gram1_checked box9409_5_gram14_checked

def box9409_5 : CoherenceTree 12 := .box box9409_5_gram0

theorem box9409_5_checked : box9409_5.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box9409_5_gram0)
    box9409_5_start_eq box9409_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
