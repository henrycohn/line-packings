module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box9409_6_start : Option (Grid 12) := box9409_6_startRows.map Grid.ofRows
private theorem box9409_6_start_eq : (some (angleStart row9409Pattern row9409Cuts (206004498580110, 206373934487043))) = box9409_6_start := by decide +kernel

private def box9409_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_start.bind (run row9409Orientation.signs 3 0xb07250423270))).map Grid.toRows)
private def box9409_6_gram0_run0 : Option (Grid 12) := box9409_6_gram0_run0Rows.map Grid.ofRows
private theorem box9409_6_gram0_run0_eq : (box9409_6_start.bind (run row9409Orientation.signs 3 0xb07250423270)) = box9409_6_gram0_run0 := by decide +kernel

private theorem box9409_6_gram0_run : box9409_6_start.bind (run row9409Orientation.signs 3 0xb07250423270) = box9409_6_gram0_run0 :=
  box9409_6_gram0_run0_eq

private def box9409_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram0_run0 0 0 5 6 (113219021286510) false).map Grid.toRows)
private def box9409_6_gram0_left : Option (Grid 12) := box9409_6_gram0_leftRows.map Grid.ofRows
private theorem box9409_6_gram0_left_eq : splitChild? row9409Orientation.signs box9409_6_gram0_run0 0 0 5 6 (113219021286510) false = box9409_6_gram0_left := by decide +kernel

private def box9409_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram0_run0 0 0 5 6 (113219021286510) true).map Grid.toRows)
private def box9409_6_gram0_right : Option (Grid 12) := box9409_6_gram0_rightRows.map Grid.ofRows
private theorem box9409_6_gram0_right_eq : splitChild? row9409Orientation.signs box9409_6_gram0_run0 0 0 5 6 (113219021286510) true = box9409_6_gram0_right := by decide +kernel

private def box9409_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram0_left.bind (run row9409Orientation.signs 30 0x814332404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380))).map Grid.toRows)
private def box9409_6_gram1_run0 : Option (Grid 12) := box9409_6_gram1_run0Rows.map Grid.ofRows
private theorem box9409_6_gram1_run0_eq : (box9409_6_gram0_left.bind (run row9409Orientation.signs 30 0x814332404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380)) = box9409_6_gram1_run0 := by decide +kernel

private theorem box9409_6_gram1_run : box9409_6_gram0_left.bind (run row9409Orientation.signs 30 0x814332404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380) = box9409_6_gram1_run0 :=
  box9409_6_gram1_run0_eq

private def box9409_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram1_run0 0 0 6 9 (-115447380884958) false).map Grid.toRows)
private def box9409_6_gram1_left : Option (Grid 12) := box9409_6_gram1_leftRows.map Grid.ofRows
private theorem box9409_6_gram1_left_eq : splitChild? row9409Orientation.signs box9409_6_gram1_run0 0 0 6 9 (-115447380884958) false = box9409_6_gram1_left := by decide +kernel

private def box9409_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram1_run0 0 0 6 9 (-115447380884958) true).map Grid.toRows)
private def box9409_6_gram1_right : Option (Grid 12) := box9409_6_gram1_rightRows.map Grid.ofRows
private theorem box9409_6_gram1_right_eq : splitChild? row9409Orientation.signs box9409_6_gram1_run0 0 0 6 9 (-115447380884958) true = box9409_6_gram1_right := by decide +kernel

private def box9409_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram1_left.bind (run row9409Orientation.signs 7 0x82412184824182a6608486a92130))).map Grid.toRows)
private def box9409_6_gram2_run0 : Option (Grid 12) := box9409_6_gram2_run0Rows.map Grid.ofRows
private theorem box9409_6_gram2_run0_eq : (box9409_6_gram1_left.bind (run row9409Orientation.signs 7 0x82412184824182a6608486a92130)) = box9409_6_gram2_run0 := by decide +kernel

private theorem box9409_6_gram2_run : box9409_6_gram1_left.bind (run row9409Orientation.signs 7 0x82412184824182a6608486a92130) = box9409_6_gram2_run0 :=
  box9409_6_gram2_run0_eq

private def box9409_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram2_run0 0 0 5 6 (66641564686244) false).map Grid.toRows)
private def box9409_6_gram2_left : Option (Grid 12) := box9409_6_gram2_leftRows.map Grid.ofRows
private theorem box9409_6_gram2_left_eq : splitChild? row9409Orientation.signs box9409_6_gram2_run0 0 0 5 6 (66641564686244) false = box9409_6_gram2_left := by decide +kernel

private def box9409_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram2_run0 0 0 5 6 (66641564686244) true).map Grid.toRows)
private def box9409_6_gram2_right : Option (Grid 12) := box9409_6_gram2_rightRows.map Grid.ofRows
private theorem box9409_6_gram2_right_eq : splitChild? row9409Orientation.signs box9409_6_gram2_run0 0 0 5 6 (66641564686244) true = box9409_6_gram2_right := by decide +kernel

private def box9409_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram2_left.bind (run row9409Orientation.signs 17 0x10844083814343824082804282312130321082a99265218465a2817282a9a2659265))).map Grid.toRows)
private def box9409_6_gram3_run0 : Option (Grid 12) := box9409_6_gram3_run0Rows.map Grid.ofRows
private theorem box9409_6_gram3_run0_eq : (box9409_6_gram2_left.bind (run row9409Orientation.signs 17 0x10844083814343824082804282312130321082a99265218465a2817282a9a2659265)) = box9409_6_gram3_run0 := by decide +kernel

private theorem box9409_6_gram3_run : box9409_6_gram2_left.bind (run row9409Orientation.signs 17 0x10844083814343824082804282312130321082a99265218465a2817282a9a2659265) = box9409_6_gram3_run0 :=
  box9409_6_gram3_run0_eq

def box9409_6_gram3 : Tree 12 := .close 17 0x10844083814343824082804282312130321082a99265218465a2817282a9a2659265
private theorem box9409_6_gram3_checked : box9409_6_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_6_gram3_run (by decide +kernel)

private def box9409_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram2_right.bind (run row9409Orientation.signs 1 0x9042))).map Grid.toRows)
private def box9409_6_gram4_run0 : Option (Grid 12) := box9409_6_gram4_run0Rows.map Grid.ofRows
private theorem box9409_6_gram4_run0_eq : (box9409_6_gram2_right.bind (run row9409Orientation.signs 1 0x9042)) = box9409_6_gram4_run0 := by decide +kernel

private theorem box9409_6_gram4_run : box9409_6_gram2_right.bind (run row9409Orientation.signs 1 0x9042) = box9409_6_gram4_run0 :=
  box9409_6_gram4_run0_eq

private def box9409_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram4_run0 0 0 6 9 (-160910657686001) false).map Grid.toRows)
private def box9409_6_gram4_left : Option (Grid 12) := box9409_6_gram4_leftRows.map Grid.ofRows
private theorem box9409_6_gram4_left_eq : splitChild? row9409Orientation.signs box9409_6_gram4_run0 0 0 6 9 (-160910657686001) false = box9409_6_gram4_left := by decide +kernel

private def box9409_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram4_run0 0 0 6 9 (-160910657686001) true).map Grid.toRows)
private def box9409_6_gram4_right : Option (Grid 12) := box9409_6_gram4_rightRows.map Grid.ofRows
private theorem box9409_6_gram4_right_eq : splitChild? row9409Orientation.signs box9409_6_gram4_run0 0 0 6 9 (-160910657686001) true = box9409_6_gram4_right := by decide +kernel

private def box9409_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram4_left.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_6_gram5_run0 : Option (Grid 12) := box9409_6_gram5_run0Rows.map Grid.ofRows
private theorem box9409_6_gram5_run0_eq : (box9409_6_gram4_left.bind (run row9409Orientation.signs 1 0x9065)) = box9409_6_gram5_run0 := by decide +kernel

private theorem box9409_6_gram5_run : box9409_6_gram4_left.bind (run row9409Orientation.signs 1 0x9065) = box9409_6_gram5_run0 :=
  box9409_6_gram5_run0_eq

def box9409_6_gram5 : Tree 12 := .close 1 0x9065
private theorem box9409_6_gram5_checked : box9409_6_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_6_gram5_run (by decide +kernel)

private theorem box9409_6_gram6_run : box9409_6_gram4_right.bind (run row9409Orientation.signs 0 0x0) = box9409_6_gram4_right :=
  run_from_zero row9409Orientation.signs 0 box9409_6_gram4_right

private def box9409_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram4_right 0 0 5 6 (89930292986377) false).map Grid.toRows)
private def box9409_6_gram6_left : Option (Grid 12) := box9409_6_gram6_leftRows.map Grid.ofRows
private theorem box9409_6_gram6_left_eq : splitChild? row9409Orientation.signs box9409_6_gram4_right 0 0 5 6 (89930292986377) false = box9409_6_gram6_left := by decide +kernel

private def box9409_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram4_right 0 0 5 6 (89930292986377) true).map Grid.toRows)
private def box9409_6_gram6_right : Option (Grid 12) := box9409_6_gram6_rightRows.map Grid.ofRows
private theorem box9409_6_gram6_right_eq : splitChild? row9409Orientation.signs box9409_6_gram4_right 0 0 5 6 (89930292986377) true = box9409_6_gram6_right := by decide +kernel

private def box9409_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram6_left.bind (run row9409Orientation.signs 11 0x40828042823140314321213032102184817282a99265))).map Grid.toRows)
private def box9409_6_gram7_run0 : Option (Grid 12) := box9409_6_gram7_run0Rows.map Grid.ofRows
private theorem box9409_6_gram7_run0_eq : (box9409_6_gram6_left.bind (run row9409Orientation.signs 11 0x40828042823140314321213032102184817282a99265)) = box9409_6_gram7_run0 := by decide +kernel

private theorem box9409_6_gram7_run : box9409_6_gram6_left.bind (run row9409Orientation.signs 11 0x40828042823140314321213032102184817282a99265) = box9409_6_gram7_run0 :=
  box9409_6_gram7_run0_eq

def box9409_6_gram7 : Tree 12 := .close 11 0x40828042823140314321213032102184817282a99265
private theorem box9409_6_gram7_checked : box9409_6_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box9409_6_gram7_run (by decide +kernel)

private def box9409_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram6_right.bind (run row9409Orientation.signs 7 0x9280824082a9a265926590655062))).map Grid.toRows)
private def box9409_6_gram8_run0 : Option (Grid 12) := box9409_6_gram8_run0Rows.map Grid.ofRows
private theorem box9409_6_gram8_run0_eq : (box9409_6_gram6_right.bind (run row9409Orientation.signs 7 0x9280824082a9a265926590655062)) = box9409_6_gram8_run0 := by decide +kernel

private theorem box9409_6_gram8_run : box9409_6_gram6_right.bind (run row9409Orientation.signs 7 0x9280824082a9a265926590655062) = box9409_6_gram8_run0 :=
  box9409_6_gram8_run0_eq

def box9409_6_gram8 : Tree 12 := .close 7 0x9280824082a9a265926590655062
private theorem box9409_6_gram8_checked : box9409_6_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box9409_6_gram8_run (by decide +kernel)

def box9409_6_gram6 : Tree 12 := .split 0 0x0 5 6 (89930292986377) box9409_6_gram7 box9409_6_gram8
private theorem box9409_6_gram6_checked : box9409_6_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box9409_6_gram6_run box9409_6_gram6_left_eq box9409_6_gram6_right_eq box9409_6_gram7_checked box9409_6_gram8_checked

def box9409_6_gram4 : Tree 12 := .split 1 0x9042 6 9 (-160910657686001) box9409_6_gram5 box9409_6_gram6
private theorem box9409_6_gram4_checked : box9409_6_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_6_gram4_run box9409_6_gram4_left_eq box9409_6_gram4_right_eq box9409_6_gram5_checked box9409_6_gram6_checked

def box9409_6_gram2 : Tree 12 := .split 7 0x82412184824182a6608486a92130 5 6 (66641564686244) box9409_6_gram3 box9409_6_gram4
private theorem box9409_6_gram2_checked : box9409_6_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_6_gram2_run box9409_6_gram2_left_eq box9409_6_gram2_right_eq box9409_6_gram3_checked box9409_6_gram4_checked

private def box9409_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram1_right.bind (run row9409Orientation.signs 9 0x82412184824121848241608482a686942130))).map Grid.toRows)
private def box9409_6_gram9_run0 : Option (Grid 12) := box9409_6_gram9_run0Rows.map Grid.ofRows
private theorem box9409_6_gram9_run0_eq : (box9409_6_gram1_right.bind (run row9409Orientation.signs 9 0x82412184824121848241608482a686942130)) = box9409_6_gram9_run0 := by decide +kernel

private theorem box9409_6_gram9_run : box9409_6_gram1_right.bind (run row9409Orientation.signs 9 0x82412184824121848241608482a686942130) = box9409_6_gram9_run0 :=
  box9409_6_gram9_run0_eq

private def box9409_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram9_run0 0 0 5 6 (66641564686244) false).map Grid.toRows)
private def box9409_6_gram9_left : Option (Grid 12) := box9409_6_gram9_leftRows.map Grid.ofRows
private theorem box9409_6_gram9_left_eq : splitChild? row9409Orientation.signs box9409_6_gram9_run0 0 0 5 6 (66641564686244) false = box9409_6_gram9_left := by decide +kernel

private def box9409_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram9_run0 0 0 5 6 (66641564686244) true).map Grid.toRows)
private def box9409_6_gram9_right : Option (Grid 12) := box9409_6_gram9_rightRows.map Grid.ofRows
private theorem box9409_6_gram9_right_eq : splitChild? row9409Orientation.signs box9409_6_gram9_run0 0 0 5 6 (66641564686244) true = box9409_6_gram9_right := by decide +kernel

private def box9409_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram9_left.bind (run row9409Orientation.signs 7 0xa26565a2a26565a2a26565a2a265))).map Grid.toRows)
private def box9409_6_gram10_run0 : Option (Grid 12) := box9409_6_gram10_run0Rows.map Grid.ofRows
private theorem box9409_6_gram10_run0_eq : (box9409_6_gram9_left.bind (run row9409Orientation.signs 7 0xa26565a2a26565a2a26565a2a265)) = box9409_6_gram10_run0 := by decide +kernel

private theorem box9409_6_gram10_run : box9409_6_gram9_left.bind (run row9409Orientation.signs 7 0xa26565a2a26565a2a26565a2a265) = box9409_6_gram10_run0 :=
  box9409_6_gram10_run0_eq

private def box9409_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram10_run0 0 0 6 9 (-69984104083916) false).map Grid.toRows)
private def box9409_6_gram10_left : Option (Grid 12) := box9409_6_gram10_leftRows.map Grid.ofRows
private theorem box9409_6_gram10_left_eq : splitChild? row9409Orientation.signs box9409_6_gram10_run0 0 0 6 9 (-69984104083916) false = box9409_6_gram10_left := by decide +kernel

private def box9409_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram10_run0 0 0 6 9 (-69984104083916) true).map Grid.toRows)
private def box9409_6_gram10_right : Option (Grid 12) := box9409_6_gram10_rightRows.map Grid.ofRows
private theorem box9409_6_gram10_right_eq : splitChild? row9409Orientation.signs box9409_6_gram10_run0 0 0 6 9 (-69984104083916) true = box9409_6_gram10_right := by decide +kernel

private def box9409_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram10_left.bind (run row9409Orientation.signs 13 0x421040a8218440828172a062a4b982a992a6b496a965926565a2))).map Grid.toRows)
private def box9409_6_gram11_run0 : Option (Grid 12) := box9409_6_gram11_run0Rows.map Grid.ofRows
private theorem box9409_6_gram11_run0_eq : (box9409_6_gram10_left.bind (run row9409Orientation.signs 13 0x421040a8218440828172a062a4b982a992a6b496a965926565a2)) = box9409_6_gram11_run0 := by decide +kernel

private theorem box9409_6_gram11_run : box9409_6_gram10_left.bind (run row9409Orientation.signs 13 0x421040a8218440828172a062a4b982a992a6b496a965926565a2) = box9409_6_gram11_run0 :=
  box9409_6_gram11_run0_eq

def box9409_6_gram11 : Tree 12 := .close 13 0x421040a8218440828172a062a4b982a992a6b496a965926565a2
private theorem box9409_6_gram11_checked : box9409_6_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box9409_6_gram11_run (by decide +kernel)

private def box9409_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram10_right.bind (run row9409Orientation.signs 3 0x86a9a9658694))).map Grid.toRows)
private def box9409_6_gram12_run0 : Option (Grid 12) := box9409_6_gram12_run0Rows.map Grid.ofRows
private theorem box9409_6_gram12_run0_eq : (box9409_6_gram10_right.bind (run row9409Orientation.signs 3 0x86a9a9658694)) = box9409_6_gram12_run0 := by decide +kernel

private theorem box9409_6_gram12_run : box9409_6_gram10_right.bind (run row9409Orientation.signs 3 0x86a9a9658694) = box9409_6_gram12_run0 :=
  box9409_6_gram12_run0_eq

def box9409_6_gram12 : Tree 12 := .close 3 0x86a9a9658694
private theorem box9409_6_gram12_checked : box9409_6_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box9409_6_gram12_run (by decide +kernel)

def box9409_6_gram10 : Tree 12 := .split 7 0xa26565a2a26565a2a26565a2a265 6 9 (-69984104083916) box9409_6_gram11 box9409_6_gram12
private theorem box9409_6_gram10_checked : box9409_6_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box9409_6_gram10_run box9409_6_gram10_left_eq box9409_6_gram10_right_eq box9409_6_gram11_checked box9409_6_gram12_checked

private theorem box9409_6_gram13_run : box9409_6_gram9_right.bind (run row9409Orientation.signs 0 0x0) = box9409_6_gram9_right :=
  run_from_zero row9409Orientation.signs 0 box9409_6_gram9_right

private def box9409_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram9_right 0 0 6 9 (-69984104083916) false).map Grid.toRows)
private def box9409_6_gram13_left : Option (Grid 12) := box9409_6_gram13_leftRows.map Grid.ofRows
private theorem box9409_6_gram13_left_eq : splitChild? row9409Orientation.signs box9409_6_gram9_right 0 0 6 9 (-69984104083916) false = box9409_6_gram13_left := by decide +kernel

private def box9409_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram9_right 0 0 6 9 (-69984104083916) true).map Grid.toRows)
private def box9409_6_gram13_right : Option (Grid 12) := box9409_6_gram13_rightRows.map Grid.ofRows
private theorem box9409_6_gram13_right_eq : splitChild? row9409Orientation.signs box9409_6_gram9_right 0 0 6 9 (-69984104083916) true = box9409_6_gram13_right := by decide +kernel

private theorem box9409_6_gram14_run : box9409_6_gram13_left.bind (run row9409Orientation.signs 0 0x0) = box9409_6_gram13_left :=
  run_from_zero row9409Orientation.signs 0 box9409_6_gram13_left

private def box9409_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram13_left 0 0 5 6 (89930292986377) false).map Grid.toRows)
private def box9409_6_gram14_left : Option (Grid 12) := box9409_6_gram14_leftRows.map Grid.ofRows
private theorem box9409_6_gram14_left_eq : splitChild? row9409Orientation.signs box9409_6_gram13_left 0 0 5 6 (89930292986377) false = box9409_6_gram14_left := by decide +kernel

private def box9409_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram13_left 0 0 5 6 (89930292986377) true).map Grid.toRows)
private def box9409_6_gram14_right : Option (Grid 12) := box9409_6_gram14_rightRows.map Grid.ofRows
private theorem box9409_6_gram14_right_eq : splitChild? row9409Orientation.signs box9409_6_gram13_left 0 0 5 6 (89930292986377) true = box9409_6_gram14_right := by decide +kernel

private def box9409_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram14_left.bind (run row9409Orientation.signs 2 0xa062a265))).map Grid.toRows)
private def box9409_6_gram15_run0 : Option (Grid 12) := box9409_6_gram15_run0Rows.map Grid.ofRows
private theorem box9409_6_gram15_run0_eq : (box9409_6_gram14_left.bind (run row9409Orientation.signs 2 0xa062a265)) = box9409_6_gram15_run0 := by decide +kernel

private theorem box9409_6_gram15_run : box9409_6_gram14_left.bind (run row9409Orientation.signs 2 0xa062a265) = box9409_6_gram15_run0 :=
  box9409_6_gram15_run0_eq

private def box9409_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram15_run0 0 0 6 9 (-92715742484437) false).map Grid.toRows)
private def box9409_6_gram15_left : Option (Grid 12) := box9409_6_gram15_leftRows.map Grid.ofRows
private theorem box9409_6_gram15_left_eq : splitChild? row9409Orientation.signs box9409_6_gram15_run0 0 0 6 9 (-92715742484437) false = box9409_6_gram15_left := by decide +kernel

private def box9409_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram15_run0 0 0 6 9 (-92715742484437) true).map Grid.toRows)
private def box9409_6_gram15_right : Option (Grid 12) := box9409_6_gram15_rightRows.map Grid.ofRows
private theorem box9409_6_gram15_right_eq : splitChild? row9409Orientation.signs box9409_6_gram15_run0 0 0 6 9 (-92715742484437) true = box9409_6_gram15_right := by decide +kernel

private def box9409_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram15_left.bind (run row9409Orientation.signs 6 0x8430431040a8a496a4b9b496))).map Grid.toRows)
private def box9409_6_gram16_run0 : Option (Grid 12) := box9409_6_gram16_run0Rows.map Grid.ofRows
private theorem box9409_6_gram16_run0_eq : (box9409_6_gram15_left.bind (run row9409Orientation.signs 6 0x8430431040a8a496a4b9b496)) = box9409_6_gram16_run0 := by decide +kernel

private theorem box9409_6_gram16_run : box9409_6_gram15_left.bind (run row9409Orientation.signs 6 0x8430431040a8a496a4b9b496) = box9409_6_gram16_run0 :=
  box9409_6_gram16_run0_eq

def box9409_6_gram16 : Tree 12 := .close 6 0x8430431040a8a496a4b9b496
private theorem box9409_6_gram16_checked : box9409_6_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box9409_6_gram16_run (by decide +kernel)

private def box9409_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram15_right.bind (run row9409Orientation.signs 12 0x421040a8a496a4862184824186a982a68196a96586949164))).map Grid.toRows)
private def box9409_6_gram17_run0 : Option (Grid 12) := box9409_6_gram17_run0Rows.map Grid.ofRows
private theorem box9409_6_gram17_run0_eq : (box9409_6_gram15_right.bind (run row9409Orientation.signs 12 0x421040a8a496a4862184824186a982a68196a96586949164)) = box9409_6_gram17_run0 := by decide +kernel

private theorem box9409_6_gram17_run : box9409_6_gram15_right.bind (run row9409Orientation.signs 12 0x421040a8a496a4862184824186a982a68196a96586949164) = box9409_6_gram17_run0 :=
  box9409_6_gram17_run0_eq

def box9409_6_gram17 : Tree 12 := .close 12 0x421040a8a496a4862184824186a982a68196a96586949164
private theorem box9409_6_gram17_checked : box9409_6_gram17.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box9409_6_gram17_run (by decide +kernel)

def box9409_6_gram15 : Tree 12 := .split 2 0xa062a265 6 9 (-92715742484437) box9409_6_gram16 box9409_6_gram17
private theorem box9409_6_gram15_checked : box9409_6_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box9409_6_gram15_run box9409_6_gram15_left_eq box9409_6_gram15_right_eq box9409_6_gram16_checked box9409_6_gram17_checked

private def box9409_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram14_right.bind (run row9409Orientation.signs 12 0x4280824082303210218481434382408282a982a6a2659265))).map Grid.toRows)
private def box9409_6_gram18_run0 : Option (Grid 12) := box9409_6_gram18_run0Rows.map Grid.ofRows
private theorem box9409_6_gram18_run0_eq : (box9409_6_gram14_right.bind (run row9409Orientation.signs 12 0x4280824082303210218481434382408282a982a6a2659265)) = box9409_6_gram18_run0 := by decide +kernel

private theorem box9409_6_gram18_run : box9409_6_gram14_right.bind (run row9409Orientation.signs 12 0x4280824082303210218481434382408282a982a6a2659265) = box9409_6_gram18_run0 :=
  box9409_6_gram18_run0_eq

def box9409_6_gram18 : Tree 12 := .close 12 0x4280824082303210218481434382408282a982a6a2659265
private theorem box9409_6_gram18_checked : box9409_6_gram18.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box9409_6_gram18_run (by decide +kernel)

def box9409_6_gram14 : Tree 12 := .split 0 0x0 5 6 (89930292986377) box9409_6_gram15 box9409_6_gram18
private theorem box9409_6_gram14_checked : box9409_6_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box9409_6_gram14_run box9409_6_gram14_left_eq box9409_6_gram14_right_eq box9409_6_gram15_checked box9409_6_gram18_checked

private def box9409_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram13_right.bind (run row9409Orientation.signs 14 0x21a6a186819461949684a18491849864a4b986a9b496819686949164))).map Grid.toRows)
private def box9409_6_gram19_run0 : Option (Grid 12) := box9409_6_gram19_run0Rows.map Grid.ofRows
private theorem box9409_6_gram19_run0_eq : (box9409_6_gram13_right.bind (run row9409Orientation.signs 14 0x21a6a186819461949684a18491849864a4b986a9b496819686949164)) = box9409_6_gram19_run0 := by decide +kernel

private theorem box9409_6_gram19_run : box9409_6_gram13_right.bind (run row9409Orientation.signs 14 0x21a6a186819461949684a18491849864a4b986a9b496819686949164) = box9409_6_gram19_run0 :=
  box9409_6_gram19_run0_eq

def box9409_6_gram19 : Tree 12 := .close 14 0x21a6a186819461949684a18491849864a4b986a9b496819686949164
private theorem box9409_6_gram19_checked : box9409_6_gram19.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box9409_6_gram19_run (by decide +kernel)

def box9409_6_gram13 : Tree 12 := .split 0 0x0 6 9 (-69984104083916) box9409_6_gram14 box9409_6_gram19
private theorem box9409_6_gram13_checked : box9409_6_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box9409_6_gram13_run box9409_6_gram13_left_eq box9409_6_gram13_right_eq box9409_6_gram14_checked box9409_6_gram19_checked

def box9409_6_gram9 : Tree 12 := .split 9 0x82412184824121848241608482a686942130 5 6 (66641564686244) box9409_6_gram10 box9409_6_gram13
private theorem box9409_6_gram9_checked : box9409_6_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box9409_6_gram9_run box9409_6_gram9_left_eq box9409_6_gram9_right_eq box9409_6_gram10_checked box9409_6_gram13_checked

def box9409_6_gram1 : Tree 12 := .split 30 0x814332404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380 6 9 (-115447380884958) box9409_6_gram2 box9409_6_gram9
private theorem box9409_6_gram1_checked : box9409_6_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_6_gram1_run box9409_6_gram1_left_eq box9409_6_gram1_right_eq box9409_6_gram2_checked box9409_6_gram9_checked

private def box9409_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram0_right.bind (run row9409Orientation.signs 32 0x54767654814370324031324043105476765440314380431074b9547697656574765440314380431074b954767654403143804310547697656574765440314380431074b99765657440314380431074b997656052657140314380431096a5b4657465516440314380))).map Grid.toRows)
private def box9409_6_gram20_run0 : Option (Grid 12) := box9409_6_gram20_run0Rows.map Grid.ofRows
private theorem box9409_6_gram20_run0_eq : (box9409_6_gram0_right.bind (run row9409Orientation.signs 32 0x54767654814370324031324043105476765440314380431074b9547697656574765440314380431074b954767654403143804310547697656574765440314380431074b99765657440314380431074b997656052657140314380431096a5b4657465516440314380)) = box9409_6_gram20_run0 := by decide +kernel

private def box9409_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram20_run0.bind (run row9409Orientation.signs 20 0x54767654814370324031324043105476765440314380431074b95476976565747654403143804310))).map Grid.toRows)
private def box9409_6_gram20_run32 : Option (Grid 12) := box9409_6_gram20_run32Rows.map Grid.ofRows
private theorem box9409_6_gram20_run32_eq : (box9409_6_gram20_run0.bind (run row9409Orientation.signs 20 0x54767654814370324031324043105476765440314380431074b95476976565747654403143804310)) = box9409_6_gram20_run32 := by decide +kernel

private theorem box9409_6_gram20_run : box9409_6_gram0_right.bind (run row9409Orientation.signs 52 0x54767654814370324031324043105476765440314380431074b9547697656574765440314380431074b954767654403143804310547697656574765440314380431074b99765657440314380431074b997656052657140314380431096a5b4657465516440314380) = box9409_6_gram20_run32 :=
  run_from_eq row9409Orientation.signs 32 20 0x54767654814370324031324043105476765440314380431074b9547697656574765440314380431074b954767654403143804310547697656574765440314380431074b99765657440314380431074b997656052657140314380431096a5b4657465516440314380 box9409_6_gram20_run0_eq (box9409_6_gram20_run32_eq)

private def box9409_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram20_run32 0 0 6 9 (-83778618482629) false).map Grid.toRows)
private def box9409_6_gram20_left : Option (Grid 12) := box9409_6_gram20_leftRows.map Grid.ofRows
private theorem box9409_6_gram20_left_eq : splitChild? row9409Orientation.signs box9409_6_gram20_run32 0 0 6 9 (-83778618482629) false = box9409_6_gram20_left := by decide +kernel

private def box9409_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_6_gram20_run32 0 0 6 9 (-83778618482629) true).map Grid.toRows)
private def box9409_6_gram20_right : Option (Grid 12) := box9409_6_gram20_rightRows.map Grid.ofRows
private theorem box9409_6_gram20_right_eq : splitChild? row9409Orientation.signs box9409_6_gram20_run32 0 0 6 9 (-83778618482629) true = box9409_6_gram20_right := by decide +kernel

private def box9409_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram20_left.bind (run row9409Orientation.signs 17 0x8132824182402130321082a982a6a265926565742174865474b95476769597652130))).map Grid.toRows)
private def box9409_6_gram21_run0 : Option (Grid 12) := box9409_6_gram21_run0Rows.map Grid.ofRows
private theorem box9409_6_gram21_run0_eq : (box9409_6_gram20_left.bind (run row9409Orientation.signs 17 0x8132824182402130321082a982a6a265926565742174865474b95476769597652130)) = box9409_6_gram21_run0 := by decide +kernel

private theorem box9409_6_gram21_run : box9409_6_gram20_left.bind (run row9409Orientation.signs 17 0x8132824182402130321082a982a6a265926565742174865474b95476769597652130) = box9409_6_gram21_run0 :=
  box9409_6_gram21_run0_eq

def box9409_6_gram21 : Tree 12 := .close 17 0x8132824182402130321082a982a6a265926565742174865474b95476769597652130
private theorem box9409_6_gram21_checked : box9409_6_gram21.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box9409_6_gram21_run (by decide +kernel)

private def box9409_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram20_right.bind (run row9409Orientation.signs 32 0x8052823185402130321021b850b8b598b09885a654a682a6a4968196a48691869086b276a265b194968465846084b86498647654506260718241904186a9a2b6b4965476b2768694916476542130))).map Grid.toRows)
private def box9409_6_gram22_run0 : Option (Grid 12) := box9409_6_gram22_run0Rows.map Grid.ofRows
private theorem box9409_6_gram22_run0_eq : (box9409_6_gram20_right.bind (run row9409Orientation.signs 32 0x8052823185402130321021b850b8b598b09885a654a682a6a4968196a48691869086b276a265b194968465846084b86498647654506260718241904186a9a2b6b4965476b2768694916476542130)) = box9409_6_gram22_run0 := by decide +kernel

private def box9409_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_6_gram22_run0.bind (run row9409Orientation.signs 7 0x8052823185402130321021b850b8))).map Grid.toRows)
private def box9409_6_gram22_run32 : Option (Grid 12) := box9409_6_gram22_run32Rows.map Grid.ofRows
private theorem box9409_6_gram22_run32_eq : (box9409_6_gram22_run0.bind (run row9409Orientation.signs 7 0x8052823185402130321021b850b8)) = box9409_6_gram22_run32 := by decide +kernel

private theorem box9409_6_gram22_run : box9409_6_gram20_right.bind (run row9409Orientation.signs 39 0x8052823185402130321021b850b8b598b09885a654a682a6a4968196a48691869086b276a265b194968465846084b86498647654506260718241904186a9a2b6b4965476b2768694916476542130) = box9409_6_gram22_run32 :=
  run_from_eq row9409Orientation.signs 32 7 0x8052823185402130321021b850b8b598b09885a654a682a6a4968196a48691869086b276a265b194968465846084b86498647654506260718241904186a9a2b6b4965476b2768694916476542130 box9409_6_gram22_run0_eq (box9409_6_gram22_run32_eq)

def box9409_6_gram22 : Tree 12 := .close 39 0x8052823185402130321021b850b8b598b09885a654a682a6a4968196a48691869086b276a265b194968465846084b86498647654506260718241904186a9a2b6b4965476b2768694916476542130
private theorem box9409_6_gram22_checked : box9409_6_gram22.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box9409_6_gram22_run (by decide +kernel)

def box9409_6_gram20 : Tree 12 := .split 52 0x54767654814370324031324043105476765440314380431074b9547697656574765440314380431074b954767654403143804310547697656574765440314380431074b99765657440314380431074b997656052657140314380431096a5b4657465516440314380 6 9 (-83778618482629) box9409_6_gram21 box9409_6_gram22
private theorem box9409_6_gram20_checked : box9409_6_gram20.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_6_gram20_run box9409_6_gram20_left_eq box9409_6_gram20_right_eq box9409_6_gram21_checked box9409_6_gram22_checked

def box9409_6_gram0 : Tree 12 := .split 3 0xb07250423270 5 6 (113219021286510) box9409_6_gram1 box9409_6_gram20
private theorem box9409_6_gram0_checked : box9409_6_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_6_start = true :=
  Tree.checkToFrom_split_eq box9409_6_gram0_run box9409_6_gram0_left_eq box9409_6_gram0_right_eq box9409_6_gram1_checked box9409_6_gram20_checked

def box9409_6 : CoherenceTree 12 := .box box9409_6_gram0

theorem box9409_6_checked : box9409_6.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box9409_6_gram0)
    box9409_6_start_eq box9409_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
