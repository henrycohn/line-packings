module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12864_0_start : Option (Grid 12) := box12864_0_startRows.map Grid.ofRows
private theorem box12864_0_start_eq : (some (angleStart row12864Pattern row12864Cuts (203787883138514, 204157319045446))) = box12864_0_start := by decide +kernel

private def box12864_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_start.bind (run row12864Orientation.signs 19 0x91a22130321074a572a12130321075baba752130321075ba85b7829563b4b173403121303210))).map Grid.toRows)
private def box12864_0_gram0_run0 : Option (Grid 12) := box12864_0_gram0_run0Rows.map Grid.ofRows
private theorem box12864_0_gram0_run0_eq : (box12864_0_start.bind (run row12864Orientation.signs 19 0x91a22130321074a572a12130321075baba752130321075ba85b7829563b4b173403121303210)) = box12864_0_gram0_run0 := by decide +kernel

private theorem box12864_0_gram0_run : box12864_0_start.bind (run row12864Orientation.signs 19 0x91a22130321074a572a12130321075baba752130321075ba85b7829563b4b173403121303210) = box12864_0_gram0_run0 :=
  box12864_0_gram0_run0_eq

private def box12864_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram0_run0 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box12864_0_gram0_left : Option (Grid 12) := box12864_0_gram0_leftRows.map Grid.ofRows
private theorem box12864_0_gram0_left_eq : splitChild? row12864Orientation.signs box12864_0_gram0_run0 0 0 4 6 (-108883598559678) false = box12864_0_gram0_left := by decide +kernel

private def box12864_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram0_run0 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box12864_0_gram0_right : Option (Grid 12) := box12864_0_gram0_rightRows.map Grid.ofRows
private theorem box12864_0_gram0_right_eq : splitChild? row12864Orientation.signs box12864_0_gram0_run0 0 0 4 6 (-108883598559678) true = box12864_0_gram0_right := by decide +kernel

private def box12864_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram0_left.bind (run row12864Orientation.signs 3 0x63b465a46194))).map Grid.toRows)
private def box12864_0_gram1_run0 : Option (Grid 12) := box12864_0_gram1_run0Rows.map Grid.ofRows
private theorem box12864_0_gram1_run0_eq : (box12864_0_gram0_left.bind (run row12864Orientation.signs 3 0x63b465a46194)) = box12864_0_gram1_run0 := by decide +kernel

private theorem box12864_0_gram1_run : box12864_0_gram0_left.bind (run row12864Orientation.signs 3 0x63b465a46194) = box12864_0_gram1_run0 :=
  box12864_0_gram1_run0_eq

private def box12864_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram1_run0 0 0 5 6 (77661377087124) false).map Grid.toRows)
private def box12864_0_gram1_left : Option (Grid 12) := box12864_0_gram1_leftRows.map Grid.ofRows
private theorem box12864_0_gram1_left_eq : splitChild? row12864Orientation.signs box12864_0_gram1_run0 0 0 5 6 (77661377087124) false = box12864_0_gram1_left := by decide +kernel

private def box12864_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram1_run0 0 0 5 6 (77661377087124) true).map Grid.toRows)
private def box12864_0_gram1_right : Option (Grid 12) := box12864_0_gram1_rightRows.map Grid.ofRows
private theorem box12864_0_gram1_right_eq : splitChild? row12864Orientation.signs box12864_0_gram1_run0 0 0 5 6 (77661377087124) true = box12864_0_gram1_right := by decide +kernel

private theorem box12864_0_gram2_run : box12864_0_gram1_left.bind (run row12864Orientation.signs 0 0x0) = box12864_0_gram1_left :=
  run_from_zero row12864Orientation.signs 0 box12864_0_gram1_left

private def box12864_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram1_left 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box12864_0_gram2_left : Option (Grid 12) := box12864_0_gram2_leftRows.map Grid.ofRows
private theorem box12864_0_gram2_left_eq : splitChild? row12864Orientation.signs box12864_0_gram1_left 0 0 4 6 (-156520458802562) false = box12864_0_gram2_left := by decide +kernel

private def box12864_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram1_left 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box12864_0_gram2_right : Option (Grid 12) := box12864_0_gram2_rightRows.map Grid.ofRows
private theorem box12864_0_gram2_right_eq : splitChild? row12864Orientation.signs box12864_0_gram1_left 0 0 4 6 (-156520458802562) true = box12864_0_gram2_right := by decide +kernel

private def box12864_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram2_left.bind (run row12864Orientation.signs 17 0xb084b4638492b342b0424031321021ba43b774b682b642b6849686b463b4b264b164))).map Grid.toRows)
private def box12864_0_gram3_run0 : Option (Grid 12) := box12864_0_gram3_run0Rows.map Grid.ofRows
private theorem box12864_0_gram3_run0_eq : (box12864_0_gram2_left.bind (run row12864Orientation.signs 17 0xb084b4638492b342b0424031321021ba43b774b682b642b6849686b463b4b264b164)) = box12864_0_gram3_run0 := by decide +kernel

private theorem box12864_0_gram3_run : box12864_0_gram2_left.bind (run row12864Orientation.signs 17 0xb084b4638492b342b0424031321021ba43b774b682b642b6849686b463b4b264b164) = box12864_0_gram3_run0 :=
  box12864_0_gram3_run0_eq

def box12864_0_gram3 : Tree 12 := .close 17 0xb084b4638492b342b0424031321021ba43b774b682b642b6849686b463b4b264b164
private theorem box12864_0_gram3_checked : box12864_0_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_0_gram3_run (by decide +kernel)

private def box12864_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram2_right.bind (run row12864Orientation.signs 18 0xa172a162a67172612130321061a72176a694619491a272a1a9212130321021766194a964))).map Grid.toRows)
private def box12864_0_gram4_run0 : Option (Grid 12) := box12864_0_gram4_run0Rows.map Grid.ofRows
private theorem box12864_0_gram4_run0_eq : (box12864_0_gram2_right.bind (run row12864Orientation.signs 18 0xa172a162a67172612130321061a72176a694619491a272a1a9212130321021766194a964)) = box12864_0_gram4_run0 := by decide +kernel

private theorem box12864_0_gram4_run : box12864_0_gram2_right.bind (run row12864Orientation.signs 18 0xa172a162a67172612130321061a72176a694619491a272a1a9212130321021766194a964) = box12864_0_gram4_run0 :=
  box12864_0_gram4_run0_eq

def box12864_0_gram4 : Tree 12 := .close 18 0xa172a162a67172612130321061a72176a694619491a272a1a9212130321021766194a964
private theorem box12864_0_gram4_checked : box12864_0_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_0_gram4_run (by decide +kernel)

def box12864_0_gram2 : Tree 12 := .split 0 0x0 4 6 (-156520458802562) box12864_0_gram3 box12864_0_gram4
private theorem box12864_0_gram2_checked : box12864_0_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_0_gram2_run box12864_0_gram2_left_eq box12864_0_gram2_right_eq box12864_0_gram3_checked box12864_0_gram4_checked

private def box12864_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram1_right.bind (run row12864Orientation.signs 30 0x43929362635292a143212130321021a9427674a575a4a96453646453536272a1a6712130321021a974a575a46194a9645364a67143b764957465a654))).map Grid.toRows)
private def box12864_0_gram5_run0 : Option (Grid 12) := box12864_0_gram5_run0Rows.map Grid.ofRows
private theorem box12864_0_gram5_run0_eq : (box12864_0_gram1_right.bind (run row12864Orientation.signs 30 0x43929362635292a143212130321021a9427674a575a4a96453646453536272a1a6712130321021a974a575a46194a9645364a67143b764957465a654)) = box12864_0_gram5_run0 := by decide +kernel

private theorem box12864_0_gram5_run : box12864_0_gram1_right.bind (run row12864Orientation.signs 30 0x43929362635292a143212130321021a9427674a575a4a96453646453536272a1a6712130321021a974a575a46194a9645364a67143b764957465a654) = box12864_0_gram5_run0 :=
  box12864_0_gram5_run0_eq

def box12864_0_gram5 : Tree 12 := .close 30 0x43929362635292a143212130321021a9427674a575a4a96453646453536272a1a6712130321021a974a575a46194a9645364a67143b764957465a654
private theorem box12864_0_gram5_checked : box12864_0_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_0_gram5_run (by decide +kernel)

def box12864_0_gram1 : Tree 12 := .split 3 0x63b465a46194 5 6 (77661377087124) box12864_0_gram2 box12864_0_gram5
private theorem box12864_0_gram1_checked : box12864_0_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_0_gram1_run box12864_0_gram1_left_eq box12864_0_gram1_right_eq box12864_0_gram2_checked box12864_0_gram5_checked

private theorem box12864_0_gram6_run : box12864_0_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_0_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_0_gram0_right

private def box12864_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram0_right 0 0 5 6 (104283252478444) false).map Grid.toRows)
private def box12864_0_gram6_left : Option (Grid 12) := box12864_0_gram6_leftRows.map Grid.ofRows
private theorem box12864_0_gram6_left_eq : splitChild? row12864Orientation.signs box12864_0_gram0_right 0 0 5 6 (104283252478444) false = box12864_0_gram6_left := by decide +kernel

private def box12864_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram0_right 0 0 5 6 (104283252478444) true).map Grid.toRows)
private def box12864_0_gram6_right : Option (Grid 12) := box12864_0_gram6_rightRows.map Grid.ofRows
private theorem box12864_0_gram6_right_eq : splitChild? row12864Orientation.signs box12864_0_gram0_right 0 0 5 6 (104283252478444) true = box12864_0_gram6_right := by decide +kernel

private theorem box12864_0_gram7_run : box12864_0_gram6_left.bind (run row12864Orientation.signs 0 0x0) = box12864_0_gram6_left :=
  run_from_zero row12864Orientation.signs 0 box12864_0_gram6_left

private def box12864_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram6_left 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box12864_0_gram7_left : Option (Grid 12) := box12864_0_gram7_leftRows.map Grid.ofRows
private theorem box12864_0_gram7_left_eq : splitChild? row12864Orientation.signs box12864_0_gram6_left 0 0 4 6 (-61246738316794) false = box12864_0_gram7_left := by decide +kernel

private def box12864_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram6_left 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box12864_0_gram7_right : Option (Grid 12) := box12864_0_gram7_rightRows.map Grid.ofRows
private theorem box12864_0_gram7_right_eq : splitChild? row12864Orientation.signs box12864_0_gram6_left 0 0 4 6 (-61246738316794) true = box12864_0_gram7_right := by decide +kernel

private theorem box12864_0_gram8_run : box12864_0_gram7_left.bind (run row12864Orientation.signs 0 0x0) = box12864_0_gram7_left :=
  run_from_zero row12864Orientation.signs 0 box12864_0_gram7_left

private def box12864_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram7_left 0 0 5 6 (58946565276177) false).map Grid.toRows)
private def box12864_0_gram8_left : Option (Grid 12) := box12864_0_gram8_leftRows.map Grid.ofRows
private theorem box12864_0_gram8_left_eq : splitChild? row12864Orientation.signs box12864_0_gram7_left 0 0 5 6 (58946565276177) false = box12864_0_gram8_left := by decide +kernel

private def box12864_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram7_left 0 0 5 6 (58946565276177) true).map Grid.toRows)
private def box12864_0_gram8_right : Option (Grid 12) := box12864_0_gram8_rightRows.map Grid.ofRows
private theorem box12864_0_gram8_right_eq : splitChild? row12864Orientation.signs box12864_0_gram7_left 0 0 5 6 (58946565276177) true = box12864_0_gram8_right := by decide +kernel

private def box12864_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram8_left.bind (run row12864Orientation.signs 3 0xb26565b2b265))).map Grid.toRows)
private def box12864_0_gram9_run0 : Option (Grid 12) := box12864_0_gram9_run0Rows.map Grid.ofRows
private theorem box12864_0_gram9_run0_eq : (box12864_0_gram8_left.bind (run row12864Orientation.signs 3 0xb26565b2b265)) = box12864_0_gram9_run0 := by decide +kernel

private theorem box12864_0_gram9_run : box12864_0_gram8_left.bind (run row12864Orientation.signs 3 0xb26565b2b265) = box12864_0_gram9_run0 :=
  box12864_0_gram9_run0_eq

def box12864_0_gram9 : Tree 12 := .close 3 0xb26565b2b265
private theorem box12864_0_gram9_checked : box12864_0_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_0_gram9_run (by decide +kernel)

private theorem box12864_0_gram10_run : box12864_0_gram8_right.bind (run row12864Orientation.signs 0 0x0) = box12864_0_gram8_right :=
  run_from_zero row12864Orientation.signs 0 box12864_0_gram8_right

private def box12864_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram8_right 0 0 4 6 (-85065168438236) false).map Grid.toRows)
private def box12864_0_gram10_left : Option (Grid 12) := box12864_0_gram10_leftRows.map Grid.ofRows
private theorem box12864_0_gram10_left_eq : splitChild? row12864Orientation.signs box12864_0_gram8_right 0 0 4 6 (-85065168438236) false = box12864_0_gram10_left := by decide +kernel

private def box12864_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram8_right 0 0 4 6 (-85065168438236) true).map Grid.toRows)
private def box12864_0_gram10_right : Option (Grid 12) := box12864_0_gram10_rightRows.map Grid.ofRows
private theorem box12864_0_gram10_right_eq : splitChild? row12864Orientation.signs box12864_0_gram8_right 0 0 4 6 (-85065168438236) true = box12864_0_gram10_right := by decide +kernel

private def box12864_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram10_left.bind (run row12864Orientation.signs 10 0x31202176619491a272a12130321021a9a964a654))).map Grid.toRows)
private def box12864_0_gram11_run0 : Option (Grid 12) := box12864_0_gram11_run0Rows.map Grid.ofRows
private theorem box12864_0_gram11_run0_eq : (box12864_0_gram10_left.bind (run row12864Orientation.signs 10 0x31202176619491a272a12130321021a9a964a654)) = box12864_0_gram11_run0 := by decide +kernel

private theorem box12864_0_gram11_run : box12864_0_gram10_left.bind (run row12864Orientation.signs 10 0x31202176619491a272a12130321021a9a964a654) = box12864_0_gram11_run0 :=
  box12864_0_gram11_run0_eq

def box12864_0_gram11 : Tree 12 := .close 10 0x31202176619491a272a12130321021a9a964a654
private theorem box12864_0_gram11_checked : box12864_0_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_0_gram11_run (by decide +kernel)

private def box12864_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram10_right.bind (run row12864Orientation.signs 11 0x4196916461a2a671213032102176619491a2a964a654))).map Grid.toRows)
private def box12864_0_gram12_run0 : Option (Grid 12) := box12864_0_gram12_run0Rows.map Grid.ofRows
private theorem box12864_0_gram12_run0_eq : (box12864_0_gram10_right.bind (run row12864Orientation.signs 11 0x4196916461a2a671213032102176619491a2a964a654)) = box12864_0_gram12_run0 := by decide +kernel

private theorem box12864_0_gram12_run : box12864_0_gram10_right.bind (run row12864Orientation.signs 11 0x4196916461a2a671213032102176619491a2a964a654) = box12864_0_gram12_run0 :=
  box12864_0_gram12_run0_eq

def box12864_0_gram12 : Tree 12 := .close 11 0x4196916461a2a671213032102176619491a2a964a654
private theorem box12864_0_gram12_checked : box12864_0_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box12864_0_gram12_run (by decide +kernel)

def box12864_0_gram10 : Tree 12 := .split 0 0x0 4 6 (-85065168438236) box12864_0_gram11 box12864_0_gram12
private theorem box12864_0_gram10_checked : box12864_0_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_0_gram10_run box12864_0_gram10_left_eq box12864_0_gram10_right_eq box12864_0_gram11_checked box12864_0_gram12_checked

def box12864_0_gram8 : Tree 12 := .split 0 0x0 5 6 (58946565276177) box12864_0_gram9 box12864_0_gram10
private theorem box12864_0_gram8_checked : box12864_0_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_0_gram8_run box12864_0_gram8_left_eq box12864_0_gram8_right_eq box12864_0_gram9_checked box12864_0_gram10_checked

private theorem box12864_0_gram13_run : box12864_0_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_0_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_0_gram7_right

private def box12864_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram7_right 0 0 5 6 (58946565276177) false).map Grid.toRows)
private def box12864_0_gram13_left : Option (Grid 12) := box12864_0_gram13_leftRows.map Grid.ofRows
private theorem box12864_0_gram13_left_eq : splitChild? row12864Orientation.signs box12864_0_gram7_right 0 0 5 6 (58946565276177) false = box12864_0_gram13_left := by decide +kernel

private def box12864_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram7_right 0 0 5 6 (58946565276177) true).map Grid.toRows)
private def box12864_0_gram13_right : Option (Grid 12) := box12864_0_gram13_rightRows.map Grid.ofRows
private theorem box12864_0_gram13_right_eq : splitChild? row12864Orientation.signs box12864_0_gram7_right 0 0 5 6 (58946565276177) true = box12864_0_gram13_right := by decide +kernel

private def box12864_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram13_left.bind (run row12864Orientation.signs 3 0xb26565b2b265))).map Grid.toRows)
private def box12864_0_gram14_run0 : Option (Grid 12) := box12864_0_gram14_run0Rows.map Grid.ofRows
private theorem box12864_0_gram14_run0_eq : (box12864_0_gram13_left.bind (run row12864Orientation.signs 3 0xb26565b2b265)) = box12864_0_gram14_run0 := by decide +kernel

private theorem box12864_0_gram14_run : box12864_0_gram13_left.bind (run row12864Orientation.signs 3 0xb26565b2b265) = box12864_0_gram14_run0 :=
  box12864_0_gram14_run0_eq

def box12864_0_gram14 : Tree 12 := .close 3 0xb26565b2b265
private theorem box12864_0_gram14_checked : box12864_0_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box12864_0_gram14_run (by decide +kernel)

private def box12864_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram13_right.bind (run row12864Orientation.signs 30 0x3241403121304320324140312130432032414031213043203241403121303241213032412130324121304320324140312130b9523241432042b6b265))).map Grid.toRows)
private def box12864_0_gram15_run0 : Option (Grid 12) := box12864_0_gram15_run0Rows.map Grid.ofRows
private theorem box12864_0_gram15_run0_eq : (box12864_0_gram13_right.bind (run row12864Orientation.signs 30 0x3241403121304320324140312130432032414031213043203241403121303241213032412130324121304320324140312130b9523241432042b6b265)) = box12864_0_gram15_run0 := by decide +kernel

private theorem box12864_0_gram15_run : box12864_0_gram13_right.bind (run row12864Orientation.signs 30 0x3241403121304320324140312130432032414031213043203241403121303241213032412130324121304320324140312130b9523241432042b6b265) = box12864_0_gram15_run0 :=
  box12864_0_gram15_run0_eq

private def box12864_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram15_run0 0 0 4 6 (-37428308195352) false).map Grid.toRows)
private def box12864_0_gram15_left : Option (Grid 12) := box12864_0_gram15_leftRows.map Grid.ofRows
private theorem box12864_0_gram15_left_eq : splitChild? row12864Orientation.signs box12864_0_gram15_run0 0 0 4 6 (-37428308195352) false = box12864_0_gram15_left := by decide +kernel

private def box12864_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram15_run0 0 0 4 6 (-37428308195352) true).map Grid.toRows)
private def box12864_0_gram15_right : Option (Grid 12) := box12864_0_gram15_rightRows.map Grid.ofRows
private theorem box12864_0_gram15_right_eq : splitChild? row12864Orientation.signs box12864_0_gram15_run0 0 0 4 6 (-37428308195352) true = box12864_0_gram15_right := by decide +kernel

private def box12864_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram15_left.bind (run row12864Orientation.signs 30 0x716575a465a471a451a4a1645164a172a671a271746172612130321061a774a672a62176617372a1a6712130612063a76194a65491a23241a3212130))).map Grid.toRows)
private def box12864_0_gram16_run0 : Option (Grid 12) := box12864_0_gram16_run0Rows.map Grid.ofRows
private theorem box12864_0_gram16_run0_eq : (box12864_0_gram15_left.bind (run row12864Orientation.signs 30 0x716575a465a471a451a4a1645164a172a671a271746172612130321061a774a672a62176617372a1a6712130612063a76194a65491a23241a3212130)) = box12864_0_gram16_run0 := by decide +kernel

private theorem box12864_0_gram16_run : box12864_0_gram15_left.bind (run row12864Orientation.signs 30 0x716575a465a471a451a4a1645164a172a671a271746172612130321061a774a672a62176617372a1a6712130612063a76194a65491a23241a3212130) = box12864_0_gram16_run0 :=
  box12864_0_gram16_run0_eq

def box12864_0_gram16 : Tree 12 := .close 30 0x716575a465a471a451a4a1645164a172a671a271746172612130321061a774a672a62176617372a1a6712130612063a76194a65491a23241a3212130
private theorem box12864_0_gram16_checked : box12864_0_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box12864_0_gram16_run (by decide +kernel)

private def box12864_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram15_right.bind (run row12864Orientation.signs 32 0x75a1758187b085b08590815090b8b0989076516487b35163b04360435362b0627062506272a1904160414031402121402130432061a79764b3646173604332414031432063a774a642656194a6544031a3214320))).map Grid.toRows)
private def box12864_0_gram17_run0 : Option (Grid 12) := box12864_0_gram17_run0Rows.map Grid.ofRows
private theorem box12864_0_gram17_run0_eq : (box12864_0_gram15_right.bind (run row12864Orientation.signs 32 0x75a1758187b085b08590815090b8b0989076516487b35163b04360435362b0627062506272a1904160414031402121402130432061a79764b3646173604332414031432063a774a642656194a6544031a3214320)) = box12864_0_gram17_run0 := by decide +kernel

private def box12864_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram17_run0.bind (run row12864Orientation.signs 10 0x75a1758187b085b08590815090b8b09890765164))).map Grid.toRows)
private def box12864_0_gram17_run32 : Option (Grid 12) := box12864_0_gram17_run32Rows.map Grid.ofRows
private theorem box12864_0_gram17_run32_eq : (box12864_0_gram17_run0.bind (run row12864Orientation.signs 10 0x75a1758187b085b08590815090b8b09890765164)) = box12864_0_gram17_run32 := by decide +kernel

private theorem box12864_0_gram17_run : box12864_0_gram15_right.bind (run row12864Orientation.signs 42 0x75a1758187b085b08590815090b8b0989076516487b35163b04360435362b0627062506272a1904160414031402121402130432061a79764b3646173604332414031432063a774a642656194a6544031a3214320) = box12864_0_gram17_run32 :=
  run_from_eq row12864Orientation.signs 32 10 0x75a1758187b085b08590815090b8b0989076516487b35163b04360435362b0627062506272a1904160414031402121402130432061a79764b3646173604332414031432063a774a642656194a6544031a3214320 box12864_0_gram17_run0_eq (box12864_0_gram17_run32_eq)

def box12864_0_gram17 : Tree 12 := .close 42 0x75a1758187b085b08590815090b8b0989076516487b35163b04360435362b0627062506272a1904160414031402121402130432061a79764b3646173604332414031432063a774a642656194a6544031a3214320
private theorem box12864_0_gram17_checked : box12864_0_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box12864_0_gram17_run (by decide +kernel)

def box12864_0_gram15 : Tree 12 := .split 30 0x3241403121304320324140312130432032414031213043203241403121303241213032412130324121304320324140312130b9523241432042b6b265 4 6 (-37428308195352) box12864_0_gram16 box12864_0_gram17
private theorem box12864_0_gram15_checked : box12864_0_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box12864_0_gram15_run box12864_0_gram15_left_eq box12864_0_gram15_right_eq box12864_0_gram16_checked box12864_0_gram17_checked

def box12864_0_gram13 : Tree 12 := .split 0 0x0 5 6 (58946565276177) box12864_0_gram14 box12864_0_gram15
private theorem box12864_0_gram13_checked : box12864_0_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_0_gram13_run box12864_0_gram13_left_eq box12864_0_gram13_right_eq box12864_0_gram14_checked box12864_0_gram15_checked

def box12864_0_gram7 : Tree 12 := .split 0 0x0 4 6 (-61246738316794) box12864_0_gram8 box12864_0_gram13
private theorem box12864_0_gram7_checked : box12864_0_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_0_gram7_run box12864_0_gram7_left_eq box12864_0_gram7_right_eq box12864_0_gram8_checked box12864_0_gram13_checked

private def box12864_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram6_right.bind (run row12864Orientation.signs 3 0x612086956052))).map Grid.toRows)
private def box12864_0_gram18_run0 : Option (Grid 12) := box12864_0_gram18_run0Rows.map Grid.ofRows
private theorem box12864_0_gram18_run0_eq : (box12864_0_gram6_right.bind (run row12864Orientation.signs 3 0x612086956052)) = box12864_0_gram18_run0 := by decide +kernel

private theorem box12864_0_gram18_run : box12864_0_gram6_right.bind (run row12864Orientation.signs 3 0x612086956052) = box12864_0_gram18_run0 :=
  box12864_0_gram18_run0_eq

private def box12864_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram18_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box12864_0_gram18_left : Option (Grid 12) := box12864_0_gram18_leftRows.map Grid.ofRows
private theorem box12864_0_gram18_left_eq : splitChild? row12864Orientation.signs box12864_0_gram18_run0 0 0 4 6 (-61246738316794) false = box12864_0_gram18_left := by decide +kernel

private def box12864_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram18_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box12864_0_gram18_right : Option (Grid 12) := box12864_0_gram18_rightRows.map Grid.ofRows
private theorem box12864_0_gram18_right_eq : splitChild? row12864Orientation.signs box12864_0_gram18_run0 0 0 4 6 (-61246738316794) true = box12864_0_gram18_right := by decide +kernel

private def box12864_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram18_left.bind (run row12864Orientation.signs 22 0x6372635272a17261213032102176619491a261a25362615272a1a6712130321021a965a46194a9645364a654))).map Grid.toRows)
private def box12864_0_gram19_run0 : Option (Grid 12) := box12864_0_gram19_run0Rows.map Grid.ofRows
private theorem box12864_0_gram19_run0_eq : (box12864_0_gram18_left.bind (run row12864Orientation.signs 22 0x6372635272a17261213032102176619491a261a25362615272a1a6712130321021a965a46194a9645364a654)) = box12864_0_gram19_run0 := by decide +kernel

private theorem box12864_0_gram19_run : box12864_0_gram18_left.bind (run row12864Orientation.signs 22 0x6372635272a17261213032102176619491a261a25362615272a1a6712130321021a965a46194a9645364a654) = box12864_0_gram19_run0 :=
  box12864_0_gram19_run0_eq

def box12864_0_gram19 : Tree 12 := .close 22 0x6372635272a17261213032102176619491a261a25362615272a1a6712130321021a965a46194a9645364a654
private theorem box12864_0_gram19_checked : box12864_0_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box12864_0_gram19_run (by decide +kernel)

private def box12864_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram18_right.bind (run row12864Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box12864_0_gram20_run0 : Option (Grid 12) := box12864_0_gram20_run0Rows.map Grid.ofRows
private theorem box12864_0_gram20_run0_eq : (box12864_0_gram18_right.bind (run row12864Orientation.signs 1 0x65a4)) = box12864_0_gram20_run0 := by decide +kernel

private theorem box12864_0_gram20_run : box12864_0_gram18_right.bind (run row12864Orientation.signs 1 0x65a4) = box12864_0_gram20_run0 :=
  box12864_0_gram20_run0_eq

private def box12864_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram20_run0 0 0 5 6 (142287938624628) false).map Grid.toRows)
private def box12864_0_gram20_left : Option (Grid 12) := box12864_0_gram20_leftRows.map Grid.ofRows
private theorem box12864_0_gram20_left_eq : splitChild? row12864Orientation.signs box12864_0_gram20_run0 0 0 5 6 (142287938624628) false = box12864_0_gram20_left := by decide +kernel

private def box12864_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram20_run0 0 0 5 6 (142287938624628) true).map Grid.toRows)
private def box12864_0_gram20_right : Option (Grid 12) := box12864_0_gram20_rightRows.map Grid.ofRows
private theorem box12864_0_gram20_right_eq : splitChild? row12864Orientation.signs box12864_0_gram20_run0 0 0 5 6 (142287938624628) true = box12864_0_gram20_right := by decide +kernel

private def box12864_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram20_left.bind (run row12864Orientation.signs 4 0xb1a285b682b6b265))).map Grid.toRows)
private def box12864_0_gram21_run0 : Option (Grid 12) := box12864_0_gram21_run0Rows.map Grid.ofRows
private theorem box12864_0_gram21_run0_eq : (box12864_0_gram20_left.bind (run row12864Orientation.signs 4 0xb1a285b682b6b265)) = box12864_0_gram21_run0 := by decide +kernel

private theorem box12864_0_gram21_run : box12864_0_gram20_left.bind (run row12864Orientation.signs 4 0xb1a285b682b6b265) = box12864_0_gram21_run0 :=
  box12864_0_gram21_run0_eq

private def box12864_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram21_run0 0 0 4 6 (-37428308195352) false).map Grid.toRows)
private def box12864_0_gram21_left : Option (Grid 12) := box12864_0_gram21_leftRows.map Grid.ofRows
private theorem box12864_0_gram21_left_eq : splitChild? row12864Orientation.signs box12864_0_gram21_run0 0 0 4 6 (-37428308195352) false = box12864_0_gram21_left := by decide +kernel

private def box12864_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_0_gram21_run0 0 0 4 6 (-37428308195352) true).map Grid.toRows)
private def box12864_0_gram21_right : Option (Grid 12) := box12864_0_gram21_rightRows.map Grid.ofRows
private theorem box12864_0_gram21_right_eq : splitChild? row12864Orientation.signs box12864_0_gram21_run0 0 0 4 6 (-37428308195352) true = box12864_0_gram21_right := by decide +kernel

private def box12864_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram21_left.bind (run row12864Orientation.signs 17 0x65212130321051b721a661945164b1a291a261a2a67121303210217661b46194a654))).map Grid.toRows)
private def box12864_0_gram22_run0 : Option (Grid 12) := box12864_0_gram22_run0Rows.map Grid.ofRows
private theorem box12864_0_gram22_run0_eq : (box12864_0_gram21_left.bind (run row12864Orientation.signs 17 0x65212130321051b721a661945164b1a291a261a2a67121303210217661b46194a654)) = box12864_0_gram22_run0 := by decide +kernel

private theorem box12864_0_gram22_run : box12864_0_gram21_left.bind (run row12864Orientation.signs 17 0x65212130321051b721a661945164b1a291a261a2a67121303210217661b46194a654) = box12864_0_gram22_run0 :=
  box12864_0_gram22_run0_eq

def box12864_0_gram22 : Tree 12 := .close 17 0x65212130321051b721a661945164b1a291a261a2a67121303210217661b46194a654
private theorem box12864_0_gram22_checked : box12864_0_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_0_gram22_run (by decide +kernel)

private def box12864_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram21_right.bind (run row12864Orientation.signs 32 0x5073705353627062506275a1758063405120321085b686b58695218385738753604381a25362506275a172a132414031214082302130432051b76395a8736043b1a2536232414031213043206395536232414031a3214021213043206395536232414031213043204265a89232414031432042b6a9645364a654))).map Grid.toRows)
private def box12864_0_gram23_run0 : Option (Grid 12) := box12864_0_gram23_run0Rows.map Grid.ofRows
private theorem box12864_0_gram23_run0_eq : (box12864_0_gram21_right.bind (run row12864Orientation.signs 32 0x5073705353627062506275a1758063405120321085b686b58695218385738753604381a25362506275a172a132414031214082302130432051b76395a8736043b1a2536232414031213043206395536232414031a3214021213043206395536232414031213043204265a89232414031432042b6a9645364a654)) = box12864_0_gram23_run0 := by decide +kernel

private def box12864_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram23_run0.bind (run row12864Orientation.signs 29 0x5073705353627062506275a1758063405120321085b686b58695218385738753604381a25362506275a172a132414031214082302130432051b7))).map Grid.toRows)
private def box12864_0_gram23_run32 : Option (Grid 12) := box12864_0_gram23_run32Rows.map Grid.ofRows
private theorem box12864_0_gram23_run32_eq : (box12864_0_gram23_run0.bind (run row12864Orientation.signs 29 0x5073705353627062506275a1758063405120321085b686b58695218385738753604381a25362506275a172a132414031214082302130432051b7)) = box12864_0_gram23_run32 := by decide +kernel

private theorem box12864_0_gram23_run : box12864_0_gram21_right.bind (run row12864Orientation.signs 61 0x5073705353627062506275a1758063405120321085b686b58695218385738753604381a25362506275a172a132414031214082302130432051b76395a8736043b1a2536232414031213043206395536232414031a3214021213043206395536232414031213043204265a89232414031432042b6a9645364a654) = box12864_0_gram23_run32 :=
  run_from_eq row12864Orientation.signs 32 29 0x5073705353627062506275a1758063405120321085b686b58695218385738753604381a25362506275a172a132414031214082302130432051b76395a8736043b1a2536232414031213043206395536232414031a3214021213043206395536232414031213043204265a89232414031432042b6a9645364a654 box12864_0_gram23_run0_eq (box12864_0_gram23_run32_eq)

def box12864_0_gram23 : Tree 12 := .close 61 0x5073705353627062506275a1758063405120321085b686b58695218385738753604381a25362506275a172a132414031214082302130432051b76395a8736043b1a2536232414031213043206395536232414031a3214021213043206395536232414031213043204265a89232414031432042b6a9645364a654
private theorem box12864_0_gram23_checked : box12864_0_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_0_gram23_run (by decide +kernel)

def box12864_0_gram21 : Tree 12 := .split 4 0xb1a285b682b6b265 4 6 (-37428308195352) box12864_0_gram22 box12864_0_gram23
private theorem box12864_0_gram21_checked : box12864_0_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_0_gram21_run box12864_0_gram21_left_eq box12864_0_gram21_right_eq box12864_0_gram22_checked box12864_0_gram23_checked

private def box12864_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_0_gram20_right.bind (run row12864Orientation.signs 23 0x71b881b7b1838173b1a2b3422130321042ba43b7b387218782b642b6879672b5b2a58695ba7597657465b2657562))).map Grid.toRows)
private def box12864_0_gram24_run0 : Option (Grid 12) := box12864_0_gram24_run0Rows.map Grid.ofRows
private theorem box12864_0_gram24_run0_eq : (box12864_0_gram20_right.bind (run row12864Orientation.signs 23 0x71b881b7b1838173b1a2b3422130321042ba43b7b387218782b642b6879672b5b2a58695ba7597657465b2657562)) = box12864_0_gram24_run0 := by decide +kernel

private theorem box12864_0_gram24_run : box12864_0_gram20_right.bind (run row12864Orientation.signs 23 0x71b881b7b1838173b1a2b3422130321042ba43b7b387218782b642b6879672b5b2a58695ba7597657465b2657562) = box12864_0_gram24_run0 :=
  box12864_0_gram24_run0_eq

def box12864_0_gram24 : Tree 12 := .close 23 0x71b881b7b1838173b1a2b3422130321042ba43b7b387218782b642b6879672b5b2a58695ba7597657465b2657562
private theorem box12864_0_gram24_checked : box12864_0_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box12864_0_gram24_run (by decide +kernel)

def box12864_0_gram20 : Tree 12 := .split 1 0x65a4 5 6 (142287938624628) box12864_0_gram21 box12864_0_gram24
private theorem box12864_0_gram20_checked : box12864_0_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box12864_0_gram20_run box12864_0_gram20_left_eq box12864_0_gram20_right_eq box12864_0_gram21_checked box12864_0_gram24_checked

def box12864_0_gram18 : Tree 12 := .split 3 0x612086956052 4 6 (-61246738316794) box12864_0_gram19 box12864_0_gram20
private theorem box12864_0_gram18_checked : box12864_0_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_0_gram18_run box12864_0_gram18_left_eq box12864_0_gram18_right_eq box12864_0_gram19_checked box12864_0_gram20_checked

def box12864_0_gram6 : Tree 12 := .split 0 0x0 5 6 (104283252478444) box12864_0_gram7 box12864_0_gram18
private theorem box12864_0_gram6_checked : box12864_0_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_0_gram6_run box12864_0_gram6_left_eq box12864_0_gram6_right_eq box12864_0_gram7_checked box12864_0_gram18_checked

def box12864_0_gram0 : Tree 12 := .split 19 0x91a22130321074a572a12130321075baba752130321075ba85b7829563b4b173403121303210 4 6 (-108883598559678) box12864_0_gram1 box12864_0_gram6
private theorem box12864_0_gram0_checked : box12864_0_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_0_start = true :=
  Tree.checkToFrom_split_eq box12864_0_gram0_run box12864_0_gram0_left_eq box12864_0_gram0_right_eq box12864_0_gram1_checked box12864_0_gram6_checked

def box12864_0 : CoherenceTree 12 := .box box12864_0_gram0

theorem box12864_0_checked : box12864_0.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12864_0_gram0)
    box12864_0_start_eq box12864_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
