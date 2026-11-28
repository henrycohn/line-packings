module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27087_6_start : Option (Grid 12) := box27087_6_startRows.map Grid.ofRows
private theorem box27087_6_start_eq : (some (angleStart row27087Pattern row27087Cuts (206004498580110, 206373934487043))) = box27087_6_start := by decide +kernel

private def box27087_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_start.bind (run row27087Orientation.signs 10 0x3210a2532150321050212150a043615282719041))).map Grid.toRows)
private def box27087_6_gram0_run0 : Option (Grid 12) := box27087_6_gram0_run0Rows.map Grid.ofRows
private theorem box27087_6_gram0_run0_eq : (box27087_6_start.bind (run row27087Orientation.signs 10 0x3210a2532150321050212150a043615282719041)) = box27087_6_gram0_run0 := by decide +kernel

private theorem box27087_6_gram0_run : box27087_6_start.bind (run row27087Orientation.signs 10 0x3210a2532150321050212150a043615282719041) = box27087_6_gram0_run0 :=
  box27087_6_gram0_run0_eq

private def box27087_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram0_run0 0 0 3 7 (113219021286510) false).map Grid.toRows)
private def box27087_6_gram0_left : Option (Grid 12) := box27087_6_gram0_leftRows.map Grid.ofRows
private theorem box27087_6_gram0_left_eq : splitChild? row27087Orientation.signs box27087_6_gram0_run0 0 0 3 7 (113219021286510) false = box27087_6_gram0_left := by decide +kernel

private def box27087_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram0_run0 0 0 3 7 (113219021286510) true).map Grid.toRows)
private def box27087_6_gram0_right : Option (Grid 12) := box27087_6_gram0_rightRows.map Grid.ofRows
private theorem box27087_6_gram0_right_eq : splitChild? row27087Orientation.signs box27087_6_gram0_run0 0 0 3 7 (113219021286510) true = box27087_6_gram0_right := by decide +kernel

private theorem box27087_6_gram1_run : box27087_6_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_6_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_6_gram0_left

private def box27087_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram0_left 0 0 0 7 (109591245632751) false).map Grid.toRows)
private def box27087_6_gram1_left : Option (Grid 12) := box27087_6_gram1_leftRows.map Grid.ofRows
private theorem box27087_6_gram1_left_eq : splitChild? row27087Orientation.signs box27087_6_gram0_left 0 0 0 7 (109591245632751) false = box27087_6_gram1_left := by decide +kernel

private def box27087_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram0_left 0 0 0 7 (109591245632751) true).map Grid.toRows)
private def box27087_6_gram1_right : Option (Grid 12) := box27087_6_gram1_rightRows.map Grid.ofRows
private theorem box27087_6_gram1_right_eq : splitChild? row27087Orientation.signs box27087_6_gram0_left 0 0 0 7 (109591245632751) true = box27087_6_gram1_right := by decide +kernel

private theorem box27087_6_gram2_run : box27087_6_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_6_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_6_gram1_left

private def box27087_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram1_left 0 0 3 7 (66641564686244) false).map Grid.toRows)
private def box27087_6_gram2_left : Option (Grid 12) := box27087_6_gram2_leftRows.map Grid.ofRows
private theorem box27087_6_gram2_left_eq : splitChild? row27087Orientation.signs box27087_6_gram1_left 0 0 3 7 (66641564686244) false = box27087_6_gram2_left := by decide +kernel

private def box27087_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram1_left 0 0 3 7 (66641564686244) true).map Grid.toRows)
private def box27087_6_gram2_right : Option (Grid 12) := box27087_6_gram2_rightRows.map Grid.ofRows
private theorem box27087_6_gram2_right_eq : splitChild? row27087Orientation.signs box27087_6_gram1_left 0 0 3 7 (66641564686244) true = box27087_6_gram2_right := by decide +kernel

private def box27087_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram2_left.bind (run row27087Orientation.signs 12 0xa5425421423021303210a573a273423153214230213032a7))).map Grid.toRows)
private def box27087_6_gram3_run0 : Option (Grid 12) := box27087_6_gram3_run0Rows.map Grid.ofRows
private theorem box27087_6_gram3_run0_eq : (box27087_6_gram2_left.bind (run row27087Orientation.signs 12 0xa5425421423021303210a573a273423153214230213032a7)) = box27087_6_gram3_run0 := by decide +kernel

private theorem box27087_6_gram3_run : box27087_6_gram2_left.bind (run row27087Orientation.signs 12 0xa5425421423021303210a573a273423153214230213032a7) = box27087_6_gram3_run0 :=
  box27087_6_gram3_run0_eq

def box27087_6_gram3 : Tree 12 := .close 12 0xa5425421423021303210a573a273423153214230213032a7
private theorem box27087_6_gram3_checked : box27087_6_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_6_gram3_run (by decide +kernel)

private theorem box27087_6_gram4_run : box27087_6_gram2_right.bind (run row27087Orientation.signs 0 0x0) = box27087_6_gram2_right :=
  run_from_zero row27087Orientation.signs 0 box27087_6_gram2_right

private def box27087_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram2_right 0 0 0 7 (64827676859364) false).map Grid.toRows)
private def box27087_6_gram4_left : Option (Grid 12) := box27087_6_gram4_leftRows.map Grid.ofRows
private theorem box27087_6_gram4_left_eq : splitChild? row27087Orientation.signs box27087_6_gram2_right 0 0 0 7 (64827676859364) false = box27087_6_gram4_left := by decide +kernel

private def box27087_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram2_right 0 0 0 7 (64827676859364) true).map Grid.toRows)
private def box27087_6_gram4_right : Option (Grid 12) := box27087_6_gram4_rightRows.map Grid.ofRows
private theorem box27087_6_gram4_right_eq : splitChild? row27087Orientation.signs box27087_6_gram2_right 0 0 0 7 (64827676859364) true = box27087_6_gram4_right := by decide +kernel

private def box27087_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270))).map Grid.toRows)
private def box27087_6_gram5_run0 : Option (Grid 12) := box27087_6_gram5_run0Rows.map Grid.ofRows
private theorem box27087_6_gram5_run0_eq : (box27087_6_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270)) = box27087_6_gram5_run0 := by decide +kernel

private theorem box27087_6_gram5_run : box27087_6_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270) = box27087_6_gram5_run0 :=
  box27087_6_gram5_run0_eq

def box27087_6_gram5 : Tree 12 := .close 10 0xa073a043a372a072703273203210a25321303270
private theorem box27087_6_gram5_checked : box27087_6_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_6_gram5_run (by decide +kernel)

private def box27087_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram4_right.bind (run row27087Orientation.signs 3 0x74a0a0727430))).map Grid.toRows)
private def box27087_6_gram6_run0 : Option (Grid 12) := box27087_6_gram6_run0Rows.map Grid.ofRows
private theorem box27087_6_gram6_run0_eq : (box27087_6_gram4_right.bind (run row27087Orientation.signs 3 0x74a0a0727430)) = box27087_6_gram6_run0 := by decide +kernel

private theorem box27087_6_gram6_run : box27087_6_gram4_right.bind (run row27087Orientation.signs 3 0x74a0a0727430) = box27087_6_gram6_run0 :=
  box27087_6_gram6_run0_eq

private def box27087_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram6_run0 0 0 0 7 (87209461246057) false).map Grid.toRows)
private def box27087_6_gram6_left : Option (Grid 12) := box27087_6_gram6_leftRows.map Grid.ofRows
private theorem box27087_6_gram6_left_eq : splitChild? row27087Orientation.signs box27087_6_gram6_run0 0 0 0 7 (87209461246057) false = box27087_6_gram6_left := by decide +kernel

private def box27087_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram6_run0 0 0 0 7 (87209461246057) true).map Grid.toRows)
private def box27087_6_gram6_right : Option (Grid 12) := box27087_6_gram6_rightRows.map Grid.ofRows
private theorem box27087_6_gram6_right_eq : splitChild? row27087Orientation.signs box27087_6_gram6_run0 0 0 0 7 (87209461246057) true = box27087_6_gram6_right := by decide +kernel

private def box27087_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram6_left.bind (run row27087Orientation.signs 5 0x70a4a073a07274a07430))).map Grid.toRows)
private def box27087_6_gram7_run0 : Option (Grid 12) := box27087_6_gram7_run0Rows.map Grid.ofRows
private theorem box27087_6_gram7_run0_eq : (box27087_6_gram6_left.bind (run row27087Orientation.signs 5 0x70a4a073a07274a07430)) = box27087_6_gram7_run0 := by decide +kernel

private theorem box27087_6_gram7_run : box27087_6_gram6_left.bind (run row27087Orientation.signs 5 0x70a4a073a07274a07430) = box27087_6_gram7_run0 :=
  box27087_6_gram7_run0_eq

def box27087_6_gram7 : Tree 12 := .close 5 0x70a4a073a07274a07430
private theorem box27087_6_gram7_checked : box27087_6_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_6_gram7_run (by decide +kernel)

private def box27087_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram6_right.bind (run row27087Orientation.signs 4 0xa074a07373407430))).map Grid.toRows)
private def box27087_6_gram8_run0 : Option (Grid 12) := box27087_6_gram8_run0Rows.map Grid.ofRows
private theorem box27087_6_gram8_run0_eq : (box27087_6_gram6_right.bind (run row27087Orientation.signs 4 0xa074a07373407430)) = box27087_6_gram8_run0 := by decide +kernel

private theorem box27087_6_gram8_run : box27087_6_gram6_right.bind (run row27087Orientation.signs 4 0xa074a07373407430) = box27087_6_gram8_run0 :=
  box27087_6_gram8_run0_eq

def box27087_6_gram8 : Tree 12 := .close 4 0xa074a07373407430
private theorem box27087_6_gram8_checked : box27087_6_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27087_6_gram8_run (by decide +kernel)

def box27087_6_gram6 : Tree 12 := .split 3 0x74a0a0727430 0 7 (87209461246057) box27087_6_gram7 box27087_6_gram8
private theorem box27087_6_gram6_checked : box27087_6_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_6_gram6_run box27087_6_gram6_left_eq box27087_6_gram6_right_eq box27087_6_gram7_checked box27087_6_gram8_checked

def box27087_6_gram4 : Tree 12 := .split 0 0x0 0 7 (64827676859364) box27087_6_gram5 box27087_6_gram6
private theorem box27087_6_gram4_checked : box27087_6_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_6_gram4_run box27087_6_gram4_left_eq box27087_6_gram4_right_eq box27087_6_gram5_checked box27087_6_gram6_checked

def box27087_6_gram2 : Tree 12 := .split 0 0x0 3 7 (66641564686244) box27087_6_gram3 box27087_6_gram4
private theorem box27087_6_gram2_checked : box27087_6_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_6_gram2_run box27087_6_gram2_left_eq box27087_6_gram2_right_eq box27087_6_gram3_checked box27087_6_gram4_checked

private def box27087_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram1_right.bind (run row27087Orientation.signs 4 0x80a3a07270919740))).map Grid.toRows)
private def box27087_6_gram9_run0 : Option (Grid 12) := box27087_6_gram9_run0Rows.map Grid.ofRows
private theorem box27087_6_gram9_run0_eq : (box27087_6_gram1_right.bind (run row27087Orientation.signs 4 0x80a3a07270919740)) = box27087_6_gram9_run0 := by decide +kernel

private theorem box27087_6_gram9_run : box27087_6_gram1_right.bind (run row27087Orientation.signs 4 0x80a3a07270919740) = box27087_6_gram9_run0 :=
  box27087_6_gram9_run0_eq

private def box27087_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram9_run0 0 0 3 7 (66641564686244) false).map Grid.toRows)
private def box27087_6_gram9_left : Option (Grid 12) := box27087_6_gram9_leftRows.map Grid.ofRows
private theorem box27087_6_gram9_left_eq : splitChild? row27087Orientation.signs box27087_6_gram9_run0 0 0 3 7 (66641564686244) false = box27087_6_gram9_left := by decide +kernel

private def box27087_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram9_run0 0 0 3 7 (66641564686244) true).map Grid.toRows)
private def box27087_6_gram9_right : Option (Grid 12) := box27087_6_gram9_rightRows.map Grid.ofRows
private theorem box27087_6_gram9_right_eq : splitChild? row27087Orientation.signs box27087_6_gram9_run0 0 0 3 7 (66641564686244) true = box27087_6_gram9_right := by decide +kernel

private def box27087_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram9_left.bind (run row27087Orientation.signs 6 0x20a770a3a08370838073a253))).map Grid.toRows)
private def box27087_6_gram10_run0 : Option (Grid 12) := box27087_6_gram10_run0Rows.map Grid.ofRows
private theorem box27087_6_gram10_run0_eq : (box27087_6_gram9_left.bind (run row27087Orientation.signs 6 0x20a770a3a08370838073a253)) = box27087_6_gram10_run0 := by decide +kernel

private theorem box27087_6_gram10_run : box27087_6_gram9_left.bind (run row27087Orientation.signs 6 0x20a770a3a08370838073a253) = box27087_6_gram10_run0 :=
  box27087_6_gram10_run0_eq

def box27087_6_gram10 : Tree 12 := .close 6 0x20a770a3a08370838073a253
private theorem box27087_6_gram10_checked : box27087_6_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box27087_6_gram10_run (by decide +kernel)

private def box27087_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram9_right.bind (run row27087Orientation.signs 5 0xa2533270709197817130))).map Grid.toRows)
private def box27087_6_gram11_run0 : Option (Grid 12) := box27087_6_gram11_run0Rows.map Grid.ofRows
private theorem box27087_6_gram11_run0_eq : (box27087_6_gram9_right.bind (run row27087Orientation.signs 5 0xa2533270709197817130)) = box27087_6_gram11_run0 := by decide +kernel

private theorem box27087_6_gram11_run : box27087_6_gram9_right.bind (run row27087Orientation.signs 5 0xa2533270709197817130) = box27087_6_gram11_run0 :=
  box27087_6_gram11_run0_eq

private def box27087_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram11_run0 0 0 0 7 (151937655765950) false).map Grid.toRows)
private def box27087_6_gram11_left : Option (Grid 12) := box27087_6_gram11_leftRows.map Grid.ofRows
private theorem box27087_6_gram11_left_eq : splitChild? row27087Orientation.signs box27087_6_gram11_run0 0 0 0 7 (151937655765950) false = box27087_6_gram11_left := by decide +kernel

private def box27087_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram11_run0 0 0 0 7 (151937655765950) true).map Grid.toRows)
private def box27087_6_gram11_right : Option (Grid 12) := box27087_6_gram11_rightRows.map Grid.ofRows
private theorem box27087_6_gram11_right_eq : splitChild? row27087Orientation.signs box27087_6_gram11_run0 0 0 0 7 (151937655765950) true = box27087_6_gram11_right := by decide +kernel

private def box27087_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram11_left.bind (run row27087Orientation.signs 7 0x817071a4a140a13080a3a0727430))).map Grid.toRows)
private def box27087_6_gram12_run0 : Option (Grid 12) := box27087_6_gram12_run0Rows.map Grid.ofRows
private theorem box27087_6_gram12_run0_eq : (box27087_6_gram11_left.bind (run row27087Orientation.signs 7 0x817071a4a140a13080a3a0727430)) = box27087_6_gram12_run0 := by decide +kernel

private theorem box27087_6_gram12_run : box27087_6_gram11_left.bind (run row27087Orientation.signs 7 0x817071a4a140a13080a3a0727430) = box27087_6_gram12_run0 :=
  box27087_6_gram12_run0_eq

def box27087_6_gram12 : Tree 12 := .close 7 0x817071a4a140a13080a3a0727430
private theorem box27087_6_gram12_checked : box27087_6_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_6_gram12_run (by decide +kernel)

private def box27087_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram11_right.bind (run row27087Orientation.signs 5 0x732032a7a253a5323270))).map Grid.toRows)
private def box27087_6_gram13_run0 : Option (Grid 12) := box27087_6_gram13_run0Rows.map Grid.ofRows
private theorem box27087_6_gram13_run0_eq : (box27087_6_gram11_right.bind (run row27087Orientation.signs 5 0x732032a7a253a5323270)) = box27087_6_gram13_run0 := by decide +kernel

private theorem box27087_6_gram13_run : box27087_6_gram11_right.bind (run row27087Orientation.signs 5 0x732032a7a253a5323270) = box27087_6_gram13_run0 :=
  box27087_6_gram13_run0_eq

def box27087_6_gram13 : Tree 12 := .close 5 0x732032a7a253a5323270
private theorem box27087_6_gram13_checked : box27087_6_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27087_6_gram13_run (by decide +kernel)

def box27087_6_gram11 : Tree 12 := .split 5 0xa2533270709197817130 0 7 (151937655765950) box27087_6_gram12 box27087_6_gram13
private theorem box27087_6_gram11_checked : box27087_6_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27087_6_gram11_run box27087_6_gram11_left_eq box27087_6_gram11_right_eq box27087_6_gram12_checked box27087_6_gram13_checked

def box27087_6_gram9 : Tree 12 := .split 4 0x80a3a07270919740 3 7 (66641564686244) box27087_6_gram10 box27087_6_gram11
private theorem box27087_6_gram9_checked : box27087_6_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_6_gram9_run box27087_6_gram9_left_eq box27087_6_gram9_right_eq box27087_6_gram10_checked box27087_6_gram11_checked

def box27087_6_gram1 : Tree 12 := .split 0 0x0 0 7 (109591245632751) box27087_6_gram2 box27087_6_gram9
private theorem box27087_6_gram1_checked : box27087_6_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_6_gram1_run box27087_6_gram1_left_eq box27087_6_gram1_right_eq box27087_6_gram2_checked box27087_6_gram9_checked

private def box27087_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram0_right.bind (run row27087Orientation.signs 4 0x4231421021303275))).map Grid.toRows)
private def box27087_6_gram14_run0 : Option (Grid 12) := box27087_6_gram14_run0Rows.map Grid.ofRows
private theorem box27087_6_gram14_run0_eq : (box27087_6_gram0_right.bind (run row27087Orientation.signs 4 0x4231421021303275)) = box27087_6_gram14_run0 := by decide +kernel

private theorem box27087_6_gram14_run : box27087_6_gram0_right.bind (run row27087Orientation.signs 4 0x4231421021303275) = box27087_6_gram14_run0 :=
  box27087_6_gram14_run0_eq

private def box27087_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram14_run0 0 0 0 7 (118129479224078) false).map Grid.toRows)
private def box27087_6_gram14_left : Option (Grid 12) := box27087_6_gram14_leftRows.map Grid.ofRows
private theorem box27087_6_gram14_left_eq : splitChild? row27087Orientation.signs box27087_6_gram14_run0 0 0 0 7 (118129479224078) false = box27087_6_gram14_left := by decide +kernel

private def box27087_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram14_run0 0 0 0 7 (118129479224078) true).map Grid.toRows)
private def box27087_6_gram14_right : Option (Grid 12) := box27087_6_gram14_rightRows.map Grid.ofRows
private theorem box27087_6_gram14_right_eq : splitChild? row27087Orientation.signs box27087_6_gram14_run0 0 0 0 7 (118129479224078) true = box27087_6_gram14_right := by decide +kernel

private def box27087_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram14_left.bind (run row27087Orientation.signs 9 0x213032103270213070323210924021303270))).map Grid.toRows)
private def box27087_6_gram15_run0 : Option (Grid 12) := box27087_6_gram15_run0Rows.map Grid.ofRows
private theorem box27087_6_gram15_run0_eq : (box27087_6_gram14_left.bind (run row27087Orientation.signs 9 0x213032103270213070323210924021303270)) = box27087_6_gram15_run0 := by decide +kernel

private theorem box27087_6_gram15_run : box27087_6_gram14_left.bind (run row27087Orientation.signs 9 0x213032103270213070323210924021303270) = box27087_6_gram15_run0 :=
  box27087_6_gram15_run0_eq

private def box27087_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram15_run0 0 0 0 7 (83059454770161) false).map Grid.toRows)
private def box27087_6_gram15_left : Option (Grid 12) := box27087_6_gram15_leftRows.map Grid.ofRows
private theorem box27087_6_gram15_left_eq : splitChild? row27087Orientation.signs box27087_6_gram15_run0 0 0 0 7 (83059454770161) false = box27087_6_gram15_left := by decide +kernel

private def box27087_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram15_run0 0 0 0 7 (83059454770161) true).map Grid.toRows)
private def box27087_6_gram15_right : Option (Grid 12) := box27087_6_gram15_rightRows.map Grid.ofRows
private theorem box27087_6_gram15_right_eq : splitChild? row27087Orientation.signs box27087_6_gram15_run0 0 0 0 7 (83059454770161) true = box27087_6_gram15_right := by decide +kernel

private def box27087_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram15_left.bind (run row27087Orientation.signs 5 0x31203270703232703210))).map Grid.toRows)
private def box27087_6_gram16_run0 : Option (Grid 12) := box27087_6_gram16_run0Rows.map Grid.ofRows
private theorem box27087_6_gram16_run0_eq : (box27087_6_gram15_left.bind (run row27087Orientation.signs 5 0x31203270703232703210)) = box27087_6_gram16_run0 := by decide +kernel

private theorem box27087_6_gram16_run : box27087_6_gram15_left.bind (run row27087Orientation.signs 5 0x31203270703232703210) = box27087_6_gram16_run0 :=
  box27087_6_gram16_run0_eq

def box27087_6_gram16 : Tree 12 := .close 5 0x31203270703232703210
private theorem box27087_6_gram16_checked : box27087_6_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27087_6_gram16_run (by decide +kernel)

private def box27087_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram15_right.bind (run row27087Orientation.signs 17 0x63203210a17460522130321074a0a1302130321080a350a3a0723270734074307130))).map Grid.toRows)
private def box27087_6_gram17_run0 : Option (Grid 12) := box27087_6_gram17_run0Rows.map Grid.ofRows
private theorem box27087_6_gram17_run0_eq : (box27087_6_gram15_right.bind (run row27087Orientation.signs 17 0x63203210a17460522130321074a0a1302130321080a350a3a0723270734074307130)) = box27087_6_gram17_run0 := by decide +kernel

private theorem box27087_6_gram17_run : box27087_6_gram15_right.bind (run row27087Orientation.signs 17 0x63203210a17460522130321074a0a1302130321080a350a3a0723270734074307130) = box27087_6_gram17_run0 :=
  box27087_6_gram17_run0_eq

private def box27087_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram17_run0 0 0 3 7 (137556354623879) false).map Grid.toRows)
private def box27087_6_gram17_left : Option (Grid 12) := box27087_6_gram17_leftRows.map Grid.ofRows
private theorem box27087_6_gram17_left_eq : splitChild? row27087Orientation.signs box27087_6_gram17_run0 0 0 3 7 (137556354623879) false = box27087_6_gram17_left := by decide +kernel

private def box27087_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram17_run0 0 0 3 7 (137556354623879) true).map Grid.toRows)
private def box27087_6_gram17_right : Option (Grid 12) := box27087_6_gram17_rightRows.map Grid.ofRows
private theorem box27087_6_gram17_right_eq : splitChild? row27087Orientation.signs box27087_6_gram17_run0 0 0 3 7 (137556354623879) true = box27087_6_gram17_right := by decide +kernel

private def box27087_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram17_left.bind (run row27087Orientation.signs 11 0xa041a174814384a074a0a1408620847382738073a041))).map Grid.toRows)
private def box27087_6_gram18_run0 : Option (Grid 12) := box27087_6_gram18_run0Rows.map Grid.ofRows
private theorem box27087_6_gram18_run0_eq : (box27087_6_gram17_left.bind (run row27087Orientation.signs 11 0xa041a174814384a074a0a1408620847382738073a041)) = box27087_6_gram18_run0 := by decide +kernel

private theorem box27087_6_gram18_run : box27087_6_gram17_left.bind (run row27087Orientation.signs 11 0xa041a174814384a074a0a1408620847382738073a041) = box27087_6_gram18_run0 :=
  box27087_6_gram18_run0_eq

private def box27087_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram18_run0 0 0 0 7 (100594466997119) false).map Grid.toRows)
private def box27087_6_gram18_left : Option (Grid 12) := box27087_6_gram18_leftRows.map Grid.ofRows
private theorem box27087_6_gram18_left_eq : splitChild? row27087Orientation.signs box27087_6_gram18_run0 0 0 0 7 (100594466997119) false = box27087_6_gram18_left := by decide +kernel

private def box27087_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram18_run0 0 0 0 7 (100594466997119) true).map Grid.toRows)
private def box27087_6_gram18_right : Option (Grid 12) := box27087_6_gram18_rightRows.map Grid.ofRows
private theorem box27087_6_gram18_right_eq : splitChild? row27087Orientation.signs box27087_6_gram18_run0 0 0 0 7 (100594466997119) true = box27087_6_gram18_right := by decide +kernel

private def box27087_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram18_left.bind (run row27087Orientation.signs 23 0x926196212130321061a861749281967164718621762174a0a140213061a8827376a2a07297819271a27032707130))).map Grid.toRows)
private def box27087_6_gram19_run0 : Option (Grid 12) := box27087_6_gram19_run0Rows.map Grid.ofRows
private theorem box27087_6_gram19_run0_eq : (box27087_6_gram18_left.bind (run row27087Orientation.signs 23 0x926196212130321061a861749281967164718621762174a0a140213061a8827376a2a07297819271a27032707130)) = box27087_6_gram19_run0 := by decide +kernel

private theorem box27087_6_gram19_run : box27087_6_gram18_left.bind (run row27087Orientation.signs 23 0x926196212130321061a861749281967164718621762174a0a140213061a8827376a2a07297819271a27032707130) = box27087_6_gram19_run0 :=
  box27087_6_gram19_run0_eq

def box27087_6_gram19 : Tree 12 := .close 23 0x926196212130321061a861749281967164718621762174a0a140213061a8827376a2a07297819271a27032707130
private theorem box27087_6_gram19_checked : box27087_6_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27087_6_gram19_run (by decide +kernel)

private def box27087_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram18_right.bind (run row27087Orientation.signs 30 0x91629281967176212130321061a892b6b2a69174ba5381439781862184a074a0a2708270a140a5302130862061a880738143a0728470a27032707130))).map Grid.toRows)
private def box27087_6_gram20_run0 : Option (Grid 12) := box27087_6_gram20_run0Rows.map Grid.ofRows
private theorem box27087_6_gram20_run0_eq : (box27087_6_gram18_right.bind (run row27087Orientation.signs 30 0x91629281967176212130321061a892b6b2a69174ba5381439781862184a074a0a2708270a140a5302130862061a880738143a0728470a27032707130)) = box27087_6_gram20_run0 := by decide +kernel

private theorem box27087_6_gram20_run : box27087_6_gram18_right.bind (run row27087Orientation.signs 30 0x91629281967176212130321061a892b6b2a69174ba5381439781862184a074a0a2708270a140a5302130862061a880738143a0728470a27032707130) = box27087_6_gram20_run0 :=
  box27087_6_gram20_run0_eq

def box27087_6_gram20 : Tree 12 := .close 30 0x91629281967176212130321061a892b6b2a69174ba5381439781862184a074a0a2708270a140a5302130862061a880738143a0728470a27032707130
private theorem box27087_6_gram20_checked : box27087_6_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27087_6_gram20_run (by decide +kernel)

def box27087_6_gram18 : Tree 12 := .split 11 0xa041a174814384a074a0a1408620847382738073a041 0 7 (100594466997119) box27087_6_gram19 box27087_6_gram20
private theorem box27087_6_gram18_checked : box27087_6_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box27087_6_gram18_run box27087_6_gram18_left_eq box27087_6_gram18_right_eq box27087_6_gram19_checked box27087_6_gram20_checked

private def box27087_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram17_right.bind (run row27087Orientation.signs 32 0x9174916261529781928196717621714074307130213061a792b63275b265917465a3a5738273527376538143704353726352978184703270a140714074307130))).map Grid.toRows)
private def box27087_6_gram21_run0 : Option (Grid 12) := box27087_6_gram21_run0Rows.map Grid.ofRows
private theorem box27087_6_gram21_run0_eq : (box27087_6_gram17_right.bind (run row27087Orientation.signs 32 0x9174916261529781928196717621714074307130213061a792b63275b265917465a3a5738273527376538143704353726352978184703270a140714074307130)) = box27087_6_gram21_run0 := by decide +kernel

private theorem box27087_6_gram21_run : box27087_6_gram17_right.bind (run row27087Orientation.signs 32 0x9174916261529781928196717621714074307130213061a792b63275b265917465a3a5738273527376538143704353726352978184703270a140714074307130) = box27087_6_gram21_run0 :=
  box27087_6_gram21_run0_eq

def box27087_6_gram21 : Tree 12 := .close 32 0x9174916261529781928196717621714074307130213061a792b63275b265917465a3a5738273527376538143704353726352978184703270a140714074307130
private theorem box27087_6_gram21_checked : box27087_6_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27087_6_gram21_run (by decide +kernel)

def box27087_6_gram17 : Tree 12 := .split 17 0x63203210a17460522130321074a0a1302130321080a350a3a0723270734074307130 3 7 (137556354623879) box27087_6_gram18 box27087_6_gram21
private theorem box27087_6_gram17_checked : box27087_6_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box27087_6_gram17_run box27087_6_gram17_left_eq box27087_6_gram17_right_eq box27087_6_gram18_checked box27087_6_gram21_checked

def box27087_6_gram15 : Tree 12 := .split 9 0x213032103270213070323210924021303270 0 7 (83059454770161) box27087_6_gram16 box27087_6_gram17
private theorem box27087_6_gram15_checked : box27087_6_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box27087_6_gram15_run box27087_6_gram15_left_eq box27087_6_gram15_right_eq box27087_6_gram16_checked box27087_6_gram17_checked

private def box27087_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram14_right.bind (run row27087Orientation.signs 5 0x60727091978197407130))).map Grid.toRows)
private def box27087_6_gram22_run0 : Option (Grid 12) := box27087_6_gram22_run0Rows.map Grid.ofRows
private theorem box27087_6_gram22_run0_eq : (box27087_6_gram14_right.bind (run row27087Orientation.signs 5 0x60727091978197407130)) = box27087_6_gram22_run0 := by decide +kernel

private theorem box27087_6_gram22_run : box27087_6_gram14_right.bind (run row27087Orientation.signs 5 0x60727091978197407130) = box27087_6_gram22_run0 :=
  box27087_6_gram22_run0_eq

private def box27087_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram22_run0 0 0 0 7 (155205301864492) false).map Grid.toRows)
private def box27087_6_gram22_left : Option (Grid 12) := box27087_6_gram22_leftRows.map Grid.ofRows
private theorem box27087_6_gram22_left_eq : splitChild? row27087Orientation.signs box27087_6_gram22_run0 0 0 0 7 (155205301864492) false = box27087_6_gram22_left := by decide +kernel

private def box27087_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram22_run0 0 0 0 7 (155205301864492) true).map Grid.toRows)
private def box27087_6_gram22_right : Option (Grid 12) := box27087_6_gram22_rightRows.map Grid.ofRows
private theorem box27087_6_gram22_right_eq : splitChild? row27087Orientation.signs box27087_6_gram22_run0 0 0 0 7 (155205301864492) true = box27087_6_gram22_right := by decide +kernel

private def box27087_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram22_left.bind (run row27087Orientation.signs 11 0x54a1a571a041a140a130a17480a350a3a07274307130))).map Grid.toRows)
private def box27087_6_gram23_run0 : Option (Grid 12) := box27087_6_gram23_run0Rows.map Grid.ofRows
private theorem box27087_6_gram23_run0_eq : (box27087_6_gram22_left.bind (run row27087Orientation.signs 11 0x54a1a571a041a140a130a17480a350a3a07274307130)) = box27087_6_gram23_run0 := by decide +kernel

private theorem box27087_6_gram23_run : box27087_6_gram22_left.bind (run row27087Orientation.signs 11 0x54a1a571a041a140a130a17480a350a3a07274307130) = box27087_6_gram23_run0 :=
  box27087_6_gram23_run0_eq

private def box27087_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram23_run0 0 0 3 7 (143590135832228) false).map Grid.toRows)
private def box27087_6_gram23_left : Option (Grid 12) := box27087_6_gram23_leftRows.map Grid.ofRows
private theorem box27087_6_gram23_left_eq : splitChild? row27087Orientation.signs box27087_6_gram23_run0 0 0 3 7 (143590135832228) false = box27087_6_gram23_left := by decide +kernel

private def box27087_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram23_run0 0 0 3 7 (143590135832228) true).map Grid.toRows)
private def box27087_6_gram23_right : Option (Grid 12) := box27087_6_gram23_rightRows.map Grid.ofRows
private theorem box27087_6_gram23_right_eq : splitChild? row27087Orientation.signs box27087_6_gram23_run0 0 0 3 7 (143590135832228) true = box27087_6_gram23_right := by decide +kernel

private def box27087_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram23_left.bind (run row27087Orientation.signs 32 0x61a88270a140862042a781438043a07260529781504184a074a054a0a2808270843081438043a072a04184a0a28082708430a174804384a074a08043a04184a0a174804384a074a08043a072a0415087a17484738073a253a57184a074a03270a140))).map Grid.toRows)
private def box27087_6_gram24_run0 : Option (Grid 12) := box27087_6_gram24_run0Rows.map Grid.ofRows
private theorem box27087_6_gram24_run0_eq : (box27087_6_gram23_left.bind (run row27087Orientation.signs 32 0x61a88270a140862042a781438043a07260529781504184a074a054a0a2808270843081438043a072a04184a0a28082708430a174804384a074a08043a04184a0a174804384a074a08043a072a0415087a17484738073a253a57184a074a03270a140)) = box27087_6_gram24_run0 := by decide +kernel

private def box27087_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram24_run0.bind (run row27087Orientation.signs 17 0x61a88270a140862042a781438043a07260529781504184a074a054a0a28082708430))).map Grid.toRows)
private def box27087_6_gram24_run32 : Option (Grid 12) := box27087_6_gram24_run32Rows.map Grid.ofRows
private theorem box27087_6_gram24_run32_eq : (box27087_6_gram24_run0.bind (run row27087Orientation.signs 17 0x61a88270a140862042a781438043a07260529781504184a074a054a0a28082708430)) = box27087_6_gram24_run32 := by decide +kernel

private theorem box27087_6_gram24_run : box27087_6_gram23_left.bind (run row27087Orientation.signs 49 0x61a88270a140862042a781438043a07260529781504184a074a054a0a2808270843081438043a072a04184a0a28082708430a174804384a074a08043a04184a0a174804384a074a08043a072a0415087a17484738073a253a57184a074a03270a140) = box27087_6_gram24_run32 :=
  run_from_eq row27087Orientation.signs 32 17 0x61a88270a140862042a781438043a07260529781504184a074a054a0a2808270843081438043a072a04184a0a28082708430a174804384a074a08043a04184a0a174804384a074a08043a072a0415087a17484738073a253a57184a074a03270a140 box27087_6_gram24_run0_eq (box27087_6_gram24_run32_eq)

private def box27087_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram24_run32 0 0 0 7 (136667390544285) false).map Grid.toRows)
private def box27087_6_gram24_left : Option (Grid 12) := box27087_6_gram24_leftRows.map Grid.ofRows
private theorem box27087_6_gram24_left_eq : splitChild? row27087Orientation.signs box27087_6_gram24_run32 0 0 0 7 (136667390544285) false = box27087_6_gram24_left := by decide +kernel

private def box27087_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_6_gram24_run32 0 0 0 7 (136667390544285) true).map Grid.toRows)
private def box27087_6_gram24_right : Option (Grid 12) := box27087_6_gram24_rightRows.map Grid.ofRows
private theorem box27087_6_gram24_right_eq : splitChild? row27087Orientation.signs box27087_6_gram24_run32 0 0 0 7 (136667390544285) true = box27087_6_gram24_right := by decide +kernel

private def box27087_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram24_left.bind (run row27087Orientation.signs 28 0x506465735473647263726072746276427691978164715041762154a061a842a750878143a072862174a02180847082704270327071308620))).map Grid.toRows)
private def box27087_6_gram25_run0 : Option (Grid 12) := box27087_6_gram25_run0Rows.map Grid.ofRows
private theorem box27087_6_gram25_run0_eq : (box27087_6_gram24_left.bind (run row27087Orientation.signs 28 0x506465735473647263726072746276427691978164715041762154a061a842a750878143a072862174a02180847082704270327071308620)) = box27087_6_gram25_run0 := by decide +kernel

private theorem box27087_6_gram25_run : box27087_6_gram24_left.bind (run row27087Orientation.signs 28 0x506465735473647263726072746276427691978164715041762154a061a842a750878143a072862174a02180847082704270327071308620) = box27087_6_gram25_run0 :=
  box27087_6_gram25_run0_eq

def box27087_6_gram25 : Tree 12 := .close 28 0x506465735473647263726072746276427691978164715041762154a061a842a750878143a072862174a02180847082704270327071308620
private theorem box27087_6_gram25_checked : box27087_6_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27087_6_gram25_run (by decide +kernel)

private def box27087_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram24_right.bind (run row27087Orientation.signs 24 0x9076906560a465a36372607276427691978190819671a5719571647190714231762174a0218082703270743071307620))).map Grid.toRows)
private def box27087_6_gram26_run0 : Option (Grid 12) := box27087_6_gram26_run0Rows.map Grid.ofRows
private theorem box27087_6_gram26_run0_eq : (box27087_6_gram24_right.bind (run row27087Orientation.signs 24 0x9076906560a465a36372607276427691978190819671a5719571647190714231762174a0218082703270743071307620)) = box27087_6_gram26_run0 := by decide +kernel

private theorem box27087_6_gram26_run : box27087_6_gram24_right.bind (run row27087Orientation.signs 24 0x9076906560a465a36372607276427691978190819671a5719571647190714231762174a0218082703270743071307620) = box27087_6_gram26_run0 :=
  box27087_6_gram26_run0_eq

def box27087_6_gram26 : Tree 12 := .close 24 0x9076906560a465a36372607276427691978190819671a5719571647190714231762174a0218082703270743071307620
private theorem box27087_6_gram26_checked : box27087_6_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box27087_6_gram26_run (by decide +kernel)

def box27087_6_gram24 : Tree 12 := .split 49 0x61a88270a140862042a781438043a07260529781504184a074a054a0a2808270843081438043a072a04184a0a28082708430a174804384a074a08043a04184a0a174804384a074a08043a072a0415087a17484738073a253a57184a074a03270a140 0 7 (136667390544285) box27087_6_gram25 box27087_6_gram26
private theorem box27087_6_gram24_checked : box27087_6_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box27087_6_gram24_run box27087_6_gram24_left_eq box27087_6_gram24_right_eq box27087_6_gram25_checked box27087_6_gram26_checked

private def box27087_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram23_right.bind (run row27087Orientation.signs 29 0x9162615292819671827152719261762196502130321061a792b63275b2659174907465a3a5736352978195713271507121808270743071306320))).map Grid.toRows)
private def box27087_6_gram27_run0 : Option (Grid 12) := box27087_6_gram27_run0Rows.map Grid.ofRows
private theorem box27087_6_gram27_run0_eq : (box27087_6_gram23_right.bind (run row27087Orientation.signs 29 0x9162615292819671827152719261762196502130321061a792b63275b2659174907465a3a5736352978195713271507121808270743071306320)) = box27087_6_gram27_run0 := by decide +kernel

private theorem box27087_6_gram27_run : box27087_6_gram23_right.bind (run row27087Orientation.signs 29 0x9162615292819671827152719261762196502130321061a792b63275b2659174907465a3a5736352978195713271507121808270743071306320) = box27087_6_gram27_run0 :=
  box27087_6_gram27_run0_eq

def box27087_6_gram27 : Tree 12 := .close 29 0x9162615292819671827152719261762196502130321061a792b63275b2659174907465a3a5736352978195713271507121808270743071306320
private theorem box27087_6_gram27_checked : box27087_6_gram27.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box27087_6_gram27_run (by decide +kernel)

def box27087_6_gram23 : Tree 12 := .split 11 0x54a1a571a041a140a130a17480a350a3a07274307130 3 7 (143590135832228) box27087_6_gram24 box27087_6_gram27
private theorem box27087_6_gram23_checked : box27087_6_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27087_6_gram23_run box27087_6_gram23_left_eq box27087_6_gram23_right_eq box27087_6_gram24_checked box27087_6_gram27_checked

private def box27087_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_6_gram22_right.bind (run row27087Orientation.signs 7 0x742042a774314270743071307410))).map Grid.toRows)
private def box27087_6_gram28_run0 : Option (Grid 12) := box27087_6_gram28_run0Rows.map Grid.ofRows
private theorem box27087_6_gram28_run0_eq : (box27087_6_gram22_right.bind (run row27087Orientation.signs 7 0x742042a774314270743071307410)) = box27087_6_gram28_run0 := by decide +kernel

private theorem box27087_6_gram28_run : box27087_6_gram22_right.bind (run row27087Orientation.signs 7 0x742042a774314270743071307410) = box27087_6_gram28_run0 :=
  box27087_6_gram28_run0_eq

def box27087_6_gram28 : Tree 12 := .close 7 0x742042a774314270743071307410
private theorem box27087_6_gram28_checked : box27087_6_gram28.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box27087_6_gram28_run (by decide +kernel)

def box27087_6_gram22 : Tree 12 := .split 5 0x60727091978197407130 0 7 (155205301864492) box27087_6_gram23 box27087_6_gram28
private theorem box27087_6_gram22_checked : box27087_6_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27087_6_gram22_run box27087_6_gram22_left_eq box27087_6_gram22_right_eq box27087_6_gram23_checked box27087_6_gram28_checked

def box27087_6_gram14 : Tree 12 := .split 4 0x4231421021303275 0 7 (118129479224078) box27087_6_gram15 box27087_6_gram22
private theorem box27087_6_gram14_checked : box27087_6_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_6_gram14_run box27087_6_gram14_left_eq box27087_6_gram14_right_eq box27087_6_gram15_checked box27087_6_gram22_checked

def box27087_6_gram0 : Tree 12 := .split 10 0x3210a2532150321050212150a043615282719041 3 7 (113219021286510) box27087_6_gram1 box27087_6_gram14
private theorem box27087_6_gram0_checked : box27087_6_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_6_start = true :=
  Tree.checkToFrom_split_eq box27087_6_gram0_run box27087_6_gram0_left_eq box27087_6_gram0_right_eq box27087_6_gram1_checked box27087_6_gram14_checked

def box27087_6 : CoherenceTree 12 := .box box27087_6_gram0

theorem box27087_6_checked : box27087_6.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27087_6_gram0)
    box27087_6_start_eq box27087_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
