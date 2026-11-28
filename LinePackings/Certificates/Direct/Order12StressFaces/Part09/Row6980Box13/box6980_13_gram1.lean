module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

/-! # Gram checks for row 6980 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram0_left.bind (run row6980Orientation.signs 8 0x7063762121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box6980_13_gram1_run0 : Option (Grid 12) := box6980_13_gram1_run0Rows.map Grid.ofRows
private theorem box6980_13_gram1_run0_eq : (box6980_13_gram0_left.bind (run row6980Orientation.signs 8 0x7063762121303210326121303210326121303210326121303210326121303210)) = box6980_13_gram1_run0 := by decide +kernel

private def box6980_13_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram1_run0.bind (run row6980Orientation.signs 8 0x70637621213032103261213032103261))).map Grid.toRows)
private def box6980_13_gram1_run8 : Option (Grid 12) := box6980_13_gram1_run8Rows.map Grid.ofRows
private theorem box6980_13_gram1_run8_eq : (box6980_13_gram1_run0.bind (run row6980Orientation.signs 8 0x70637621213032103261213032103261)) = box6980_13_gram1_run8 := by decide +kernel

private theorem box6980_13_gram1_run : box6980_13_gram0_left.bind (run row6980Orientation.signs 16 0x7063762121303210326121303210326121303210326121303210326121303210) = box6980_13_gram1_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x7063762121303210326121303210326121303210326121303210326121303210 box6980_13_gram1_run0_eq (box6980_13_gram1_run8_eq)

private def box6980_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram1_run8 0 0 3 4 (113941420972003) false).map Grid.toRows)
private def box6980_13_gram1_left : Option (Grid 12) := box6980_13_gram1_leftRows.map Grid.ofRows
private theorem box6980_13_gram1_left_eq : splitChild? row6980Orientation.signs box6980_13_gram1_run8 0 0 3 4 (113941420972003) false = box6980_13_gram1_left := by decide +kernel

private def box6980_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram1_run8 0 0 3 4 (113941420972003) true).map Grid.toRows)
private def box6980_13_gram1_right : Option (Grid 12) := box6980_13_gram1_rightRows.map Grid.ofRows
private theorem box6980_13_gram1_right_eq : splitChild? row6980Orientation.signs box6980_13_gram1_run8 0 0 3 4 (113941420972003) true = box6980_13_gram1_right := by decide +kernel

private theorem box6980_13_gram2_run : box6980_13_gram1_left.bind (run row6980Orientation.signs 0 0x0) = box6980_13_gram1_left :=
  run_from_zero row6980Orientation.signs 0 box6980_13_gram1_left

private def box6980_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram1_left 0 0 3 5 (-126461419522961) false).map Grid.toRows)
private def box6980_13_gram2_left : Option (Grid 12) := box6980_13_gram2_leftRows.map Grid.ofRows
private theorem box6980_13_gram2_left_eq : splitChild? row6980Orientation.signs box6980_13_gram1_left 0 0 3 5 (-126461419522961) false = box6980_13_gram2_left := by decide +kernel

private def box6980_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram1_left 0 0 3 5 (-126461419522961) true).map Grid.toRows)
private def box6980_13_gram2_right : Option (Grid 12) := box6980_13_gram2_rightRows.map Grid.ofRows
private theorem box6980_13_gram2_right_eq : splitChild? row6980Orientation.signs box6980_13_gram1_left 0 0 3 5 (-126461419522961) true = box6980_13_gram2_right := by decide +kernel

private def box6980_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163))).map Grid.toRows)
private def box6980_13_gram3_run0 : Option (Grid 12) := box6980_13_gram3_run0Rows.map Grid.ofRows
private theorem box6980_13_gram3_run0_eq : (box6980_13_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163)) = box6980_13_gram3_run0 := by decide +kernel

private theorem box6980_13_gram3_run : box6980_13_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163) = box6980_13_gram3_run0 :=
  box6980_13_gram3_run0_eq

def box6980_13_gram3 : Tree 12 := .close 4 0x6185518365735163
private theorem box6980_13_gram3_checked : box6980_13_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram3_run (by decide +kernel)

private def box6980_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram2_right.bind (run row6980Orientation.signs 8 0x51835371518353715183537151835371518353715183))).map Grid.toRows)
private def box6980_13_gram4_run0 : Option (Grid 12) := box6980_13_gram4_run0Rows.map Grid.ofRows
private theorem box6980_13_gram4_run0_eq : (box6980_13_gram2_right.bind (run row6980Orientation.signs 8 0x51835371518353715183537151835371518353715183)) = box6980_13_gram4_run0 := by decide +kernel

private def box6980_13_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram4_run0.bind (run row6980Orientation.signs 3 0x518353715183))).map Grid.toRows)
private def box6980_13_gram4_run8 : Option (Grid 12) := box6980_13_gram4_run8Rows.map Grid.ofRows
private theorem box6980_13_gram4_run8_eq : (box6980_13_gram4_run0.bind (run row6980Orientation.signs 3 0x518353715183)) = box6980_13_gram4_run8 := by decide +kernel

private theorem box6980_13_gram4_run : box6980_13_gram2_right.bind (run row6980Orientation.signs 11 0x51835371518353715183537151835371518353715183) = box6980_13_gram4_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x51835371518353715183537151835371518353715183 box6980_13_gram4_run0_eq (box6980_13_gram4_run8_eq)

private def box6980_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram4_run8 0 0 3 4 (70811856537165) false).map Grid.toRows)
private def box6980_13_gram4_left : Option (Grid 12) := box6980_13_gram4_leftRows.map Grid.ofRows
private theorem box6980_13_gram4_left_eq : splitChild? row6980Orientation.signs box6980_13_gram4_run8 0 0 3 4 (70811856537165) false = box6980_13_gram4_left := by decide +kernel

private def box6980_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram4_run8 0 0 3 4 (70811856537165) true).map Grid.toRows)
private def box6980_13_gram4_right : Option (Grid 12) := box6980_13_gram4_rightRows.map Grid.ofRows
private theorem box6980_13_gram4_right_eq : splitChild? row6980Orientation.signs box6980_13_gram4_run8 0 0 3 4 (70811856537165) true = box6980_13_gram4_right := by decide +kernel

private def box6980_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram4_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_13_gram5_run0 : Option (Grid 12) := box6980_13_gram5_run0Rows.map Grid.ofRows
private theorem box6980_13_gram5_run0_eq : (box6980_13_gram4_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_13_gram5_run0 := by decide +kernel

private theorem box6980_13_gram5_run : box6980_13_gram4_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_13_gram5_run0 :=
  box6980_13_gram5_run0_eq

private def box6980_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram5_run0 0 0 3 5 (-88949478984711) false).map Grid.toRows)
private def box6980_13_gram5_left : Option (Grid 12) := box6980_13_gram5_leftRows.map Grid.ofRows
private theorem box6980_13_gram5_left_eq : splitChild? row6980Orientation.signs box6980_13_gram5_run0 0 0 3 5 (-88949478984711) false = box6980_13_gram5_left := by decide +kernel

private def box6980_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram5_run0 0 0 3 5 (-88949478984711) true).map Grid.toRows)
private def box6980_13_gram5_right : Option (Grid 12) := box6980_13_gram5_rightRows.map Grid.ofRows
private theorem box6980_13_gram5_right_eq : splitChild? row6980Orientation.signs box6980_13_gram5_run0 0 0 3 5 (-88949478984711) true = box6980_13_gram5_right := by decide +kernel

private theorem box6980_13_gram6_run : box6980_13_gram5_left.bind (run row6980Orientation.signs 0 0x0) = box6980_13_gram5_left :=
  run_from_zero row6980Orientation.signs 0 box6980_13_gram5_left

private def box6980_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram5_left 0 0 3 4 (49247074319746) false).map Grid.toRows)
private def box6980_13_gram6_left : Option (Grid 12) := box6980_13_gram6_leftRows.map Grid.ofRows
private theorem box6980_13_gram6_left_eq : splitChild? row6980Orientation.signs box6980_13_gram5_left 0 0 3 4 (49247074319746) false = box6980_13_gram6_left := by decide +kernel

private def box6980_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram5_left 0 0 3 4 (49247074319746) true).map Grid.toRows)
private def box6980_13_gram6_right : Option (Grid 12) := box6980_13_gram6_rightRows.map Grid.ofRows
private theorem box6980_13_gram6_right_eq : splitChild? row6980Orientation.signs box6980_13_gram5_left 0 0 3 4 (49247074319746) true = box6980_13_gram6_right := by decide +kernel

private theorem box6980_13_gram7_run : box6980_13_gram6_left.bind (run row6980Orientation.signs 0 0x0) = box6980_13_gram6_left :=
  run_from_zero row6980Orientation.signs 0 box6980_13_gram6_left

private def box6980_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram6_left 0 0 3 5 (-107705449253836) false).map Grid.toRows)
private def box6980_13_gram7_left : Option (Grid 12) := box6980_13_gram7_leftRows.map Grid.ofRows
private theorem box6980_13_gram7_left_eq : splitChild? row6980Orientation.signs box6980_13_gram6_left 0 0 3 5 (-107705449253836) false = box6980_13_gram7_left := by decide +kernel

private def box6980_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram6_left 0 0 3 5 (-107705449253836) true).map Grid.toRows)
private def box6980_13_gram7_right : Option (Grid 12) := box6980_13_gram7_rightRows.map Grid.ofRows
private theorem box6980_13_gram7_right_eq : splitChild? row6980Orientation.signs box6980_13_gram6_left 0 0 3 5 (-107705449253836) true = box6980_13_gram7_right := by decide +kernel

private def box6980_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram7_left.bind (run row6980Orientation.signs 5 0x31858175518351638753))).map Grid.toRows)
private def box6980_13_gram8_run0 : Option (Grid 12) := box6980_13_gram8_run0Rows.map Grid.ofRows
private theorem box6980_13_gram8_run0_eq : (box6980_13_gram7_left.bind (run row6980Orientation.signs 5 0x31858175518351638753)) = box6980_13_gram8_run0 := by decide +kernel

private theorem box6980_13_gram8_run : box6980_13_gram7_left.bind (run row6980Orientation.signs 5 0x31858175518351638753) = box6980_13_gram8_run0 :=
  box6980_13_gram8_run0_eq

def box6980_13_gram8 : Tree 12 := .close 5 0x31858175518351638753
private theorem box6980_13_gram8_checked : box6980_13_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram8_run (by decide +kernel)

private def box6980_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram7_right.bind (run row6980Orientation.signs 6 0x318551835381817551838753))).map Grid.toRows)
private def box6980_13_gram9_run0 : Option (Grid 12) := box6980_13_gram9_run0Rows.map Grid.ofRows
private theorem box6980_13_gram9_run0_eq : (box6980_13_gram7_right.bind (run row6980Orientation.signs 6 0x318551835381817551838753)) = box6980_13_gram9_run0 := by decide +kernel

private theorem box6980_13_gram9_run : box6980_13_gram7_right.bind (run row6980Orientation.signs 6 0x318551835381817551838753) = box6980_13_gram9_run0 :=
  box6980_13_gram9_run0_eq

def box6980_13_gram9 : Tree 12 := .close 6 0x318551835381817551838753
private theorem box6980_13_gram9_checked : box6980_13_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram9_run (by decide +kernel)

def box6980_13_gram7 : Tree 12 := .split 0 0x0 3 5 (-107705449253836) box6980_13_gram8 box6980_13_gram9
private theorem box6980_13_gram7_checked : box6980_13_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram7_run box6980_13_gram7_left_eq box6980_13_gram7_right_eq box6980_13_gram8_checked box6980_13_gram9_checked

private theorem box6980_13_gram10_run : box6980_13_gram6_right.bind (run row6980Orientation.signs 0 0x0) = box6980_13_gram6_right :=
  run_from_zero row6980Orientation.signs 0 box6980_13_gram6_right

private def box6980_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram6_right 0 0 3 5 (-107705449253836) false).map Grid.toRows)
private def box6980_13_gram10_left : Option (Grid 12) := box6980_13_gram10_leftRows.map Grid.ofRows
private theorem box6980_13_gram10_left_eq : splitChild? row6980Orientation.signs box6980_13_gram6_right 0 0 3 5 (-107705449253836) false = box6980_13_gram10_left := by decide +kernel

private def box6980_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram6_right 0 0 3 5 (-107705449253836) true).map Grid.toRows)
private def box6980_13_gram10_right : Option (Grid 12) := box6980_13_gram10_rightRows.map Grid.ofRows
private theorem box6980_13_gram10_right_eq : splitChild? row6980Orientation.signs box6980_13_gram6_right 0 0 3 5 (-107705449253836) true = box6980_13_gram10_right := by decide +kernel

private def box6980_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram10_left.bind (run row6980Orientation.signs 5 0x31858175518351638753))).map Grid.toRows)
private def box6980_13_gram11_run0 : Option (Grid 12) := box6980_13_gram11_run0Rows.map Grid.ofRows
private theorem box6980_13_gram11_run0_eq : (box6980_13_gram10_left.bind (run row6980Orientation.signs 5 0x31858175518351638753)) = box6980_13_gram11_run0 := by decide +kernel

private theorem box6980_13_gram11_run : box6980_13_gram10_left.bind (run row6980Orientation.signs 5 0x31858175518351638753) = box6980_13_gram11_run0 :=
  box6980_13_gram11_run0_eq

def box6980_13_gram11 : Tree 12 := .close 5 0x31858175518351638753
private theorem box6980_13_gram11_checked : box6980_13_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram11_run (by decide +kernel)

private def box6980_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram10_right.bind (run row6980Orientation.signs 6 0x318551835381817551838753))).map Grid.toRows)
private def box6980_13_gram12_run0 : Option (Grid 12) := box6980_13_gram12_run0Rows.map Grid.ofRows
private theorem box6980_13_gram12_run0_eq : (box6980_13_gram10_right.bind (run row6980Orientation.signs 6 0x318551835381817551838753)) = box6980_13_gram12_run0 := by decide +kernel

private theorem box6980_13_gram12_run : box6980_13_gram10_right.bind (run row6980Orientation.signs 6 0x318551835381817551838753) = box6980_13_gram12_run0 :=
  box6980_13_gram12_run0_eq

def box6980_13_gram12 : Tree 12 := .close 6 0x318551835381817551838753
private theorem box6980_13_gram12_checked : box6980_13_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram12_run (by decide +kernel)

def box6980_13_gram10 : Tree 12 := .split 0 0x0 3 5 (-107705449253836) box6980_13_gram11 box6980_13_gram12
private theorem box6980_13_gram10_checked : box6980_13_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram10_run box6980_13_gram10_left_eq box6980_13_gram10_right_eq box6980_13_gram11_checked box6980_13_gram12_checked

def box6980_13_gram6 : Tree 12 := .split 0 0x0 3 4 (49247074319746) box6980_13_gram7 box6980_13_gram10
private theorem box6980_13_gram6_checked : box6980_13_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram6_run box6980_13_gram6_left_eq box6980_13_gram6_right_eq box6980_13_gram7_checked box6980_13_gram10_checked

private def box6980_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram5_right.bind (run row6980Orientation.signs 6 0x421081755371517387537153))).map Grid.toRows)
private def box6980_13_gram13_run0 : Option (Grid 12) := box6980_13_gram13_run0Rows.map Grid.ofRows
private theorem box6980_13_gram13_run0_eq : (box6980_13_gram5_right.bind (run row6980Orientation.signs 6 0x421081755371517387537153)) = box6980_13_gram13_run0 := by decide +kernel

private theorem box6980_13_gram13_run : box6980_13_gram5_right.bind (run row6980Orientation.signs 6 0x421081755371517387537153) = box6980_13_gram13_run0 :=
  box6980_13_gram13_run0_eq

private def box6980_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram13_run0 0 0 3 4 (49247074319746) false).map Grid.toRows)
private def box6980_13_gram13_left : Option (Grid 12) := box6980_13_gram13_leftRows.map Grid.ofRows
private theorem box6980_13_gram13_left_eq : splitChild? row6980Orientation.signs box6980_13_gram13_run0 0 0 3 4 (49247074319746) false = box6980_13_gram13_left := by decide +kernel

private def box6980_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram13_run0 0 0 3 4 (49247074319746) true).map Grid.toRows)
private def box6980_13_gram13_right : Option (Grid 12) := box6980_13_gram13_rightRows.map Grid.ofRows
private theorem box6980_13_gram13_right_eq : splitChild? row6980Orientation.signs box6980_13_gram13_run0 0 0 3 4 (49247074319746) true = box6980_13_gram13_right := by decide +kernel

private def box6980_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram13_left.bind (run row6980Orientation.signs 8 0x8270217032107251217070637251843140317621))).map Grid.toRows)
private def box6980_13_gram14_run0 : Option (Grid 12) := box6980_13_gram14_run0Rows.map Grid.ofRows
private theorem box6980_13_gram14_run0_eq : (box6980_13_gram13_left.bind (run row6980Orientation.signs 8 0x8270217032107251217070637251843140317621)) = box6980_13_gram14_run0 := by decide +kernel

private def box6980_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram14_run0.bind (run row6980Orientation.signs 2 0x82702170))).map Grid.toRows)
private def box6980_13_gram14_run8 : Option (Grid 12) := box6980_13_gram14_run8Rows.map Grid.ofRows
private theorem box6980_13_gram14_run8_eq : (box6980_13_gram14_run0.bind (run row6980Orientation.signs 2 0x82702170)) = box6980_13_gram14_run8 := by decide +kernel

private theorem box6980_13_gram14_run : box6980_13_gram13_left.bind (run row6980Orientation.signs 10 0x8270217032107251217070637251843140317621) = box6980_13_gram14_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x8270217032107251217070637251843140317621 box6980_13_gram14_run0_eq (box6980_13_gram14_run8_eq)

private def box6980_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram14_run8 0 0 3 5 (-74771001697635) false).map Grid.toRows)
private def box6980_13_gram14_left : Option (Grid 12) := box6980_13_gram14_leftRows.map Grid.ofRows
private theorem box6980_13_gram14_left_eq : splitChild? row6980Orientation.signs box6980_13_gram14_run8 0 0 3 5 (-74771001697635) false = box6980_13_gram14_left := by decide +kernel

private def box6980_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram14_run8 0 0 3 5 (-74771001697635) true).map Grid.toRows)
private def box6980_13_gram14_right : Option (Grid 12) := box6980_13_gram14_rightRows.map Grid.ofRows
private theorem box6980_13_gram14_right_eq : splitChild? row6980Orientation.signs box6980_13_gram14_run8 0 0 3 5 (-74771001697635) true = box6980_13_gram14_right := by decide +kernel

private def box6980_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram14_left.bind (run row6980Orientation.signs 8 0x3251725121303210914393813251213032109143325150312170518370638753765381537153))).map Grid.toRows)
private def box6980_13_gram15_run0 : Option (Grid 12) := box6980_13_gram15_run0Rows.map Grid.ofRows
private theorem box6980_13_gram15_run0_eq : (box6980_13_gram14_left.bind (run row6980Orientation.signs 8 0x3251725121303210914393813251213032109143325150312170518370638753765381537153)) = box6980_13_gram15_run0 := by decide +kernel

private def box6980_13_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram15_run0.bind (run row6980Orientation.signs 8 0x32517251213032109143938132512130321091433251))).map Grid.toRows)
private def box6980_13_gram15_run8 : Option (Grid 12) := box6980_13_gram15_run8Rows.map Grid.ofRows
private theorem box6980_13_gram15_run8_eq : (box6980_13_gram15_run0.bind (run row6980Orientation.signs 8 0x32517251213032109143938132512130321091433251)) = box6980_13_gram15_run8 := by decide +kernel

private def box6980_13_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram15_run8.bind (run row6980Orientation.signs 3 0x325172512130))).map Grid.toRows)
private def box6980_13_gram15_run16 : Option (Grid 12) := box6980_13_gram15_run16Rows.map Grid.ofRows
private theorem box6980_13_gram15_run16_eq : (box6980_13_gram15_run8.bind (run row6980Orientation.signs 3 0x325172512130)) = box6980_13_gram15_run16 := by decide +kernel

private theorem box6980_13_gram15_run : box6980_13_gram14_left.bind (run row6980Orientation.signs 19 0x3251725121303210914393813251213032109143325150312170518370638753765381537153) = box6980_13_gram15_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x3251725121303210914393813251213032109143325150312170518370638753765381537153 box6980_13_gram15_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x32517251213032109143938132512130321091433251 box6980_13_gram15_run8_eq (box6980_13_gram15_run16_eq))

private def box6980_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram15_run16 0 0 3 4 (38464683211037) false).map Grid.toRows)
private def box6980_13_gram15_left : Option (Grid 12) := box6980_13_gram15_leftRows.map Grid.ofRows
private theorem box6980_13_gram15_left_eq : splitChild? row6980Orientation.signs box6980_13_gram15_run16 0 0 3 4 (38464683211037) false = box6980_13_gram15_left := by decide +kernel

private def box6980_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram15_run16 0 0 3 4 (38464683211037) true).map Grid.toRows)
private def box6980_13_gram15_right : Option (Grid 12) := box6980_13_gram15_rightRows.map Grid.ofRows
private theorem box6980_13_gram15_right_eq : splitChild? row6980Orientation.signs box6980_13_gram15_run16 0 0 3 4 (38464683211037) true = box6980_13_gram15_right := by decide +kernel

private theorem box6980_13_gram16_run : box6980_13_gram15_left.bind (run row6980Orientation.signs 0 0x0) = box6980_13_gram15_left :=
  run_from_zero row6980Orientation.signs 0 box6980_13_gram15_left

private def box6980_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram15_left 0 0 3 5 (-81860240341173) false).map Grid.toRows)
private def box6980_13_gram16_left : Option (Grid 12) := box6980_13_gram16_leftRows.map Grid.ofRows
private theorem box6980_13_gram16_left_eq : splitChild? row6980Orientation.signs box6980_13_gram15_left 0 0 3 5 (-81860240341173) false = box6980_13_gram16_left := by decide +kernel

private def box6980_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram15_left 0 0 3 5 (-81860240341173) true).map Grid.toRows)
private def box6980_13_gram16_right : Option (Grid 12) := box6980_13_gram16_rightRows.map Grid.ofRows
private theorem box6980_13_gram16_right_eq : splitChild? row6980Orientation.signs box6980_13_gram15_left 0 0 3 5 (-81860240341173) true = box6980_13_gram16_right := by decide +kernel

private def box6980_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram16_left.bind (run row6980Orientation.signs 1 0x3185))).map Grid.toRows)
private def box6980_13_gram17_run0 : Option (Grid 12) := box6980_13_gram17_run0Rows.map Grid.ofRows
private theorem box6980_13_gram17_run0_eq : (box6980_13_gram16_left.bind (run row6980Orientation.signs 1 0x3185)) = box6980_13_gram17_run0 := by decide +kernel

private theorem box6980_13_gram17_run : box6980_13_gram16_left.bind (run row6980Orientation.signs 1 0x3185) = box6980_13_gram17_run0 :=
  box6980_13_gram17_run0_eq

def box6980_13_gram17 : Tree 12 := .close 1 0x3185
private theorem box6980_13_gram17_checked : box6980_13_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram17_run (by decide +kernel)

private def box6980_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram16_right.bind (run row6980Orientation.signs 4 0x3185518331855183))).map Grid.toRows)
private def box6980_13_gram18_run0 : Option (Grid 12) := box6980_13_gram18_run0Rows.map Grid.ofRows
private theorem box6980_13_gram18_run0_eq : (box6980_13_gram16_right.bind (run row6980Orientation.signs 4 0x3185518331855183)) = box6980_13_gram18_run0 := by decide +kernel

private theorem box6980_13_gram18_run : box6980_13_gram16_right.bind (run row6980Orientation.signs 4 0x3185518331855183) = box6980_13_gram18_run0 :=
  box6980_13_gram18_run0_eq

def box6980_13_gram18 : Tree 12 := .close 4 0x3185518331855183
private theorem box6980_13_gram18_checked : box6980_13_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram18_run (by decide +kernel)

def box6980_13_gram16 : Tree 12 := .split 0 0x0 3 5 (-81860240341173) box6980_13_gram17 box6980_13_gram18
private theorem box6980_13_gram16_checked : box6980_13_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram16_run box6980_13_gram16_left_eq box6980_13_gram16_right_eq box6980_13_gram17_checked box6980_13_gram18_checked

private def box6980_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram15_right.bind (run row6980Orientation.signs 8 0x8094907290524052974292717251423021303210429897859285826591847453915332519541843154314031652154218270423021303210))).map Grid.toRows)
private def box6980_13_gram19_run0 : Option (Grid 12) := box6980_13_gram19_run0Rows.map Grid.ofRows
private theorem box6980_13_gram19_run0_eq : (box6980_13_gram15_right.bind (run row6980Orientation.signs 8 0x8094907290524052974292717251423021303210429897859285826591847453915332519541843154314031652154218270423021303210)) = box6980_13_gram19_run0 := by decide +kernel

private def box6980_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram19_run0.bind (run row6980Orientation.signs 8 0x80949072905240529742927172514230213032104298978592858265918474539153325195418431))).map Grid.toRows)
private def box6980_13_gram19_run8 : Option (Grid 12) := box6980_13_gram19_run8Rows.map Grid.ofRows
private theorem box6980_13_gram19_run8_eq : (box6980_13_gram19_run0.bind (run row6980Orientation.signs 8 0x80949072905240529742927172514230213032104298978592858265918474539153325195418431)) = box6980_13_gram19_run8 := by decide +kernel

private def box6980_13_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram19_run8.bind (run row6980Orientation.signs 8 0x809490729052405297429271725142302130321042989785))).map Grid.toRows)
private def box6980_13_gram19_run16 : Option (Grid 12) := box6980_13_gram19_run16Rows.map Grid.ofRows
private theorem box6980_13_gram19_run16_eq : (box6980_13_gram19_run8.bind (run row6980Orientation.signs 8 0x809490729052405297429271725142302130321042989785)) = box6980_13_gram19_run16 := by decide +kernel

private def box6980_13_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram19_run16.bind (run row6980Orientation.signs 4 0x8094907290524052))).map Grid.toRows)
private def box6980_13_gram19_run24 : Option (Grid 12) := box6980_13_gram19_run24Rows.map Grid.ofRows
private theorem box6980_13_gram19_run24_eq : (box6980_13_gram19_run16.bind (run row6980Orientation.signs 4 0x8094907290524052)) = box6980_13_gram19_run24 := by decide +kernel

private theorem box6980_13_gram19_run : box6980_13_gram15_right.bind (run row6980Orientation.signs 28 0x8094907290524052974292717251423021303210429897859285826591847453915332519541843154314031652154218270423021303210) = box6980_13_gram19_run24 :=
  run_from_eq row6980Orientation.signs 8 20 0x8094907290524052974292717251423021303210429897859285826591847453915332519541843154314031652154218270423021303210 box6980_13_gram19_run0_eq (run_from_eq row6980Orientation.signs 8 12 0x80949072905240529742927172514230213032104298978592858265918474539153325195418431 box6980_13_gram19_run8_eq (run_from_eq row6980Orientation.signs 8 4 0x809490729052405297429271725142302130321042989785 box6980_13_gram19_run16_eq (box6980_13_gram19_run24_eq)))

def box6980_13_gram19 : Tree 12 := .close 28 0x8094907290524052974292717251423021303210429897859285826591847453915332519541843154314031652154218270423021303210
private theorem box6980_13_gram19_checked : box6980_13_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram19_run (by decide +kernel)

def box6980_13_gram15 : Tree 12 := .split 19 0x3251725121303210914393813251213032109143325150312170518370638753765381537153 3 4 (38464683211037) box6980_13_gram16 box6980_13_gram19
private theorem box6980_13_gram15_checked : box6980_13_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram15_run box6980_13_gram15_left_eq box6980_13_gram15_right_eq box6980_13_gram16_checked box6980_13_gram19_checked

private def box6980_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram14_right.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a27150717251325170518431503165212130b286a1747483608386738173617351738753765371533251))).map Grid.toRows)
private def box6980_13_gram20_run0 : Option (Grid 12) := box6980_13_gram20_run0Rows.map Grid.ofRows
private theorem box6980_13_gram20_run0_eq : (box6980_13_gram14_right.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a27150717251325170518431503165212130b286a1747483608386738173617351738753765371533251)) = box6980_13_gram20_run0 := by decide +kernel

private def box6980_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram20_run0.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a27150717251325170518431503165212130b286a17474836083))).map Grid.toRows)
private def box6980_13_gram20_run8 : Option (Grid 12) := box6980_13_gram20_run8Rows.map Grid.ofRows
private theorem box6980_13_gram20_run8_eq : (box6980_13_gram20_run0.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a27150717251325170518431503165212130b286a17474836083)) = box6980_13_gram20_run8 := by decide +kernel

private def box6980_13_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram20_run8.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a2715071725132517051))).map Grid.toRows)
private def box6980_13_gram20_run16 : Option (Grid 12) := box6980_13_gram20_run16Rows.map Grid.ofRows
private theorem box6980_13_gram20_run16_eq : (box6980_13_gram20_run8.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a2715071725132517051)) = box6980_13_gram20_run16 := by decide +kernel

private def box6980_13_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram20_run16.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b062))).map Grid.toRows)
private def box6980_13_gram20_run24 : Option (Grid 12) := box6980_13_gram20_run24Rows.map Grid.ofRows
private theorem box6980_13_gram20_run24_eq : (box6980_13_gram20_run16.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b062)) = box6980_13_gram20_run24 := by decide +kernel

private def box6980_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram20_run24.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a1747483))).map Grid.toRows)
private def box6980_13_gram20_run32 : Option (Grid 12) := box6980_13_gram20_run32Rows.map Grid.ofRows
private theorem box6980_13_gram20_run32_eq : (box6980_13_gram20_run24.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a1747483)) = box6980_13_gram20_run32 := by decide +kernel

private def box6980_13_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram20_run32.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521))).map Grid.toRows)
private def box6980_13_gram20_run40 : Option (Grid 12) := box6980_13_gram20_run40Rows.map Grid.ofRows
private theorem box6980_13_gram20_run40_eq : (box6980_13_gram20_run32.bind (run row6980Orientation.signs 8 0x21b6b286b1a4867376536153a172a261a65172516521)) = box6980_13_gram20_run40 := by decide +kernel

private def box6980_13_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram20_run40.bind (run row6980Orientation.signs 3 0x21b6b286b1a4))).map Grid.toRows)
private def box6980_13_gram20_run48 : Option (Grid 12) := box6980_13_gram20_run48Rows.map Grid.ofRows
private theorem box6980_13_gram20_run48_eq : (box6980_13_gram20_run40.bind (run row6980Orientation.signs 3 0x21b6b286b1a4)) = box6980_13_gram20_run48 := by decide +kernel

private theorem box6980_13_gram20_run : box6980_13_gram14_right.bind (run row6980Orientation.signs 51 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a27150717251325170518431503165212130b286a1747483608386738173617351738753765371533251) = box6980_13_gram20_run48 :=
  run_from_eq row6980Orientation.signs 8 43 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a27150717251325170518431503165212130b286a1747483608386738173617351738753765371533251 box6980_13_gram20_run0_eq (run_from_eq row6980Orientation.signs 8 35 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a27150717251325170518431503165212130b286a17474836083 box6980_13_gram20_run8_eq (run_from_eq row6980Orientation.signs 8 27 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a2715071725132517051 box6980_13_gram20_run16_eq (run_from_eq row6980Orientation.signs 8 19 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b062 box6980_13_gram20_run24_eq (run_from_eq row6980Orientation.signs 8 11 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a1747483 box6980_13_gram20_run32_eq (run_from_eq row6980Orientation.signs 8 3 0x21b6b286b1a4867376536153a172a261a65172516521 box6980_13_gram20_run40_eq (box6980_13_gram20_run48_eq))))))

def box6980_13_gram20 : Tree 12 := .close 51 0x21b6b286b1a4867376536153a172a261a65172516521b47082702170b786b186b076a17474836083867387537653715361536053b0626032a5715371a27150717251325170518431503165212130b286a1747483608386738173617351738753765371533251
private theorem box6980_13_gram20_checked : box6980_13_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram20_run (by decide +kernel)

def box6980_13_gram14 : Tree 12 := .split 10 0x8270217032107251217070637251843140317621 3 5 (-74771001697635) box6980_13_gram15 box6980_13_gram20
private theorem box6980_13_gram14_checked : box6980_13_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram14_run box6980_13_gram14_left_eq box6980_13_gram14_right_eq box6980_13_gram15_checked box6980_13_gram20_checked

private def box6980_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram13_right.bind (run row6980Orientation.signs 8 0x9385537493549543435154319384548354738431))).map Grid.toRows)
private def box6980_13_gram21_run0 : Option (Grid 12) := box6980_13_gram21_run0Rows.map Grid.ofRows
private theorem box6980_13_gram21_run0_eq : (box6980_13_gram13_right.bind (run row6980Orientation.signs 8 0x9385537493549543435154319384548354738431)) = box6980_13_gram21_run0 := by decide +kernel

private def box6980_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram21_run0.bind (run row6980Orientation.signs 2 0x93855374))).map Grid.toRows)
private def box6980_13_gram21_run8 : Option (Grid 12) := box6980_13_gram21_run8Rows.map Grid.ofRows
private theorem box6980_13_gram21_run8_eq : (box6980_13_gram21_run0.bind (run row6980Orientation.signs 2 0x93855374)) = box6980_13_gram21_run8 := by decide +kernel

private theorem box6980_13_gram21_run : box6980_13_gram13_right.bind (run row6980Orientation.signs 10 0x9385537493549543435154319384548354738431) = box6980_13_gram21_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x9385537493549543435154319384548354738431 box6980_13_gram21_run0_eq (box6980_13_gram21_run8_eq)

def box6980_13_gram21 : Tree 12 := .close 10 0x9385537493549543435154319384548354738431
private theorem box6980_13_gram21_checked : box6980_13_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram21_run (by decide +kernel)

def box6980_13_gram13 : Tree 12 := .split 6 0x421081755371517387537153 3 4 (49247074319746) box6980_13_gram14 box6980_13_gram21
private theorem box6980_13_gram13_checked : box6980_13_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram13_run box6980_13_gram13_left_eq box6980_13_gram13_right_eq box6980_13_gram14_checked box6980_13_gram21_checked

def box6980_13_gram5 : Tree 12 := .split 1 0x4031 3 5 (-88949478984711) box6980_13_gram6 box6980_13_gram13
private theorem box6980_13_gram5_checked : box6980_13_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram5_run box6980_13_gram5_left_eq box6980_13_gram5_right_eq box6980_13_gram6_checked box6980_13_gram13_checked

private def box6980_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram4_right.bind (run row6980Orientation.signs 8 0x5183516353415498954395418431918491835183938481538431817553745183534154315471743054734031))).map Grid.toRows)
private def box6980_13_gram22_run0 : Option (Grid 12) := box6980_13_gram22_run0Rows.map Grid.ofRows
private theorem box6980_13_gram22_run0_eq : (box6980_13_gram4_right.bind (run row6980Orientation.signs 8 0x5183516353415498954395418431918491835183938481538431817553745183534154315471743054734031)) = box6980_13_gram22_run0 := by decide +kernel

private def box6980_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram22_run0.bind (run row6980Orientation.signs 8 0x51835163534154989543954184319184918351839384815384318175))).map Grid.toRows)
private def box6980_13_gram22_run8 : Option (Grid 12) := box6980_13_gram22_run8Rows.map Grid.ofRows
private theorem box6980_13_gram22_run8_eq : (box6980_13_gram22_run0.bind (run row6980Orientation.signs 8 0x51835163534154989543954184319184918351839384815384318175)) = box6980_13_gram22_run8 := by decide +kernel

private def box6980_13_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram22_run8.bind (run row6980Orientation.signs 6 0x518351635341549895439541))).map Grid.toRows)
private def box6980_13_gram22_run16 : Option (Grid 12) := box6980_13_gram22_run16Rows.map Grid.ofRows
private theorem box6980_13_gram22_run16_eq : (box6980_13_gram22_run8.bind (run row6980Orientation.signs 6 0x518351635341549895439541)) = box6980_13_gram22_run16 := by decide +kernel

private theorem box6980_13_gram22_run : box6980_13_gram4_right.bind (run row6980Orientation.signs 22 0x5183516353415498954395418431918491835183938481538431817553745183534154315471743054734031) = box6980_13_gram22_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0x5183516353415498954395418431918491835183938481538431817553745183534154315471743054734031 box6980_13_gram22_run0_eq (run_from_eq row6980Orientation.signs 8 6 0x51835163534154989543954184319184918351839384815384318175 box6980_13_gram22_run8_eq (box6980_13_gram22_run16_eq))

def box6980_13_gram22 : Tree 12 := .close 22 0x5183516353415498954395418431918491835183938481538431817553745183534154315471743054734031
private theorem box6980_13_gram22_checked : box6980_13_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram22_run (by decide +kernel)

def box6980_13_gram4 : Tree 12 := .split 11 0x51835371518353715183537151835371518353715183 3 4 (70811856537165) box6980_13_gram5 box6980_13_gram22
private theorem box6980_13_gram4_checked : box6980_13_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram4_run box6980_13_gram4_left_eq box6980_13_gram4_right_eq box6980_13_gram5_checked box6980_13_gram22_checked

def box6980_13_gram2 : Tree 12 := .split 0 0x0 3 5 (-126461419522961) box6980_13_gram3 box6980_13_gram4
private theorem box6980_13_gram2_checked : box6980_13_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram2_run box6980_13_gram2_left_eq box6980_13_gram2_right_eq box6980_13_gram3_checked box6980_13_gram4_checked

private def box6980_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram1_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_13_gram23_run0 : Option (Grid 12) := box6980_13_gram23_run0Rows.map Grid.ofRows
private theorem box6980_13_gram23_run0_eq : (box6980_13_gram1_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_13_gram23_run0 := by decide +kernel

private theorem box6980_13_gram23_run : box6980_13_gram1_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_13_gram23_run0 :=
  box6980_13_gram23_run0_eq

def box6980_13_gram23 : Tree 12 := .close 1 0x3041
private theorem box6980_13_gram23_checked : box6980_13_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram23_run (by decide +kernel)

def box6980_13_gram1 : Tree 12 := .split 16 0x7063762121303210326121303210326121303210326121303210326121303210 3 4 (113941420972003) box6980_13_gram2 box6980_13_gram23
theorem box6980_13_gram1_checked : box6980_13_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram1_run box6980_13_gram1_left_eq box6980_13_gram1_right_eq box6980_13_gram2_checked box6980_13_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
