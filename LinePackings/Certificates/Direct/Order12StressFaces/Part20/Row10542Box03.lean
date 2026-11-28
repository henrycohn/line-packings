module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box10542_3_start : Option (Grid 12) := box10542_3_startRows.map Grid.ofRows
private theorem box10542_3_start_eq : (some (angleStart row10542Pattern row10542Cuts (204896190859312, 205265626766245))) = box10542_3_start := by decide +kernel

private def box10542_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_start.bind (run row10542Orientation.signs 17 0x40312130321021303210213032102130321021303210a9b4b194a083908343912130))).map Grid.toRows)
private def box10542_3_gram0_run0 : Option (Grid 12) := box10542_3_gram0_run0Rows.map Grid.ofRows
private theorem box10542_3_gram0_run0_eq : (box10542_3_start.bind (run row10542Orientation.signs 17 0x40312130321021303210213032102130321021303210a9b4b194a083908343912130)) = box10542_3_gram0_run0 := by decide +kernel

private theorem box10542_3_gram0_run : box10542_3_start.bind (run row10542Orientation.signs 17 0x40312130321021303210213032102130321021303210a9b4b194a083908343912130) = box10542_3_gram0_run0 :=
  box10542_3_gram0_run0_eq

private def box10542_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram0_run0 0 0 1 10 (117760002677268) false).map Grid.toRows)
private def box10542_3_gram0_left : Option (Grid 12) := box10542_3_gram0_leftRows.map Grid.ofRows
private theorem box10542_3_gram0_left_eq : splitChild? row10542Orientation.signs box10542_3_gram0_run0 0 0 1 10 (117760002677268) false = box10542_3_gram0_left := by decide +kernel

private def box10542_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram0_run0 0 0 1 10 (117760002677268) true).map Grid.toRows)
private def box10542_3_gram0_right : Option (Grid 12) := box10542_3_gram0_rightRows.map Grid.ofRows
private theorem box10542_3_gram0_right_eq : splitChild? row10542Orientation.signs box10542_3_gram0_run0 0 0 1 10 (117760002677268) true = box10542_3_gram0_right := by decide +kernel

private def box10542_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram0_left.bind (run row10542Orientation.signs 11 0x8143a0414031431040314310a1b44031431040314310))).map Grid.toRows)
private def box10542_3_gram1_run0 : Option (Grid 12) := box10542_3_gram1_run0Rows.map Grid.ofRows
private theorem box10542_3_gram1_run0_eq : (box10542_3_gram0_left.bind (run row10542Orientation.signs 11 0x8143a0414031431040314310a1b44031431040314310)) = box10542_3_gram1_run0 := by decide +kernel

private theorem box10542_3_gram1_run : box10542_3_gram0_left.bind (run row10542Orientation.signs 11 0x8143a0414031431040314310a1b44031431040314310) = box10542_3_gram1_run0 :=
  box10542_3_gram1_run0_eq

private def box10542_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram1_run0 0 0 1 8 (148818808883647) false).map Grid.toRows)
private def box10542_3_gram1_left : Option (Grid 12) := box10542_3_gram1_leftRows.map Grid.ofRows
private theorem box10542_3_gram1_left_eq : splitChild? row10542Orientation.signs box10542_3_gram1_run0 0 0 1 8 (148818808883647) false = box10542_3_gram1_left := by decide +kernel

private def box10542_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram1_run0 0 0 1 8 (148818808883647) true).map Grid.toRows)
private def box10542_3_gram1_right : Option (Grid 12) := box10542_3_gram1_rightRows.map Grid.ofRows
private theorem box10542_3_gram1_right_eq : splitChild? row10542Orientation.signs box10542_3_gram1_run0 0 0 1 8 (148818808883647) true = box10542_3_gram1_right := by decide +kernel

private def box10542_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram1_left.bind (run row10542Orientation.signs 12 0x43104098906280419231403160a89384918481434381a081))).map Grid.toRows)
private def box10542_3_gram2_run0 : Option (Grid 12) := box10542_3_gram2_run0Rows.map Grid.ofRows
private theorem box10542_3_gram2_run0_eq : (box10542_3_gram1_left.bind (run row10542Orientation.signs 12 0x43104098906280419231403160a89384918481434381a081)) = box10542_3_gram2_run0 := by decide +kernel

private theorem box10542_3_gram2_run : box10542_3_gram1_left.bind (run row10542Orientation.signs 12 0x43104098906280419231403160a89384918481434381a081) = box10542_3_gram2_run0 :=
  box10542_3_gram2_run0_eq

def box10542_3_gram2 : Tree 12 := .close 12 0x43104098906280419231403160a89384918481434381a081
private theorem box10542_3_gram2_checked : box10542_3_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram2_run (by decide +kernel)

private def box10542_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram1_right.bind (run row10542Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10542_3_gram3_run0 : Option (Grid 12) := box10542_3_gram3_run0Rows.map Grid.ofRows
private theorem box10542_3_gram3_run0_eq : (box10542_3_gram1_right.bind (run row10542Orientation.signs 2 0x43919184)) = box10542_3_gram3_run0 := by decide +kernel

private theorem box10542_3_gram3_run : box10542_3_gram1_right.bind (run row10542Orientation.signs 2 0x43919184) = box10542_3_gram3_run0 :=
  box10542_3_gram3_run0_eq

private def box10542_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram3_run0 0 0 1 10 (74075404216999) false).map Grid.toRows)
private def box10542_3_gram3_left : Option (Grid 12) := box10542_3_gram3_leftRows.map Grid.ofRows
private theorem box10542_3_gram3_left_eq : splitChild? row10542Orientation.signs box10542_3_gram3_run0 0 0 1 10 (74075404216999) false = box10542_3_gram3_left := by decide +kernel

private def box10542_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram3_run0 0 0 1 10 (74075404216999) true).map Grid.toRows)
private def box10542_3_gram3_right : Option (Grid 12) := box10542_3_gram3_rightRows.map Grid.ofRows
private theorem box10542_3_gram3_right_eq : splitChild? row10542Orientation.signs box10542_3_gram3_run0 0 0 1 10 (74075404216999) true = box10542_3_gram3_right := by decide +kernel

private def box10542_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram3_left.bind (run row10542Orientation.signs 4 0xa87387a1a391a941))).map Grid.toRows)
private def box10542_3_gram4_run0 : Option (Grid 12) := box10542_3_gram4_run0Rows.map Grid.ofRows
private theorem box10542_3_gram4_run0_eq : (box10542_3_gram3_left.bind (run row10542Orientation.signs 4 0xa87387a1a391a941)) = box10542_3_gram4_run0 := by decide +kernel

private theorem box10542_3_gram4_run : box10542_3_gram3_left.bind (run row10542Orientation.signs 4 0xa87387a1a391a941) = box10542_3_gram4_run0 :=
  box10542_3_gram4_run0_eq

def box10542_3_gram4 : Tree 12 := .close 4 0xa87387a1a391a941
private theorem box10542_3_gram4_checked : box10542_3_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram4_run (by decide +kernel)

private def box10542_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_3_gram5_run0 : Option (Grid 12) := box10542_3_gram5_run0Rows.map Grid.ofRows
private theorem box10542_3_gram5_run0_eq : (box10542_3_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_3_gram5_run0 := by decide +kernel

private theorem box10542_3_gram5_run : box10542_3_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_3_gram5_run0 :=
  box10542_3_gram5_run0_eq

private def box10542_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram5_run0 0 0 1 8 (177042217824946) false).map Grid.toRows)
private def box10542_3_gram5_left : Option (Grid 12) := box10542_3_gram5_leftRows.map Grid.ofRows
private theorem box10542_3_gram5_left_eq : splitChild? row10542Orientation.signs box10542_3_gram5_run0 0 0 1 8 (177042217824946) false = box10542_3_gram5_left := by decide +kernel

private def box10542_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram5_run0 0 0 1 8 (177042217824946) true).map Grid.toRows)
private def box10542_3_gram5_right : Option (Grid 12) := box10542_3_gram5_rightRows.map Grid.ofRows
private theorem box10542_3_gram5_right_eq : splitChild? row10542Orientation.signs box10542_3_gram5_run0 0 0 1 8 (177042217824946) true = box10542_3_gram5_right := by decide +kernel

private def box10542_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram5_left.bind (run row10542Orientation.signs 12 0x93212130321021baa286ba41a6808230b1849184a0818031))).map Grid.toRows)
private def box10542_3_gram6_run0 : Option (Grid 12) := box10542_3_gram6_run0Rows.map Grid.ofRows
private theorem box10542_3_gram6_run0_eq : (box10542_3_gram5_left.bind (run row10542Orientation.signs 12 0x93212130321021baa286ba41a6808230b1849184a0818031)) = box10542_3_gram6_run0 := by decide +kernel

private theorem box10542_3_gram6_run : box10542_3_gram5_left.bind (run row10542Orientation.signs 12 0x93212130321021baa286ba41a6808230b1849184a0818031) = box10542_3_gram6_run0 :=
  box10542_3_gram6_run0_eq

def box10542_3_gram6 : Tree 12 := .close 12 0x93212130321021baa286ba41a6808230b1849184a0818031
private theorem box10542_3_gram6_checked : box10542_3_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram6_run (by decide +kernel)

private def box10542_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram5_right.bind (run row10542Orientation.signs 14 0xba85a286a68085baa081ba41a041903140318230b184918443818031))).map Grid.toRows)
private def box10542_3_gram7_run0 : Option (Grid 12) := box10542_3_gram7_run0Rows.map Grid.ofRows
private theorem box10542_3_gram7_run0_eq : (box10542_3_gram5_right.bind (run row10542Orientation.signs 14 0xba85a286a68085baa081ba41a041903140318230b184918443818031)) = box10542_3_gram7_run0 := by decide +kernel

private theorem box10542_3_gram7_run : box10542_3_gram5_right.bind (run row10542Orientation.signs 14 0xba85a286a68085baa081ba41a041903140318230b184918443818031) = box10542_3_gram7_run0 :=
  box10542_3_gram7_run0_eq

private def box10542_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram7_run0 0 0 1 10 (95917703447133) false).map Grid.toRows)
private def box10542_3_gram7_left : Option (Grid 12) := box10542_3_gram7_leftRows.map Grid.ofRows
private theorem box10542_3_gram7_left_eq : splitChild? row10542Orientation.signs box10542_3_gram7_run0 0 0 1 10 (95917703447133) false = box10542_3_gram7_left := by decide +kernel

private def box10542_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram7_run0 0 0 1 10 (95917703447133) true).map Grid.toRows)
private def box10542_3_gram7_right : Option (Grid 12) := box10542_3_gram7_rightRows.map Grid.ofRows
private theorem box10542_3_gram7_right_eq : splitChild? row10542Orientation.signs box10542_3_gram7_run0 0 0 1 10 (95917703447133) true = box10542_3_gram7_right := by decide +kernel

private def box10542_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram7_left.bind (run row10542Orientation.signs 3 0xa87387a1a391))).map Grid.toRows)
private def box10542_3_gram8_run0 : Option (Grid 12) := box10542_3_gram8_run0Rows.map Grid.ofRows
private theorem box10542_3_gram8_run0_eq : (box10542_3_gram7_left.bind (run row10542Orientation.signs 3 0xa87387a1a391)) = box10542_3_gram8_run0 := by decide +kernel

private theorem box10542_3_gram8_run : box10542_3_gram7_left.bind (run row10542Orientation.signs 3 0xa87387a1a391) = box10542_3_gram8_run0 :=
  box10542_3_gram8_run0_eq

def box10542_3_gram8 : Tree 12 := .close 3 0xa87387a1a391
private theorem box10542_3_gram8_checked : box10542_3_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram8_run (by decide +kernel)

private def box10542_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram7_right.bind (run row10542Orientation.signs 8 0x90629231321021ba60a8a2b5b2a1ba41))).map Grid.toRows)
private def box10542_3_gram9_run0 : Option (Grid 12) := box10542_3_gram9_run0Rows.map Grid.ofRows
private theorem box10542_3_gram9_run0_eq : (box10542_3_gram7_right.bind (run row10542Orientation.signs 8 0x90629231321021ba60a8a2b5b2a1ba41)) = box10542_3_gram9_run0 := by decide +kernel

private theorem box10542_3_gram9_run : box10542_3_gram7_right.bind (run row10542Orientation.signs 8 0x90629231321021ba60a8a2b5b2a1ba41) = box10542_3_gram9_run0 :=
  box10542_3_gram9_run0_eq

def box10542_3_gram9 : Tree 12 := .close 8 0x90629231321021ba60a8a2b5b2a1ba41
private theorem box10542_3_gram9_checked : box10542_3_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box10542_3_gram9_run (by decide +kernel)

def box10542_3_gram7 : Tree 12 := .split 14 0xba85a286a68085baa081ba41a041903140318230b184918443818031 1 10 (95917703447133) box10542_3_gram8 box10542_3_gram9
private theorem box10542_3_gram7_checked : box10542_3_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box10542_3_gram7_run box10542_3_gram7_left_eq box10542_3_gram7_right_eq box10542_3_gram8_checked box10542_3_gram9_checked

def box10542_3_gram5 : Tree 12 := .split 1 0xa041 1 8 (177042217824946) box10542_3_gram6 box10542_3_gram7
private theorem box10542_3_gram5_checked : box10542_3_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_3_gram5_run box10542_3_gram5_left_eq box10542_3_gram5_right_eq box10542_3_gram6_checked box10542_3_gram7_checked

def box10542_3_gram3 : Tree 12 := .split 2 0x43919184 1 10 (74075404216999) box10542_3_gram4 box10542_3_gram5
private theorem box10542_3_gram3_checked : box10542_3_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_3_gram3_run box10542_3_gram3_left_eq box10542_3_gram3_right_eq box10542_3_gram4_checked box10542_3_gram5_checked

def box10542_3_gram1 : Tree 12 := .split 11 0x8143a0414031431040314310a1b44031431040314310 1 8 (148818808883647) box10542_3_gram2 box10542_3_gram3
private theorem box10542_3_gram1_checked : box10542_3_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_3_gram1_run box10542_3_gram1_left_eq box10542_3_gram1_right_eq box10542_3_gram2_checked box10542_3_gram3_checked

private def box10542_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram0_right.bind (run row10542Orientation.signs 10 0x8143403143104031431040314310a04140314310))).map Grid.toRows)
private def box10542_3_gram10_run0 : Option (Grid 12) := box10542_3_gram10_run0Rows.map Grid.ofRows
private theorem box10542_3_gram10_run0_eq : (box10542_3_gram0_right.bind (run row10542Orientation.signs 10 0x8143403143104031431040314310a04140314310)) = box10542_3_gram10_run0 := by decide +kernel

private theorem box10542_3_gram10_run : box10542_3_gram0_right.bind (run row10542Orientation.signs 10 0x8143403143104031431040314310a04140314310) = box10542_3_gram10_run0 :=
  box10542_3_gram10_run0_eq

private def box10542_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram10_run0 0 0 1 8 (148818808883647) false).map Grid.toRows)
private def box10542_3_gram10_left : Option (Grid 12) := box10542_3_gram10_leftRows.map Grid.ofRows
private theorem box10542_3_gram10_left_eq : splitChild? row10542Orientation.signs box10542_3_gram10_run0 0 0 1 8 (148818808883647) false = box10542_3_gram10_left := by decide +kernel

private def box10542_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram10_run0 0 0 1 8 (148818808883647) true).map Grid.toRows)
private def box10542_3_gram10_right : Option (Grid 12) := box10542_3_gram10_rightRows.map Grid.ofRows
private theorem box10542_3_gram10_right_eq : splitChild? row10542Orientation.signs box10542_3_gram10_run0 0 0 1 8 (148818808883647) true = box10542_3_gram10_right := by decide +kernel

private def box10542_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram10_left.bind (run row10542Orientation.signs 15 0x43104098906243919271804197319231403160a89184a083814343818041))).map Grid.toRows)
private def box10542_3_gram11_run0 : Option (Grid 12) := box10542_3_gram11_run0Rows.map Grid.ofRows
private theorem box10542_3_gram11_run0_eq : (box10542_3_gram10_left.bind (run row10542Orientation.signs 15 0x43104098906243919271804197319231403160a89184a083814343818041)) = box10542_3_gram11_run0 := by decide +kernel

private theorem box10542_3_gram11_run : box10542_3_gram10_left.bind (run row10542Orientation.signs 15 0x43104098906243919271804197319231403160a89184a083814343818041) = box10542_3_gram11_run0 :=
  box10542_3_gram11_run0_eq

def box10542_3_gram11 : Tree 12 := .close 15 0x43104098906243919271804197319231403160a89184a083814343818041
private theorem box10542_3_gram11_checked : box10542_3_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram11_run (by decide +kernel)

private theorem box10542_3_gram12_run : box10542_3_gram10_right.bind (run row10542Orientation.signs 0 0x0) = box10542_3_gram10_right :=
  run_from_zero row10542Orientation.signs 0 box10542_3_gram10_right

private def box10542_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram10_right 0 0 1 10 (161512814721756) false).map Grid.toRows)
private def box10542_3_gram12_left : Option (Grid 12) := box10542_3_gram12_leftRows.map Grid.ofRows
private theorem box10542_3_gram12_left_eq : splitChild? row10542Orientation.signs box10542_3_gram10_right 0 0 1 10 (161512814721756) false = box10542_3_gram12_left := by decide +kernel

private def box10542_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram10_right 0 0 1 10 (161512814721756) true).map Grid.toRows)
private def box10542_3_gram12_right : Option (Grid 12) := box10542_3_gram12_rightRows.map Grid.ofRows
private theorem box10542_3_gram12_right_eq : splitChild? row10542Orientation.signs box10542_3_gram10_right 0 0 1 10 (161512814721756) true = box10542_3_gram12_right := by decide +kernel

private theorem box10542_3_gram13_run : box10542_3_gram12_left.bind (run row10542Orientation.signs 0 0x0) = box10542_3_gram12_left :=
  run_from_zero row10542Orientation.signs 0 box10542_3_gram12_left

private def box10542_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram12_left 0 0 1 8 (177042217824946) false).map Grid.toRows)
private def box10542_3_gram13_left : Option (Grid 12) := box10542_3_gram13_leftRows.map Grid.ofRows
private theorem box10542_3_gram13_left_eq : splitChild? row10542Orientation.signs box10542_3_gram12_left 0 0 1 8 (177042217824946) false = box10542_3_gram13_left := by decide +kernel

private def box10542_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram12_left 0 0 1 8 (177042217824946) true).map Grid.toRows)
private def box10542_3_gram13_right : Option (Grid 12) := box10542_3_gram13_rightRows.map Grid.ofRows
private theorem box10542_3_gram13_right_eq : splitChild? row10542Orientation.signs box10542_3_gram12_left 0 0 1 8 (177042217824946) true = box10542_3_gram13_right := by decide +kernel

private def box10542_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram13_left.bind (run row10542Orientation.signs 17 0x431040b9b098b094908490629231403193b860a8b384b3914391b1849184a0818031))).map Grid.toRows)
private def box10542_3_gram14_run0 : Option (Grid 12) := box10542_3_gram14_run0Rows.map Grid.ofRows
private theorem box10542_3_gram14_run0_eq : (box10542_3_gram13_left.bind (run row10542Orientation.signs 17 0x431040b9b098b094908490629231403193b860a8b384b3914391b1849184a0818031)) = box10542_3_gram14_run0 := by decide +kernel

private theorem box10542_3_gram14_run : box10542_3_gram13_left.bind (run row10542Orientation.signs 17 0x431040b9b098b094908490629231403193b860a8b384b3914391b1849184a0818031) = box10542_3_gram14_run0 :=
  box10542_3_gram14_run0_eq

def box10542_3_gram14 : Tree 12 := .close 17 0x431040b9b098b094908490629231403193b860a8b384b3914391b1849184a0818031
private theorem box10542_3_gram14_checked : box10542_3_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram14_run (by decide +kernel)

private def box10542_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram13_right.bind (run row10542Orientation.signs 14 0x92319031421093b8b3844031b39193b843b8b3914391b18491848031))).map Grid.toRows)
private def box10542_3_gram15_run0 : Option (Grid 12) := box10542_3_gram15_run0Rows.map Grid.ofRows
private theorem box10542_3_gram15_run0_eq : (box10542_3_gram13_right.bind (run row10542Orientation.signs 14 0x92319031421093b8b3844031b39193b843b8b3914391b18491848031)) = box10542_3_gram15_run0 := by decide +kernel

private theorem box10542_3_gram15_run : box10542_3_gram13_right.bind (run row10542Orientation.signs 14 0x92319031421093b8b3844031b39193b843b8b3914391b18491848031) = box10542_3_gram15_run0 :=
  box10542_3_gram15_run0_eq

private def box10542_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram15_run0 0 0 1 10 (139636408699512) false).map Grid.toRows)
private def box10542_3_gram15_left : Option (Grid 12) := box10542_3_gram15_leftRows.map Grid.ofRows
private theorem box10542_3_gram15_left_eq : splitChild? row10542Orientation.signs box10542_3_gram15_run0 0 0 1 10 (139636408699512) false = box10542_3_gram15_left := by decide +kernel

private def box10542_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram15_run0 0 0 1 10 (139636408699512) true).map Grid.toRows)
private def box10542_3_gram15_right : Option (Grid 12) := box10542_3_gram15_rightRows.map Grid.ofRows
private theorem box10542_3_gram15_right_eq : splitChild? row10542Orientation.signs box10542_3_gram15_run0 0 0 1 10 (139636408699512) true = box10542_3_gram15_right := by decide +kernel

private def box10542_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram15_left.bind (run row10542Orientation.signs 4 0x4296648060a8a081))).map Grid.toRows)
private def box10542_3_gram16_run0 : Option (Grid 12) := box10542_3_gram16_run0Rows.map Grid.ofRows
private theorem box10542_3_gram16_run0_eq : (box10542_3_gram15_left.bind (run row10542Orientation.signs 4 0x4296648060a8a081)) = box10542_3_gram16_run0 := by decide +kernel

private theorem box10542_3_gram16_run : box10542_3_gram15_left.bind (run row10542Orientation.signs 4 0x4296648060a8a081) = box10542_3_gram16_run0 :=
  box10542_3_gram16_run0_eq

private def box10542_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram16_run0 0 0 1 8 (191153922295595) false).map Grid.toRows)
private def box10542_3_gram16_left : Option (Grid 12) := box10542_3_gram16_leftRows.map Grid.ofRows
private theorem box10542_3_gram16_left_eq : splitChild? row10542Orientation.signs box10542_3_gram16_run0 0 0 1 8 (191153922295595) false = box10542_3_gram16_left := by decide +kernel

private def box10542_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram16_run0 0 0 1 8 (191153922295595) true).map Grid.toRows)
private def box10542_3_gram16_right : Option (Grid 12) := box10542_3_gram16_rightRows.map Grid.ofRows
private theorem box10542_3_gram16_right_eq : splitChild? row10542Orientation.signs box10542_3_gram16_run0 0 0 1 8 (191153922295595) true = box10542_3_gram16_right := by decide +kernel

private def box10542_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram16_left.bind (run row10542Orientation.signs 9 0x90629231903193b860a8b38491844381a081))).map Grid.toRows)
private def box10542_3_gram17_run0 : Option (Grid 12) := box10542_3_gram17_run0Rows.map Grid.ofRows
private theorem box10542_3_gram17_run0_eq : (box10542_3_gram16_left.bind (run row10542Orientation.signs 9 0x90629231903193b860a8b38491844381a081)) = box10542_3_gram17_run0 := by decide +kernel

private theorem box10542_3_gram17_run : box10542_3_gram16_left.bind (run row10542Orientation.signs 9 0x90629231903193b860a8b38491844381a081) = box10542_3_gram17_run0 :=
  box10542_3_gram17_run0_eq

def box10542_3_gram17 : Tree 12 := .close 9 0x90629231903193b860a8b38491844381a081
private theorem box10542_3_gram17_checked : box10542_3_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram17_run (by decide +kernel)

private def box10542_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram16_right.bind (run row10542Orientation.signs 7 0x90629231324060a84381a0818031))).map Grid.toRows)
private def box10542_3_gram18_run0 : Option (Grid 12) := box10542_3_gram18_run0Rows.map Grid.ofRows
private theorem box10542_3_gram18_run0_eq : (box10542_3_gram16_right.bind (run row10542Orientation.signs 7 0x90629231324060a84381a0818031)) = box10542_3_gram18_run0 := by decide +kernel

private theorem box10542_3_gram18_run : box10542_3_gram16_right.bind (run row10542Orientation.signs 7 0x90629231324060a84381a0818031) = box10542_3_gram18_run0 :=
  box10542_3_gram18_run0_eq

def box10542_3_gram18 : Tree 12 := .close 7 0x90629231324060a84381a0818031
private theorem box10542_3_gram18_checked : box10542_3_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box10542_3_gram18_run (by decide +kernel)

def box10542_3_gram16 : Tree 12 := .split 4 0x4296648060a8a081 1 8 (191153922295595) box10542_3_gram17 box10542_3_gram18
private theorem box10542_3_gram16_checked : box10542_3_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box10542_3_gram16_run box10542_3_gram16_left_eq box10542_3_gram16_right_eq box10542_3_gram17_checked box10542_3_gram18_checked

private def box10542_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram15_right.bind (run row10542Orientation.signs 7 0x4296648060a8a083a391a941a841))).map Grid.toRows)
private def box10542_3_gram19_run0 : Option (Grid 12) := box10542_3_gram19_run0Rows.map Grid.ofRows
private theorem box10542_3_gram19_run0_eq : (box10542_3_gram15_right.bind (run row10542Orientation.signs 7 0x4296648060a8a083a391a941a841)) = box10542_3_gram19_run0 := by decide +kernel

private theorem box10542_3_gram19_run : box10542_3_gram15_right.bind (run row10542Orientation.signs 7 0x4296648060a8a083a391a941a841) = box10542_3_gram19_run0 :=
  box10542_3_gram19_run0_eq

private def box10542_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram19_run0 0 0 1 8 (191153922295595) false).map Grid.toRows)
private def box10542_3_gram19_left : Option (Grid 12) := box10542_3_gram19_leftRows.map Grid.ofRows
private theorem box10542_3_gram19_left_eq : splitChild? row10542Orientation.signs box10542_3_gram19_run0 0 0 1 8 (191153922295595) false = box10542_3_gram19_left := by decide +kernel

private def box10542_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram19_run0 0 0 1 8 (191153922295595) true).map Grid.toRows)
private def box10542_3_gram19_right : Option (Grid 12) := box10542_3_gram19_rightRows.map Grid.ofRows
private theorem box10542_3_gram19_right_eq : splitChild? row10542Orientation.signs box10542_3_gram19_run0 0 0 1 8 (191153922295595) true = box10542_3_gram19_right := by decide +kernel

private def box10542_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram19_left.bind (run row10542Orientation.signs 11 0x90629231903193b860a8b38491844381a081a8418031))).map Grid.toRows)
private def box10542_3_gram20_run0 : Option (Grid 12) := box10542_3_gram20_run0Rows.map Grid.ofRows
private theorem box10542_3_gram20_run0_eq : (box10542_3_gram19_left.bind (run row10542Orientation.signs 11 0x90629231903193b860a8b38491844381a081a8418031)) = box10542_3_gram20_run0 := by decide +kernel

private theorem box10542_3_gram20_run : box10542_3_gram19_left.bind (run row10542Orientation.signs 11 0x90629231903193b860a8b38491844381a081a8418031) = box10542_3_gram20_run0 :=
  box10542_3_gram20_run0_eq

def box10542_3_gram20 : Tree 12 := .close 11 0x90629231903193b860a8b38491844381a081a8418031
private theorem box10542_3_gram20_checked : box10542_3_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram20_run (by decide +kernel)

private def box10542_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram19_right.bind (run row10542Orientation.signs 10 0x10b9b098b0949062923132406098b18443818031))).map Grid.toRows)
private def box10542_3_gram21_run0 : Option (Grid 12) := box10542_3_gram21_run0Rows.map Grid.ofRows
private theorem box10542_3_gram21_run0_eq : (box10542_3_gram19_right.bind (run row10542Orientation.signs 10 0x10b9b098b0949062923132406098b18443818031)) = box10542_3_gram21_run0 := by decide +kernel

private theorem box10542_3_gram21_run : box10542_3_gram19_right.bind (run row10542Orientation.signs 10 0x10b9b098b0949062923132406098b18443818031) = box10542_3_gram21_run0 :=
  box10542_3_gram21_run0_eq

def box10542_3_gram21 : Tree 12 := .close 10 0x10b9b098b0949062923132406098b18443818031
private theorem box10542_3_gram21_checked : box10542_3_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box10542_3_gram21_run (by decide +kernel)

def box10542_3_gram19 : Tree 12 := .split 7 0x4296648060a8a083a391a941a841 1 8 (191153922295595) box10542_3_gram20 box10542_3_gram21
private theorem box10542_3_gram19_checked : box10542_3_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box10542_3_gram19_run box10542_3_gram19_left_eq box10542_3_gram19_right_eq box10542_3_gram20_checked box10542_3_gram21_checked

def box10542_3_gram15 : Tree 12 := .split 14 0x92319031421093b8b3844031b39193b843b8b3914391b18491848031 1 10 (139636408699512) box10542_3_gram16 box10542_3_gram19
private theorem box10542_3_gram15_checked : box10542_3_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box10542_3_gram15_run box10542_3_gram15_left_eq box10542_3_gram15_right_eq box10542_3_gram16_checked box10542_3_gram19_checked

def box10542_3_gram13 : Tree 12 := .split 0 0x0 1 8 (177042217824946) box10542_3_gram14 box10542_3_gram15
private theorem box10542_3_gram13_checked : box10542_3_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box10542_3_gram13_run box10542_3_gram13_left_eq box10542_3_gram13_right_eq box10542_3_gram14_checked box10542_3_gram15_checked

private def box10542_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram12_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_3_gram22_run0 : Option (Grid 12) := box10542_3_gram22_run0Rows.map Grid.ofRows
private theorem box10542_3_gram22_run0_eq : (box10542_3_gram12_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_3_gram22_run0 := by decide +kernel

private theorem box10542_3_gram22_run : box10542_3_gram12_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_3_gram22_run0 :=
  box10542_3_gram22_run0_eq

private def box10542_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram22_run0 0 0 1 8 (177042217824946) false).map Grid.toRows)
private def box10542_3_gram22_left : Option (Grid 12) := box10542_3_gram22_leftRows.map Grid.ofRows
private theorem box10542_3_gram22_left_eq : splitChild? row10542Orientation.signs box10542_3_gram22_run0 0 0 1 8 (177042217824946) false = box10542_3_gram22_left := by decide +kernel

private def box10542_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram22_run0 0 0 1 8 (177042217824946) true).map Grid.toRows)
private def box10542_3_gram22_right : Option (Grid 12) := box10542_3_gram22_rightRows.map Grid.ofRows
private theorem box10542_3_gram22_right_eq : splitChild? row10542Orientation.signs box10542_3_gram22_run0 0 0 1 8 (177042217824946) true = box10542_3_gram22_right := by decide +kernel

private def box10542_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram22_left.bind (run row10542Orientation.signs 21 0x9062923132404310421060a842969231903140316480431093b8b384b39143914031b184918443818031))).map Grid.toRows)
private def box10542_3_gram23_run0 : Option (Grid 12) := box10542_3_gram23_run0Rows.map Grid.ofRows
private theorem box10542_3_gram23_run0_eq : (box10542_3_gram22_left.bind (run row10542Orientation.signs 21 0x9062923132404310421060a842969231903140316480431093b8b384b39143914031b184918443818031)) = box10542_3_gram23_run0 := by decide +kernel

private theorem box10542_3_gram23_run : box10542_3_gram22_left.bind (run row10542Orientation.signs 21 0x9062923132404310421060a842969231903140316480431093b8b384b39143914031b184918443818031) = box10542_3_gram23_run0 :=
  box10542_3_gram23_run0_eq

def box10542_3_gram23 : Tree 12 := .close 21 0x9062923132404310421060a842969231903140316480431093b8b384b39143914031b184918443818031
private theorem box10542_3_gram23_checked : box10542_3_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram23_run (by decide +kernel)

private def box10542_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram22_right.bind (run row10542Orientation.signs 27 0x85baba8585baba8585baba8585baba8585baba8585ba93b8ba85b38485ba43b8ba85b39193b8b3914391ba41b384b184918443818031))).map Grid.toRows)
private def box10542_3_gram24_run0 : Option (Grid 12) := box10542_3_gram24_run0Rows.map Grid.ofRows
private theorem box10542_3_gram24_run0_eq : (box10542_3_gram22_right.bind (run row10542Orientation.signs 27 0x85baba8585baba8585baba8585baba8585baba8585ba93b8ba85b38485ba43b8ba85b39193b8b3914391ba41b384b184918443818031)) = box10542_3_gram24_run0 := by decide +kernel

private theorem box10542_3_gram24_run : box10542_3_gram22_right.bind (run row10542Orientation.signs 27 0x85baba8585baba8585baba8585baba8585baba8585ba93b8ba85b38485ba43b8ba85b39193b8b3914391ba41b384b184918443818031) = box10542_3_gram24_run0 :=
  box10542_3_gram24_run0_eq

private def box10542_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram24_run0 0 0 1 10 (183389220744000) false).map Grid.toRows)
private def box10542_3_gram24_left : Option (Grid 12) := box10542_3_gram24_leftRows.map Grid.ofRows
private theorem box10542_3_gram24_left_eq : splitChild? row10542Orientation.signs box10542_3_gram24_run0 0 0 1 10 (183389220744000) false = box10542_3_gram24_left := by decide +kernel

private def box10542_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_3_gram24_run0 0 0 1 10 (183389220744000) true).map Grid.toRows)
private def box10542_3_gram24_right : Option (Grid 12) := box10542_3_gram24_rightRows.map Grid.ofRows
private theorem box10542_3_gram24_right_eq : splitChild? row10542Orientation.signs box10542_3_gram24_run0 0 0 1 10 (183389220744000) true = box10542_3_gram24_right := by decide +kernel

private def box10542_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram24_left.bind (run row10542Orientation.signs 32 0x931093a8a8b591b4b1a490626052a9b150a1a391ba41a9419231903151baba85a1b491b4b1a4519385ba53ba95b853a860a8ba8551a4a68085baa8b5ba85a391ba41a941))).map Grid.toRows)
private def box10542_3_gram25_run0 : Option (Grid 12) := box10542_3_gram25_run0Rows.map Grid.ofRows
private theorem box10542_3_gram25_run0_eq : (box10542_3_gram24_left.bind (run row10542Orientation.signs 32 0x931093a8a8b591b4b1a490626052a9b150a1a391ba41a9419231903151baba85a1b491b4b1a4519385ba53ba95b853a860a8ba8551a4a68085baa8b5ba85a391ba41a941)) = box10542_3_gram25_run0 := by decide +kernel

private def box10542_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram25_run0.bind (run row10542Orientation.signs 2 0x931093a8))).map Grid.toRows)
private def box10542_3_gram25_run32 : Option (Grid 12) := box10542_3_gram25_run32Rows.map Grid.ofRows
private theorem box10542_3_gram25_run32_eq : (box10542_3_gram25_run0.bind (run row10542Orientation.signs 2 0x931093a8)) = box10542_3_gram25_run32 := by decide +kernel

private theorem box10542_3_gram25_run : box10542_3_gram24_left.bind (run row10542Orientation.signs 34 0x931093a8a8b591b4b1a490626052a9b150a1a391ba41a9419231903151baba85a1b491b4b1a4519385ba53ba95b853a860a8ba8551a4a68085baa8b5ba85a391ba41a941) = box10542_3_gram25_run32 :=
  run_from_eq row10542Orientation.signs 32 2 0x931093a8a8b591b4b1a490626052a9b150a1a391ba41a9419231903151baba85a1b491b4b1a4519385ba53ba95b853a860a8ba8551a4a68085baa8b5ba85a391ba41a941 box10542_3_gram25_run0_eq (box10542_3_gram25_run32_eq)

def box10542_3_gram25 : Tree 12 := .close 34 0x931093a8a8b591b4b1a490626052a9b150a1a391ba41a9419231903151baba85a1b491b4b1a4519385ba53ba95b853a860a8ba8551a4a68085baa8b5ba85a391ba41a941
private theorem box10542_3_gram25_checked : box10542_3_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box10542_3_gram25_run (by decide +kernel)

private def box10542_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_3_gram24_right.bind (run row10542Orientation.signs 1 0xa031))).map Grid.toRows)
private def box10542_3_gram26_run0 : Option (Grid 12) := box10542_3_gram26_run0Rows.map Grid.ofRows
private theorem box10542_3_gram26_run0_eq : (box10542_3_gram24_right.bind (run row10542Orientation.signs 1 0xa031)) = box10542_3_gram26_run0 := by decide +kernel

private theorem box10542_3_gram26_run : box10542_3_gram24_right.bind (run row10542Orientation.signs 1 0xa031) = box10542_3_gram26_run0 :=
  box10542_3_gram26_run0_eq

def box10542_3_gram26 : Tree 12 := .close 1 0xa031
private theorem box10542_3_gram26_checked : box10542_3_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box10542_3_gram26_run (by decide +kernel)

def box10542_3_gram24 : Tree 12 := .split 27 0x85baba8585baba8585baba8585baba8585baba8585ba93b8ba85b38485ba43b8ba85b39193b8b3914391ba41b384b184918443818031 1 10 (183389220744000) box10542_3_gram25 box10542_3_gram26
private theorem box10542_3_gram24_checked : box10542_3_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box10542_3_gram24_run box10542_3_gram24_left_eq box10542_3_gram24_right_eq box10542_3_gram25_checked box10542_3_gram26_checked

def box10542_3_gram22 : Tree 12 := .split 1 0xa041 1 8 (177042217824946) box10542_3_gram23 box10542_3_gram24
private theorem box10542_3_gram22_checked : box10542_3_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box10542_3_gram22_run box10542_3_gram22_left_eq box10542_3_gram22_right_eq box10542_3_gram23_checked box10542_3_gram24_checked

def box10542_3_gram12 : Tree 12 := .split 0 0x0 1 10 (161512814721756) box10542_3_gram13 box10542_3_gram22
private theorem box10542_3_gram12_checked : box10542_3_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box10542_3_gram12_run box10542_3_gram12_left_eq box10542_3_gram12_right_eq box10542_3_gram13_checked box10542_3_gram22_checked

def box10542_3_gram10 : Tree 12 := .split 10 0x8143403143104031431040314310a04140314310 1 8 (148818808883647) box10542_3_gram11 box10542_3_gram12
private theorem box10542_3_gram10_checked : box10542_3_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_3_gram10_run box10542_3_gram10_left_eq box10542_3_gram10_right_eq box10542_3_gram11_checked box10542_3_gram12_checked

def box10542_3_gram0 : Tree 12 := .split 17 0x40312130321021303210213032102130321021303210a9b4b194a083908343912130 1 10 (117760002677268) box10542_3_gram1 box10542_3_gram10
private theorem box10542_3_gram0_checked : box10542_3_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_3_start = true :=
  Tree.checkToFrom_split_eq box10542_3_gram0_run box10542_3_gram0_left_eq box10542_3_gram0_right_eq box10542_3_gram1_checked box10542_3_gram10_checked

def box10542_3 : CoherenceTree 12 := .box box10542_3_gram0

theorem box10542_3_checked : box10542_3.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box10542_3_gram0)
    box10542_3_start_eq box10542_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
