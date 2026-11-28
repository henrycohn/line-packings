module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10542_8_start : Option (Grid 12) := box10542_8_startRows.map Grid.ofRows
private theorem box10542_8_start_eq : (some (angleStart row10542Pattern row10542Cuts (206743370393976, 207112806300908))) = box10542_8_start := by decide +kernel

private def box10542_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_start.bind (run row10542Orientation.signs 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130))).map Grid.toRows)
private def box10542_8_gram0_run0 : Option (Grid 12) := box10542_8_gram0_run0Rows.map Grid.ofRows
private theorem box10542_8_gram0_run0_eq : (box10542_8_start.bind (run row10542Orientation.signs 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130)) = box10542_8_gram0_run0 := by decide +kernel

private theorem box10542_8_gram0_run : box10542_8_start.bind (run row10542Orientation.signs 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130) = box10542_8_gram0_run0 :=
  box10542_8_gram0_run0_eq

private def box10542_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram0_run0 0 0 1 10 (122888441299331) false).map Grid.toRows)
private def box10542_8_gram0_left : Option (Grid 12) := box10542_8_gram0_leftRows.map Grid.ofRows
private theorem box10542_8_gram0_left_eq : splitChild? row10542Orientation.signs box10542_8_gram0_run0 0 0 1 10 (122888441299331) false = box10542_8_gram0_left := by decide +kernel

private def box10542_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram0_run0 0 0 1 10 (122888441299331) true).map Grid.toRows)
private def box10542_8_gram0_right : Option (Grid 12) := box10542_8_gram0_rightRows.map Grid.ofRows
private theorem box10542_8_gram0_right_eq : splitChild? row10542Orientation.signs box10542_8_gram0_run0 0 0 1 10 (122888441299331) true = box10542_8_gram0_right := by decide +kernel

private def box10542_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram0_left.bind (run row10542Orientation.signs 10 0x81434310403143104031431040314310b1a44031))).map Grid.toRows)
private def box10542_8_gram1_run0 : Option (Grid 12) := box10542_8_gram1_run0Rows.map Grid.ofRows
private theorem box10542_8_gram1_run0_eq : (box10542_8_gram0_left.bind (run row10542Orientation.signs 10 0x81434310403143104031431040314310b1a44031)) = box10542_8_gram1_run0 := by decide +kernel

private theorem box10542_8_gram1_run : box10542_8_gram0_left.bind (run row10542Orientation.signs 10 0x81434310403143104031431040314310b1a44031) = box10542_8_gram1_run0 :=
  box10542_8_gram1_run0_eq

private def box10542_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram1_run0 0 0 1 8 (151120572881435) false).map Grid.toRows)
private def box10542_8_gram1_left : Option (Grid 12) := box10542_8_gram1_leftRows.map Grid.ofRows
private theorem box10542_8_gram1_left_eq : splitChild? row10542Orientation.signs box10542_8_gram1_run0 0 0 1 8 (151120572881435) false = box10542_8_gram1_left := by decide +kernel

private def box10542_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram1_run0 0 0 1 8 (151120572881435) true).map Grid.toRows)
private def box10542_8_gram1_right : Option (Grid 12) := box10542_8_gram1_rightRows.map Grid.ofRows
private theorem box10542_8_gram1_right_eq : splitChild? row10542Orientation.signs box10542_8_gram1_run0 0 0 1 8 (151120572881435) true = box10542_8_gram1_right := by decide +kernel

private def box10542_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram1_left.bind (run row10542Orientation.signs 20 0x312021baa286a894b2a1ba41a941a6808230a21060a8a1b4a0b4b1849184b08481434381a0818041))).map Grid.toRows)
private def box10542_8_gram2_run0 : Option (Grid 12) := box10542_8_gram2_run0Rows.map Grid.ofRows
private theorem box10542_8_gram2_run0_eq : (box10542_8_gram1_left.bind (run row10542Orientation.signs 20 0x312021baa286a894b2a1ba41a941a6808230a21060a8a1b4a0b4b1849184b08481434381a0818041)) = box10542_8_gram2_run0 := by decide +kernel

private theorem box10542_8_gram2_run : box10542_8_gram1_left.bind (run row10542Orientation.signs 20 0x312021baa286a894b2a1ba41a941a6808230a21060a8a1b4a0b4b1849184b08481434381a0818041) = box10542_8_gram2_run0 :=
  box10542_8_gram2_run0_eq

def box10542_8_gram2 : Tree 12 := .close 20 0x312021baa286a894b2a1ba41a941a6808230a21060a8a1b4a0b4b1849184b08481434381a0818041
private theorem box10542_8_gram2_checked : box10542_8_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram2_run (by decide +kernel)

private def box10542_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram1_right.bind (run row10542Orientation.signs 2 0xa1b49184))).map Grid.toRows)
private def box10542_8_gram3_run0 : Option (Grid 12) := box10542_8_gram3_run0Rows.map Grid.ofRows
private theorem box10542_8_gram3_run0_eq : (box10542_8_gram1_right.bind (run row10542Orientation.signs 2 0xa1b49184)) = box10542_8_gram3_run0 := by decide +kernel

private theorem box10542_8_gram3_run : box10542_8_gram1_right.bind (run row10542Orientation.signs 2 0xa1b49184) = box10542_8_gram3_run0 :=
  box10542_8_gram3_run0_eq

private def box10542_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram3_run0 0 0 1 10 (80900615011536) false).map Grid.toRows)
private def box10542_8_gram3_left : Option (Grid 12) := box10542_8_gram3_leftRows.map Grid.ofRows
private theorem box10542_8_gram3_left_eq : splitChild? row10542Orientation.signs box10542_8_gram3_run0 0 0 1 10 (80900615011536) false = box10542_8_gram3_left := by decide +kernel

private def box10542_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram3_run0 0 0 1 10 (80900615011536) true).map Grid.toRows)
private def box10542_8_gram3_right : Option (Grid 12) := box10542_8_gram3_rightRows.map Grid.ofRows
private theorem box10542_8_gram3_right_eq : splitChild? row10542Orientation.signs box10542_8_gram3_run0 0 0 1 10 (80900615011536) true = box10542_8_gram3_right := by decide +kernel

private def box10542_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram3_left.bind (run row10542Orientation.signs 12 0xa871873171a881a487a3a87387a1a387a89487a1a391a941))).map Grid.toRows)
private def box10542_8_gram4_run0 : Option (Grid 12) := box10542_8_gram4_run0Rows.map Grid.ofRows
private theorem box10542_8_gram4_run0_eq : (box10542_8_gram3_left.bind (run row10542Orientation.signs 12 0xa871873171a881a487a3a87387a1a387a89487a1a391a941)) = box10542_8_gram4_run0 := by decide +kernel

private theorem box10542_8_gram4_run : box10542_8_gram3_left.bind (run row10542Orientation.signs 12 0xa871873171a881a487a3a87387a1a387a89487a1a391a941) = box10542_8_gram4_run0 :=
  box10542_8_gram4_run0_eq

def box10542_8_gram4 : Tree 12 := .close 12 0xa871873171a881a487a3a87387a1a387a89487a1a391a941
private theorem box10542_8_gram4_checked : box10542_8_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram4_run (by decide +kernel)

private def box10542_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_8_gram5_run0 : Option (Grid 12) := box10542_8_gram5_run0Rows.map Grid.ofRows
private theorem box10542_8_gram5_run0_eq : (box10542_8_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_8_gram5_run0 := by decide +kernel

private theorem box10542_8_gram5_run : box10542_8_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_8_gram5_run0 :=
  box10542_8_gram5_run0_eq

private def box10542_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram5_run0 0 0 1 8 (179116689591171) false).map Grid.toRows)
private def box10542_8_gram5_left : Option (Grid 12) := box10542_8_gram5_leftRows.map Grid.ofRows
private theorem box10542_8_gram5_left_eq : splitChild? row10542Orientation.signs box10542_8_gram5_run0 0 0 1 8 (179116689591171) false = box10542_8_gram5_left := by decide +kernel

private def box10542_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram5_run0 0 0 1 8 (179116689591171) true).map Grid.toRows)
private def box10542_8_gram5_right : Option (Grid 12) := box10542_8_gram5_rightRows.map Grid.ofRows
private theorem box10542_8_gram5_right_eq : splitChild? row10542Orientation.signs box10542_8_gram5_run0 0 0 1 8 (179116689591171) true = box10542_8_gram5_right := by decide +kernel

private def box10542_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram5_left.bind (run row10542Orientation.signs 19 0xb2a1b29192312130321021baa286a89493844391ba41a941a680823060a8b1849184a0818031))).map Grid.toRows)
private def box10542_8_gram6_run0 : Option (Grid 12) := box10542_8_gram6_run0Rows.map Grid.ofRows
private theorem box10542_8_gram6_run0_eq : (box10542_8_gram5_left.bind (run row10542Orientation.signs 19 0xb2a1b29192312130321021baa286a89493844391ba41a941a680823060a8b1849184a0818031)) = box10542_8_gram6_run0 := by decide +kernel

private theorem box10542_8_gram6_run : box10542_8_gram5_left.bind (run row10542Orientation.signs 19 0xb2a1b29192312130321021baa286a89493844391ba41a941a680823060a8b1849184a0818031) = box10542_8_gram6_run0 :=
  box10542_8_gram6_run0_eq

def box10542_8_gram6 : Tree 12 := .close 19 0xb2a1b29192312130321021baa286a89493844391ba41a941a680823060a8b1849184a0818031
private theorem box10542_8_gram6_checked : box10542_8_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram6_run (by decide +kernel)

private def box10542_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram5_right.bind (run row10542Orientation.signs 12 0x93b8a286b384b39143919031a6808230b1849184a0818031))).map Grid.toRows)
private def box10542_8_gram7_run0 : Option (Grid 12) := box10542_8_gram7_run0Rows.map Grid.ofRows
private theorem box10542_8_gram7_run0_eq : (box10542_8_gram5_right.bind (run row10542Orientation.signs 12 0x93b8a286b384b39143919031a6808230b1849184a0818031)) = box10542_8_gram7_run0 := by decide +kernel

private theorem box10542_8_gram7_run : box10542_8_gram5_right.bind (run row10542Orientation.signs 12 0x93b8a286b384b39143919031a6808230b1849184a0818031) = box10542_8_gram7_run0 :=
  box10542_8_gram7_run0_eq

private def box10542_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram7_run0 0 0 1 10 (101894528155433) false).map Grid.toRows)
private def box10542_8_gram7_left : Option (Grid 12) := box10542_8_gram7_leftRows.map Grid.ofRows
private theorem box10542_8_gram7_left_eq : splitChild? row10542Orientation.signs box10542_8_gram7_run0 0 0 1 10 (101894528155433) false = box10542_8_gram7_left := by decide +kernel

private def box10542_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram7_run0 0 0 1 10 (101894528155433) true).map Grid.toRows)
private def box10542_8_gram7_right : Option (Grid 12) := box10542_8_gram7_rightRows.map Grid.ofRows
private theorem box10542_8_gram7_right_eq : splitChild? row10542Orientation.signs box10542_8_gram7_run0 0 0 1 10 (101894528155433) true = box10542_8_gram7_right := by decide +kernel

private def box10542_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram7_left.bind (run row10542Orientation.signs 13 0x90629231321021ba60a8a2b5b2a1a2b5b2a1a2b5b2a1a081ba41))).map Grid.toRows)
private def box10542_8_gram8_run0 : Option (Grid 12) := box10542_8_gram8_run0Rows.map Grid.ofRows
private theorem box10542_8_gram8_run0_eq : (box10542_8_gram7_left.bind (run row10542Orientation.signs 13 0x90629231321021ba60a8a2b5b2a1a2b5b2a1a2b5b2a1a081ba41)) = box10542_8_gram8_run0 := by decide +kernel

private theorem box10542_8_gram8_run : box10542_8_gram7_left.bind (run row10542Orientation.signs 13 0x90629231321021ba60a8a2b5b2a1a2b5b2a1a2b5b2a1a081ba41) = box10542_8_gram8_run0 :=
  box10542_8_gram8_run0_eq

def box10542_8_gram8 : Tree 12 := .close 13 0x90629231321021ba60a8a2b5b2a1a2b5b2a1a2b5b2a1a081ba41
private theorem box10542_8_gram8_checked : box10542_8_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram8_run (by decide +kernel)

private def box10542_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram7_right.bind (run row10542Orientation.signs 19 0x906292312130321021baa2b5b2a160a8a2b5ba85b2a185baa286ba85a68085baba41a841a041))).map Grid.toRows)
private def box10542_8_gram9_run0 : Option (Grid 12) := box10542_8_gram9_run0Rows.map Grid.ofRows
private theorem box10542_8_gram9_run0_eq : (box10542_8_gram7_right.bind (run row10542Orientation.signs 19 0x906292312130321021baa2b5b2a160a8a2b5ba85b2a185baa286ba85a68085baba41a841a041)) = box10542_8_gram9_run0 := by decide +kernel

private theorem box10542_8_gram9_run : box10542_8_gram7_right.bind (run row10542Orientation.signs 19 0x906292312130321021baa2b5b2a160a8a2b5ba85b2a185baa286ba85a68085baba41a841a041) = box10542_8_gram9_run0 :=
  box10542_8_gram9_run0_eq

def box10542_8_gram9 : Tree 12 := .close 19 0x906292312130321021baa2b5b2a160a8a2b5ba85b2a185baa286ba85a68085baba41a841a041
private theorem box10542_8_gram9_checked : box10542_8_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box10542_8_gram9_run (by decide +kernel)

def box10542_8_gram7 : Tree 12 := .split 12 0x93b8a286b384b39143919031a6808230b1849184a0818031 1 10 (101894528155433) box10542_8_gram8 box10542_8_gram9
private theorem box10542_8_gram7_checked : box10542_8_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box10542_8_gram7_run box10542_8_gram7_left_eq box10542_8_gram7_right_eq box10542_8_gram8_checked box10542_8_gram9_checked

def box10542_8_gram5 : Tree 12 := .split 1 0xa041 1 8 (179116689591171) box10542_8_gram6 box10542_8_gram7
private theorem box10542_8_gram5_checked : box10542_8_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_8_gram5_run box10542_8_gram5_left_eq box10542_8_gram5_right_eq box10542_8_gram6_checked box10542_8_gram7_checked

def box10542_8_gram3 : Tree 12 := .split 2 0xa1b49184 1 10 (80900615011536) box10542_8_gram4 box10542_8_gram5
private theorem box10542_8_gram3_checked : box10542_8_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_8_gram3_run box10542_8_gram3_left_eq box10542_8_gram3_right_eq box10542_8_gram4_checked box10542_8_gram5_checked

def box10542_8_gram1 : Tree 12 := .split 10 0x81434310403143104031431040314310b1a44031 1 8 (151120572881435) box10542_8_gram2 box10542_8_gram3
private theorem box10542_8_gram1_checked : box10542_8_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_8_gram1_run box10542_8_gram1_left_eq box10542_8_gram1_right_eq box10542_8_gram2_checked box10542_8_gram3_checked

private def box10542_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram0_right.bind (run row10542Orientation.signs 7 0x4310814340314310403143104031))).map Grid.toRows)
private def box10542_8_gram10_run0 : Option (Grid 12) := box10542_8_gram10_run0Rows.map Grid.ofRows
private theorem box10542_8_gram10_run0_eq : (box10542_8_gram0_right.bind (run row10542Orientation.signs 7 0x4310814340314310403143104031)) = box10542_8_gram10_run0 := by decide +kernel

private theorem box10542_8_gram10_run : box10542_8_gram0_right.bind (run row10542Orientation.signs 7 0x4310814340314310403143104031) = box10542_8_gram10_run0 :=
  box10542_8_gram10_run0_eq

private def box10542_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram10_run0 0 0 1 8 (151120572881435) false).map Grid.toRows)
private def box10542_8_gram10_left : Option (Grid 12) := box10542_8_gram10_leftRows.map Grid.ofRows
private theorem box10542_8_gram10_left_eq : splitChild? row10542Orientation.signs box10542_8_gram10_run0 0 0 1 8 (151120572881435) false = box10542_8_gram10_left := by decide +kernel

private def box10542_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram10_run0 0 0 1 8 (151120572881435) true).map Grid.toRows)
private def box10542_8_gram10_right : Option (Grid 12) := box10542_8_gram10_rightRows.map Grid.ofRows
private theorem box10542_8_gram10_right_eq : splitChild? row10542Orientation.signs box10542_8_gram10_run0 0 0 1 8 (151120572881435) true = box10542_8_gram10_right := by decide +kernel

private def box10542_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10542_8_gram11_run0 : Option (Grid 12) := box10542_8_gram11_run0Rows.map Grid.ofRows
private theorem box10542_8_gram11_run0_eq : (box10542_8_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381)) = box10542_8_gram11_run0 := by decide +kernel

private theorem box10542_8_gram11_run : box10542_8_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381) = box10542_8_gram11_run0 :=
  box10542_8_gram11_run0_eq

def box10542_8_gram11 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10542_8_gram11_checked : box10542_8_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram11_run (by decide +kernel)

private theorem box10542_8_gram12_run : box10542_8_gram10_right.bind (run row10542Orientation.signs 0 0x0) = box10542_8_gram10_right :=
  run_from_zero row10542Orientation.signs 0 box10542_8_gram10_right

private def box10542_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram10_right 0 0 1 10 (165000623800119) false).map Grid.toRows)
private def box10542_8_gram12_left : Option (Grid 12) := box10542_8_gram12_leftRows.map Grid.ofRows
private theorem box10542_8_gram12_left_eq : splitChild? row10542Orientation.signs box10542_8_gram10_right 0 0 1 10 (165000623800119) false = box10542_8_gram12_left := by decide +kernel

private def box10542_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram10_right 0 0 1 10 (165000623800119) true).map Grid.toRows)
private def box10542_8_gram12_right : Option (Grid 12) := box10542_8_gram12_rightRows.map Grid.ofRows
private theorem box10542_8_gram12_right_eq : splitChild? row10542Orientation.signs box10542_8_gram10_right 0 0 1 10 (165000623800119) true = box10542_8_gram12_right := by decide +kernel

private theorem box10542_8_gram13_run : box10542_8_gram12_left.bind (run row10542Orientation.signs 0 0x0) = box10542_8_gram12_left :=
  run_from_zero row10542Orientation.signs 0 box10542_8_gram12_left

private def box10542_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram12_left 0 0 1 8 (179116689591171) false).map Grid.toRows)
private def box10542_8_gram13_left : Option (Grid 12) := box10542_8_gram13_leftRows.map Grid.ofRows
private theorem box10542_8_gram13_left_eq : splitChild? row10542Orientation.signs box10542_8_gram12_left 0 0 1 8 (179116689591171) false = box10542_8_gram13_left := by decide +kernel

private def box10542_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram12_left 0 0 1 8 (179116689591171) true).map Grid.toRows)
private def box10542_8_gram13_right : Option (Grid 12) := box10542_8_gram13_rightRows.map Grid.ofRows
private theorem box10542_8_gram13_right_eq : splitChild? row10542Orientation.signs box10542_8_gram12_left 0 0 1 8 (179116689591171) true = box10542_8_gram13_right := by decide +kernel

private def box10542_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram13_left.bind (run row10542Orientation.signs 19 0x9062923190313240421060a842969231403164804310938440314310403143919184a0818031))).map Grid.toRows)
private def box10542_8_gram14_run0 : Option (Grid 12) := box10542_8_gram14_run0Rows.map Grid.ofRows
private theorem box10542_8_gram14_run0_eq : (box10542_8_gram13_left.bind (run row10542Orientation.signs 19 0x9062923190313240421060a842969231403164804310938440314310403143919184a0818031)) = box10542_8_gram14_run0 := by decide +kernel

private theorem box10542_8_gram14_run : box10542_8_gram13_left.bind (run row10542Orientation.signs 19 0x9062923190313240421060a842969231403164804310938440314310403143919184a0818031) = box10542_8_gram14_run0 :=
  box10542_8_gram14_run0_eq

def box10542_8_gram14 : Tree 12 := .close 19 0x9062923190313240421060a842969231403164804310938440314310403143919184a0818031
private theorem box10542_8_gram14_checked : box10542_8_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram14_run (by decide +kernel)

private def box10542_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram13_right.bind (run row10542Orientation.signs 1 0xb184))).map Grid.toRows)
private def box10542_8_gram15_run0 : Option (Grid 12) := box10542_8_gram15_run0Rows.map Grid.ofRows
private theorem box10542_8_gram15_run0_eq : (box10542_8_gram13_right.bind (run row10542Orientation.signs 1 0xb184)) = box10542_8_gram15_run0 := by decide +kernel

private theorem box10542_8_gram15_run : box10542_8_gram13_right.bind (run row10542Orientation.signs 1 0xb184) = box10542_8_gram15_run0 :=
  box10542_8_gram15_run0_eq

private def box10542_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram15_run0 0 0 1 10 (143944532549725) false).map Grid.toRows)
private def box10542_8_gram15_left : Option (Grid 12) := box10542_8_gram15_leftRows.map Grid.ofRows
private theorem box10542_8_gram15_left_eq : splitChild? row10542Orientation.signs box10542_8_gram15_run0 0 0 1 10 (143944532549725) false = box10542_8_gram15_left := by decide +kernel

private def box10542_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram15_run0 0 0 1 10 (143944532549725) true).map Grid.toRows)
private def box10542_8_gram15_right : Option (Grid 12) := box10542_8_gram15_rightRows.map Grid.ofRows
private theorem box10542_8_gram15_right_eq : splitChild? row10542Orientation.signs box10542_8_gram15_run0 0 0 1 10 (143944532549725) true = box10542_8_gram15_right := by decide +kernel

private def box10542_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram15_left.bind (run row10542Orientation.signs 2 0xba85ba41))).map Grid.toRows)
private def box10542_8_gram16_run0 : Option (Grid 12) := box10542_8_gram16_run0Rows.map Grid.ofRows
private theorem box10542_8_gram16_run0_eq : (box10542_8_gram15_left.bind (run row10542Orientation.signs 2 0xba85ba41)) = box10542_8_gram16_run0 := by decide +kernel

private theorem box10542_8_gram16_run : box10542_8_gram15_left.bind (run row10542Orientation.signs 2 0xba85ba41) = box10542_8_gram16_run0 :=
  box10542_8_gram16_run0_eq

private def box10542_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram16_run0 0 0 1 8 (193114747946039) false).map Grid.toRows)
private def box10542_8_gram16_left : Option (Grid 12) := box10542_8_gram16_leftRows.map Grid.ofRows
private theorem box10542_8_gram16_left_eq : splitChild? row10542Orientation.signs box10542_8_gram16_run0 0 0 1 8 (193114747946039) false = box10542_8_gram16_left := by decide +kernel

private def box10542_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram16_run0 0 0 1 8 (193114747946039) true).map Grid.toRows)
private def box10542_8_gram16_right : Option (Grid 12) := box10542_8_gram16_rightRows.map Grid.ofRows
private theorem box10542_8_gram16_right_eq : splitChild? row10542Orientation.signs box10542_8_gram16_run0 0 0 1 8 (193114747946039) true = box10542_8_gram16_right := by decide +kernel

private def box10542_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram16_left.bind (run row10542Orientation.signs 27 0x932121b02130b210321021baa2b5ba85b094b0849062b2a19231403185ba93b860a8a286b3844391a680b18491844381a081a8418031))).map Grid.toRows)
private def box10542_8_gram17_run0 : Option (Grid 12) := box10542_8_gram17_run0Rows.map Grid.ofRows
private theorem box10542_8_gram17_run0_eq : (box10542_8_gram16_left.bind (run row10542Orientation.signs 27 0x932121b02130b210321021baa2b5ba85b094b0849062b2a19231403185ba93b860a8a286b3844391a680b18491844381a081a8418031)) = box10542_8_gram17_run0 := by decide +kernel

private theorem box10542_8_gram17_run : box10542_8_gram16_left.bind (run row10542Orientation.signs 27 0x932121b02130b210321021baa2b5ba85b094b0849062b2a19231403185ba93b860a8a286b3844391a680b18491844381a081a8418031) = box10542_8_gram17_run0 :=
  box10542_8_gram17_run0_eq

def box10542_8_gram17 : Tree 12 := .close 27 0x932121b02130b210321021baa2b5ba85b094b0849062b2a19231403185ba93b860a8a286b3844391a680b18491844381a081a8418031
private theorem box10542_8_gram17_checked : box10542_8_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram17_run (by decide +kernel)

private def box10542_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram16_right.bind (run row10542Orientation.signs 22 0x906292312130321021baa2b5b2a1a2b5b2a1903160a8a286ba85ba41a680823085bab1849184a081a8418031))).map Grid.toRows)
private def box10542_8_gram18_run0 : Option (Grid 12) := box10542_8_gram18_run0Rows.map Grid.ofRows
private theorem box10542_8_gram18_run0_eq : (box10542_8_gram16_right.bind (run row10542Orientation.signs 22 0x906292312130321021baa2b5b2a1a2b5b2a1903160a8a286ba85ba41a680823085bab1849184a081a8418031)) = box10542_8_gram18_run0 := by decide +kernel

private theorem box10542_8_gram18_run : box10542_8_gram16_right.bind (run row10542Orientation.signs 22 0x906292312130321021baa2b5b2a1a2b5b2a1903160a8a286ba85ba41a680823085bab1849184a081a8418031) = box10542_8_gram18_run0 :=
  box10542_8_gram18_run0_eq

def box10542_8_gram18 : Tree 12 := .close 22 0x906292312130321021baa2b5b2a1a2b5b2a1903160a8a286ba85ba41a680823085bab1849184a081a8418031
private theorem box10542_8_gram18_checked : box10542_8_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box10542_8_gram18_run (by decide +kernel)

def box10542_8_gram16 : Tree 12 := .split 2 0xba85ba41 1 8 (193114747946039) box10542_8_gram17 box10542_8_gram18
private theorem box10542_8_gram16_checked : box10542_8_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box10542_8_gram16_run box10542_8_gram16_left_eq box10542_8_gram16_right_eq box10542_8_gram17_checked box10542_8_gram18_checked

private def box10542_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram15_right.bind (run row10542Orientation.signs 6 0xba8585baba8585baba41a041))).map Grid.toRows)
private def box10542_8_gram19_run0 : Option (Grid 12) := box10542_8_gram19_run0Rows.map Grid.ofRows
private theorem box10542_8_gram19_run0_eq : (box10542_8_gram15_right.bind (run row10542Orientation.signs 6 0xba8585baba8585baba41a041)) = box10542_8_gram19_run0 := by decide +kernel

private theorem box10542_8_gram19_run : box10542_8_gram15_right.bind (run row10542Orientation.signs 6 0xba8585baba8585baba41a041) = box10542_8_gram19_run0 :=
  box10542_8_gram19_run0_eq

private def box10542_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram19_run0 0 0 1 8 (193114747946039) false).map Grid.toRows)
private def box10542_8_gram19_left : Option (Grid 12) := box10542_8_gram19_leftRows.map Grid.ofRows
private theorem box10542_8_gram19_left_eq : splitChild? row10542Orientation.signs box10542_8_gram19_run0 0 0 1 8 (193114747946039) false = box10542_8_gram19_left := by decide +kernel

private def box10542_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram19_run0 0 0 1 8 (193114747946039) true).map Grid.toRows)
private def box10542_8_gram19_right : Option (Grid 12) := box10542_8_gram19_rightRows.map Grid.ofRows
private theorem box10542_8_gram19_right_eq : splitChild? row10542Orientation.signs box10542_8_gram19_run0 0 0 1 8 (193114747946039) true = box10542_8_gram19_right := by decide +kernel

private def box10542_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram19_left.bind (run row10542Orientation.signs 19 0x90629231324042104296923190314031648060a8439193814031a68091844381a081a8418031))).map Grid.toRows)
private def box10542_8_gram20_run0 : Option (Grid 12) := box10542_8_gram20_run0Rows.map Grid.ofRows
private theorem box10542_8_gram20_run0_eq : (box10542_8_gram19_left.bind (run row10542Orientation.signs 19 0x90629231324042104296923190314031648060a8439193814031a68091844381a081a8418031)) = box10542_8_gram20_run0 := by decide +kernel

private theorem box10542_8_gram20_run : box10542_8_gram19_left.bind (run row10542Orientation.signs 19 0x90629231324042104296923190314031648060a8439193814031a68091844381a081a8418031) = box10542_8_gram20_run0 :=
  box10542_8_gram20_run0_eq

def box10542_8_gram20 : Tree 12 := .close 19 0x90629231324042104296923190314031648060a8439193814031a68091844381a081a8418031
private theorem box10542_8_gram20_checked : box10542_8_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram20_run (by decide +kernel)

private def box10542_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram19_right.bind (run row10542Orientation.signs 32 0x431040b9b0989052b091409195b895a89052903185ba50ba95b893b895a8ba85b384b084403185ba43b850a8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031))).map Grid.toRows)
private def box10542_8_gram21_run0 : Option (Grid 12) := box10542_8_gram21_run0Rows.map Grid.ofRows
private theorem box10542_8_gram21_run0_eq : (box10542_8_gram19_right.bind (run row10542Orientation.signs 32 0x431040b9b0989052b091409195b895a89052903185ba50ba95b893b895a8ba85b384b084403185ba43b850a8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031)) = box10542_8_gram21_run0 := by decide +kernel

private def box10542_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram21_run0.bind (run row10542Orientation.signs 5 0x431040b9b0989052b091))).map Grid.toRows)
private def box10542_8_gram21_run32 : Option (Grid 12) := box10542_8_gram21_run32Rows.map Grid.ofRows
private theorem box10542_8_gram21_run32_eq : (box10542_8_gram21_run0.bind (run row10542Orientation.signs 5 0x431040b9b0989052b091)) = box10542_8_gram21_run32 := by decide +kernel

private theorem box10542_8_gram21_run : box10542_8_gram19_right.bind (run row10542Orientation.signs 37 0x431040b9b0989052b091409195b895a89052903185ba50ba95b893b895a8ba85b384b084403185ba43b850a8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031) = box10542_8_gram21_run32 :=
  run_from_eq row10542Orientation.signs 32 5 0x431040b9b0989052b091409195b895a89052903185ba50ba95b893b895a8ba85b384b084403185ba43b850a8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031 box10542_8_gram21_run0_eq (box10542_8_gram21_run32_eq)

def box10542_8_gram21 : Tree 12 := .close 37 0x431040b9b0989052b091409195b895a89052903185ba50ba95b893b895a8ba85b384b084403185ba43b850a8a8b5ba85b3914391ba41a941923185ba93b8b384b18491844381a8418031
private theorem box10542_8_gram21_checked : box10542_8_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box10542_8_gram21_run (by decide +kernel)

def box10542_8_gram19 : Tree 12 := .split 6 0xba8585baba8585baba41a041 1 8 (193114747946039) box10542_8_gram20 box10542_8_gram21
private theorem box10542_8_gram19_checked : box10542_8_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box10542_8_gram19_run box10542_8_gram19_left_eq box10542_8_gram19_right_eq box10542_8_gram20_checked box10542_8_gram21_checked

def box10542_8_gram15 : Tree 12 := .split 1 0xb184 1 10 (143944532549725) box10542_8_gram16 box10542_8_gram19
private theorem box10542_8_gram15_checked : box10542_8_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box10542_8_gram15_run box10542_8_gram15_left_eq box10542_8_gram15_right_eq box10542_8_gram16_checked box10542_8_gram19_checked

def box10542_8_gram13 : Tree 12 := .split 0 0x0 1 8 (179116689591171) box10542_8_gram14 box10542_8_gram15
private theorem box10542_8_gram13_checked : box10542_8_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box10542_8_gram13_run box10542_8_gram13_left_eq box10542_8_gram13_right_eq box10542_8_gram14_checked box10542_8_gram15_checked

private def box10542_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram12_right.bind (run row10542Orientation.signs 3 0x87a3a391a041))).map Grid.toRows)
private def box10542_8_gram22_run0 : Option (Grid 12) := box10542_8_gram22_run0Rows.map Grid.ofRows
private theorem box10542_8_gram22_run0_eq : (box10542_8_gram12_right.bind (run row10542Orientation.signs 3 0x87a3a391a041)) = box10542_8_gram22_run0 := by decide +kernel

private theorem box10542_8_gram22_run : box10542_8_gram12_right.bind (run row10542Orientation.signs 3 0x87a3a391a041) = box10542_8_gram22_run0 :=
  box10542_8_gram22_run0_eq

private def box10542_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram22_run0 0 0 1 8 (179116689591171) false).map Grid.toRows)
private def box10542_8_gram22_left : Option (Grid 12) := box10542_8_gram22_leftRows.map Grid.ofRows
private theorem box10542_8_gram22_left_eq : splitChild? row10542Orientation.signs box10542_8_gram22_run0 0 0 1 8 (179116689591171) false = box10542_8_gram22_left := by decide +kernel

private def box10542_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram22_run0 0 0 1 8 (179116689591171) true).map Grid.toRows)
private def box10542_8_gram22_right : Option (Grid 12) := box10542_8_gram22_rightRows.map Grid.ofRows
private theorem box10542_8_gram22_right_eq : splitChild? row10542Orientation.signs box10542_8_gram22_run0 0 0 1 8 (179116689591171) true = box10542_8_gram22_right := by decide +kernel

private def box10542_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram22_left.bind (run row10542Orientation.signs 23 0x906292719031217060a8938497a372a371a380a370a3a3914391a941a931a680a8409184a183a083708343818031))).map Grid.toRows)
private def box10542_8_gram23_run0 : Option (Grid 12) := box10542_8_gram23_run0Rows.map Grid.ofRows
private theorem box10542_8_gram23_run0_eq : (box10542_8_gram22_left.bind (run row10542Orientation.signs 23 0x906292719031217060a8938497a372a371a380a370a3a3914391a941a931a680a8409184a183a083708343818031)) = box10542_8_gram23_run0 := by decide +kernel

private theorem box10542_8_gram23_run : box10542_8_gram22_left.bind (run row10542Orientation.signs 23 0x906292719031217060a8938497a372a371a380a370a3a3914391a941a931a680a8409184a183a083708343818031) = box10542_8_gram23_run0 :=
  box10542_8_gram23_run0_eq

def box10542_8_gram23 : Tree 12 := .close 23 0x906292719031217060a8938497a372a371a380a370a3a3914391a941a931a680a8409184a183a083708343818031
private theorem box10542_8_gram23_checked : box10542_8_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram23_run (by decide +kernel)

private def box10542_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram22_right.bind (run row10542Orientation.signs 15 0x903193b8b384b39193b843b860a8b3914391a680b384b184918443818031))).map Grid.toRows)
private def box10542_8_gram24_run0 : Option (Grid 12) := box10542_8_gram24_run0Rows.map Grid.ofRows
private theorem box10542_8_gram24_run0_eq : (box10542_8_gram22_right.bind (run row10542Orientation.signs 15 0x903193b8b384b39193b843b860a8b3914391a680b384b184918443818031)) = box10542_8_gram24_run0 := by decide +kernel

private theorem box10542_8_gram24_run : box10542_8_gram22_right.bind (run row10542Orientation.signs 15 0x903193b8b384b39193b843b860a8b3914391a680b384b184918443818031) = box10542_8_gram24_run0 :=
  box10542_8_gram24_run0_eq

private def box10542_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram24_run0 0 0 1 10 (183509891744808) false).map Grid.toRows)
private def box10542_8_gram24_left : Option (Grid 12) := box10542_8_gram24_leftRows.map Grid.ofRows
private theorem box10542_8_gram24_left_eq : splitChild? row10542Orientation.signs box10542_8_gram24_run0 0 0 1 10 (183509891744808) false = box10542_8_gram24_left := by decide +kernel

private def box10542_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram24_run0 0 0 1 10 (183509891744808) true).map Grid.toRows)
private def box10542_8_gram24_right : Option (Grid 12) := box10542_8_gram24_rightRows.map Grid.ofRows
private theorem box10542_8_gram24_right_eq : splitChild? row10542Orientation.signs box10542_8_gram24_run0 0 0 1 10 (183509891744808) true = box10542_8_gram24_right := by decide +kernel

private def box10542_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram24_left.bind (run row10542Orientation.signs 13 0xba8585baba8585baba859062927197a372a371a3a391ba41a941))).map Grid.toRows)
private def box10542_8_gram25_run0 : Option (Grid 12) := box10542_8_gram25_run0Rows.map Grid.ofRows
private theorem box10542_8_gram25_run0_eq : (box10542_8_gram24_left.bind (run row10542Orientation.signs 13 0xba8585baba8585baba859062927197a372a371a3a391ba41a941)) = box10542_8_gram25_run0 := by decide +kernel

private theorem box10542_8_gram25_run : box10542_8_gram24_left.bind (run row10542Orientation.signs 13 0xba8585baba8585baba859062927197a372a371a3a391ba41a941) = box10542_8_gram25_run0 :=
  box10542_8_gram25_run0_eq

private def box10542_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram25_run0 0 0 1 8 (193114747946039) false).map Grid.toRows)
private def box10542_8_gram25_left : Option (Grid 12) := box10542_8_gram25_leftRows.map Grid.ofRows
private theorem box10542_8_gram25_left_eq : splitChild? row10542Orientation.signs box10542_8_gram25_run0 0 0 1 8 (193114747946039) false = box10542_8_gram25_left := by decide +kernel

private def box10542_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_8_gram25_run0 0 0 1 8 (193114747946039) true).map Grid.toRows)
private def box10542_8_gram25_right : Option (Grid 12) := box10542_8_gram25_rightRows.map Grid.ofRows
private theorem box10542_8_gram25_right_eq : splitChild? row10542Orientation.signs box10542_8_gram25_run0 0 0 1 8 (193114747946039) true = box10542_8_gram25_right := by decide +kernel

private def box10542_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram25_left.bind (run row10542Orientation.signs 32 0xb2a1b291a271923121b0a2803240931093b8b0984296a8b582b5b2a5b094b384b0439062b391439193819271ba414031a2906480823085ba60a8b1849184a08343814081a8418031))).map Grid.toRows)
private def box10542_8_gram26_run0 : Option (Grid 12) := box10542_8_gram26_run0Rows.map Grid.ofRows
private theorem box10542_8_gram26_run0_eq : (box10542_8_gram25_left.bind (run row10542Orientation.signs 32 0xb2a1b291a271923121b0a2803240931093b8b0984296a8b582b5b2a5b094b384b0439062b391439193819271ba414031a2906480823085ba60a8b1849184a08343814081a8418031)) = box10542_8_gram26_run0 := by decide +kernel

private def box10542_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram26_run0.bind (run row10542Orientation.signs 4 0xb2a1b291a2719231))).map Grid.toRows)
private def box10542_8_gram26_run32 : Option (Grid 12) := box10542_8_gram26_run32Rows.map Grid.ofRows
private theorem box10542_8_gram26_run32_eq : (box10542_8_gram26_run0.bind (run row10542Orientation.signs 4 0xb2a1b291a2719231)) = box10542_8_gram26_run32 := by decide +kernel

private theorem box10542_8_gram26_run : box10542_8_gram25_left.bind (run row10542Orientation.signs 36 0xb2a1b291a271923121b0a2803240931093b8b0984296a8b582b5b2a5b094b384b0439062b391439193819271ba414031a2906480823085ba60a8b1849184a08343814081a8418031) = box10542_8_gram26_run32 :=
  run_from_eq row10542Orientation.signs 32 4 0xb2a1b291a271923121b0a2803240931093b8b0984296a8b582b5b2a5b094b384b0439062b391439193819271ba414031a2906480823085ba60a8b1849184a08343814081a8418031 box10542_8_gram26_run0_eq (box10542_8_gram26_run32_eq)

def box10542_8_gram26 : Tree 12 := .close 36 0xb2a1b291a271923121b0a2803240931093b8b0984296a8b582b5b2a5b094b384b0439062b391439193819271ba414031a2906480823085ba60a8b1849184a08343814081a8418031
private theorem box10542_8_gram26_checked : box10542_8_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box10542_8_gram26_run (by decide +kernel)

private def box10542_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram25_right.bind (run row10542Orientation.signs 18 0x90626052903150ba93a860a850a8a8b5b084ba41a941403185bab18491844381a8418031))).map Grid.toRows)
private def box10542_8_gram27_run0 : Option (Grid 12) := box10542_8_gram27_run0Rows.map Grid.ofRows
private theorem box10542_8_gram27_run0_eq : (box10542_8_gram25_right.bind (run row10542Orientation.signs 18 0x90626052903150ba93a860a850a8a8b5b084ba41a941403185bab18491844381a8418031)) = box10542_8_gram27_run0 := by decide +kernel

private theorem box10542_8_gram27_run : box10542_8_gram25_right.bind (run row10542Orientation.signs 18 0x90626052903150ba93a860a850a8a8b5b084ba41a941403185bab18491844381a8418031) = box10542_8_gram27_run0 :=
  box10542_8_gram27_run0_eq

def box10542_8_gram27 : Tree 12 := .close 18 0x90626052903150ba93a860a850a8a8b5b084ba41a941403185bab18491844381a8418031
private theorem box10542_8_gram27_checked : box10542_8_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box10542_8_gram27_run (by decide +kernel)

def box10542_8_gram25 : Tree 12 := .split 13 0xba8585baba8585baba859062927197a372a371a3a391ba41a941 1 8 (193114747946039) box10542_8_gram26 box10542_8_gram27
private theorem box10542_8_gram25_checked : box10542_8_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box10542_8_gram25_run box10542_8_gram25_left_eq box10542_8_gram25_right_eq box10542_8_gram26_checked box10542_8_gram27_checked

private def box10542_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_8_gram24_right.bind (run row10542Orientation.signs 1 0xa031))).map Grid.toRows)
private def box10542_8_gram28_run0 : Option (Grid 12) := box10542_8_gram28_run0Rows.map Grid.ofRows
private theorem box10542_8_gram28_run0_eq : (box10542_8_gram24_right.bind (run row10542Orientation.signs 1 0xa031)) = box10542_8_gram28_run0 := by decide +kernel

private theorem box10542_8_gram28_run : box10542_8_gram24_right.bind (run row10542Orientation.signs 1 0xa031) = box10542_8_gram28_run0 :=
  box10542_8_gram28_run0_eq

def box10542_8_gram28 : Tree 12 := .close 1 0xa031
private theorem box10542_8_gram28_checked : box10542_8_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box10542_8_gram28_run (by decide +kernel)

def box10542_8_gram24 : Tree 12 := .split 15 0x903193b8b384b39193b843b860a8b3914391a680b384b184918443818031 1 10 (183509891744808) box10542_8_gram25 box10542_8_gram28
private theorem box10542_8_gram24_checked : box10542_8_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box10542_8_gram24_run box10542_8_gram24_left_eq box10542_8_gram24_right_eq box10542_8_gram25_checked box10542_8_gram28_checked

def box10542_8_gram22 : Tree 12 := .split 3 0x87a3a391a041 1 8 (179116689591171) box10542_8_gram23 box10542_8_gram24
private theorem box10542_8_gram22_checked : box10542_8_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box10542_8_gram22_run box10542_8_gram22_left_eq box10542_8_gram22_right_eq box10542_8_gram23_checked box10542_8_gram24_checked

def box10542_8_gram12 : Tree 12 := .split 0 0x0 1 10 (165000623800119) box10542_8_gram13 box10542_8_gram22
private theorem box10542_8_gram12_checked : box10542_8_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box10542_8_gram12_run box10542_8_gram12_left_eq box10542_8_gram12_right_eq box10542_8_gram13_checked box10542_8_gram22_checked

def box10542_8_gram10 : Tree 12 := .split 7 0x4310814340314310403143104031 1 8 (151120572881435) box10542_8_gram11 box10542_8_gram12
private theorem box10542_8_gram10_checked : box10542_8_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_8_gram10_run box10542_8_gram10_left_eq box10542_8_gram10_right_eq box10542_8_gram11_checked box10542_8_gram12_checked

def box10542_8_gram0 : Tree 12 := .split 16 0x213032102130321021303210b091903121303210a9b4b194a083908343912130 1 10 (122888441299331) box10542_8_gram1 box10542_8_gram10
private theorem box10542_8_gram0_checked : box10542_8_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_8_start = true :=
  Tree.checkToFrom_split_eq box10542_8_gram0_run box10542_8_gram0_left_eq box10542_8_gram0_right_eq box10542_8_gram1_checked box10542_8_gram10_checked

def box10542_8 : CoherenceTree 12 := .box box10542_8_gram0

theorem box10542_8_checked : box10542_8.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10542_8_gram0)
    box10542_8_start_eq box10542_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
