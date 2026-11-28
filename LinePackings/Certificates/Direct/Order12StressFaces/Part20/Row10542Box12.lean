module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box10542_12_start : Option (Grid 12) := box10542_12_startRows.map Grid.ofRows
private theorem box10542_12_start_eq : (some (angleStart row10542Pattern row10542Cuts (208221114021707, 208590549928640))) = box10542_12_start := by decide +kernel

private def box10542_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_start.bind (run row10542Orientation.signs 18 0x213032102130321021303210b091903121303210ba85a9b4b194a0839083439121303210))).map Grid.toRows)
private def box10542_12_gram0_run0 : Option (Grid 12) := box10542_12_gram0_run0Rows.map Grid.ofRows
private theorem box10542_12_gram0_run0_eq : (box10542_12_start.bind (run row10542Orientation.signs 18 0x213032102130321021303210b091903121303210ba85a9b4b194a0839083439121303210)) = box10542_12_gram0_run0 := by decide +kernel

private theorem box10542_12_gram0_run : box10542_12_start.bind (run row10542Orientation.signs 18 0x213032102130321021303210b091903121303210ba85a9b4b194a0839083439121303210) = box10542_12_gram0_run0 :=
  box10542_12_gram0_run0_eq

private def box10542_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram0_run0 0 0 1 10 (127225685980272) false).map Grid.toRows)
private def box10542_12_gram0_left : Option (Grid 12) := box10542_12_gram0_leftRows.map Grid.ofRows
private theorem box10542_12_gram0_left_eq : splitChild? row10542Orientation.signs box10542_12_gram0_run0 0 0 1 10 (127225685980272) false = box10542_12_gram0_left := by decide +kernel

private def box10542_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram0_run0 0 0 1 10 (127225685980272) true).map Grid.toRows)
private def box10542_12_gram0_right : Option (Grid 12) := box10542_12_gram0_rightRows.map Grid.ofRows
private theorem box10542_12_gram0_right_eq : splitChild? row10542Orientation.signs box10542_12_gram0_run0 0 0 1 10 (127225685980272) true = box10542_12_gram0_right := by decide +kernel

private def box10542_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram0_left.bind (run row10542Orientation.signs 8 0x814343104031431040314310b1a44031))).map Grid.toRows)
private def box10542_12_gram1_run0 : Option (Grid 12) := box10542_12_gram1_run0Rows.map Grid.ofRows
private theorem box10542_12_gram1_run0_eq : (box10542_12_gram0_left.bind (run row10542Orientation.signs 8 0x814343104031431040314310b1a44031)) = box10542_12_gram1_run0 := by decide +kernel

private theorem box10542_12_gram1_run : box10542_12_gram0_left.bind (run row10542Orientation.signs 8 0x814343104031431040314310b1a44031) = box10542_12_gram1_run0 :=
  box10542_12_gram1_run0_eq

private def box10542_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram1_run0 0 0 1 8 (152950697276398) false).map Grid.toRows)
private def box10542_12_gram1_left : Option (Grid 12) := box10542_12_gram1_leftRows.map Grid.ofRows
private theorem box10542_12_gram1_left_eq : splitChild? row10542Orientation.signs box10542_12_gram1_run0 0 0 1 8 (152950697276398) false = box10542_12_gram1_left := by decide +kernel

private def box10542_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram1_run0 0 0 1 8 (152950697276398) true).map Grid.toRows)
private def box10542_12_gram1_right : Option (Grid 12) := box10542_12_gram1_rightRows.map Grid.ofRows
private theorem box10542_12_gram1_right_eq : splitChild? row10542Orientation.signs box10542_12_gram1_run0 0 0 1 8 (152950697276398) true = box10542_12_gram1_right := by decide +kernel

private def box10542_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram1_left.bind (run row10542Orientation.signs 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041))).map Grid.toRows)
private def box10542_12_gram2_run0 : Option (Grid 12) := box10542_12_gram2_run0Rows.map Grid.ofRows
private theorem box10542_12_gram2_run0_eq : (box10542_12_gram1_left.bind (run row10542Orientation.signs 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041)) = box10542_12_gram2_run0 := by decide +kernel

private theorem box10542_12_gram2_run : box10542_12_gram1_left.bind (run row10542Orientation.signs 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041) = box10542_12_gram2_run0 :=
  box10542_12_gram2_run0_eq

def box10542_12_gram2 : Tree 12 := .close 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041
private theorem box10542_12_gram2_checked : box10542_12_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram2_run (by decide +kernel)

private def box10542_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram1_right.bind (run row10542Orientation.signs 3 0xa1b4b1849184))).map Grid.toRows)
private def box10542_12_gram3_run0 : Option (Grid 12) := box10542_12_gram3_run0Rows.map Grid.ofRows
private theorem box10542_12_gram3_run0_eq : (box10542_12_gram1_right.bind (run row10542Orientation.signs 3 0xa1b4b1849184)) = box10542_12_gram3_run0 := by decide +kernel

private theorem box10542_12_gram3_run : box10542_12_gram1_right.bind (run row10542Orientation.signs 3 0xa1b4b1849184) = box10542_12_gram3_run0 :=
  box10542_12_gram3_run0_eq

private def box10542_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram3_run0 0 0 1 10 (86677838024902) false).map Grid.toRows)
private def box10542_12_gram3_left : Option (Grid 12) := box10542_12_gram3_leftRows.map Grid.ofRows
private theorem box10542_12_gram3_left_eq : splitChild? row10542Orientation.signs box10542_12_gram3_run0 0 0 1 10 (86677838024902) false = box10542_12_gram3_left := by decide +kernel

private def box10542_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram3_run0 0 0 1 10 (86677838024902) true).map Grid.toRows)
private def box10542_12_gram3_right : Option (Grid 12) := box10542_12_gram3_rightRows.map Grid.ofRows
private theorem box10542_12_gram3_right_eq : splitChild? row10542Orientation.signs box10542_12_gram3_run0 0 0 1 10 (86677838024902) true = box10542_12_gram3_right := by decide +kernel

private def box10542_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram3_left.bind (run row10542Orientation.signs 8 0x87a3a38787a3a387a89487a1a391a941))).map Grid.toRows)
private def box10542_12_gram4_run0 : Option (Grid 12) := box10542_12_gram4_run0Rows.map Grid.ofRows
private theorem box10542_12_gram4_run0_eq : (box10542_12_gram3_left.bind (run row10542Orientation.signs 8 0x87a3a38787a3a387a89487a1a391a941)) = box10542_12_gram4_run0 := by decide +kernel

private theorem box10542_12_gram4_run : box10542_12_gram3_left.bind (run row10542Orientation.signs 8 0x87a3a38787a3a387a89487a1a391a941) = box10542_12_gram4_run0 :=
  box10542_12_gram4_run0_eq

private def box10542_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram4_run0 0 0 1 8 (180770623602519) false).map Grid.toRows)
private def box10542_12_gram4_left : Option (Grid 12) := box10542_12_gram4_leftRows.map Grid.ofRows
private theorem box10542_12_gram4_left_eq : splitChild? row10542Orientation.signs box10542_12_gram4_run0 0 0 1 8 (180770623602519) false = box10542_12_gram4_left := by decide +kernel

private def box10542_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram4_run0 0 0 1 8 (180770623602519) true).map Grid.toRows)
private def box10542_12_gram4_right : Option (Grid 12) := box10542_12_gram4_rightRows.map Grid.ofRows
private theorem box10542_12_gram4_right_eq : splitChild? row10542Orientation.signs box10542_12_gram4_run0 0 0 1 8 (180770623602519) true = box10542_12_gram4_right := by decide +kernel

private def box10542_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram4_left.bind (run row10542Orientation.signs 9 0xa062a2b1ba41a680a0b4b184b084a0818031))).map Grid.toRows)
private def box10542_12_gram5_run0 : Option (Grid 12) := box10542_12_gram5_run0Rows.map Grid.ofRows
private theorem box10542_12_gram5_run0_eq : (box10542_12_gram4_left.bind (run row10542Orientation.signs 9 0xa062a2b1ba41a680a0b4b184b084a0818031)) = box10542_12_gram5_run0 := by decide +kernel

private theorem box10542_12_gram5_run : box10542_12_gram4_left.bind (run row10542Orientation.signs 9 0xa062a2b1ba41a680a0b4b184b084a0818031) = box10542_12_gram5_run0 :=
  box10542_12_gram5_run0_eq

def box10542_12_gram5 : Tree 12 := .close 9 0xa062a2b1ba41a680a0b4b184b084a0818031
private theorem box10542_12_gram5_checked : box10542_12_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram5_run (by decide +kernel)

private def box10542_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram4_right.bind (run row10542Orientation.signs 7 0xa87387a1a391a9419184718387a1))).map Grid.toRows)
private def box10542_12_gram6_run0 : Option (Grid 12) := box10542_12_gram6_run0Rows.map Grid.ofRows
private theorem box10542_12_gram6_run0_eq : (box10542_12_gram4_right.bind (run row10542Orientation.signs 7 0xa87387a1a391a9419184718387a1)) = box10542_12_gram6_run0 := by decide +kernel

private theorem box10542_12_gram6_run : box10542_12_gram4_right.bind (run row10542Orientation.signs 7 0xa87387a1a391a9419184718387a1) = box10542_12_gram6_run0 :=
  box10542_12_gram6_run0_eq

def box10542_12_gram6 : Tree 12 := .close 7 0xa87387a1a391a9419184718387a1
private theorem box10542_12_gram6_checked : box10542_12_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box10542_12_gram6_run (by decide +kernel)

def box10542_12_gram4 : Tree 12 := .split 8 0x87a3a38787a3a387a89487a1a391a941 1 8 (180770623602519) box10542_12_gram5 box10542_12_gram6
private theorem box10542_12_gram4_checked : box10542_12_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box10542_12_gram4_run box10542_12_gram4_left_eq box10542_12_gram4_right_eq box10542_12_gram5_checked box10542_12_gram6_checked

private def box10542_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_12_gram7_run0 : Option (Grid 12) := box10542_12_gram7_run0Rows.map Grid.ofRows
private theorem box10542_12_gram7_run0_eq : (box10542_12_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_12_gram7_run0 := by decide +kernel

private theorem box10542_12_gram7_run : box10542_12_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_12_gram7_run0 :=
  box10542_12_gram7_run0_eq

private def box10542_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram7_run0 0 0 1 8 (180770623602519) false).map Grid.toRows)
private def box10542_12_gram7_left : Option (Grid 12) := box10542_12_gram7_leftRows.map Grid.ofRows
private theorem box10542_12_gram7_left_eq : splitChild? row10542Orientation.signs box10542_12_gram7_run0 0 0 1 8 (180770623602519) false = box10542_12_gram7_left := by decide +kernel

private def box10542_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram7_run0 0 0 1 8 (180770623602519) true).map Grid.toRows)
private def box10542_12_gram7_right : Option (Grid 12) := box10542_12_gram7_rightRows.map Grid.ofRows
private theorem box10542_12_gram7_right_eq : splitChild? row10542Orientation.signs box10542_12_gram7_run0 0 0 1 8 (180770623602519) true = box10542_12_gram7_right := by decide +kernel

private def box10542_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram7_left.bind (run row10542Orientation.signs 17 0x90629231321021bab2a160a8a286a894ba41a9419031a6808230b1849184a0818031))).map Grid.toRows)
private def box10542_12_gram8_run0 : Option (Grid 12) := box10542_12_gram8_run0Rows.map Grid.ofRows
private theorem box10542_12_gram8_run0_eq : (box10542_12_gram7_left.bind (run row10542Orientation.signs 17 0x90629231321021bab2a160a8a286a894ba41a9419031a6808230b1849184a0818031)) = box10542_12_gram8_run0 := by decide +kernel

private theorem box10542_12_gram8_run : box10542_12_gram7_left.bind (run row10542Orientation.signs 17 0x90629231321021bab2a160a8a286a894ba41a9419031a6808230b1849184a0818031) = box10542_12_gram8_run0 :=
  box10542_12_gram8_run0_eq

def box10542_12_gram8 : Tree 12 := .close 17 0x90629231321021bab2a160a8a286a894ba41a9419031a6808230b1849184a0818031
private theorem box10542_12_gram8_checked : box10542_12_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram8_run (by decide +kernel)

private def box10542_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram7_right.bind (run row10542Orientation.signs 4 0x4031439191848031))).map Grid.toRows)
private def box10542_12_gram9_run0 : Option (Grid 12) := box10542_12_gram9_run0Rows.map Grid.ofRows
private theorem box10542_12_gram9_run0_eq : (box10542_12_gram7_right.bind (run row10542Orientation.signs 4 0x4031439191848031)) = box10542_12_gram9_run0 := by decide +kernel

private theorem box10542_12_gram9_run : box10542_12_gram7_right.bind (run row10542Orientation.signs 4 0x4031439191848031) = box10542_12_gram9_run0 :=
  box10542_12_gram9_run0_eq

private def box10542_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram9_run0 0 0 1 10 (106951762002587) false).map Grid.toRows)
private def box10542_12_gram9_left : Option (Grid 12) := box10542_12_gram9_leftRows.map Grid.ofRows
private theorem box10542_12_gram9_left_eq : splitChild? row10542Orientation.signs box10542_12_gram9_run0 0 0 1 10 (106951762002587) false = box10542_12_gram9_left := by decide +kernel

private def box10542_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram9_run0 0 0 1 10 (106951762002587) true).map Grid.toRows)
private def box10542_12_gram9_right : Option (Grid 12) := box10542_12_gram9_rightRows.map Grid.ofRows
private theorem box10542_12_gram9_right_eq : splitChild? row10542Orientation.signs box10542_12_gram9_run0 0 0 1 10 (106951762002587) true = box10542_12_gram9_right := by decide +kernel

private def box10542_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram9_left.bind (run row10542Orientation.signs 2 0xa680a081))).map Grid.toRows)
private def box10542_12_gram10_run0 : Option (Grid 12) := box10542_12_gram10_run0Rows.map Grid.ofRows
private theorem box10542_12_gram10_run0_eq : (box10542_12_gram9_left.bind (run row10542Orientation.signs 2 0xa680a081)) = box10542_12_gram10_run0 := by decide +kernel

private theorem box10542_12_gram10_run : box10542_12_gram9_left.bind (run row10542Orientation.signs 2 0xa680a081) = box10542_12_gram10_run0 :=
  box10542_12_gram10_run0_eq

private def box10542_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram10_run0 0 0 1 8 (194680586765579) false).map Grid.toRows)
private def box10542_12_gram10_left : Option (Grid 12) := box10542_12_gram10_leftRows.map Grid.ofRows
private theorem box10542_12_gram10_left_eq : splitChild? row10542Orientation.signs box10542_12_gram10_run0 0 0 1 8 (194680586765579) false = box10542_12_gram10_left := by decide +kernel

private def box10542_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram10_run0 0 0 1 8 (194680586765579) true).map Grid.toRows)
private def box10542_12_gram10_right : Option (Grid 12) := box10542_12_gram10_rightRows.map Grid.ofRows
private theorem box10542_12_gram10_right_eq : splitChild? row10542Orientation.signs box10542_12_gram10_run0 0 0 1 8 (194680586765579) true = box10542_12_gram10_right := by decide +kernel

private def box10542_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram10_left.bind (run row10542Orientation.signs 14 0xba212130321021baa28682b1b2a1ba41a680a210b184a081a8418031))).map Grid.toRows)
private def box10542_12_gram11_run0 : Option (Grid 12) := box10542_12_gram11_run0Rows.map Grid.ofRows
private theorem box10542_12_gram11_run0_eq : (box10542_12_gram10_left.bind (run row10542Orientation.signs 14 0xba212130321021baa28682b1b2a1ba41a680a210b184a081a8418031)) = box10542_12_gram11_run0 := by decide +kernel

private theorem box10542_12_gram11_run : box10542_12_gram10_left.bind (run row10542Orientation.signs 14 0xba212130321021baa28682b1b2a1ba41a680a210b184a081a8418031) = box10542_12_gram11_run0 :=
  box10542_12_gram11_run0_eq

def box10542_12_gram11 : Tree 12 := .close 14 0xba212130321021baa28682b1b2a1ba41a680a210b184a081a8418031
private theorem box10542_12_gram11_checked : box10542_12_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram11_run (by decide +kernel)

private def box10542_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram10_right.bind (run row10542Orientation.signs 15 0x9062923190312130321021ba93b860a8a2b5b2a1b391ba41a286b184a841))).map Grid.toRows)
private def box10542_12_gram12_run0 : Option (Grid 12) := box10542_12_gram12_run0Rows.map Grid.ofRows
private theorem box10542_12_gram12_run0_eq : (box10542_12_gram10_right.bind (run row10542Orientation.signs 15 0x9062923190312130321021ba93b860a8a2b5b2a1b391ba41a286b184a841)) = box10542_12_gram12_run0 := by decide +kernel

private theorem box10542_12_gram12_run : box10542_12_gram10_right.bind (run row10542Orientation.signs 15 0x9062923190312130321021ba93b860a8a2b5b2a1b391ba41a286b184a841) = box10542_12_gram12_run0 :=
  box10542_12_gram12_run0_eq

def box10542_12_gram12 : Tree 12 := .close 15 0x9062923190312130321021ba93b860a8a2b5b2a1b391ba41a286b184a841
private theorem box10542_12_gram12_checked : box10542_12_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box10542_12_gram12_run (by decide +kernel)

def box10542_12_gram10 : Tree 12 := .split 2 0xa680a081 1 8 (194680586765579) box10542_12_gram11 box10542_12_gram12
private theorem box10542_12_gram10_checked : box10542_12_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box10542_12_gram10_run box10542_12_gram10_left_eq box10542_12_gram10_right_eq box10542_12_gram11_checked box10542_12_gram12_checked

private def box10542_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram9_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_12_gram13_run0 : Option (Grid 12) := box10542_12_gram13_run0Rows.map Grid.ofRows
private theorem box10542_12_gram13_run0_eq : (box10542_12_gram9_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_12_gram13_run0 := by decide +kernel

private theorem box10542_12_gram13_run : box10542_12_gram9_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_12_gram13_run0 :=
  box10542_12_gram13_run0_eq

private def box10542_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram13_run0 0 0 1 8 (194680586765579) false).map Grid.toRows)
private def box10542_12_gram13_left : Option (Grid 12) := box10542_12_gram13_leftRows.map Grid.ofRows
private theorem box10542_12_gram13_left_eq : splitChild? row10542Orientation.signs box10542_12_gram13_run0 0 0 1 8 (194680586765579) false = box10542_12_gram13_left := by decide +kernel

private def box10542_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram13_run0 0 0 1 8 (194680586765579) true).map Grid.toRows)
private def box10542_12_gram13_right : Option (Grid 12) := box10542_12_gram13_rightRows.map Grid.ofRows
private theorem box10542_12_gram13_right_eq : splitChild? row10542Orientation.signs box10542_12_gram13_run0 0 0 1 8 (194680586765579) true = box10542_12_gram13_right := by decide +kernel

private def box10542_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram13_left.bind (run row10542Orientation.signs 11 0x906292319031321093b860a821a0b38491844381a081))).map Grid.toRows)
private def box10542_12_gram14_run0 : Option (Grid 12) := box10542_12_gram14_run0Rows.map Grid.ofRows
private theorem box10542_12_gram14_run0_eq : (box10542_12_gram13_left.bind (run row10542Orientation.signs 11 0x906292319031321093b860a821a0b38491844381a081)) = box10542_12_gram14_run0 := by decide +kernel

private theorem box10542_12_gram14_run : box10542_12_gram13_left.bind (run row10542Orientation.signs 11 0x906292319031321093b860a821a0b38491844381a081) = box10542_12_gram14_run0 :=
  box10542_12_gram14_run0_eq

def box10542_12_gram14 : Tree 12 := .close 11 0x906292319031321093b860a821a0b38491844381a081
private theorem box10542_12_gram14_checked : box10542_12_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram14_run (by decide +kernel)

private def box10542_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram13_right.bind (run row10542Orientation.signs 26 0x3041438080b940b9b098b09490629231903140313240421093b843b860a8b384b3914391403142a0b18491844381a081a8418031))).map Grid.toRows)
private def box10542_12_gram15_run0 : Option (Grid 12) := box10542_12_gram15_run0Rows.map Grid.ofRows
private theorem box10542_12_gram15_run0_eq : (box10542_12_gram13_right.bind (run row10542Orientation.signs 26 0x3041438080b940b9b098b09490629231903140313240421093b843b860a8b384b3914391403142a0b18491844381a081a8418031)) = box10542_12_gram15_run0 := by decide +kernel

private theorem box10542_12_gram15_run : box10542_12_gram13_right.bind (run row10542Orientation.signs 26 0x3041438080b940b9b098b09490629231903140313240421093b843b860a8b384b3914391403142a0b18491844381a081a8418031) = box10542_12_gram15_run0 :=
  box10542_12_gram15_run0_eq

def box10542_12_gram15 : Tree 12 := .close 26 0x3041438080b940b9b098b09490629231903140313240421093b843b860a8b384b3914391403142a0b18491844381a081a8418031
private theorem box10542_12_gram15_checked : box10542_12_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box10542_12_gram15_run (by decide +kernel)

def box10542_12_gram13 : Tree 12 := .split 1 0xa041 1 8 (194680586765579) box10542_12_gram14 box10542_12_gram15
private theorem box10542_12_gram13_checked : box10542_12_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box10542_12_gram13_run box10542_12_gram13_left_eq box10542_12_gram13_right_eq box10542_12_gram14_checked box10542_12_gram15_checked

def box10542_12_gram9 : Tree 12 := .split 4 0x4031439191848031 1 10 (106951762002587) box10542_12_gram10 box10542_12_gram13
private theorem box10542_12_gram9_checked : box10542_12_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box10542_12_gram9_run box10542_12_gram9_left_eq box10542_12_gram9_right_eq box10542_12_gram10_checked box10542_12_gram13_checked

def box10542_12_gram7 : Tree 12 := .split 1 0xa041 1 8 (180770623602519) box10542_12_gram8 box10542_12_gram9
private theorem box10542_12_gram7_checked : box10542_12_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_12_gram7_run box10542_12_gram7_left_eq box10542_12_gram7_right_eq box10542_12_gram8_checked box10542_12_gram9_checked

def box10542_12_gram3 : Tree 12 := .split 3 0xa1b4b1849184 1 10 (86677838024902) box10542_12_gram4 box10542_12_gram7
private theorem box10542_12_gram3_checked : box10542_12_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_12_gram3_run box10542_12_gram3_left_eq box10542_12_gram3_right_eq box10542_12_gram4_checked box10542_12_gram7_checked

def box10542_12_gram1 : Tree 12 := .split 8 0x814343104031431040314310b1a44031 1 8 (152950697276398) box10542_12_gram2 box10542_12_gram3
private theorem box10542_12_gram1_checked : box10542_12_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_12_gram1_run box10542_12_gram1_left_eq box10542_12_gram1_right_eq box10542_12_gram2_checked box10542_12_gram3_checked

private def box10542_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram0_right.bind (run row10542Orientation.signs 6 0x8143431040314310a0414031))).map Grid.toRows)
private def box10542_12_gram16_run0 : Option (Grid 12) := box10542_12_gram16_run0Rows.map Grid.ofRows
private theorem box10542_12_gram16_run0_eq : (box10542_12_gram0_right.bind (run row10542Orientation.signs 6 0x8143431040314310a0414031)) = box10542_12_gram16_run0 := by decide +kernel

private theorem box10542_12_gram16_run : box10542_12_gram0_right.bind (run row10542Orientation.signs 6 0x8143431040314310a0414031) = box10542_12_gram16_run0 :=
  box10542_12_gram16_run0_eq

private def box10542_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram16_run0 0 0 1 8 (152950697276398) false).map Grid.toRows)
private def box10542_12_gram16_left : Option (Grid 12) := box10542_12_gram16_leftRows.map Grid.ofRows
private theorem box10542_12_gram16_left_eq : splitChild? row10542Orientation.signs box10542_12_gram16_run0 0 0 1 8 (152950697276398) false = box10542_12_gram16_left := by decide +kernel

private def box10542_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram16_run0 0 0 1 8 (152950697276398) true).map Grid.toRows)
private def box10542_12_gram16_right : Option (Grid 12) := box10542_12_gram16_rightRows.map Grid.ofRows
private theorem box10542_12_gram16_right_eq : splitChild? row10542Orientation.signs box10542_12_gram16_run0 0 0 1 8 (152950697276398) true = box10542_12_gram16_right := by decide +kernel

private def box10542_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram16_left.bind (run row10542Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10542_12_gram17_run0 : Option (Grid 12) := box10542_12_gram17_run0Rows.map Grid.ofRows
private theorem box10542_12_gram17_run0_eq : (box10542_12_gram16_left.bind (run row10542Orientation.signs 5 0x30414380804140314381)) = box10542_12_gram17_run0 := by decide +kernel

private theorem box10542_12_gram17_run : box10542_12_gram16_left.bind (run row10542Orientation.signs 5 0x30414380804140314381) = box10542_12_gram17_run0 :=
  box10542_12_gram17_run0_eq

def box10542_12_gram17 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10542_12_gram17_checked : box10542_12_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram17_run (by decide +kernel)

private theorem box10542_12_gram18_run : box10542_12_gram16_right.bind (run row10542Orientation.signs 0 0x0) = box10542_12_gram16_right :=
  run_from_zero row10542Orientation.signs 0 box10542_12_gram16_right

private def box10542_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram16_right 0 0 1 10 (167908117954456) false).map Grid.toRows)
private def box10542_12_gram18_left : Option (Grid 12) := box10542_12_gram18_leftRows.map Grid.ofRows
private theorem box10542_12_gram18_left_eq : splitChild? row10542Orientation.signs box10542_12_gram16_right 0 0 1 10 (167908117954456) false = box10542_12_gram18_left := by decide +kernel

private def box10542_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram16_right 0 0 1 10 (167908117954456) true).map Grid.toRows)
private def box10542_12_gram18_right : Option (Grid 12) := box10542_12_gram18_rightRows.map Grid.ofRows
private theorem box10542_12_gram18_right_eq : splitChild? row10542Orientation.signs box10542_12_gram16_right 0 0 1 10 (167908117954456) true = box10542_12_gram18_right := by decide +kernel

private theorem box10542_12_gram19_run : box10542_12_gram18_left.bind (run row10542Orientation.signs 0 0x0) = box10542_12_gram18_left :=
  run_from_zero row10542Orientation.signs 0 box10542_12_gram18_left

private def box10542_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram18_left 0 0 1 8 (180770623602519) false).map Grid.toRows)
private def box10542_12_gram19_left : Option (Grid 12) := box10542_12_gram19_leftRows.map Grid.ofRows
private theorem box10542_12_gram19_left_eq : splitChild? row10542Orientation.signs box10542_12_gram18_left 0 0 1 8 (180770623602519) false = box10542_12_gram19_left := by decide +kernel

private def box10542_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram18_left 0 0 1 8 (180770623602519) true).map Grid.toRows)
private def box10542_12_gram19_right : Option (Grid 12) := box10542_12_gram19_rightRows.map Grid.ofRows
private theorem box10542_12_gram19_right_eq : splitChild? row10542Orientation.signs box10542_12_gram18_left 0 0 1 8 (180770623602519) true = box10542_12_gram19_right := by decide +kernel

private def box10542_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram19_left.bind (run row10542Orientation.signs 19 0xa286b0844031a680a8404310403143104031431043914031823060a8b1849184a08343818031))).map Grid.toRows)
private def box10542_12_gram20_run0 : Option (Grid 12) := box10542_12_gram20_run0Rows.map Grid.ofRows
private theorem box10542_12_gram20_run0_eq : (box10542_12_gram19_left.bind (run row10542Orientation.signs 19 0xa286b0844031a680a8404310403143104031431043914031823060a8b1849184a08343818031)) = box10542_12_gram20_run0 := by decide +kernel

private theorem box10542_12_gram20_run : box10542_12_gram19_left.bind (run row10542Orientation.signs 19 0xa286b0844031a680a8404310403143104031431043914031823060a8b1849184a08343818031) = box10542_12_gram20_run0 :=
  box10542_12_gram20_run0_eq

private def box10542_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram20_run0 0 0 1 10 (147566901967364) false).map Grid.toRows)
private def box10542_12_gram20_left : Option (Grid 12) := box10542_12_gram20_leftRows.map Grid.ofRows
private theorem box10542_12_gram20_left_eq : splitChild? row10542Orientation.signs box10542_12_gram20_run0 0 0 1 10 (147566901967364) false = box10542_12_gram20_left := by decide +kernel

private def box10542_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram20_run0 0 0 1 10 (147566901967364) true).map Grid.toRows)
private def box10542_12_gram20_right : Option (Grid 12) := box10542_12_gram20_rightRows.map Grid.ofRows
private theorem box10542_12_gram20_right_eq : splitChild? row10542Orientation.signs box10542_12_gram20_run0 0 0 1 10 (147566901967364) true = box10542_12_gram20_right := by decide +kernel

private def box10542_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram20_left.bind (run row10542Orientation.signs 10 0x906292319031321021baa2b59384b2a1ba41ba40))).map Grid.toRows)
private def box10542_12_gram21_run0 : Option (Grid 12) := box10542_12_gram21_run0Rows.map Grid.ofRows
private theorem box10542_12_gram21_run0_eq : (box10542_12_gram20_left.bind (run row10542Orientation.signs 10 0x906292319031321021baa2b59384b2a1ba41ba40)) = box10542_12_gram21_run0 := by decide +kernel

private theorem box10542_12_gram21_run : box10542_12_gram20_left.bind (run row10542Orientation.signs 10 0x906292319031321021baa2b59384b2a1ba41ba40) = box10542_12_gram21_run0 :=
  box10542_12_gram21_run0_eq

def box10542_12_gram21 : Tree 12 := .close 10 0x906292319031321021baa2b59384b2a1ba41ba40
private theorem box10542_12_gram21_checked : box10542_12_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram21_run (by decide +kernel)

private def box10542_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram20_right.bind (run row10542Orientation.signs 8 0x90629231903132404210938442a3a391))).map Grid.toRows)
private def box10542_12_gram22_run0 : Option (Grid 12) := box10542_12_gram22_run0Rows.map Grid.ofRows
private theorem box10542_12_gram22_run0_eq : (box10542_12_gram20_right.bind (run row10542Orientation.signs 8 0x90629231903132404210938442a3a391)) = box10542_12_gram22_run0 := by decide +kernel

private theorem box10542_12_gram22_run : box10542_12_gram20_right.bind (run row10542Orientation.signs 8 0x90629231903132404210938442a3a391) = box10542_12_gram22_run0 :=
  box10542_12_gram22_run0_eq

def box10542_12_gram22 : Tree 12 := .close 8 0x90629231903132404210938442a3a391
private theorem box10542_12_gram22_checked : box10542_12_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box10542_12_gram22_run (by decide +kernel)

def box10542_12_gram20 : Tree 12 := .split 19 0xa286b0844031a680a8404310403143104031431043914031823060a8b1849184a08343818031 1 10 (147566901967364) box10542_12_gram21 box10542_12_gram22
private theorem box10542_12_gram20_checked : box10542_12_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box10542_12_gram20_run box10542_12_gram20_left_eq box10542_12_gram20_right_eq box10542_12_gram21_checked box10542_12_gram22_checked

private def box10542_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram19_right.bind (run row10542Orientation.signs 1 0xb184))).map Grid.toRows)
private def box10542_12_gram23_run0 : Option (Grid 12) := box10542_12_gram23_run0Rows.map Grid.ofRows
private theorem box10542_12_gram23_run0_eq : (box10542_12_gram19_right.bind (run row10542Orientation.signs 1 0xb184)) = box10542_12_gram23_run0 := by decide +kernel

private theorem box10542_12_gram23_run : box10542_12_gram19_right.bind (run row10542Orientation.signs 1 0xb184) = box10542_12_gram23_run0 :=
  box10542_12_gram23_run0_eq

private def box10542_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram23_run0 0 0 1 10 (147566901967364) false).map Grid.toRows)
private def box10542_12_gram23_left : Option (Grid 12) := box10542_12_gram23_leftRows.map Grid.ofRows
private theorem box10542_12_gram23_left_eq : splitChild? row10542Orientation.signs box10542_12_gram23_run0 0 0 1 10 (147566901967364) false = box10542_12_gram23_left := by decide +kernel

private def box10542_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram23_run0 0 0 1 10 (147566901967364) true).map Grid.toRows)
private def box10542_12_gram23_right : Option (Grid 12) := box10542_12_gram23_rightRows.map Grid.ofRows
private theorem box10542_12_gram23_right_eq : splitChild? row10542Orientation.signs box10542_12_gram23_run0 0 0 1 10 (147566901967364) true = box10542_12_gram23_right := by decide +kernel

private def box10542_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram23_left.bind (run row10542Orientation.signs 6 0xba8585baba8585baba41a841))).map Grid.toRows)
private def box10542_12_gram24_run0 : Option (Grid 12) := box10542_12_gram24_run0Rows.map Grid.ofRows
private theorem box10542_12_gram24_run0_eq : (box10542_12_gram23_left.bind (run row10542Orientation.signs 6 0xba8585baba8585baba41a841)) = box10542_12_gram24_run0 := by decide +kernel

private theorem box10542_12_gram24_run : box10542_12_gram23_left.bind (run row10542Orientation.signs 6 0xba8585baba8585baba41a841) = box10542_12_gram24_run0 :=
  box10542_12_gram24_run0_eq

private def box10542_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram24_run0 0 0 1 8 (194680586765579) false).map Grid.toRows)
private def box10542_12_gram24_left : Option (Grid 12) := box10542_12_gram24_leftRows.map Grid.ofRows
private theorem box10542_12_gram24_left_eq : splitChild? row10542Orientation.signs box10542_12_gram24_run0 0 0 1 8 (194680586765579) false = box10542_12_gram24_left := by decide +kernel

private def box10542_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram24_run0 0 0 1 8 (194680586765579) true).map Grid.toRows)
private def box10542_12_gram24_right : Option (Grid 12) := box10542_12_gram24_rightRows.map Grid.ofRows
private theorem box10542_12_gram24_right_eq : splitChild? row10542Orientation.signs box10542_12_gram24_run0 0 0 1 8 (194680586765579) true = box10542_12_gram24_right := by decide +kernel

private def box10542_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram24_left.bind (run row10542Orientation.signs 20 0x906292319031321021ba93b860a8a2b5ba85b2a1b391a286a680823085bab1849184a081a8418031))).map Grid.toRows)
private def box10542_12_gram25_run0 : Option (Grid 12) := box10542_12_gram25_run0Rows.map Grid.ofRows
private theorem box10542_12_gram25_run0_eq : (box10542_12_gram24_left.bind (run row10542Orientation.signs 20 0x906292319031321021ba93b860a8a2b5ba85b2a1b391a286a680823085bab1849184a081a8418031)) = box10542_12_gram25_run0 := by decide +kernel

private theorem box10542_12_gram25_run : box10542_12_gram24_left.bind (run row10542Orientation.signs 20 0x906292319031321021ba93b860a8a2b5ba85b2a1b391a286a680823085bab1849184a081a8418031) = box10542_12_gram25_run0 :=
  box10542_12_gram25_run0_eq

def box10542_12_gram25 : Tree 12 := .close 20 0x906292319031321021ba93b860a8a2b5ba85b2a1b391a286a680823085bab1849184a081a8418031
private theorem box10542_12_gram25_checked : box10542_12_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram25_run (by decide +kernel)

private def box10542_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram24_right.bind (run row10542Orientation.signs 32 0x932121b0b2a03290b19021309310321021bab098a098a2b5b09490629231b2a02130321021baa2b5ba85b2a185baa2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a083a3919031a68085ba93b860a8ba85b384b084a083a391403185ba93b843b8ba85b384b3914391ba41a941923185ba93b8b384b18491844381a8418031))).map Grid.toRows)
private def box10542_12_gram26_run0 : Option (Grid 12) := box10542_12_gram26_run0Rows.map Grid.ofRows
private theorem box10542_12_gram26_run0_eq : (box10542_12_gram24_right.bind (run row10542Orientation.signs 32 0x932121b0b2a03290b19021309310321021bab098a098a2b5b09490629231b2a02130321021baa2b5ba85b2a185baa2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a083a3919031a68085ba93b860a8ba85b384b084a083a391403185ba93b843b8ba85b384b3914391ba41a941923185ba93b8b384b18491844381a8418031)) = box10542_12_gram26_run0 := by decide +kernel

private def box10542_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram26_run0.bind (run row10542Orientation.signs 32 0x932121b0b2a03290b19021309310321021bab098a098a2b5b09490629231b2a02130321021baa2b5ba85b2a185baa2b5ba85b2a185ba60a8a2b5ba85b2a185baa296))).map Grid.toRows)
private def box10542_12_gram26_run32 : Option (Grid 12) := box10542_12_gram26_run32Rows.map Grid.ofRows
private theorem box10542_12_gram26_run32_eq : (box10542_12_gram26_run0.bind (run row10542Orientation.signs 32 0x932121b0b2a03290b19021309310321021bab098a098a2b5b09490629231b2a02130321021baa2b5ba85b2a185baa2b5ba85b2a185ba60a8a2b5ba85b2a185baa296)) = box10542_12_gram26_run32 := by decide +kernel

private def box10542_12_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram26_run32.bind (run row10542Orientation.signs 1 0x9321))).map Grid.toRows)
private def box10542_12_gram26_run64 : Option (Grid 12) := box10542_12_gram26_run64Rows.map Grid.ofRows
private theorem box10542_12_gram26_run64_eq : (box10542_12_gram26_run32.bind (run row10542Orientation.signs 1 0x9321)) = box10542_12_gram26_run64 := by decide +kernel

private theorem box10542_12_gram26_run : box10542_12_gram24_right.bind (run row10542Orientation.signs 65 0x932121b0b2a03290b19021309310321021bab098a098a2b5b09490629231b2a02130321021baa2b5ba85b2a185baa2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a083a3919031a68085ba93b860a8ba85b384b084a083a391403185ba93b843b8ba85b384b3914391ba41a941923185ba93b8b384b18491844381a8418031) = box10542_12_gram26_run64 :=
  run_from_eq row10542Orientation.signs 32 33 0x932121b0b2a03290b19021309310321021bab098a098a2b5b09490629231b2a02130321021baa2b5ba85b2a185baa2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a083a3919031a68085ba93b860a8ba85b384b084a083a391403185ba93b843b8ba85b384b3914391ba41a941923185ba93b8b384b18491844381a8418031 box10542_12_gram26_run0_eq (run_from_eq row10542Orientation.signs 32 1 0x932121b0b2a03290b19021309310321021bab098a098a2b5b09490629231b2a02130321021baa2b5ba85b2a185baa2b5ba85b2a185ba60a8a2b5ba85b2a185baa296 box10542_12_gram26_run32_eq (box10542_12_gram26_run64_eq))

def box10542_12_gram26 : Tree 12 := .close 65 0x932121b0b2a03290b19021309310321021bab098a098a2b5b09490629231b2a02130321021baa2b5ba85b2a185baa2b5ba85b2a185ba60a8a2b5ba85b2a185baa296ba85a083a3919031a68085ba93b860a8ba85b384b084a083a391403185ba93b843b8ba85b384b3914391ba41a941923185ba93b8b384b18491844381a8418031
private theorem box10542_12_gram26_checked : box10542_12_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box10542_12_gram26_run (by decide +kernel)

def box10542_12_gram24 : Tree 12 := .split 6 0xba8585baba8585baba41a841 1 8 (194680586765579) box10542_12_gram25 box10542_12_gram26
private theorem box10542_12_gram24_checked : box10542_12_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box10542_12_gram24_run box10542_12_gram24_left_eq box10542_12_gram24_right_eq box10542_12_gram25_checked box10542_12_gram26_checked

private def box10542_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram23_right.bind (run row10542Orientation.signs 2 0xba41a041))).map Grid.toRows)
private def box10542_12_gram27_run0 : Option (Grid 12) := box10542_12_gram27_run0Rows.map Grid.ofRows
private theorem box10542_12_gram27_run0_eq : (box10542_12_gram23_right.bind (run row10542Orientation.signs 2 0xba41a041)) = box10542_12_gram27_run0 := by decide +kernel

private theorem box10542_12_gram27_run : box10542_12_gram23_right.bind (run row10542Orientation.signs 2 0xba41a041) = box10542_12_gram27_run0 :=
  box10542_12_gram27_run0_eq

private def box10542_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram27_run0 0 0 1 8 (194680586765579) false).map Grid.toRows)
private def box10542_12_gram27_left : Option (Grid 12) := box10542_12_gram27_leftRows.map Grid.ofRows
private theorem box10542_12_gram27_left_eq : splitChild? row10542Orientation.signs box10542_12_gram27_run0 0 0 1 8 (194680586765579) false = box10542_12_gram27_left := by decide +kernel

private def box10542_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram27_run0 0 0 1 8 (194680586765579) true).map Grid.toRows)
private def box10542_12_gram27_right : Option (Grid 12) := box10542_12_gram27_rightRows.map Grid.ofRows
private theorem box10542_12_gram27_right_eq : splitChild? row10542Orientation.signs box10542_12_gram27_run0 0 0 1 8 (194680586765579) true = box10542_12_gram27_right := by decide +kernel

private def box10542_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram27_left.bind (run row10542Orientation.signs 32 0x51baba8585baba8585baba8585ba51935183903153ba95b893b853a850a8ba85b0844031a68085baba85b384b391a39143919381ba4185bab18491844381a8418031))).map Grid.toRows)
private def box10542_12_gram28_run0 : Option (Grid 12) := box10542_12_gram28_run0Rows.map Grid.ofRows
private theorem box10542_12_gram28_run0_eq : (box10542_12_gram27_left.bind (run row10542Orientation.signs 32 0x51baba8585baba8585baba8585ba51935183903153ba95b893b853a850a8ba85b0844031a68085baba85b384b391a39143919381ba4185bab18491844381a8418031)) = box10542_12_gram28_run0 := by decide +kernel

private def box10542_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram28_run0.bind (run row10542Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box10542_12_gram28_run32 : Option (Grid 12) := box10542_12_gram28_run32Rows.map Grid.ofRows
private theorem box10542_12_gram28_run32_eq : (box10542_12_gram28_run0.bind (run row10542Orientation.signs 1 0x51ba)) = box10542_12_gram28_run32 := by decide +kernel

private theorem box10542_12_gram28_run : box10542_12_gram27_left.bind (run row10542Orientation.signs 33 0x51baba8585baba8585baba8585ba51935183903153ba95b893b853a850a8ba85b0844031a68085baba85b384b391a39143919381ba4185bab18491844381a8418031) = box10542_12_gram28_run32 :=
  run_from_eq row10542Orientation.signs 32 1 0x51baba8585baba8585baba8585ba51935183903153ba95b893b853a850a8ba85b0844031a68085baba85b384b391a39143919381ba4185bab18491844381a8418031 box10542_12_gram28_run0_eq (box10542_12_gram28_run32_eq)

private def box10542_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram28_run32 0 0 1 10 (157737509960910) false).map Grid.toRows)
private def box10542_12_gram28_left : Option (Grid 12) := box10542_12_gram28_leftRows.map Grid.ofRows
private theorem box10542_12_gram28_left_eq : splitChild? row10542Orientation.signs box10542_12_gram28_run32 0 0 1 10 (157737509960910) false = box10542_12_gram28_left := by decide +kernel

private def box10542_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram28_run32 0 0 1 10 (157737509960910) true).map Grid.toRows)
private def box10542_12_gram28_right : Option (Grid 12) := box10542_12_gram28_rightRows.map Grid.ofRows
private theorem box10542_12_gram28_right_eq : splitChild? row10542Orientation.signs box10542_12_gram28_run32 0 0 1 10 (157737509960910) true = box10542_12_gram28_right := by decide +kernel

private def box10542_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram28_left.bind (run row10542Orientation.signs 11 0x9062605292312130321050ba60a821a5a081ba41a841))).map Grid.toRows)
private def box10542_12_gram29_run0 : Option (Grid 12) := box10542_12_gram29_run0Rows.map Grid.ofRows
private theorem box10542_12_gram29_run0_eq : (box10542_12_gram28_left.bind (run row10542Orientation.signs 11 0x9062605292312130321050ba60a821a5a081ba41a841)) = box10542_12_gram29_run0 := by decide +kernel

private theorem box10542_12_gram29_run : box10542_12_gram28_left.bind (run row10542Orientation.signs 11 0x9062605292312130321050ba60a821a5a081ba41a841) = box10542_12_gram29_run0 :=
  box10542_12_gram29_run0_eq

def box10542_12_gram29 : Tree 12 := .close 11 0x9062605292312130321050ba60a821a5a081ba41a841
private theorem box10542_12_gram29_checked : box10542_12_gram29.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram29_run (by decide +kernel)

private def box10542_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram28_right.bind (run row10542Orientation.signs 12 0x90626052923132a050ba60a8a2b5b2a1a391a271ba41a041))).map Grid.toRows)
private def box10542_12_gram30_run0 : Option (Grid 12) := box10542_12_gram30_run0Rows.map Grid.ofRows
private theorem box10542_12_gram30_run0_eq : (box10542_12_gram28_right.bind (run row10542Orientation.signs 12 0x90626052923132a050ba60a8a2b5b2a1a391a271ba41a041)) = box10542_12_gram30_run0 := by decide +kernel

private theorem box10542_12_gram30_run : box10542_12_gram28_right.bind (run row10542Orientation.signs 12 0x90626052923132a050ba60a8a2b5b2a1a391a271ba41a041) = box10542_12_gram30_run0 :=
  box10542_12_gram30_run0_eq

def box10542_12_gram30 : Tree 12 := .close 12 0x90626052923132a050ba60a8a2b5b2a1a391a271ba41a041
private theorem box10542_12_gram30_checked : box10542_12_gram30.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box10542_12_gram30_run (by decide +kernel)

def box10542_12_gram28 : Tree 12 := .split 33 0x51baba8585baba8585baba8585ba51935183903153ba95b893b853a850a8ba85b0844031a68085baba85b384b391a39143919381ba4185bab18491844381a8418031 1 10 (157737509960910) box10542_12_gram29 box10542_12_gram30
private theorem box10542_12_gram28_checked : box10542_12_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box10542_12_gram28_run box10542_12_gram28_left_eq box10542_12_gram28_right_eq box10542_12_gram29_checked box10542_12_gram30_checked

private def box10542_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram27_right.bind (run row10542Orientation.signs 31 0x85baba855193518385ba53ba53a850a8ba85b08490314031a68085ba95b893b843b8a8b5ba85b384b391a3914391ba41a94185bab18491844381a8418031))).map Grid.toRows)
private def box10542_12_gram31_run0 : Option (Grid 12) := box10542_12_gram31_run0Rows.map Grid.ofRows
private theorem box10542_12_gram31_run0_eq : (box10542_12_gram27_right.bind (run row10542Orientation.signs 31 0x85baba855193518385ba53ba53a850a8ba85b08490314031a68085ba95b893b843b8a8b5ba85b384b391a3914391ba41a94185bab18491844381a8418031)) = box10542_12_gram31_run0 := by decide +kernel

private theorem box10542_12_gram31_run : box10542_12_gram27_right.bind (run row10542Orientation.signs 31 0x85baba855193518385ba53ba53a850a8ba85b08490314031a68085ba95b893b843b8a8b5ba85b384b391a3914391ba41a94185bab18491844381a8418031) = box10542_12_gram31_run0 :=
  box10542_12_gram31_run0_eq

private def box10542_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram31_run0 0 0 1 10 (157737509960910) false).map Grid.toRows)
private def box10542_12_gram31_left : Option (Grid 12) := box10542_12_gram31_leftRows.map Grid.ofRows
private theorem box10542_12_gram31_left_eq : splitChild? row10542Orientation.signs box10542_12_gram31_run0 0 0 1 10 (157737509960910) false = box10542_12_gram31_left := by decide +kernel

private def box10542_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_12_gram31_run0 0 0 1 10 (157737509960910) true).map Grid.toRows)
private def box10542_12_gram31_right : Option (Grid 12) := box10542_12_gram31_rightRows.map Grid.ofRows
private theorem box10542_12_gram31_right_eq : splitChild? row10542Orientation.signs box10542_12_gram31_run0 0 0 1 10 (157737509960910) true = box10542_12_gram31_right := by decide +kernel

private def box10542_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram31_left.bind (run row10542Orientation.signs 32 0xa2b1b2a1a2b021b0a28021303210b098a2b582b5b2a521a5b0949062b2a19231a290324021304210321060a84296a28621a5829390529231a68064802130321051ba95b895a860a821a5ba85605285ba51ba50baba8585baba8585baba85a083a391ba41a941a841))).map Grid.toRows)
private def box10542_12_gram32_run0 : Option (Grid 12) := box10542_12_gram32_run0Rows.map Grid.ofRows
private theorem box10542_12_gram32_run0_eq : (box10542_12_gram31_left.bind (run row10542Orientation.signs 32 0xa2b1b2a1a2b021b0a28021303210b098a2b582b5b2a521a5b0949062b2a19231a290324021304210321060a84296a28621a5829390529231a68064802130321051ba95b895a860a821a5ba85605285ba51ba50baba8585baba8585baba85a083a391ba41a941a841)) = box10542_12_gram32_run0 := by decide +kernel

private def box10542_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram32_run0.bind (run row10542Orientation.signs 20 0xa2b1b2a1a2b021b0a28021303210b098a2b582b5b2a521a5b0949062b2a19231a290324021304210))).map Grid.toRows)
private def box10542_12_gram32_run32 : Option (Grid 12) := box10542_12_gram32_run32Rows.map Grid.ofRows
private theorem box10542_12_gram32_run32_eq : (box10542_12_gram32_run0.bind (run row10542Orientation.signs 20 0xa2b1b2a1a2b021b0a28021303210b098a2b582b5b2a521a5b0949062b2a19231a290324021304210)) = box10542_12_gram32_run32 := by decide +kernel

private theorem box10542_12_gram32_run : box10542_12_gram31_left.bind (run row10542Orientation.signs 52 0xa2b1b2a1a2b021b0a28021303210b098a2b582b5b2a521a5b0949062b2a19231a290324021304210321060a84296a28621a5829390529231a68064802130321051ba95b895a860a821a5ba85605285ba51ba50baba8585baba8585baba85a083a391ba41a941a841) = box10542_12_gram32_run32 :=
  run_from_eq row10542Orientation.signs 32 20 0xa2b1b2a1a2b021b0a28021303210b098a2b582b5b2a521a5b0949062b2a19231a290324021304210321060a84296a28621a5829390529231a68064802130321051ba95b895a860a821a5ba85605285ba51ba50baba8585baba8585baba85a083a391ba41a941a841 box10542_12_gram32_run0_eq (box10542_12_gram32_run32_eq)

def box10542_12_gram32 : Tree 12 := .close 52 0xa2b1b2a1a2b021b0a28021303210b098a2b582b5b2a521a5b0949062b2a19231a290324021304210321060a84296a28621a5829390529231a68064802130321051ba95b895a860a821a5ba85605285ba51ba50baba8585baba8585baba85a083a391ba41a941a841
private theorem box10542_12_gram32_checked : box10542_12_gram32.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box10542_12_gram32_run (by decide +kernel)

private def box10542_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram31_right.bind (run row10542Orientation.signs 32 0x42b0b2a042a0a280b240b230823042103210b09882b5b2a521a5b09490626052a2719271a29085ba51ba50ba60a8a697a8b5ba8597a372a371a3a391ba41a941a041))).map Grid.toRows)
private def box10542_12_gram33_run0 : Option (Grid 12) := box10542_12_gram33_run0Rows.map Grid.ofRows
private theorem box10542_12_gram33_run0_eq : (box10542_12_gram31_right.bind (run row10542Orientation.signs 32 0x42b0b2a042a0a280b240b230823042103210b09882b5b2a521a5b09490626052a2719271a29085ba51ba50ba60a8a697a8b5ba8597a372a371a3a391ba41a941a041)) = box10542_12_gram33_run0 := by decide +kernel

private def box10542_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram33_run0.bind (run row10542Orientation.signs 1 0x42b0))).map Grid.toRows)
private def box10542_12_gram33_run32 : Option (Grid 12) := box10542_12_gram33_run32Rows.map Grid.ofRows
private theorem box10542_12_gram33_run32_eq : (box10542_12_gram33_run0.bind (run row10542Orientation.signs 1 0x42b0)) = box10542_12_gram33_run32 := by decide +kernel

private theorem box10542_12_gram33_run : box10542_12_gram31_right.bind (run row10542Orientation.signs 33 0x42b0b2a042a0a280b240b230823042103210b09882b5b2a521a5b09490626052a2719271a29085ba51ba50ba60a8a697a8b5ba8597a372a371a3a391ba41a941a041) = box10542_12_gram33_run32 :=
  run_from_eq row10542Orientation.signs 32 1 0x42b0b2a042a0a280b240b230823042103210b09882b5b2a521a5b09490626052a2719271a29085ba51ba50ba60a8a697a8b5ba8597a372a371a3a391ba41a941a041 box10542_12_gram33_run0_eq (box10542_12_gram33_run32_eq)

def box10542_12_gram33 : Tree 12 := .close 33 0x42b0b2a042a0a280b240b230823042103210b09882b5b2a521a5b09490626052a2719271a29085ba51ba50ba60a8a697a8b5ba8597a372a371a3a391ba41a941a041
private theorem box10542_12_gram33_checked : box10542_12_gram33.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box10542_12_gram33_run (by decide +kernel)

def box10542_12_gram31 : Tree 12 := .split 31 0x85baba855193518385ba53ba53a850a8ba85b08490314031a68085ba95b893b843b8a8b5ba85b384b391a3914391ba41a94185bab18491844381a8418031 1 10 (157737509960910) box10542_12_gram32 box10542_12_gram33
private theorem box10542_12_gram31_checked : box10542_12_gram31.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box10542_12_gram31_run box10542_12_gram31_left_eq box10542_12_gram31_right_eq box10542_12_gram32_checked box10542_12_gram33_checked

def box10542_12_gram27 : Tree 12 := .split 2 0xba41a041 1 8 (194680586765579) box10542_12_gram28 box10542_12_gram31
private theorem box10542_12_gram27_checked : box10542_12_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box10542_12_gram27_run box10542_12_gram27_left_eq box10542_12_gram27_right_eq box10542_12_gram28_checked box10542_12_gram31_checked

def box10542_12_gram23 : Tree 12 := .split 1 0xb184 1 10 (147566901967364) box10542_12_gram24 box10542_12_gram27
private theorem box10542_12_gram23_checked : box10542_12_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box10542_12_gram23_run box10542_12_gram23_left_eq box10542_12_gram23_right_eq box10542_12_gram24_checked box10542_12_gram27_checked

def box10542_12_gram19 : Tree 12 := .split 0 0x0 1 8 (180770623602519) box10542_12_gram20 box10542_12_gram23
private theorem box10542_12_gram19_checked : box10542_12_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box10542_12_gram19_run box10542_12_gram19_left_eq box10542_12_gram19_right_eq box10542_12_gram20_checked box10542_12_gram23_checked

private def box10542_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram18_right.bind (run row10542Orientation.signs 32 0x421021b940b992b842b8b298b098b2a5b0a29062a271ba419231b2a082a042a0a280a8402130321082b960a8b094b084b2a380a3a1739062a391a671a271a941a93192319031403121306120321060a821a7b384b184918481a371a380a343a1a391a041))).map Grid.toRows)
private def box10542_12_gram34_run0 : Option (Grid 12) := box10542_12_gram34_run0Rows.map Grid.ofRows
private theorem box10542_12_gram34_run0_eq : (box10542_12_gram18_right.bind (run row10542Orientation.signs 32 0x421021b940b992b842b8b298b098b2a5b0a29062a271ba419231b2a082a042a0a280a8402130321082b960a8b094b084b2a380a3a1739062a391a671a271a941a93192319031403121306120321060a821a7b384b184918481a371a380a343a1a391a041)) = box10542_12_gram34_run0 := by decide +kernel

private def box10542_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_12_gram34_run0.bind (run row10542Orientation.signs 18 0x421021b940b992b842b8b298b098b2a5b0a29062a271ba419231b2a082a042a0a280a840))).map Grid.toRows)
private def box10542_12_gram34_run32 : Option (Grid 12) := box10542_12_gram34_run32Rows.map Grid.ofRows
private theorem box10542_12_gram34_run32_eq : (box10542_12_gram34_run0.bind (run row10542Orientation.signs 18 0x421021b940b992b842b8b298b098b2a5b0a29062a271ba419231b2a082a042a0a280a840)) = box10542_12_gram34_run32 := by decide +kernel

private theorem box10542_12_gram34_run : box10542_12_gram18_right.bind (run row10542Orientation.signs 50 0x421021b940b992b842b8b298b098b2a5b0a29062a271ba419231b2a082a042a0a280a8402130321082b960a8b094b084b2a380a3a1739062a391a671a271a941a93192319031403121306120321060a821a7b384b184918481a371a380a343a1a391a041) = box10542_12_gram34_run32 :=
  run_from_eq row10542Orientation.signs 32 18 0x421021b940b992b842b8b298b098b2a5b0a29062a271ba419231b2a082a042a0a280a8402130321082b960a8b094b084b2a380a3a1739062a391a671a271a941a93192319031403121306120321060a821a7b384b184918481a371a380a343a1a391a041 box10542_12_gram34_run0_eq (box10542_12_gram34_run32_eq)

def box10542_12_gram34 : Tree 12 := .close 50 0x421021b940b992b842b8b298b098b2a5b0a29062a271ba419231b2a082a042a0a280a8402130321082b960a8b094b084b2a380a3a1739062a391a671a271a941a93192319031403121306120321060a821a7b384b184918481a371a380a343a1a391a041
private theorem box10542_12_gram34_checked : box10542_12_gram34.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box10542_12_gram34_run (by decide +kernel)

def box10542_12_gram18 : Tree 12 := .split 0 0x0 1 10 (167908117954456) box10542_12_gram19 box10542_12_gram34
private theorem box10542_12_gram18_checked : box10542_12_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box10542_12_gram18_run box10542_12_gram18_left_eq box10542_12_gram18_right_eq box10542_12_gram19_checked box10542_12_gram34_checked

def box10542_12_gram16 : Tree 12 := .split 6 0x8143431040314310a0414031 1 8 (152950697276398) box10542_12_gram17 box10542_12_gram18
private theorem box10542_12_gram16_checked : box10542_12_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_12_gram16_run box10542_12_gram16_left_eq box10542_12_gram16_right_eq box10542_12_gram17_checked box10542_12_gram18_checked

def box10542_12_gram0 : Tree 12 := .split 18 0x213032102130321021303210b091903121303210ba85a9b4b194a0839083439121303210 1 10 (127225685980272) box10542_12_gram1 box10542_12_gram16
private theorem box10542_12_gram0_checked : box10542_12_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_12_start = true :=
  Tree.checkToFrom_split_eq box10542_12_gram0_run box10542_12_gram0_left_eq box10542_12_gram0_right_eq box10542_12_gram1_checked box10542_12_gram16_checked

def box10542_12 : CoherenceTree 12 := .box box10542_12_gram0

theorem box10542_12_checked : box10542_12.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10542_12_gram0)
    box10542_12_start_eq box10542_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
