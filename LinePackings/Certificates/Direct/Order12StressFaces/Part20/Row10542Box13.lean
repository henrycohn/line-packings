module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10542_13_start : Option (Grid 12) := box10542_13_startRows.map Grid.ofRows
private theorem box10542_13_start_eq : (some (angleStart row10542Pattern row10542Cuts (208590549928640, 208959985835573))) = box10542_13_start := by decide +kernel

private def box10542_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_start.bind (run row10542Orientation.signs 14 0x2130321021303210b091903121303210a9b4b194a083908343912130))).map Grid.toRows)
private def box10542_13_gram0_run0 : Option (Grid 12) := box10542_13_gram0_run0Rows.map Grid.ofRows
private theorem box10542_13_gram0_run0_eq : (box10542_13_start.bind (run row10542Orientation.signs 14 0x2130321021303210b091903121303210a9b4b194a083908343912130)) = box10542_13_gram0_run0 := by decide +kernel

private theorem box10542_13_gram0_run : box10542_13_start.bind (run row10542Orientation.signs 14 0x2130321021303210b091903121303210a9b4b194a083908343912130) = box10542_13_gram0_run0 :=
  box10542_13_gram0_run0_eq

private def box10542_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram0_run0 0 0 1 10 (128340674633720) false).map Grid.toRows)
private def box10542_13_gram0_left : Option (Grid 12) := box10542_13_gram0_leftRows.map Grid.ofRows
private theorem box10542_13_gram0_left_eq : splitChild? row10542Orientation.signs box10542_13_gram0_run0 0 0 1 10 (128340674633720) false = box10542_13_gram0_left := by decide +kernel

private def box10542_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram0_run0 0 0 1 10 (128340674633720) true).map Grid.toRows)
private def box10542_13_gram0_right : Option (Grid 12) := box10542_13_gram0_rightRows.map Grid.ofRows
private theorem box10542_13_gram0_right_eq : splitChild? row10542Orientation.signs box10542_13_gram0_run0 0 0 1 10 (128340674633720) true = box10542_13_gram0_right := by decide +kernel

private def box10542_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram0_left.bind (run row10542Orientation.signs 8 0x814343104031431040314310b1a44031))).map Grid.toRows)
private def box10542_13_gram1_run0 : Option (Grid 12) := box10542_13_gram1_run0Rows.map Grid.ofRows
private theorem box10542_13_gram1_run0_eq : (box10542_13_gram0_left.bind (run row10542Orientation.signs 8 0x814343104031431040314310b1a44031)) = box10542_13_gram1_run0 := by decide +kernel

private theorem box10542_13_gram1_run : box10542_13_gram0_left.bind (run row10542Orientation.signs 8 0x814343104031431040314310b1a44031) = box10542_13_gram1_run0 :=
  box10542_13_gram1_run0_eq

private def box10542_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram1_run0 0 0 1 8 (153406658260944) false).map Grid.toRows)
private def box10542_13_gram1_left : Option (Grid 12) := box10542_13_gram1_leftRows.map Grid.ofRows
private theorem box10542_13_gram1_left_eq : splitChild? row10542Orientation.signs box10542_13_gram1_run0 0 0 1 8 (153406658260944) false = box10542_13_gram1_left := by decide +kernel

private def box10542_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram1_run0 0 0 1 8 (153406658260944) true).map Grid.toRows)
private def box10542_13_gram1_right : Option (Grid 12) := box10542_13_gram1_rightRows.map Grid.ofRows
private theorem box10542_13_gram1_right_eq : splitChild? row10542Orientation.signs box10542_13_gram1_run0 0 0 1 8 (153406658260944) true = box10542_13_gram1_right := by decide +kernel

private def box10542_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram1_left.bind (run row10542Orientation.signs 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041))).map Grid.toRows)
private def box10542_13_gram2_run0 : Option (Grid 12) := box10542_13_gram2_run0Rows.map Grid.ofRows
private theorem box10542_13_gram2_run0_eq : (box10542_13_gram1_left.bind (run row10542Orientation.signs 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041)) = box10542_13_gram2_run0 := by decide +kernel

private theorem box10542_13_gram2_run : box10542_13_gram1_left.bind (run row10542Orientation.signs 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041) = box10542_13_gram2_run0 :=
  box10542_13_gram2_run0_eq

def box10542_13_gram2 : Tree 12 := .close 23 0xb120b21021baa286a894b084b2a1ba41a94180414031a6808230a210a1b4a0b4b1849184b08481434381a0818041
private theorem box10542_13_gram2_checked : box10542_13_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram2_run (by decide +kernel)

private def box10542_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram1_right.bind (run row10542Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box10542_13_gram3_run0 : Option (Grid 12) := box10542_13_gram3_run0Rows.map Grid.ofRows
private theorem box10542_13_gram3_run0_eq : (box10542_13_gram1_right.bind (run row10542Orientation.signs 1 0xa1b4)) = box10542_13_gram3_run0 := by decide +kernel

private theorem box10542_13_gram3_run : box10542_13_gram1_right.bind (run row10542Orientation.signs 1 0xa1b4) = box10542_13_gram3_run0 :=
  box10542_13_gram3_run0_eq

private def box10542_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram3_run0 0 0 1 10 (88168210800106) false).map Grid.toRows)
private def box10542_13_gram3_left : Option (Grid 12) := box10542_13_gram3_leftRows.map Grid.ofRows
private theorem box10542_13_gram3_left_eq : splitChild? row10542Orientation.signs box10542_13_gram3_run0 0 0 1 10 (88168210800106) false = box10542_13_gram3_left := by decide +kernel

private def box10542_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram3_run0 0 0 1 10 (88168210800106) true).map Grid.toRows)
private def box10542_13_gram3_right : Option (Grid 12) := box10542_13_gram3_rightRows.map Grid.ofRows
private theorem box10542_13_gram3_right_eq : splitChild? row10542Orientation.signs box10542_13_gram3_run0 0 0 1 10 (88168210800106) true = box10542_13_gram3_right := by decide +kernel

private def box10542_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram3_left.bind (run row10542Orientation.signs 5 0xa89487a3a391a9419184))).map Grid.toRows)
private def box10542_13_gram4_run0 : Option (Grid 12) := box10542_13_gram4_run0Rows.map Grid.ofRows
private theorem box10542_13_gram4_run0_eq : (box10542_13_gram3_left.bind (run row10542Orientation.signs 5 0xa89487a3a391a9419184)) = box10542_13_gram4_run0 := by decide +kernel

private theorem box10542_13_gram4_run : box10542_13_gram3_left.bind (run row10542Orientation.signs 5 0xa89487a3a391a9419184) = box10542_13_gram4_run0 :=
  box10542_13_gram4_run0_eq

private def box10542_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram4_run0 0 0 1 8 (181426751338632) false).map Grid.toRows)
private def box10542_13_gram4_left : Option (Grid 12) := box10542_13_gram4_leftRows.map Grid.ofRows
private theorem box10542_13_gram4_left_eq : splitChild? row10542Orientation.signs box10542_13_gram4_run0 0 0 1 8 (181426751338632) false = box10542_13_gram4_left := by decide +kernel

private def box10542_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram4_run0 0 0 1 8 (181426751338632) true).map Grid.toRows)
private def box10542_13_gram4_right : Option (Grid 12) := box10542_13_gram4_rightRows.map Grid.ofRows
private theorem box10542_13_gram4_right_eq : splitChild? row10542Orientation.signs box10542_13_gram4_run0 0 0 1 8 (181426751338632) true = box10542_13_gram4_right := by decide +kernel

private def box10542_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram4_left.bind (run row10542Orientation.signs 9 0xa062a2b1ba41a680a0b4b184b084a0818031))).map Grid.toRows)
private def box10542_13_gram5_run0 : Option (Grid 12) := box10542_13_gram5_run0Rows.map Grid.ofRows
private theorem box10542_13_gram5_run0_eq : (box10542_13_gram4_left.bind (run row10542Orientation.signs 9 0xa062a2b1ba41a680a0b4b184b084a0818031)) = box10542_13_gram5_run0 := by decide +kernel

private theorem box10542_13_gram5_run : box10542_13_gram4_left.bind (run row10542Orientation.signs 9 0xa062a2b1ba41a680a0b4b184b084a0818031) = box10542_13_gram5_run0 :=
  box10542_13_gram5_run0_eq

def box10542_13_gram5 : Tree 12 := .close 9 0xa062a2b1ba41a680a0b4b184b084a0818031
private theorem box10542_13_gram5_checked : box10542_13_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram5_run (by decide +kernel)

private def box10542_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram4_right.bind (run row10542Orientation.signs 15 0xa871873171a8a194a98487a37183a87387a1a391a941a3879184718387a1))).map Grid.toRows)
private def box10542_13_gram6_run0 : Option (Grid 12) := box10542_13_gram6_run0Rows.map Grid.ofRows
private theorem box10542_13_gram6_run0_eq : (box10542_13_gram4_right.bind (run row10542Orientation.signs 15 0xa871873171a8a194a98487a37183a87387a1a391a941a3879184718387a1)) = box10542_13_gram6_run0 := by decide +kernel

private theorem box10542_13_gram6_run : box10542_13_gram4_right.bind (run row10542Orientation.signs 15 0xa871873171a8a194a98487a37183a87387a1a391a941a3879184718387a1) = box10542_13_gram6_run0 :=
  box10542_13_gram6_run0_eq

def box10542_13_gram6 : Tree 12 := .close 15 0xa871873171a8a194a98487a37183a87387a1a391a941a3879184718387a1
private theorem box10542_13_gram6_checked : box10542_13_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box10542_13_gram6_run (by decide +kernel)

def box10542_13_gram4 : Tree 12 := .split 5 0xa89487a3a391a9419184 1 8 (181426751338632) box10542_13_gram5 box10542_13_gram6
private theorem box10542_13_gram4_checked : box10542_13_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box10542_13_gram4_run box10542_13_gram4_left_eq box10542_13_gram4_right_eq box10542_13_gram5_checked box10542_13_gram6_checked

private def box10542_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_13_gram7_run0 : Option (Grid 12) := box10542_13_gram7_run0Rows.map Grid.ofRows
private theorem box10542_13_gram7_run0_eq : (box10542_13_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_13_gram7_run0 := by decide +kernel

private theorem box10542_13_gram7_run : box10542_13_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_13_gram7_run0 :=
  box10542_13_gram7_run0_eq

private def box10542_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram7_run0 0 0 1 8 (181183322048258) false).map Grid.toRows)
private def box10542_13_gram7_left : Option (Grid 12) := box10542_13_gram7_leftRows.map Grid.ofRows
private theorem box10542_13_gram7_left_eq : splitChild? row10542Orientation.signs box10542_13_gram7_run0 0 0 1 8 (181183322048258) false = box10542_13_gram7_left := by decide +kernel

private def box10542_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram7_run0 0 0 1 8 (181183322048258) true).map Grid.toRows)
private def box10542_13_gram7_right : Option (Grid 12) := box10542_13_gram7_rightRows.map Grid.ofRows
private theorem box10542_13_gram7_right_eq : splitChild? row10542Orientation.signs box10542_13_gram7_run0 0 0 1 8 (181183322048258) true = box10542_13_gram7_right := by decide +kernel

private def box10542_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram7_left.bind (run row10542Orientation.signs 22 0x90629231321021baa286908482b1b2a14031a680a286a8944391ba41a941a680823060a8b1849184a0818031))).map Grid.toRows)
private def box10542_13_gram8_run0 : Option (Grid 12) := box10542_13_gram8_run0Rows.map Grid.ofRows
private theorem box10542_13_gram8_run0_eq : (box10542_13_gram7_left.bind (run row10542Orientation.signs 22 0x90629231321021baa286908482b1b2a14031a680a286a8944391ba41a941a680823060a8b1849184a0818031)) = box10542_13_gram8_run0 := by decide +kernel

private theorem box10542_13_gram8_run : box10542_13_gram7_left.bind (run row10542Orientation.signs 22 0x90629231321021baa286908482b1b2a14031a680a286a8944391ba41a941a680823060a8b1849184a0818031) = box10542_13_gram8_run0 :=
  box10542_13_gram8_run0_eq

def box10542_13_gram8 : Tree 12 := .close 22 0x90629231321021baa286908482b1b2a14031a680a286a8944391ba41a941a680823060a8b1849184a0818031
private theorem box10542_13_gram8_checked : box10542_13_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram8_run (by decide +kernel)

private def box10542_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram7_right.bind (run row10542Orientation.signs 4 0x4391b18491848031))).map Grid.toRows)
private def box10542_13_gram9_run0 : Option (Grid 12) := box10542_13_gram9_run0Rows.map Grid.ofRows
private theorem box10542_13_gram9_run0_eq : (box10542_13_gram7_right.bind (run row10542Orientation.signs 4 0x4391b18491848031)) = box10542_13_gram9_run0 := by decide +kernel

private theorem box10542_13_gram9_run : box10542_13_gram7_right.bind (run row10542Orientation.signs 4 0x4391b18491848031) = box10542_13_gram9_run0 :=
  box10542_13_gram9_run0_eq

private def box10542_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram9_run0 0 0 1 10 (108254442716913) false).map Grid.toRows)
private def box10542_13_gram9_left : Option (Grid 12) := box10542_13_gram9_leftRows.map Grid.ofRows
private theorem box10542_13_gram9_left_eq : splitChild? row10542Orientation.signs box10542_13_gram9_run0 0 0 1 10 (108254442716913) false = box10542_13_gram9_left := by decide +kernel

private def box10542_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram9_run0 0 0 1 10 (108254442716913) true).map Grid.toRows)
private def box10542_13_gram9_right : Option (Grid 12) := box10542_13_gram9_rightRows.map Grid.ofRows
private theorem box10542_13_gram9_right_eq : splitChild? row10542Orientation.signs box10542_13_gram9_run0 0 0 1 10 (108254442716913) true = box10542_13_gram9_right := by decide +kernel

private def box10542_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram9_left.bind (run row10542Orientation.signs 4 0xa680a894a081a941))).map Grid.toRows)
private def box10542_13_gram10_run0 : Option (Grid 12) := box10542_13_gram10_run0Rows.map Grid.ofRows
private theorem box10542_13_gram10_run0_eq : (box10542_13_gram9_left.bind (run row10542Orientation.signs 4 0xa680a894a081a941)) = box10542_13_gram10_run0 := by decide +kernel

private theorem box10542_13_gram10_run : box10542_13_gram9_left.bind (run row10542Orientation.signs 4 0xa680a894a081a941) = box10542_13_gram10_run0 :=
  box10542_13_gram10_run0_eq

private def box10542_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram10_run0 0 0 1 8 (195071653941915) false).map Grid.toRows)
private def box10542_13_gram10_left : Option (Grid 12) := box10542_13_gram10_leftRows.map Grid.ofRows
private theorem box10542_13_gram10_left_eq : splitChild? row10542Orientation.signs box10542_13_gram10_run0 0 0 1 8 (195071653941915) false = box10542_13_gram10_left := by decide +kernel

private def box10542_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram10_run0 0 0 1 8 (195071653941915) true).map Grid.toRows)
private def box10542_13_gram10_right : Option (Grid 12) := box10542_13_gram10_rightRows.map Grid.ofRows
private theorem box10542_13_gram10_right_eq : splitChild? row10542Orientation.signs box10542_13_gram10_run0 0 0 1 8 (195071653941915) true = box10542_13_gram10_right := by decide +kernel

private def box10542_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram10_left.bind (run row10542Orientation.signs 20 0xb291923193212130b210321021baa286b08482b1b2a1ba41a680a210b1849184a0814081a8418031))).map Grid.toRows)
private def box10542_13_gram11_run0 : Option (Grid 12) := box10542_13_gram11_run0Rows.map Grid.ofRows
private theorem box10542_13_gram11_run0_eq : (box10542_13_gram10_left.bind (run row10542Orientation.signs 20 0xb291923193212130b210321021baa286b08482b1b2a1ba41a680a210b1849184a0814081a8418031)) = box10542_13_gram11_run0 := by decide +kernel

private theorem box10542_13_gram11_run : box10542_13_gram10_left.bind (run row10542Orientation.signs 20 0xb291923193212130b210321021baa286b08482b1b2a1ba41a680a210b1849184a0814081a8418031) = box10542_13_gram11_run0 :=
  box10542_13_gram11_run0_eq

def box10542_13_gram11 : Tree 12 := .close 20 0xb291923193212130b210321021baa286b08482b1b2a1ba41a680a210b1849184a0814081a8418031
private theorem box10542_13_gram11_checked : box10542_13_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram11_run (by decide +kernel)

private def box10542_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram10_right.bind (run row10542Orientation.signs 22 0x9062923190312130321021ba93b860a8a2b5b384b2a1b3914391ba41a286b184918482b14381a081a8418031))).map Grid.toRows)
private def box10542_13_gram12_run0 : Option (Grid 12) := box10542_13_gram12_run0Rows.map Grid.ofRows
private theorem box10542_13_gram12_run0_eq : (box10542_13_gram10_right.bind (run row10542Orientation.signs 22 0x9062923190312130321021ba93b860a8a2b5b384b2a1b3914391ba41a286b184918482b14381a081a8418031)) = box10542_13_gram12_run0 := by decide +kernel

private theorem box10542_13_gram12_run : box10542_13_gram10_right.bind (run row10542Orientation.signs 22 0x9062923190312130321021ba93b860a8a2b5b384b2a1b3914391ba41a286b184918482b14381a081a8418031) = box10542_13_gram12_run0 :=
  box10542_13_gram12_run0_eq

def box10542_13_gram12 : Tree 12 := .close 22 0x9062923190312130321021ba93b860a8a2b5b384b2a1b3914391ba41a286b184918482b14381a081a8418031
private theorem box10542_13_gram12_checked : box10542_13_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box10542_13_gram12_run (by decide +kernel)

def box10542_13_gram10 : Tree 12 := .split 4 0xa680a894a081a941 1 8 (195071653941915) box10542_13_gram11 box10542_13_gram12
private theorem box10542_13_gram10_checked : box10542_13_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box10542_13_gram10_run box10542_13_gram10_left_eq box10542_13_gram10_right_eq box10542_13_gram11_checked box10542_13_gram12_checked

private def box10542_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram9_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_13_gram13_run0 : Option (Grid 12) := box10542_13_gram13_run0Rows.map Grid.ofRows
private theorem box10542_13_gram13_run0_eq : (box10542_13_gram9_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_13_gram13_run0 := by decide +kernel

private theorem box10542_13_gram13_run : box10542_13_gram9_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_13_gram13_run0 :=
  box10542_13_gram13_run0_eq

private def box10542_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram13_run0 0 0 1 8 (195071653941915) false).map Grid.toRows)
private def box10542_13_gram13_left : Option (Grid 12) := box10542_13_gram13_leftRows.map Grid.ofRows
private theorem box10542_13_gram13_left_eq : splitChild? row10542Orientation.signs box10542_13_gram13_run0 0 0 1 8 (195071653941915) false = box10542_13_gram13_left := by decide +kernel

private def box10542_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram13_run0 0 0 1 8 (195071653941915) true).map Grid.toRows)
private def box10542_13_gram13_right : Option (Grid 12) := box10542_13_gram13_rightRows.map Grid.ofRows
private theorem box10542_13_gram13_right_eq : splitChild? row10542Orientation.signs box10542_13_gram13_run0 0 0 1 8 (195071653941915) true = box10542_13_gram13_right := by decide +kernel

private def box10542_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram13_left.bind (run row10542Orientation.signs 11 0x906292319031321093b860a821a0b38491844381a081))).map Grid.toRows)
private def box10542_13_gram14_run0 : Option (Grid 12) := box10542_13_gram14_run0Rows.map Grid.ofRows
private theorem box10542_13_gram14_run0_eq : (box10542_13_gram13_left.bind (run row10542Orientation.signs 11 0x906292319031321093b860a821a0b38491844381a081)) = box10542_13_gram14_run0 := by decide +kernel

private theorem box10542_13_gram14_run : box10542_13_gram13_left.bind (run row10542Orientation.signs 11 0x906292319031321093b860a821a0b38491844381a081) = box10542_13_gram14_run0 :=
  box10542_13_gram14_run0_eq

def box10542_13_gram14 : Tree 12 := .close 11 0x906292319031321093b860a821a0b38491844381a081
private theorem box10542_13_gram14_checked : box10542_13_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram14_run (by decide +kernel)

private def box10542_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram13_right.bind (run row10542Orientation.signs 24 0x10b9b098b0949062923190313240213040313240421093b843b860a8b3914391403142a0b18491844381a081a8418031))).map Grid.toRows)
private def box10542_13_gram15_run0 : Option (Grid 12) := box10542_13_gram15_run0Rows.map Grid.ofRows
private theorem box10542_13_gram15_run0_eq : (box10542_13_gram13_right.bind (run row10542Orientation.signs 24 0x10b9b098b0949062923190313240213040313240421093b843b860a8b3914391403142a0b18491844381a081a8418031)) = box10542_13_gram15_run0 := by decide +kernel

private theorem box10542_13_gram15_run : box10542_13_gram13_right.bind (run row10542Orientation.signs 24 0x10b9b098b0949062923190313240213040313240421093b843b860a8b3914391403142a0b18491844381a081a8418031) = box10542_13_gram15_run0 :=
  box10542_13_gram15_run0_eq

def box10542_13_gram15 : Tree 12 := .close 24 0x10b9b098b0949062923190313240213040313240421093b843b860a8b3914391403142a0b18491844381a081a8418031
private theorem box10542_13_gram15_checked : box10542_13_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box10542_13_gram15_run (by decide +kernel)

def box10542_13_gram13 : Tree 12 := .split 1 0xa041 1 8 (195071653941915) box10542_13_gram14 box10542_13_gram15
private theorem box10542_13_gram13_checked : box10542_13_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram13_run box10542_13_gram13_left_eq box10542_13_gram13_right_eq box10542_13_gram14_checked box10542_13_gram15_checked

def box10542_13_gram9 : Tree 12 := .split 4 0x4391b18491848031 1 10 (108254442716913) box10542_13_gram10 box10542_13_gram13
private theorem box10542_13_gram9_checked : box10542_13_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram9_run box10542_13_gram9_left_eq box10542_13_gram9_right_eq box10542_13_gram10_checked box10542_13_gram13_checked

def box10542_13_gram7 : Tree 12 := .split 1 0xa041 1 8 (181183322048258) box10542_13_gram8 box10542_13_gram9
private theorem box10542_13_gram7_checked : box10542_13_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram7_run box10542_13_gram7_left_eq box10542_13_gram7_right_eq box10542_13_gram8_checked box10542_13_gram9_checked

def box10542_13_gram3 : Tree 12 := .split 1 0xa1b4 1 10 (88168210800106) box10542_13_gram4 box10542_13_gram7
private theorem box10542_13_gram3_checked : box10542_13_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram3_run box10542_13_gram3_left_eq box10542_13_gram3_right_eq box10542_13_gram4_checked box10542_13_gram7_checked

def box10542_13_gram1 : Tree 12 := .split 8 0x814343104031431040314310b1a44031 1 8 (153406658260944) box10542_13_gram2 box10542_13_gram3
private theorem box10542_13_gram1_checked : box10542_13_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_13_gram1_run box10542_13_gram1_left_eq box10542_13_gram1_right_eq box10542_13_gram2_checked box10542_13_gram3_checked

private def box10542_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram0_right.bind (run row10542Orientation.signs 6 0x43104031431081a3a3914031))).map Grid.toRows)
private def box10542_13_gram16_run0 : Option (Grid 12) := box10542_13_gram16_run0Rows.map Grid.ofRows
private theorem box10542_13_gram16_run0_eq : (box10542_13_gram0_right.bind (run row10542Orientation.signs 6 0x43104031431081a3a3914031)) = box10542_13_gram16_run0 := by decide +kernel

private theorem box10542_13_gram16_run : box10542_13_gram0_right.bind (run row10542Orientation.signs 6 0x43104031431081a3a3914031) = box10542_13_gram16_run0 :=
  box10542_13_gram16_run0_eq

private def box10542_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram16_run0 0 0 1 8 (153819684248548) false).map Grid.toRows)
private def box10542_13_gram16_left : Option (Grid 12) := box10542_13_gram16_leftRows.map Grid.ofRows
private theorem box10542_13_gram16_left_eq : splitChild? row10542Orientation.signs box10542_13_gram16_run0 0 0 1 8 (153819684248548) false = box10542_13_gram16_left := by decide +kernel

private def box10542_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram16_run0 0 0 1 8 (153819684248548) true).map Grid.toRows)
private def box10542_13_gram16_right : Option (Grid 12) := box10542_13_gram16_rightRows.map Grid.ofRows
private theorem box10542_13_gram16_right_eq : splitChild? row10542Orientation.signs box10542_13_gram16_run0 0 0 1 8 (153819684248548) true = box10542_13_gram16_right := by decide +kernel

private def box10542_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram16_left.bind (run row10542Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10542_13_gram17_run0 : Option (Grid 12) := box10542_13_gram17_run0Rows.map Grid.ofRows
private theorem box10542_13_gram17_run0_eq : (box10542_13_gram16_left.bind (run row10542Orientation.signs 5 0x30414380804140314381)) = box10542_13_gram17_run0 := by decide +kernel

private theorem box10542_13_gram17_run : box10542_13_gram16_left.bind (run row10542Orientation.signs 5 0x30414380804140314381) = box10542_13_gram17_run0 :=
  box10542_13_gram17_run0_eq

def box10542_13_gram17 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10542_13_gram17_checked : box10542_13_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram17_run (by decide +kernel)

private theorem box10542_13_gram18_run : box10542_13_gram16_right.bind (run row10542Orientation.signs 0 0x0) = box10542_13_gram16_right :=
  run_from_zero row10542Orientation.signs 0 box10542_13_gram16_right

private def box10542_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram16_right 0 0 1 10 (168650330234646) false).map Grid.toRows)
private def box10542_13_gram18_left : Option (Grid 12) := box10542_13_gram18_leftRows.map Grid.ofRows
private theorem box10542_13_gram18_left_eq : splitChild? row10542Orientation.signs box10542_13_gram16_right 0 0 1 10 (168650330234646) false = box10542_13_gram18_left := by decide +kernel

private def box10542_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram16_right 0 0 1 10 (168650330234646) true).map Grid.toRows)
private def box10542_13_gram18_right : Option (Grid 12) := box10542_13_gram18_rightRows.map Grid.ofRows
private theorem box10542_13_gram18_right_eq : splitChild? row10542Orientation.signs box10542_13_gram16_right 0 0 1 10 (168650330234646) true = box10542_13_gram18_right := by decide +kernel

private theorem box10542_13_gram19_run : box10542_13_gram18_left.bind (run row10542Orientation.signs 0 0x0) = box10542_13_gram18_left :=
  run_from_zero row10542Orientation.signs 0 box10542_13_gram18_left

private def box10542_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram18_left 0 0 1 8 (181389835042060) false).map Grid.toRows)
private def box10542_13_gram19_left : Option (Grid 12) := box10542_13_gram19_leftRows.map Grid.ofRows
private theorem box10542_13_gram19_left_eq : splitChild? row10542Orientation.signs box10542_13_gram18_left 0 0 1 8 (181389835042060) false = box10542_13_gram19_left := by decide +kernel

private def box10542_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram18_left 0 0 1 8 (181389835042060) true).map Grid.toRows)
private def box10542_13_gram19_right : Option (Grid 12) := box10542_13_gram19_rightRows.map Grid.ofRows
private theorem box10542_13_gram19_right_eq : splitChild? row10542Orientation.signs box10542_13_gram18_left 0 0 1 8 (181389835042060) true = box10542_13_gram19_right := by decide +kernel

private def box10542_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram19_left.bind (run row10542Orientation.signs 16 0x4031431040314310403143104031431040314310439140319184a08343818031))).map Grid.toRows)
private def box10542_13_gram20_run0 : Option (Grid 12) := box10542_13_gram20_run0Rows.map Grid.ofRows
private theorem box10542_13_gram20_run0_eq : (box10542_13_gram19_left.bind (run row10542Orientation.signs 16 0x4031431040314310403143104031431040314310439140319184a08343818031)) = box10542_13_gram20_run0 := by decide +kernel

private theorem box10542_13_gram20_run : box10542_13_gram19_left.bind (run row10542Orientation.signs 16 0x4031431040314310403143104031431040314310439140319184a08343818031) = box10542_13_gram20_run0 :=
  box10542_13_gram20_run0_eq

private def box10542_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram20_run0 0 0 1 10 (148495502434183) false).map Grid.toRows)
private def box10542_13_gram20_left : Option (Grid 12) := box10542_13_gram20_leftRows.map Grid.ofRows
private theorem box10542_13_gram20_left_eq : splitChild? row10542Orientation.signs box10542_13_gram20_run0 0 0 1 10 (148495502434183) false = box10542_13_gram20_left := by decide +kernel

private def box10542_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram20_run0 0 0 1 10 (148495502434183) true).map Grid.toRows)
private def box10542_13_gram20_right : Option (Grid 12) := box10542_13_gram20_rightRows.map Grid.ofRows
private theorem box10542_13_gram20_right_eq : splitChild? row10542Orientation.signs box10542_13_gram20_run0 0 0 1 10 (148495502434183) true = box10542_13_gram20_right := by decide +kernel

private def box10542_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram20_left.bind (run row10542Orientation.signs 15 0x906292319031324043104210321060a8938442a3a391a081a94140314310))).map Grid.toRows)
private def box10542_13_gram21_run0 : Option (Grid 12) := box10542_13_gram21_run0Rows.map Grid.ofRows
private theorem box10542_13_gram21_run0_eq : (box10542_13_gram20_left.bind (run row10542Orientation.signs 15 0x906292319031324043104210321060a8938442a3a391a081a94140314310)) = box10542_13_gram21_run0 := by decide +kernel

private theorem box10542_13_gram21_run : box10542_13_gram20_left.bind (run row10542Orientation.signs 15 0x906292319031324043104210321060a8938442a3a391a081a94140314310) = box10542_13_gram21_run0 :=
  box10542_13_gram21_run0_eq

def box10542_13_gram21 : Tree 12 := .close 15 0x906292319031324043104210321060a8938442a3a391a081a94140314310
private theorem box10542_13_gram21_checked : box10542_13_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram21_run (by decide +kernel)

private def box10542_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram20_right.bind (run row10542Orientation.signs 10 0x9062923190313240421060a8938442a3a341a041))).map Grid.toRows)
private def box10542_13_gram22_run0 : Option (Grid 12) := box10542_13_gram22_run0Rows.map Grid.ofRows
private theorem box10542_13_gram22_run0_eq : (box10542_13_gram20_right.bind (run row10542Orientation.signs 10 0x9062923190313240421060a8938442a3a341a041)) = box10542_13_gram22_run0 := by decide +kernel

private theorem box10542_13_gram22_run : box10542_13_gram20_right.bind (run row10542Orientation.signs 10 0x9062923190313240421060a8938442a3a341a041) = box10542_13_gram22_run0 :=
  box10542_13_gram22_run0_eq

def box10542_13_gram22 : Tree 12 := .close 10 0x9062923190313240421060a8938442a3a341a041
private theorem box10542_13_gram22_checked : box10542_13_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box10542_13_gram22_run (by decide +kernel)

def box10542_13_gram20 : Tree 12 := .split 16 0x4031431040314310403143104031431040314310439140319184a08343818031 1 10 (148495502434183) box10542_13_gram21 box10542_13_gram22
private theorem box10542_13_gram20_checked : box10542_13_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box10542_13_gram20_run box10542_13_gram20_left_eq box10542_13_gram20_right_eq box10542_13_gram21_checked box10542_13_gram22_checked

private theorem box10542_13_gram23_run : box10542_13_gram19_right.bind (run row10542Orientation.signs 0 0x0) = box10542_13_gram19_right :=
  run_from_zero row10542Orientation.signs 0 box10542_13_gram19_right

private def box10542_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram19_right 0 0 1 10 (148495502434183) false).map Grid.toRows)
private def box10542_13_gram23_left : Option (Grid 12) := box10542_13_gram23_leftRows.map Grid.ofRows
private theorem box10542_13_gram23_left_eq : splitChild? row10542Orientation.signs box10542_13_gram19_right 0 0 1 10 (148495502434183) false = box10542_13_gram23_left := by decide +kernel

private def box10542_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram19_right 0 0 1 10 (148495502434183) true).map Grid.toRows)
private def box10542_13_gram23_right : Option (Grid 12) := box10542_13_gram23_rightRows.map Grid.ofRows
private theorem box10542_13_gram23_right_eq : splitChild? row10542Orientation.signs box10542_13_gram19_right 0 0 1 10 (148495502434183) true = box10542_13_gram23_right := by decide +kernel

private theorem box10542_13_gram24_run : box10542_13_gram23_left.bind (run row10542Orientation.signs 0 0x0) = box10542_13_gram23_left :=
  run_from_zero row10542Orientation.signs 0 box10542_13_gram23_left

private def box10542_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram23_left 0 0 1 8 (195174910438816) false).map Grid.toRows)
private def box10542_13_gram24_left : Option (Grid 12) := box10542_13_gram24_leftRows.map Grid.ofRows
private theorem box10542_13_gram24_left_eq : splitChild? row10542Orientation.signs box10542_13_gram23_left 0 0 1 8 (195174910438816) false = box10542_13_gram24_left := by decide +kernel

private def box10542_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram23_left 0 0 1 8 (195174910438816) true).map Grid.toRows)
private def box10542_13_gram24_right : Option (Grid 12) := box10542_13_gram24_rightRows.map Grid.ofRows
private theorem box10542_13_gram24_right_eq : splitChild? row10542Orientation.signs box10542_13_gram23_left 0 0 1 8 (195174910438816) true = box10542_13_gram24_right := by decide +kernel

private def box10542_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram24_left.bind (run row10542Orientation.signs 23 0x9062923190312130321021ba93b860a8a2b5b2a1b391a296b384ba41a9419231a680b18491844381a081a8418031))).map Grid.toRows)
private def box10542_13_gram25_run0 : Option (Grid 12) := box10542_13_gram25_run0Rows.map Grid.ofRows
private theorem box10542_13_gram25_run0_eq : (box10542_13_gram24_left.bind (run row10542Orientation.signs 23 0x9062923190312130321021ba93b860a8a2b5b2a1b391a296b384ba41a9419231a680b18491844381a081a8418031)) = box10542_13_gram25_run0 := by decide +kernel

private theorem box10542_13_gram25_run : box10542_13_gram24_left.bind (run row10542Orientation.signs 23 0x9062923190312130321021ba93b860a8a2b5b2a1b391a296b384ba41a9419231a680b18491844381a081a8418031) = box10542_13_gram25_run0 :=
  box10542_13_gram25_run0_eq

def box10542_13_gram25 : Tree 12 := .close 23 0x9062923190312130321021ba93b860a8a2b5b2a1b391a296b384ba41a9419231a680b18491844381a081a8418031
private theorem box10542_13_gram25_checked : box10542_13_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram25_run (by decide +kernel)

private def box10542_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram24_right.bind (run row10542Orientation.signs 30 0x85baba8585baba8585baba8585baa296ba85a68085ba60a8a083a391903193b8b384b3914391ba41a941923193b8b384b18491844381a081a8418031))).map Grid.toRows)
private def box10542_13_gram26_run0 : Option (Grid 12) := box10542_13_gram26_run0Rows.map Grid.ofRows
private theorem box10542_13_gram26_run0_eq : (box10542_13_gram24_right.bind (run row10542Orientation.signs 30 0x85baba8585baba8585baba8585baa296ba85a68085ba60a8a083a391903193b8b384b3914391ba41a941923193b8b384b18491844381a081a8418031)) = box10542_13_gram26_run0 := by decide +kernel

private theorem box10542_13_gram26_run : box10542_13_gram24_right.bind (run row10542Orientation.signs 30 0x85baba8585baba8585baba8585baa296ba85a68085ba60a8a083a391903193b8b384b3914391ba41a941923193b8b384b18491844381a081a8418031) = box10542_13_gram26_run0 :=
  box10542_13_gram26_run0_eq

private def box10542_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram26_run0 0 0 1 10 (138418088533951) false).map Grid.toRows)
private def box10542_13_gram26_left : Option (Grid 12) := box10542_13_gram26_leftRows.map Grid.ofRows
private theorem box10542_13_gram26_left_eq : splitChild? row10542Orientation.signs box10542_13_gram26_run0 0 0 1 10 (138418088533951) false = box10542_13_gram26_left := by decide +kernel

private def box10542_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram26_run0 0 0 1 10 (138418088533951) true).map Grid.toRows)
private def box10542_13_gram26_right : Option (Grid 12) := box10542_13_gram26_rightRows.map Grid.ofRows
private theorem box10542_13_gram26_right_eq : splitChild? row10542Orientation.signs box10542_13_gram26_run0 0 0 1 10 (138418088533951) true = box10542_13_gram26_right := by decide +kernel

private def box10542_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram26_left.bind (run row10542Orientation.signs 12 0x906292312130321021ba60a8a2b5b2a1a2b5a083b2a1a391))).map Grid.toRows)
private def box10542_13_gram27_run0 : Option (Grid 12) := box10542_13_gram27_run0Rows.map Grid.ofRows
private theorem box10542_13_gram27_run0_eq : (box10542_13_gram26_left.bind (run row10542Orientation.signs 12 0x906292312130321021ba60a8a2b5b2a1a2b5a083b2a1a391)) = box10542_13_gram27_run0 := by decide +kernel

private theorem box10542_13_gram27_run : box10542_13_gram26_left.bind (run row10542Orientation.signs 12 0x906292312130321021ba60a8a2b5b2a1a2b5a083b2a1a391) = box10542_13_gram27_run0 :=
  box10542_13_gram27_run0_eq

def box10542_13_gram27 : Tree 12 := .close 12 0x906292312130321021ba60a8a2b5b2a1a2b5a083b2a1a391
private theorem box10542_13_gram27_checked : box10542_13_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram27_run (by decide +kernel)

private def box10542_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram26_right.bind (run row10542Orientation.signs 20 0x906292312130321021baa2b5ba85b2a185ba60a8a2b5b2a1a2b5ba85b2a185baa296ba85ba41a941))).map Grid.toRows)
private def box10542_13_gram28_run0 : Option (Grid 12) := box10542_13_gram28_run0Rows.map Grid.ofRows
private theorem box10542_13_gram28_run0_eq : (box10542_13_gram26_right.bind (run row10542Orientation.signs 20 0x906292312130321021baa2b5ba85b2a185ba60a8a2b5b2a1a2b5ba85b2a185baa296ba85ba41a941)) = box10542_13_gram28_run0 := by decide +kernel

private theorem box10542_13_gram28_run : box10542_13_gram26_right.bind (run row10542Orientation.signs 20 0x906292312130321021baa2b5ba85b2a185ba60a8a2b5b2a1a2b5ba85b2a185baa296ba85ba41a941) = box10542_13_gram28_run0 :=
  box10542_13_gram28_run0_eq

def box10542_13_gram28 : Tree 12 := .close 20 0x906292312130321021baa2b5ba85b2a185ba60a8a2b5b2a1a2b5ba85b2a185baa296ba85ba41a941
private theorem box10542_13_gram28_checked : box10542_13_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box10542_13_gram28_run (by decide +kernel)

def box10542_13_gram26 : Tree 12 := .split 30 0x85baba8585baba8585baba8585baa296ba85a68085ba60a8a083a391903193b8b384b3914391ba41a941923193b8b384b18491844381a081a8418031 1 10 (138418088533951) box10542_13_gram27 box10542_13_gram28
private theorem box10542_13_gram26_checked : box10542_13_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram26_run box10542_13_gram26_left_eq box10542_13_gram26_right_eq box10542_13_gram27_checked box10542_13_gram28_checked

def box10542_13_gram24 : Tree 12 := .split 0 0x0 1 8 (195174910438816) box10542_13_gram25 box10542_13_gram26
private theorem box10542_13_gram24_checked : box10542_13_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box10542_13_gram24_run box10542_13_gram24_left_eq box10542_13_gram24_right_eq box10542_13_gram25_checked box10542_13_gram26_checked

private def box10542_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram23_right.bind (run row10542Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box10542_13_gram29_run0 : Option (Grid 12) := box10542_13_gram29_run0Rows.map Grid.ofRows
private theorem box10542_13_gram29_run0_eq : (box10542_13_gram23_right.bind (run row10542Orientation.signs 2 0x51a4a041)) = box10542_13_gram29_run0 := by decide +kernel

private theorem box10542_13_gram29_run : box10542_13_gram23_right.bind (run row10542Orientation.signs 2 0x51a4a041) = box10542_13_gram29_run0 :=
  box10542_13_gram29_run0_eq

private def box10542_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram29_run0 0 0 1 8 (195174910438816) false).map Grid.toRows)
private def box10542_13_gram29_left : Option (Grid 12) := box10542_13_gram29_leftRows.map Grid.ofRows
private theorem box10542_13_gram29_left_eq : splitChild? row10542Orientation.signs box10542_13_gram29_run0 0 0 1 8 (195174910438816) false = box10542_13_gram29_left := by decide +kernel

private def box10542_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram29_run0 0 0 1 8 (195174910438816) true).map Grid.toRows)
private def box10542_13_gram29_right : Option (Grid 12) := box10542_13_gram29_rightRows.map Grid.ofRows
private theorem box10542_13_gram29_right_eq : splitChild? row10542Orientation.signs box10542_13_gram29_run0 0 0 1 8 (195174910438816) true = box10542_13_gram29_right := by decide +kernel

private def box10542_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram29_left.bind (run row10542Orientation.signs 22 0x85baba8585baba8585baba85903185ba93b8b391ba419231a68093b860a8b384b1849184a0834381a8418031))).map Grid.toRows)
private def box10542_13_gram30_run0 : Option (Grid 12) := box10542_13_gram30_run0Rows.map Grid.ofRows
private theorem box10542_13_gram30_run0_eq : (box10542_13_gram29_left.bind (run row10542Orientation.signs 22 0x85baba8585baba8585baba85903185ba93b8b391ba419231a68093b860a8b384b1849184a0834381a8418031)) = box10542_13_gram30_run0 := by decide +kernel

private theorem box10542_13_gram30_run : box10542_13_gram29_left.bind (run row10542Orientation.signs 22 0x85baba8585baba8585baba85903185ba93b8b391ba419231a68093b860a8b384b1849184a0834381a8418031) = box10542_13_gram30_run0 :=
  box10542_13_gram30_run0_eq

private def box10542_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram30_run0 0 0 1 10 (158572916334414) false).map Grid.toRows)
private def box10542_13_gram30_left : Option (Grid 12) := box10542_13_gram30_leftRows.map Grid.ofRows
private theorem box10542_13_gram30_left_eq : splitChild? row10542Orientation.signs box10542_13_gram30_run0 0 0 1 10 (158572916334414) false = box10542_13_gram30_left := by decide +kernel

private def box10542_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram30_run0 0 0 1 10 (158572916334414) true).map Grid.toRows)
private def box10542_13_gram30_right : Option (Grid 12) := box10542_13_gram30_rightRows.map Grid.ofRows
private theorem box10542_13_gram30_right_eq : splitChild? row10542Orientation.signs box10542_13_gram30_run0 0 0 1 10 (158572916334414) true = box10542_13_gram30_right := by decide +kernel

private def box10542_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram30_left.bind (run row10542Orientation.signs 14 0x9062923132a0321060a8a2b5b2a1a296ba85a391a081ba41a941a841))).map Grid.toRows)
private def box10542_13_gram31_run0 : Option (Grid 12) := box10542_13_gram31_run0Rows.map Grid.ofRows
private theorem box10542_13_gram31_run0_eq : (box10542_13_gram30_left.bind (run row10542Orientation.signs 14 0x9062923132a0321060a8a2b5b2a1a296ba85a391a081ba41a941a841)) = box10542_13_gram31_run0 := by decide +kernel

private theorem box10542_13_gram31_run : box10542_13_gram30_left.bind (run row10542Orientation.signs 14 0x9062923132a0321060a8a2b5b2a1a296ba85a391a081ba41a941a841) = box10542_13_gram31_run0 :=
  box10542_13_gram31_run0_eq

def box10542_13_gram31 : Tree 12 := .close 14 0x9062923132a0321060a8a2b5b2a1a296ba85a391a081ba41a941a841
private theorem box10542_13_gram31_checked : box10542_13_gram31.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram31_run (by decide +kernel)

private def box10542_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram30_right.bind (run row10542Orientation.signs 10 0x9062923132a060a8a2b5b2a1a391a271ba41a841))).map Grid.toRows)
private def box10542_13_gram32_run0 : Option (Grid 12) := box10542_13_gram32_run0Rows.map Grid.ofRows
private theorem box10542_13_gram32_run0_eq : (box10542_13_gram30_right.bind (run row10542Orientation.signs 10 0x9062923132a060a8a2b5b2a1a391a271ba41a841)) = box10542_13_gram32_run0 := by decide +kernel

private theorem box10542_13_gram32_run : box10542_13_gram30_right.bind (run row10542Orientation.signs 10 0x9062923132a060a8a2b5b2a1a391a271ba41a841) = box10542_13_gram32_run0 :=
  box10542_13_gram32_run0_eq

def box10542_13_gram32 : Tree 12 := .close 10 0x9062923132a060a8a2b5b2a1a391a271ba41a841
private theorem box10542_13_gram32_checked : box10542_13_gram32.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box10542_13_gram32_run (by decide +kernel)

def box10542_13_gram30 : Tree 12 := .split 22 0x85baba8585baba8585baba85903185ba93b8b391ba419231a68093b860a8b384b1849184a0834381a8418031 1 10 (158572916334414) box10542_13_gram31 box10542_13_gram32
private theorem box10542_13_gram30_checked : box10542_13_gram30.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box10542_13_gram30_run box10542_13_gram30_left_eq box10542_13_gram30_right_eq box10542_13_gram31_checked box10542_13_gram32_checked

private def box10542_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram29_right.bind (run row10542Orientation.signs 31 0x51b995b850a895a385ba93b853a7ba85b384b08490314031a68085ba75ba93b853b843b8a8b5b384b7a1b791b391a3914391ba41a941b184918443818031))).map Grid.toRows)
private def box10542_13_gram33_run0 : Option (Grid 12) := box10542_13_gram33_run0Rows.map Grid.ofRows
private theorem box10542_13_gram33_run0_eq : (box10542_13_gram29_right.bind (run row10542Orientation.signs 31 0x51b995b850a895a385ba93b853a7ba85b384b08490314031a68085ba75ba93b853b843b8a8b5b384b7a1b791b391a3914391ba41a941b184918443818031)) = box10542_13_gram33_run0 := by decide +kernel

private theorem box10542_13_gram33_run : box10542_13_gram29_right.bind (run row10542Orientation.signs 31 0x51b995b850a895a385ba93b853a7ba85b384b08490314031a68085ba75ba93b853b843b8a8b5b384b7a1b791b391a3914391ba41a941b184918443818031) = box10542_13_gram33_run0 :=
  box10542_13_gram33_run0_eq

private def box10542_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram33_run0 0 0 1 10 (158572916334414) false).map Grid.toRows)
private def box10542_13_gram33_left : Option (Grid 12) := box10542_13_gram33_leftRows.map Grid.ofRows
private theorem box10542_13_gram33_left_eq : splitChild? row10542Orientation.signs box10542_13_gram33_run0 0 0 1 10 (158572916334414) false = box10542_13_gram33_left := by decide +kernel

private def box10542_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram33_run0 0 0 1 10 (158572916334414) true).map Grid.toRows)
private def box10542_13_gram33_right : Option (Grid 12) := box10542_13_gram33_rightRows.map Grid.ofRows
private theorem box10542_13_gram33_right_eq : splitChild? row10542Orientation.signs box10542_13_gram33_run0 0 0 1 10 (158572916334414) true = box10542_13_gram33_right := by decide +kernel

private def box10542_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram33_left.bind (run row10542Orientation.signs 7 0xba8585baba8585baba85ba41a841))).map Grid.toRows)
private def box10542_13_gram34_run0 : Option (Grid 12) := box10542_13_gram34_run0Rows.map Grid.ofRows
private theorem box10542_13_gram34_run0_eq : (box10542_13_gram33_left.bind (run row10542Orientation.signs 7 0xba8585baba8585baba85ba41a841)) = box10542_13_gram34_run0 := by decide +kernel

private theorem box10542_13_gram34_run : box10542_13_gram33_left.bind (run row10542Orientation.signs 7 0xba8585baba8585baba85ba41a841) = box10542_13_gram34_run0 :=
  box10542_13_gram34_run0_eq

private def box10542_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram34_run0 0 0 1 8 (202067448137194) false).map Grid.toRows)
private def box10542_13_gram34_left : Option (Grid 12) := box10542_13_gram34_leftRows.map Grid.ofRows
private theorem box10542_13_gram34_left_eq : splitChild? row10542Orientation.signs box10542_13_gram34_run0 0 0 1 8 (202067448137194) false = box10542_13_gram34_left := by decide +kernel

private def box10542_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_13_gram34_run0 0 0 1 8 (202067448137194) true).map Grid.toRows)
private def box10542_13_gram34_right : Option (Grid 12) := box10542_13_gram34_rightRows.map Grid.ofRows
private theorem box10542_13_gram34_right_eq : splitChild? row10542Orientation.signs box10542_13_gram34_run0 0 0 1 8 (202067448137194) true = box10542_13_gram34_right := by decide +kernel

private def box10542_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram34_left.bind (run row10542Orientation.signs 18 0x9052923190312130321050ba95a821a5ba41a941b03185ba51bab1849184b084a8418031))).map Grid.toRows)
private def box10542_13_gram35_run0 : Option (Grid 12) := box10542_13_gram35_run0Rows.map Grid.ofRows
private theorem box10542_13_gram35_run0_eq : (box10542_13_gram34_left.bind (run row10542Orientation.signs 18 0x9052923190312130321050ba95a821a5ba41a941b03185ba51bab1849184b084a8418031)) = box10542_13_gram35_run0 := by decide +kernel

private theorem box10542_13_gram35_run : box10542_13_gram34_left.bind (run row10542Orientation.signs 18 0x9052923190312130321050ba95a821a5ba41a941b03185ba51bab1849184b084a8418031) = box10542_13_gram35_run0 :=
  box10542_13_gram35_run0_eq

def box10542_13_gram35 : Tree 12 := .close 18 0x9052923190312130321050ba95a821a5ba41a941b03185ba51bab1849184b084a8418031
private theorem box10542_13_gram35_checked : box10542_13_gram35.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box10542_13_gram35_run (by decide +kernel)

private def box10542_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram34_right.bind (run row10542Orientation.signs 18 0xb210b2a521a5b031a29051baa083a0b1b391a391ba41a941903193b8b384b18491844381))).map Grid.toRows)
private def box10542_13_gram36_run0 : Option (Grid 12) := box10542_13_gram36_run0Rows.map Grid.ofRows
private theorem box10542_13_gram36_run0_eq : (box10542_13_gram34_right.bind (run row10542Orientation.signs 18 0xb210b2a521a5b031a29051baa083a0b1b391a391ba41a941903193b8b384b18491844381)) = box10542_13_gram36_run0 := by decide +kernel

private theorem box10542_13_gram36_run : box10542_13_gram34_right.bind (run row10542Orientation.signs 18 0xb210b2a521a5b031a29051baa083a0b1b391a391ba41a941903193b8b384b18491844381) = box10542_13_gram36_run0 :=
  box10542_13_gram36_run0_eq

def box10542_13_gram36 : Tree 12 := .close 18 0xb210b2a521a5b031a29051baa083a0b1b391a391ba41a941903193b8b384b18491844381
private theorem box10542_13_gram36_checked : box10542_13_gram36.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box10542_13_gram36_run (by decide +kernel)

def box10542_13_gram34 : Tree 12 := .split 7 0xba8585baba8585baba85ba41a841 1 8 (202067448137194) box10542_13_gram35 box10542_13_gram36
private theorem box10542_13_gram34_checked : box10542_13_gram34.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box10542_13_gram34_run box10542_13_gram34_left_eq box10542_13_gram34_right_eq box10542_13_gram35_checked box10542_13_gram36_checked

private def box10542_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram33_right.bind (run row10542Orientation.signs 31 0x42b0b2a042a0a28040b9b098a2b582b5b2a582a5ba85b09490626052b2a1a2719271a29085ba50ba60a8a697a8b5ba8597a372a371a3a391ba41a941a041))).map Grid.toRows)
private def box10542_13_gram37_run0 : Option (Grid 12) := box10542_13_gram37_run0Rows.map Grid.ofRows
private theorem box10542_13_gram37_run0_eq : (box10542_13_gram33_right.bind (run row10542Orientation.signs 31 0x42b0b2a042a0a28040b9b098a2b582b5b2a582a5ba85b09490626052b2a1a2719271a29085ba50ba60a8a697a8b5ba8597a372a371a3a391ba41a941a041)) = box10542_13_gram37_run0 := by decide +kernel

private theorem box10542_13_gram37_run : box10542_13_gram33_right.bind (run row10542Orientation.signs 31 0x42b0b2a042a0a28040b9b098a2b582b5b2a582a5ba85b09490626052b2a1a2719271a29085ba50ba60a8a697a8b5ba8597a372a371a3a391ba41a941a041) = box10542_13_gram37_run0 :=
  box10542_13_gram37_run0_eq

def box10542_13_gram37 : Tree 12 := .close 31 0x42b0b2a042a0a28040b9b098a2b582b5b2a582a5ba85b09490626052b2a1a2719271a29085ba50ba60a8a697a8b5ba8597a372a371a3a391ba41a941a041
private theorem box10542_13_gram37_checked : box10542_13_gram37.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box10542_13_gram37_run (by decide +kernel)

def box10542_13_gram33 : Tree 12 := .split 31 0x51b995b850a895a385ba93b853a7ba85b384b08490314031a68085ba75ba93b853b843b8a8b5b384b7a1b791b391a3914391ba41a941b184918443818031 1 10 (158572916334414) box10542_13_gram34 box10542_13_gram37
private theorem box10542_13_gram33_checked : box10542_13_gram33.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram33_run box10542_13_gram33_left_eq box10542_13_gram33_right_eq box10542_13_gram34_checked box10542_13_gram37_checked

def box10542_13_gram29 : Tree 12 := .split 2 0x51a4a041 1 8 (195174910438816) box10542_13_gram30 box10542_13_gram33
private theorem box10542_13_gram29_checked : box10542_13_gram29.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram29_run box10542_13_gram29_left_eq box10542_13_gram29_right_eq box10542_13_gram30_checked box10542_13_gram33_checked

def box10542_13_gram23 : Tree 12 := .split 0 0x0 1 10 (148495502434183) box10542_13_gram24 box10542_13_gram29
private theorem box10542_13_gram23_checked : box10542_13_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram23_run box10542_13_gram23_left_eq box10542_13_gram23_right_eq box10542_13_gram24_checked box10542_13_gram29_checked

def box10542_13_gram19 : Tree 12 := .split 0 0x0 1 8 (181389835042060) box10542_13_gram20 box10542_13_gram23
private theorem box10542_13_gram19_checked : box10542_13_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box10542_13_gram19_run box10542_13_gram19_left_eq box10542_13_gram19_right_eq box10542_13_gram20_checked box10542_13_gram23_checked

private def box10542_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_13_gram18_right.bind (run row10542Orientation.signs 1 0xa031))).map Grid.toRows)
private def box10542_13_gram38_run0 : Option (Grid 12) := box10542_13_gram38_run0Rows.map Grid.ofRows
private theorem box10542_13_gram38_run0_eq : (box10542_13_gram18_right.bind (run row10542Orientation.signs 1 0xa031)) = box10542_13_gram38_run0 := by decide +kernel

private theorem box10542_13_gram38_run : box10542_13_gram18_right.bind (run row10542Orientation.signs 1 0xa031) = box10542_13_gram38_run0 :=
  box10542_13_gram38_run0_eq

def box10542_13_gram38 : Tree 12 := .close 1 0xa031
private theorem box10542_13_gram38_checked : box10542_13_gram38.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box10542_13_gram38_run (by decide +kernel)

def box10542_13_gram18 : Tree 12 := .split 0 0x0 1 10 (168650330234646) box10542_13_gram19 box10542_13_gram38
private theorem box10542_13_gram18_checked : box10542_13_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram18_run box10542_13_gram18_left_eq box10542_13_gram18_right_eq box10542_13_gram19_checked box10542_13_gram38_checked

def box10542_13_gram16 : Tree 12 := .split 6 0x43104031431081a3a3914031 1 8 (153819684248548) box10542_13_gram17 box10542_13_gram18
private theorem box10542_13_gram16_checked : box10542_13_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_13_gram16_run box10542_13_gram16_left_eq box10542_13_gram16_right_eq box10542_13_gram17_checked box10542_13_gram18_checked

def box10542_13_gram0 : Tree 12 := .split 14 0x2130321021303210b091903121303210a9b4b194a083908343912130 1 10 (128340674633720) box10542_13_gram1 box10542_13_gram16
private theorem box10542_13_gram0_checked : box10542_13_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_13_start = true :=
  Tree.checkToFrom_split_eq box10542_13_gram0_run box10542_13_gram0_left_eq box10542_13_gram0_right_eq box10542_13_gram1_checked box10542_13_gram16_checked

def box10542_13 : CoherenceTree 12 := .box box10542_13_gram0

theorem box10542_13_checked : box10542_13.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10542_13_gram0)
    box10542_13_start_eq box10542_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
