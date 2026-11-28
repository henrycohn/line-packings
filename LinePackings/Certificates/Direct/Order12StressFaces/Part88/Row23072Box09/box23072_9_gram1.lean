module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box09.Bounds

/-! # Gram checks for row 23072 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram0_left.bind (run row23072Orientation.signs 8 0x50212130321021533210215321303210))).map Grid.toRows)
private def box23072_9_gram1_run0 : Option (Grid 12) := box23072_9_gram1_run0Rows.map Grid.ofRows
private theorem box23072_9_gram1_run0_eq : (box23072_9_gram0_left.bind (run row23072Orientation.signs 8 0x50212130321021533210215321303210)) = box23072_9_gram1_run0 := by decide +kernel

private theorem box23072_9_gram1_run : box23072_9_gram0_left.bind (run row23072Orientation.signs 8 0x50212130321021533210215321303210) = box23072_9_gram1_run0 :=
  box23072_9_gram1_run0_eq

private def box23072_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram1_run0 0 0 1 11 (69094882116933) false).map Grid.toRows)
private def box23072_9_gram1_left : Option (Grid 12) := box23072_9_gram1_leftRows.map Grid.ofRows
private theorem box23072_9_gram1_left_eq : splitChild? row23072Orientation.signs box23072_9_gram1_run0 0 0 1 11 (69094882116933) false = box23072_9_gram1_left := by decide +kernel

private def box23072_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram1_run0 0 0 1 11 (69094882116933) true).map Grid.toRows)
private def box23072_9_gram1_right : Option (Grid 12) := box23072_9_gram1_rightRows.map Grid.ofRows
private theorem box23072_9_gram1_right_eq : splitChild? row23072Orientation.signs box23072_9_gram1_run0 0 0 1 11 (69094882116933) true = box23072_9_gram1_right := by decide +kernel

private theorem box23072_9_gram2_run : box23072_9_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_9_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_9_gram1_left

private def box23072_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram1_left 0 0 0 5 (164496330723980) false).map Grid.toRows)
private def box23072_9_gram2_left : Option (Grid 12) := box23072_9_gram2_leftRows.map Grid.ofRows
private theorem box23072_9_gram2_left_eq : splitChild? row23072Orientation.signs box23072_9_gram1_left 0 0 0 5 (164496330723980) false = box23072_9_gram2_left := by decide +kernel

private def box23072_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram1_left 0 0 0 5 (164496330723980) true).map Grid.toRows)
private def box23072_9_gram2_right : Option (Grid 12) := box23072_9_gram2_rightRows.map Grid.ofRows
private theorem box23072_9_gram2_right_eq : splitChild? row23072Orientation.signs box23072_9_gram1_left 0 0 0 5 (164496330723980) true = box23072_9_gram2_right := by decide +kernel

private def box23072_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram2_left.bind (run row23072Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23072_9_gram3_run0 : Option (Grid 12) := box23072_9_gram3_run0Rows.map Grid.ofRows
private theorem box23072_9_gram3_run0_eq : (box23072_9_gram2_left.bind (run row23072Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150)) = box23072_9_gram3_run0 := by decide +kernel

private theorem box23072_9_gram3_run : box23072_9_gram2_left.bind (run row23072Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150) = box23072_9_gram3_run0 :=
  box23072_9_gram3_run0_eq

def box23072_9_gram3 : Tree 12 := .close 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150
private theorem box23072_9_gram3_checked : box23072_9_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram3_run (by decide +kernel)

private def box23072_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram2_right.bind (run row23072Orientation.signs 4 0x2153213032102153))).map Grid.toRows)
private def box23072_9_gram4_run0 : Option (Grid 12) := box23072_9_gram4_run0Rows.map Grid.ofRows
private theorem box23072_9_gram4_run0_eq : (box23072_9_gram2_right.bind (run row23072Orientation.signs 4 0x2153213032102153)) = box23072_9_gram4_run0 := by decide +kernel

private theorem box23072_9_gram4_run : box23072_9_gram2_right.bind (run row23072Orientation.signs 4 0x2153213032102153) = box23072_9_gram4_run0 :=
  box23072_9_gram4_run0_eq

private def box23072_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram4_run0 0 0 1 11 (46206144489423) false).map Grid.toRows)
private def box23072_9_gram4_left : Option (Grid 12) := box23072_9_gram4_leftRows.map Grid.ofRows
private theorem box23072_9_gram4_left_eq : splitChild? row23072Orientation.signs box23072_9_gram4_run0 0 0 1 11 (46206144489423) false = box23072_9_gram4_left := by decide +kernel

private def box23072_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram4_run0 0 0 1 11 (46206144489423) true).map Grid.toRows)
private def box23072_9_gram4_right : Option (Grid 12) := box23072_9_gram4_rightRows.map Grid.ofRows
private theorem box23072_9_gram4_right_eq : splitChild? row23072Orientation.signs box23072_9_gram4_run0 0 0 1 11 (46206144489423) true = box23072_9_gram4_right := by decide +kernel

private def box23072_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram4_left.bind (run row23072Orientation.signs 12 0xb1a4b460a1b8a8b7a1b5b052b781b751b251b05121303210))).map Grid.toRows)
private def box23072_9_gram5_run0 : Option (Grid 12) := box23072_9_gram5_run0Rows.map Grid.ofRows
private theorem box23072_9_gram5_run0_eq : (box23072_9_gram4_left.bind (run row23072Orientation.signs 12 0xb1a4b460a1b8a8b7a1b5b052b781b751b251b05121303210)) = box23072_9_gram5_run0 := by decide +kernel

private theorem box23072_9_gram5_run : box23072_9_gram4_left.bind (run row23072Orientation.signs 12 0xb1a4b460a1b8a8b7a1b5b052b781b751b251b05121303210) = box23072_9_gram5_run0 :=
  box23072_9_gram5_run0_eq

def box23072_9_gram5 : Tree 12 := .close 12 0xb1a4b460a1b8a8b7a1b5b052b781b751b251b05121303210
private theorem box23072_9_gram5_checked : box23072_9_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram5_run (by decide +kernel)

private def box23072_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram4_right.bind (run row23072Orientation.signs 5 0xb960b941b460b0516120))).map Grid.toRows)
private def box23072_9_gram6_run0 : Option (Grid 12) := box23072_9_gram6_run0Rows.map Grid.ofRows
private theorem box23072_9_gram6_run0_eq : (box23072_9_gram4_right.bind (run row23072Orientation.signs 5 0xb960b941b460b0516120)) = box23072_9_gram6_run0 := by decide +kernel

private theorem box23072_9_gram6_run : box23072_9_gram4_right.bind (run row23072Orientation.signs 5 0xb960b941b460b0516120) = box23072_9_gram6_run0 :=
  box23072_9_gram6_run0_eq

private def box23072_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram6_run0 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box23072_9_gram6_left : Option (Grid 12) := box23072_9_gram6_leftRows.map Grid.ofRows
private theorem box23072_9_gram6_left_eq : splitChild? row23072Orientation.signs box23072_9_gram6_run0 0 0 0 5 (185989286465910) false = box23072_9_gram6_left := by decide +kernel

private def box23072_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram6_run0 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box23072_9_gram6_right : Option (Grid 12) := box23072_9_gram6_rightRows.map Grid.ofRows
private theorem box23072_9_gram6_right_eq : splitChild? row23072Orientation.signs box23072_9_gram6_run0 0 0 0 5 (185989286465910) true = box23072_9_gram6_right := by decide +kernel

private def box23072_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram6_left.bind (run row23072Orientation.signs 17 0x54b1b4907120a8b7b781b7512130712032107153705370327385b051325021505310))).map Grid.toRows)
private def box23072_9_gram7_run0 : Option (Grid 12) := box23072_9_gram7_run0Rows.map Grid.ofRows
private theorem box23072_9_gram7_run0_eq : (box23072_9_gram6_left.bind (run row23072Orientation.signs 17 0x54b1b4907120a8b7b781b7512130712032107153705370327385b051325021505310)) = box23072_9_gram7_run0 := by decide +kernel

private theorem box23072_9_gram7_run : box23072_9_gram6_left.bind (run row23072Orientation.signs 17 0x54b1b4907120a8b7b781b7512130712032107153705370327385b051325021505310) = box23072_9_gram7_run0 :=
  box23072_9_gram7_run0_eq

private def box23072_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram7_run0 0 0 1 11 (57650513303178) false).map Grid.toRows)
private def box23072_9_gram7_left : Option (Grid 12) := box23072_9_gram7_leftRows.map Grid.ofRows
private theorem box23072_9_gram7_left_eq : splitChild? row23072Orientation.signs box23072_9_gram7_run0 0 0 1 11 (57650513303178) false = box23072_9_gram7_left := by decide +kernel

private def box23072_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram7_run0 0 0 1 11 (57650513303178) true).map Grid.toRows)
private def box23072_9_gram7_right : Option (Grid 12) := box23072_9_gram7_rightRows.map Grid.ofRows
private theorem box23072_9_gram7_right_eq : splitChild? row23072Orientation.signs box23072_9_gram7_run0 0 0 1 11 (57650513303178) true = box23072_9_gram7_right := by decide +kernel

private def box23072_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram7_left.bind (run row23072Orientation.signs 7 0xb1a4b490b960a1b8a8b7b781b051))).map Grid.toRows)
private def box23072_9_gram8_run0 : Option (Grid 12) := box23072_9_gram8_run0Rows.map Grid.ofRows
private theorem box23072_9_gram8_run0_eq : (box23072_9_gram7_left.bind (run row23072Orientation.signs 7 0xb1a4b490b960a1b8a8b7b781b051)) = box23072_9_gram8_run0 := by decide +kernel

private theorem box23072_9_gram8_run : box23072_9_gram7_left.bind (run row23072Orientation.signs 7 0xb1a4b490b960a1b8a8b7b781b051) = box23072_9_gram8_run0 :=
  box23072_9_gram8_run0_eq

def box23072_9_gram8 : Tree 12 := .close 7 0xb1a4b490b960a1b8a8b7b781b051
private theorem box23072_9_gram8_checked : box23072_9_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram8_run (by decide +kernel)

private def box23072_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram7_right.bind (run row23072Orientation.signs 32 0xa1b881a686b4a1b4b1a461a4a8b184b1b4a1846161b0b4906490b96084ba81baa1b8a1868475a164605286b174b154b17461405165b0a1b061b0b4906490b960b46054b1b0514051))).map Grid.toRows)
private def box23072_9_gram9_run0 : Option (Grid 12) := box23072_9_gram9_run0Rows.map Grid.ofRows
private theorem box23072_9_gram9_run0_eq : (box23072_9_gram7_right.bind (run row23072Orientation.signs 32 0xa1b881a686b4a1b4b1a461a4a8b184b1b4a1846161b0b4906490b96084ba81baa1b8a1868475a164605286b174b154b17461405165b0a1b061b0b4906490b960b46054b1b0514051)) = box23072_9_gram9_run0 := by decide +kernel

private def box23072_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram9_run0.bind (run row23072Orientation.signs 4 0xa1b881a686b4a1b4))).map Grid.toRows)
private def box23072_9_gram9_run32 : Option (Grid 12) := box23072_9_gram9_run32Rows.map Grid.ofRows
private theorem box23072_9_gram9_run32_eq : (box23072_9_gram9_run0.bind (run row23072Orientation.signs 4 0xa1b881a686b4a1b4)) = box23072_9_gram9_run32 := by decide +kernel

private theorem box23072_9_gram9_run : box23072_9_gram7_right.bind (run row23072Orientation.signs 36 0xa1b881a686b4a1b4b1a461a4a8b184b1b4a1846161b0b4906490b96084ba81baa1b8a1868475a164605286b174b154b17461405165b0a1b061b0b4906490b960b46054b1b0514051) = box23072_9_gram9_run32 :=
  run_from_eq row23072Orientation.signs 32 4 0xa1b881a686b4a1b4b1a461a4a8b184b1b4a1846161b0b4906490b96084ba81baa1b8a1868475a164605286b174b154b17461405165b0a1b061b0b4906490b960b46054b1b0514051 box23072_9_gram9_run0_eq (box23072_9_gram9_run32_eq)

def box23072_9_gram9 : Tree 12 := .close 36 0xa1b881a686b4a1b4b1a461a4a8b184b1b4a1846161b0b4906490b96084ba81baa1b8a1868475a164605286b174b154b17461405165b0a1b061b0b4906490b960b46054b1b0514051
private theorem box23072_9_gram9_checked : box23072_9_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram9_run (by decide +kernel)

def box23072_9_gram7 : Tree 12 := .split 17 0x54b1b4907120a8b7b781b7512130712032107153705370327385b051325021505310 1 11 (57650513303178) box23072_9_gram8 box23072_9_gram9
private theorem box23072_9_gram7_checked : box23072_9_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram7_run box23072_9_gram7_left_eq box23072_9_gram7_right_eq box23072_9_gram8_checked box23072_9_gram9_checked

private def box23072_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram6_right.bind (run row23072Orientation.signs 6 0xa1b42153b460b05121505310))).map Grid.toRows)
private def box23072_9_gram10_run0 : Option (Grid 12) := box23072_9_gram10_run0Rows.map Grid.ofRows
private theorem box23072_9_gram10_run0_eq : (box23072_9_gram6_right.bind (run row23072Orientation.signs 6 0xa1b42153b460b05121505310)) = box23072_9_gram10_run0 := by decide +kernel

private theorem box23072_9_gram10_run : box23072_9_gram6_right.bind (run row23072Orientation.signs 6 0xa1b42153b460b05121505310) = box23072_9_gram10_run0 :=
  box23072_9_gram10_run0_eq

private def box23072_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram10_run0 0 0 1 11 (57650513303178) false).map Grid.toRows)
private def box23072_9_gram10_left : Option (Grid 12) := box23072_9_gram10_leftRows.map Grid.ofRows
private theorem box23072_9_gram10_left_eq : splitChild? row23072Orientation.signs box23072_9_gram10_run0 0 0 1 11 (57650513303178) false = box23072_9_gram10_left := by decide +kernel

private def box23072_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram10_run0 0 0 1 11 (57650513303178) true).map Grid.toRows)
private def box23072_9_gram10_right : Option (Grid 12) := box23072_9_gram10_rightRows.map Grid.ofRows
private theorem box23072_9_gram10_right_eq : splitChild? row23072Orientation.signs box23072_9_gram10_run0 0 0 1 11 (57650513303178) true = box23072_9_gram10_right := by decide +kernel

private def box23072_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram10_left.bind (run row23072Orientation.signs 6 0x61a461b0a1b8a8b2b251b051))).map Grid.toRows)
private def box23072_9_gram11_run0 : Option (Grid 12) := box23072_9_gram11_run0Rows.map Grid.ofRows
private theorem box23072_9_gram11_run0_eq : (box23072_9_gram10_left.bind (run row23072Orientation.signs 6 0x61a461b0a1b8a8b2b251b051)) = box23072_9_gram11_run0 := by decide +kernel

private theorem box23072_9_gram11_run : box23072_9_gram10_left.bind (run row23072Orientation.signs 6 0x61a461b0a1b8a8b2b251b051) = box23072_9_gram11_run0 :=
  box23072_9_gram11_run0_eq

def box23072_9_gram11 : Tree 12 := .close 6 0x61a461b0a1b8a8b2b251b051
private theorem box23072_9_gram11_checked : box23072_9_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram11_run (by decide +kernel)

private def box23072_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram10_right.bind (run row23072Orientation.signs 8 0x81baa1b8a164a86161b0a164b05161b0))).map Grid.toRows)
private def box23072_9_gram12_run0 : Option (Grid 12) := box23072_9_gram12_run0Rows.map Grid.ofRows
private theorem box23072_9_gram12_run0_eq : (box23072_9_gram10_right.bind (run row23072Orientation.signs 8 0x81baa1b8a164a86161b0a164b05161b0)) = box23072_9_gram12_run0 := by decide +kernel

private theorem box23072_9_gram12_run : box23072_9_gram10_right.bind (run row23072Orientation.signs 8 0x81baa1b8a164a86161b0a164b05161b0) = box23072_9_gram12_run0 :=
  box23072_9_gram12_run0_eq

def box23072_9_gram12 : Tree 12 := .close 8 0x81baa1b8a164a86161b0a164b05161b0
private theorem box23072_9_gram12_checked : box23072_9_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram12_run (by decide +kernel)

def box23072_9_gram10 : Tree 12 := .split 6 0xa1b42153b460b05121505310 1 11 (57650513303178) box23072_9_gram11 box23072_9_gram12
private theorem box23072_9_gram10_checked : box23072_9_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram10_run box23072_9_gram10_left_eq box23072_9_gram10_right_eq box23072_9_gram11_checked box23072_9_gram12_checked

def box23072_9_gram6 : Tree 12 := .split 5 0xb960b941b460b0516120 0 5 (185989286465910) box23072_9_gram7 box23072_9_gram10
private theorem box23072_9_gram6_checked : box23072_9_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram6_run box23072_9_gram6_left_eq box23072_9_gram6_right_eq box23072_9_gram7_checked box23072_9_gram10_checked

def box23072_9_gram4 : Tree 12 := .split 4 0x2153213032102153 1 11 (46206144489423) box23072_9_gram5 box23072_9_gram6
private theorem box23072_9_gram4_checked : box23072_9_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram4_run box23072_9_gram4_left_eq box23072_9_gram4_right_eq box23072_9_gram5_checked box23072_9_gram6_checked

def box23072_9_gram2 : Tree 12 := .split 0 0x0 0 5 (164496330723980) box23072_9_gram3 box23072_9_gram4
private theorem box23072_9_gram2_checked : box23072_9_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram2_run box23072_9_gram2_left_eq box23072_9_gram2_right_eq box23072_9_gram3_checked box23072_9_gram4_checked

private theorem box23072_9_gram13_run : box23072_9_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_9_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_9_gram1_right

private def box23072_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram1_right 0 0 0 5 (164496330723980) false).map Grid.toRows)
private def box23072_9_gram13_left : Option (Grid 12) := box23072_9_gram13_leftRows.map Grid.ofRows
private theorem box23072_9_gram13_left_eq : splitChild? row23072Orientation.signs box23072_9_gram1_right 0 0 0 5 (164496330723980) false = box23072_9_gram13_left := by decide +kernel

private def box23072_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram1_right 0 0 0 5 (164496330723980) true).map Grid.toRows)
private def box23072_9_gram13_right : Option (Grid 12) := box23072_9_gram13_rightRows.map Grid.ofRows
private theorem box23072_9_gram13_right_eq : splitChild? row23072Orientation.signs box23072_9_gram1_right 0 0 0 5 (164496330723980) true = box23072_9_gram13_right := by decide +kernel

private def box23072_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram13_left.bind (run row23072Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23072_9_gram14_run0 : Option (Grid 12) := box23072_9_gram14_run0Rows.map Grid.ofRows
private theorem box23072_9_gram14_run0_eq : (box23072_9_gram13_left.bind (run row23072Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150)) = box23072_9_gram14_run0 := by decide +kernel

private theorem box23072_9_gram14_run : box23072_9_gram13_left.bind (run row23072Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150) = box23072_9_gram14_run0 :=
  box23072_9_gram14_run0_eq

def box23072_9_gram14 : Tree 12 := .close 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150
private theorem box23072_9_gram14_checked : box23072_9_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram14_run (by decide +kernel)

private theorem box23072_9_gram15_run : box23072_9_gram13_right.bind (run row23072Orientation.signs 0 0x0) = box23072_9_gram13_right :=
  run_from_zero row23072Orientation.signs 0 box23072_9_gram13_right

private def box23072_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram13_right 0 0 1 11 (91983619744443) false).map Grid.toRows)
private def box23072_9_gram15_left : Option (Grid 12) := box23072_9_gram15_leftRows.map Grid.ofRows
private theorem box23072_9_gram15_left_eq : splitChild? row23072Orientation.signs box23072_9_gram13_right 0 0 1 11 (91983619744443) false = box23072_9_gram15_left := by decide +kernel

private def box23072_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram13_right 0 0 1 11 (91983619744443) true).map Grid.toRows)
private def box23072_9_gram15_right : Option (Grid 12) := box23072_9_gram15_rightRows.map Grid.ofRows
private theorem box23072_9_gram15_right_eq : splitChild? row23072Orientation.signs box23072_9_gram13_right 0 0 1 11 (91983619744443) true = box23072_9_gram15_right := by decide +kernel

private def box23072_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram15_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_9_gram16_run0 : Option (Grid 12) := box23072_9_gram16_run0Rows.map Grid.ofRows
private theorem box23072_9_gram16_run0_eq : (box23072_9_gram15_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_9_gram16_run0 := by decide +kernel

private theorem box23072_9_gram16_run : box23072_9_gram15_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_9_gram16_run0 :=
  box23072_9_gram16_run0_eq

private def box23072_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram16_run0 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box23072_9_gram16_left : Option (Grid 12) := box23072_9_gram16_leftRows.map Grid.ofRows
private theorem box23072_9_gram16_left_eq : splitChild? row23072Orientation.signs box23072_9_gram16_run0 0 0 0 5 (185989286465910) false = box23072_9_gram16_left := by decide +kernel

private def box23072_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram16_run0 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box23072_9_gram16_right : Option (Grid 12) := box23072_9_gram16_rightRows.map Grid.ofRows
private theorem box23072_9_gram16_right_eq : splitChild? row23072Orientation.signs box23072_9_gram16_run0 0 0 0 5 (185989286465910) true = box23072_9_gram16_right := by decide +kernel

private def box23072_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram16_left.bind (run row23072Orientation.signs 15 0xa16461b0b4906490b96061b5605265b0b460a16061b5a064605265b0b051))).map Grid.toRows)
private def box23072_9_gram17_run0 : Option (Grid 12) := box23072_9_gram17_run0Rows.map Grid.ofRows
private theorem box23072_9_gram17_run0_eq : (box23072_9_gram16_left.bind (run row23072Orientation.signs 15 0xa16461b0b4906490b96061b5605265b0b460a16061b5a064605265b0b051)) = box23072_9_gram17_run0 := by decide +kernel

private theorem box23072_9_gram17_run : box23072_9_gram16_left.bind (run row23072Orientation.signs 15 0xa16461b0b4906490b96061b5605265b0b460a16061b5a064605265b0b051) = box23072_9_gram17_run0 :=
  box23072_9_gram17_run0_eq

private def box23072_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram17_run0 0 0 1 11 (80539250930688) false).map Grid.toRows)
private def box23072_9_gram17_left : Option (Grid 12) := box23072_9_gram17_leftRows.map Grid.ofRows
private theorem box23072_9_gram17_left_eq : splitChild? row23072Orientation.signs box23072_9_gram17_run0 0 0 1 11 (80539250930688) false = box23072_9_gram17_left := by decide +kernel

private def box23072_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram17_run0 0 0 1 11 (80539250930688) true).map Grid.toRows)
private def box23072_9_gram17_right : Option (Grid 12) := box23072_9_gram17_rightRows.map Grid.ofRows
private theorem box23072_9_gram17_right_eq : splitChild? row23072Orientation.signs box23072_9_gram17_run0 0 0 1 11 (80539250930688) true = box23072_9_gram17_right := by decide +kernel

private def box23072_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram17_left.bind (run row23072Orientation.signs 32 0x409664b565b490b460b465a4b094b064605254b140b1b4a1a541b4906490b9606510a1b8a186a164605286b154b1a861405165b061b0b49061b5a5b154b1b051))).map Grid.toRows)
private def box23072_9_gram18_run0 : Option (Grid 12) := box23072_9_gram18_run0Rows.map Grid.ofRows
private theorem box23072_9_gram18_run0_eq : (box23072_9_gram17_left.bind (run row23072Orientation.signs 32 0x409664b565b490b460b465a4b094b064605254b140b1b4a1a541b4906490b9606510a1b8a186a164605286b154b1a861405165b061b0b49061b5a5b154b1b051)) = box23072_9_gram18_run0 := by decide +kernel

private theorem box23072_9_gram18_run : box23072_9_gram17_left.bind (run row23072Orientation.signs 32 0x409664b565b490b460b465a4b094b064605254b140b1b4a1a541b4906490b9606510a1b8a186a164605286b154b1a861405165b061b0b49061b5a5b154b1b051) = box23072_9_gram18_run0 :=
  box23072_9_gram18_run0_eq

def box23072_9_gram18 : Tree 12 := .close 32 0x409664b565b490b460b465a4b094b064605254b140b1b4a1a541b4906490b9606510a1b8a186a164605286b154b1a861405165b061b0b49061b5a5b154b1b051
private theorem box23072_9_gram18_checked : box23072_9_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram18_run (by decide +kernel)

private def box23072_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram17_right.bind (run row23072Orientation.signs 13 0xba8181baa1b8a164a8b1a861649061b5605286b165b061b0b051))).map Grid.toRows)
private def box23072_9_gram19_run0 : Option (Grid 12) := box23072_9_gram19_run0Rows.map Grid.ofRows
private theorem box23072_9_gram19_run0_eq : (box23072_9_gram17_right.bind (run row23072Orientation.signs 13 0xba8181baa1b8a164a8b1a861649061b5605286b165b061b0b051)) = box23072_9_gram19_run0 := by decide +kernel

private theorem box23072_9_gram19_run : box23072_9_gram17_right.bind (run row23072Orientation.signs 13 0xba8181baa1b8a164a8b1a861649061b5605286b165b061b0b051) = box23072_9_gram19_run0 :=
  box23072_9_gram19_run0_eq

def box23072_9_gram19 : Tree 12 := .close 13 0xba8181baa1b8a164a8b1a861649061b5605286b165b061b0b051
private theorem box23072_9_gram19_checked : box23072_9_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram19_run (by decide +kernel)

def box23072_9_gram17 : Tree 12 := .split 15 0xa16461b0b4906490b96061b5605265b0b460a16061b5a064605265b0b051 1 11 (80539250930688) box23072_9_gram18 box23072_9_gram19
private theorem box23072_9_gram17_checked : box23072_9_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram17_run box23072_9_gram17_left_eq box23072_9_gram17_right_eq box23072_9_gram18_checked box23072_9_gram19_checked

private def box23072_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram16_right.bind (run row23072Orientation.signs 3 0xb9607385b051))).map Grid.toRows)
private def box23072_9_gram20_run0 : Option (Grid 12) := box23072_9_gram20_run0Rows.map Grid.ofRows
private theorem box23072_9_gram20_run0_eq : (box23072_9_gram16_right.bind (run row23072Orientation.signs 3 0xb9607385b051)) = box23072_9_gram20_run0 := by decide +kernel

private theorem box23072_9_gram20_run : box23072_9_gram16_right.bind (run row23072Orientation.signs 3 0xb9607385b051) = box23072_9_gram20_run0 :=
  box23072_9_gram20_run0_eq

private def box23072_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram20_run0 0 0 1 11 (80539250930688) false).map Grid.toRows)
private def box23072_9_gram20_left : Option (Grid 12) := box23072_9_gram20_leftRows.map Grid.ofRows
private theorem box23072_9_gram20_left_eq : splitChild? row23072Orientation.signs box23072_9_gram20_run0 0 0 1 11 (80539250930688) false = box23072_9_gram20_left := by decide +kernel

private def box23072_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram20_run0 0 0 1 11 (80539250930688) true).map Grid.toRows)
private def box23072_9_gram20_right : Option (Grid 12) := box23072_9_gram20_rightRows.map Grid.ofRows
private theorem box23072_9_gram20_right_eq : splitChild? row23072Orientation.signs box23072_9_gram20_run0 0 0 1 11 (80539250930688) true = box23072_9_gram20_right := by decide +kernel

private def box23072_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram20_left.bind (run row23072Orientation.signs 9 0xba81a1b8a8b1a861a16461b0a194b05191b0))).map Grid.toRows)
private def box23072_9_gram21_run0 : Option (Grid 12) := box23072_9_gram21_run0Rows.map Grid.ofRows
private theorem box23072_9_gram21_run0_eq : (box23072_9_gram20_left.bind (run row23072Orientation.signs 9 0xba81a1b8a8b1a861a16461b0a194b05191b0)) = box23072_9_gram21_run0 := by decide +kernel

private theorem box23072_9_gram21_run : box23072_9_gram20_left.bind (run row23072Orientation.signs 9 0xba81a1b8a8b1a861a16461b0a194b05191b0) = box23072_9_gram21_run0 :=
  box23072_9_gram21_run0_eq

def box23072_9_gram21 : Tree 12 := .close 9 0xba81a1b8a8b1a861a16461b0a194b05191b0
private theorem box23072_9_gram21_checked : box23072_9_gram21.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram21_run (by decide +kernel)

private def box23072_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram20_right.bind (run row23072Orientation.signs 6 0xa861a164a19491b061b0b051))).map Grid.toRows)
private def box23072_9_gram22_run0 : Option (Grid 12) := box23072_9_gram22_run0Rows.map Grid.ofRows
private theorem box23072_9_gram22_run0_eq : (box23072_9_gram20_right.bind (run row23072Orientation.signs 6 0xa861a164a19491b061b0b051)) = box23072_9_gram22_run0 := by decide +kernel

private theorem box23072_9_gram22_run : box23072_9_gram20_right.bind (run row23072Orientation.signs 6 0xa861a164a19491b061b0b051) = box23072_9_gram22_run0 :=
  box23072_9_gram22_run0_eq

private def box23072_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram22_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box23072_9_gram22_left : Option (Grid 12) := box23072_9_gram22_leftRows.map Grid.ofRows
private theorem box23072_9_gram22_left_eq : splitChild? row23072Orientation.signs box23072_9_gram22_run0 0 0 0 5 (196735764336875) false = box23072_9_gram22_left := by decide +kernel

private def box23072_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram22_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box23072_9_gram22_right : Option (Grid 12) := box23072_9_gram22_rightRows.map Grid.ofRows
private theorem box23072_9_gram22_right_eq : splitChild? row23072Orientation.signs box23072_9_gram22_run0 0 0 0 5 (196735764336875) true = box23072_9_gram22_right := by decide +kernel

private def box23072_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram22_left.bind (run row23072Orientation.signs 28 0xa872a8b1a281a271823181ba71baa1b8b7a8a287a164a8b1a86161b06490a1648253605286b165b061b0712070537032b051325021505310))).map Grid.toRows)
private def box23072_9_gram23_run0 : Option (Grid 12) := box23072_9_gram23_run0Rows.map Grid.ofRows
private theorem box23072_9_gram23_run0_eq : (box23072_9_gram22_left.bind (run row23072Orientation.signs 28 0xa872a8b1a281a271823181ba71baa1b8b7a8a287a164a8b1a86161b06490a1648253605286b165b061b0712070537032b051325021505310)) = box23072_9_gram23_run0 := by decide +kernel

private theorem box23072_9_gram23_run : box23072_9_gram22_left.bind (run row23072Orientation.signs 28 0xa872a8b1a281a271823181ba71baa1b8b7a8a287a164a8b1a86161b06490a1648253605286b165b061b0712070537032b051325021505310) = box23072_9_gram23_run0 :=
  box23072_9_gram23_run0_eq

def box23072_9_gram23 : Tree 12 := .close 28 0xa872a8b1a281a271823181ba71baa1b8b7a8a287a164a8b1a86161b06490a1648253605286b165b061b0712070537032b051325021505310
private theorem box23072_9_gram23_checked : box23072_9_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram23_run (by decide +kernel)

private def box23072_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram22_right.bind (run row23072Orientation.signs 26 0x54a354a14351a541a531a3b8a1b8a164a132a5b154b1a2b1a861a231a3b043b061b0b490b9603210a3b8b351b251b05121505310))).map Grid.toRows)
private def box23072_9_gram24_run0 : Option (Grid 12) := box23072_9_gram24_run0Rows.map Grid.ofRows
private theorem box23072_9_gram24_run0_eq : (box23072_9_gram22_right.bind (run row23072Orientation.signs 26 0x54a354a14351a541a531a3b8a1b8a164a132a5b154b1a2b1a861a231a3b043b061b0b490b9603210a3b8b351b251b05121505310)) = box23072_9_gram24_run0 := by decide +kernel

private theorem box23072_9_gram24_run : box23072_9_gram22_right.bind (run row23072Orientation.signs 26 0x54a354a14351a541a531a3b8a1b8a164a132a5b154b1a2b1a861a231a3b043b061b0b490b9603210a3b8b351b251b05121505310) = box23072_9_gram24_run0 :=
  box23072_9_gram24_run0_eq

def box23072_9_gram24 : Tree 12 := .close 26 0x54a354a14351a541a531a3b8a1b8a164a132a5b154b1a2b1a861a231a3b043b061b0b490b9603210a3b8b351b251b05121505310
private theorem box23072_9_gram24_checked : box23072_9_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram24_run (by decide +kernel)

def box23072_9_gram22 : Tree 12 := .split 6 0xa861a164a19491b061b0b051 0 5 (196735764336875) box23072_9_gram23 box23072_9_gram24
private theorem box23072_9_gram22_checked : box23072_9_gram22.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram22_run box23072_9_gram22_left_eq box23072_9_gram22_right_eq box23072_9_gram23_checked box23072_9_gram24_checked

def box23072_9_gram20 : Tree 12 := .split 3 0xb9607385b051 1 11 (80539250930688) box23072_9_gram21 box23072_9_gram22
private theorem box23072_9_gram20_checked : box23072_9_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram20_run box23072_9_gram20_left_eq box23072_9_gram20_right_eq box23072_9_gram21_checked box23072_9_gram22_checked

def box23072_9_gram16 : Tree 12 := .split 1 0x61b5 0 5 (185989286465910) box23072_9_gram17 box23072_9_gram20
private theorem box23072_9_gram16_checked : box23072_9_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram16_run box23072_9_gram16_left_eq box23072_9_gram16_right_eq box23072_9_gram17_checked box23072_9_gram20_checked

private theorem box23072_9_gram25_run : box23072_9_gram15_right.bind (run row23072Orientation.signs 0 0x0) = box23072_9_gram15_right :=
  run_from_zero row23072Orientation.signs 0 box23072_9_gram15_right

private def box23072_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram15_right 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box23072_9_gram25_left : Option (Grid 12) := box23072_9_gram25_leftRows.map Grid.ofRows
private theorem box23072_9_gram25_left_eq : splitChild? row23072Orientation.signs box23072_9_gram15_right 0 0 0 5 (185989286465910) false = box23072_9_gram25_left := by decide +kernel

private def box23072_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram15_right 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box23072_9_gram25_right : Option (Grid 12) := box23072_9_gram25_rightRows.map Grid.ofRows
private theorem box23072_9_gram25_right_eq : splitChild? row23072Orientation.signs box23072_9_gram15_right 0 0 0 5 (185989286465910) true = box23072_9_gram25_right := by decide +kernel

private def box23072_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram25_left.bind (run row23072Orientation.signs 25 0x7120a16464902130321061b560524061649021306510321061b5715370536052703265b061b0213032107385b05121505310))).map Grid.toRows)
private def box23072_9_gram26_run0 : Option (Grid 12) := box23072_9_gram26_run0Rows.map Grid.ofRows
private theorem box23072_9_gram26_run0_eq : (box23072_9_gram25_left.bind (run row23072Orientation.signs 25 0x7120a16464902130321061b560524061649021306510321061b5715370536052703265b061b0213032107385b05121505310)) = box23072_9_gram26_run0 := by decide +kernel

private theorem box23072_9_gram26_run : box23072_9_gram25_left.bind (run row23072Orientation.signs 25 0x7120a16464902130321061b560524061649021306510321061b5715370536052703265b061b0213032107385b05121505310) = box23072_9_gram26_run0 :=
  box23072_9_gram26_run0_eq

private def box23072_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram26_run0 0 0 1 11 (103427988558198) false).map Grid.toRows)
private def box23072_9_gram26_left : Option (Grid 12) := box23072_9_gram26_leftRows.map Grid.ofRows
private theorem box23072_9_gram26_left_eq : splitChild? row23072Orientation.signs box23072_9_gram26_run0 0 0 1 11 (103427988558198) false = box23072_9_gram26_left := by decide +kernel

private def box23072_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram26_run0 0 0 1 11 (103427988558198) true).map Grid.toRows)
private def box23072_9_gram26_right : Option (Grid 12) := box23072_9_gram26_rightRows.map Grid.ofRows
private theorem box23072_9_gram26_right_eq : splitChild? row23072Orientation.signs box23072_9_gram26_run0 0 0 1 11 (103427988558198) true = box23072_9_gram26_right := by decide +kernel

private def box23072_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram26_left.bind (run row23072Orientation.signs 8 0xa875a8b1a5b185b181baa1b8a86186b1))).map Grid.toRows)
private def box23072_9_gram27_run0 : Option (Grid 12) := box23072_9_gram27_run0Rows.map Grid.ofRows
private theorem box23072_9_gram27_run0_eq : (box23072_9_gram26_left.bind (run row23072Orientation.signs 8 0xa875a8b1a5b185b181baa1b8a86186b1)) = box23072_9_gram27_run0 := by decide +kernel

private theorem box23072_9_gram27_run : box23072_9_gram26_left.bind (run row23072Orientation.signs 8 0xa875a8b1a5b185b181baa1b8a86186b1) = box23072_9_gram27_run0 :=
  box23072_9_gram27_run0_eq

def box23072_9_gram27 : Tree 12 := .close 8 0xa875a8b1a5b185b181baa1b8a86186b1
private theorem box23072_9_gram27_checked : box23072_9_gram27.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram27_run (by decide +kernel)

private def box23072_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram26_right.bind (run row23072Orientation.signs 18 0xa875a8b1a5b1a1b8a187a164a8b1a871a86161b071ba61b586b1b7818671b761b05161b0))).map Grid.toRows)
private def box23072_9_gram28_run0 : Option (Grid 12) := box23072_9_gram28_run0Rows.map Grid.ofRows
private theorem box23072_9_gram28_run0_eq : (box23072_9_gram26_right.bind (run row23072Orientation.signs 18 0xa875a8b1a5b1a1b8a187a164a8b1a871a86161b071ba61b586b1b7818671b761b05161b0)) = box23072_9_gram28_run0 := by decide +kernel

private theorem box23072_9_gram28_run : box23072_9_gram26_right.bind (run row23072Orientation.signs 18 0xa875a8b1a5b1a1b8a187a164a8b1a871a86161b071ba61b586b1b7818671b761b05161b0) = box23072_9_gram28_run0 :=
  box23072_9_gram28_run0_eq

def box23072_9_gram28 : Tree 12 := .close 18 0xa875a8b1a5b1a1b8a187a164a8b1a871a86161b071ba61b586b1b7818671b761b05161b0
private theorem box23072_9_gram28_checked : box23072_9_gram28.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram28_run (by decide +kernel)

def box23072_9_gram26 : Tree 12 := .split 25 0x7120a16464902130321061b560524061649021306510321061b5715370536052703265b061b0213032107385b05121505310 1 11 (103427988558198) box23072_9_gram27 box23072_9_gram28
private theorem box23072_9_gram26_checked : box23072_9_gram26.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram26_run box23072_9_gram26_left_eq box23072_9_gram26_right_eq box23072_9_gram27_checked box23072_9_gram28_checked

private def box23072_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram25_right.bind (run row23072Orientation.signs 5 0x651061b061b57385b051))).map Grid.toRows)
private def box23072_9_gram29_run0 : Option (Grid 12) := box23072_9_gram29_run0Rows.map Grid.ofRows
private theorem box23072_9_gram29_run0_eq : (box23072_9_gram25_right.bind (run row23072Orientation.signs 5 0x651061b061b57385b051)) = box23072_9_gram29_run0 := by decide +kernel

private theorem box23072_9_gram29_run : box23072_9_gram25_right.bind (run row23072Orientation.signs 5 0x651061b061b57385b051) = box23072_9_gram29_run0 :=
  box23072_9_gram29_run0_eq

private def box23072_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram29_run0 0 0 1 11 (103427988558198) false).map Grid.toRows)
private def box23072_9_gram29_left : Option (Grid 12) := box23072_9_gram29_leftRows.map Grid.ofRows
private theorem box23072_9_gram29_left_eq : splitChild? row23072Orientation.signs box23072_9_gram29_run0 0 0 1 11 (103427988558198) false = box23072_9_gram29_left := by decide +kernel

private def box23072_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram29_run0 0 0 1 11 (103427988558198) true).map Grid.toRows)
private def box23072_9_gram29_right : Option (Grid 12) := box23072_9_gram29_rightRows.map Grid.ofRows
private theorem box23072_9_gram29_right_eq : splitChild? row23072Orientation.signs box23072_9_gram29_run0 0 0 1 11 (103427988558198) true = box23072_9_gram29_right := by decide +kernel

private def box23072_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram29_left.bind (run row23072Orientation.signs 13 0xa164a86161b56510a16486b154b161b0b490b960a16061b5b051))).map Grid.toRows)
private def box23072_9_gram30_run0 : Option (Grid 12) := box23072_9_gram30_run0Rows.map Grid.ofRows
private theorem box23072_9_gram30_run0_eq : (box23072_9_gram29_left.bind (run row23072Orientation.signs 13 0xa164a86161b56510a16486b154b161b0b490b960a16061b5b051)) = box23072_9_gram30_run0 := by decide +kernel

private theorem box23072_9_gram30_run : box23072_9_gram29_left.bind (run row23072Orientation.signs 13 0xa164a86161b56510a16486b154b161b0b490b960a16061b5b051) = box23072_9_gram30_run0 :=
  box23072_9_gram30_run0_eq

private def box23072_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram30_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box23072_9_gram30_left : Option (Grid 12) := box23072_9_gram30_leftRows.map Grid.ofRows
private theorem box23072_9_gram30_left_eq : splitChild? row23072Orientation.signs box23072_9_gram30_run0 0 0 0 5 (196735764336875) false = box23072_9_gram30_left := by decide +kernel

private def box23072_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram30_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box23072_9_gram30_right : Option (Grid 12) := box23072_9_gram30_rightRows.map Grid.ofRows
private theorem box23072_9_gram30_right_eq : splitChild? row23072Orientation.signs box23072_9_gram30_run0 0 0 0 5 (196735764336875) true = box23072_9_gram30_right := by decide +kernel

private def box23072_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram30_left.bind (run row23072Orientation.signs 19 0xa875a8b1a5b185b181baa1b8a587a164a8b1a8616490605286b161b061b565b2b251b0512150))).map Grid.toRows)
private def box23072_9_gram31_run0 : Option (Grid 12) := box23072_9_gram31_run0Rows.map Grid.ofRows
private theorem box23072_9_gram31_run0_eq : (box23072_9_gram30_left.bind (run row23072Orientation.signs 19 0xa875a8b1a5b185b181baa1b8a587a164a8b1a8616490605286b161b061b565b2b251b0512150)) = box23072_9_gram31_run0 := by decide +kernel

private theorem box23072_9_gram31_run : box23072_9_gram30_left.bind (run row23072Orientation.signs 19 0xa875a8b1a5b185b181baa1b8a587a164a8b1a8616490605286b161b061b565b2b251b0512150) = box23072_9_gram31_run0 :=
  box23072_9_gram31_run0_eq

def box23072_9_gram31 : Tree 12 := .close 19 0xa875a8b1a5b185b181baa1b8a587a164a8b1a8616490605286b161b061b565b2b251b0512150
private theorem box23072_9_gram31_checked : box23072_9_gram31.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram31_run (by decide +kernel)

private def box23072_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram30_right.bind (run row23072Orientation.signs 32 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b154b1b4a14351a341b49064903210a1b843a6a164a85354b140b1b4a1a3514351b4906490a164a15321536352a132a5b1a35140516490a5b3a253a132a5b154b1a2b140b15481321084baa3b8a164a5b384932153a132a8614351a231a3b043b061b0b490b960b4603210a3b8738598b3a2b1a0b1b351b251b051215065105310))).map Grid.toRows)
private def box23072_9_gram32_run0 : Option (Grid 12) := box23072_9_gram32_run0Rows.map Grid.ofRows
private theorem box23072_9_gram32_run0_eq : (box23072_9_gram30_right.bind (run row23072Orientation.signs 32 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b154b1b4a14351a341b49064903210a1b843a6a164a85354b140b1b4a1a3514351b4906490a164a15321536352a132a5b1a35140516490a5b3a253a132a5b154b1a2b140b15481321084baa3b8a164a5b384932153a132a8614351a231a3b043b061b0b490b960b4603210a3b8738598b3a2b1a0b1b351b251b051215065105310)) = box23072_9_gram32_run0 := by decide +kernel

private def box23072_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram32_run0.bind (run row23072Orientation.signs 32 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b154b1b4a14351a341b49064903210a1b843a6a164a85354b140b1b4a1a3514351b4906490a164a15321536352a132a5b1a35140516490a5b3a253a132a5b154b1))).map Grid.toRows)
private def box23072_9_gram32_run32 : Option (Grid 12) := box23072_9_gram32_run32Rows.map Grid.ofRows
private theorem box23072_9_gram32_run32_eq : (box23072_9_gram32_run0.bind (run row23072Orientation.signs 32 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b154b1b4a14351a341b49064903210a1b843a6a164a85354b140b1b4a1a3514351b4906490a164a15321536352a132a5b1a35140516490a5b3a253a132a5b154b1)) = box23072_9_gram32_run32 := by decide +kernel

private def box23072_9_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram32_run32.bind (run row23072Orientation.signs 17 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b1))).map Grid.toRows)
private def box23072_9_gram32_run64 : Option (Grid 12) := box23072_9_gram32_run64Rows.map Grid.ofRows
private theorem box23072_9_gram32_run64_eq : (box23072_9_gram32_run32.bind (run row23072Orientation.signs 17 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b1)) = box23072_9_gram32_run64 := by decide +kernel

private theorem box23072_9_gram32_run : box23072_9_gram30_right.bind (run row23072Orientation.signs 81 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b154b1b4a14351a341b49064903210a1b843a6a164a85354b140b1b4a1a3514351b4906490a164a15321536352a132a5b1a35140516490a5b3a253a132a5b154b1a2b140b15481321084baa3b8a164a5b384932153a132a8614351a231a3b043b061b0b490b960b4603210a3b8738598b3a2b1a0b1b351b251b051215065105310) = box23072_9_gram32_run64 :=
  run_from_eq row23072Orientation.signs 32 49 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b154b1b4a14351a341b49064903210a1b843a6a164a85354b140b1b4a1a3514351b4906490a164a15321536352a132a5b1a35140516490a5b3a253a132a5b154b1a2b140b15481321084baa3b8a164a5b384932153a132a8614351a231a3b043b061b0b490b960b4603210a3b8738598b3a2b1a0b1b351b251b051215065105310 box23072_9_gram32_run0_eq (run_from_eq row23072Orientation.signs 32 17 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b154b1b4a14351a341b49064903210a1b843a6a164a85354b140b1b4a1a3514351b4906490a164a15321536352a132a5b1a35140516490a5b3a253a132a5b154b1 box23072_9_gram32_run32_eq (box23072_9_gram32_run64_eq))

def box23072_9_gram32 : Tree 12 := .close 81 0xa872a8b1a271a2318231712081ba82a7a1b471a4a164a2737453a2537032a8b1a5b154b1b4a14351a341b49064903210a1b843a6a164a85354b140b1b4a1a3514351b4906490a164a15321536352a132a5b1a35140516490a5b3a253a132a5b154b1a2b140b15481321084baa3b8a164a5b384932153a132a8614351a231a3b043b061b0b490b960b4603210a3b8738598b3a2b1a0b1b351b251b051215065105310
private theorem box23072_9_gram32_checked : box23072_9_gram32.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram32_run (by decide +kernel)

def box23072_9_gram30 : Tree 12 := .split 13 0xa164a86161b56510a16486b154b161b0b490b960a16061b5b051 0 5 (196735764336875) box23072_9_gram31 box23072_9_gram32
private theorem box23072_9_gram30_checked : box23072_9_gram30.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram30_run box23072_9_gram30_left_eq box23072_9_gram30_right_eq box23072_9_gram31_checked box23072_9_gram32_checked

private def box23072_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram29_right.bind (run row23072Orientation.signs 9 0xa86161b5a164651061b561b06510b05161b0))).map Grid.toRows)
private def box23072_9_gram33_run0 : Option (Grid 12) := box23072_9_gram33_run0Rows.map Grid.ofRows
private theorem box23072_9_gram33_run0_eq : (box23072_9_gram29_right.bind (run row23072Orientation.signs 9 0xa86161b5a164651061b561b06510b05161b0)) = box23072_9_gram33_run0 := by decide +kernel

private theorem box23072_9_gram33_run : box23072_9_gram29_right.bind (run row23072Orientation.signs 9 0xa86161b5a164651061b561b06510b05161b0) = box23072_9_gram33_run0 :=
  box23072_9_gram33_run0_eq

private def box23072_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram33_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box23072_9_gram33_left : Option (Grid 12) := box23072_9_gram33_leftRows.map Grid.ofRows
private theorem box23072_9_gram33_left_eq : splitChild? row23072Orientation.signs box23072_9_gram33_run0 0 0 0 5 (196735764336875) false = box23072_9_gram33_left := by decide +kernel

private def box23072_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram33_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box23072_9_gram33_right : Option (Grid 12) := box23072_9_gram33_rightRows.map Grid.ofRows
private theorem box23072_9_gram33_right_eq : splitChild? row23072Orientation.signs box23072_9_gram33_run0 0 0 0 5 (196735764336875) true = box23072_9_gram33_right := by decide +kernel

private def box23072_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram33_left.bind (run row23072Orientation.signs 32 0xb0a4a072a271b451405154ba71bab7a8a587a287a187a1647164a253a8b1a5b1a871a861b490649074ba71baa187a1648253713286b154b1b78186714061a3b061b0b4906490b960b460b72071203210a3b87385705360527032a0b1b351b051325021505310))).map Grid.toRows)
private def box23072_9_gram34_run0 : Option (Grid 12) := box23072_9_gram34_run0Rows.map Grid.ofRows
private theorem box23072_9_gram34_run0_eq : (box23072_9_gram33_left.bind (run row23072Orientation.signs 32 0xb0a4a072a271b451405154ba71bab7a8a587a287a187a1647164a253a8b1a5b1a871a861b490649074ba71baa187a1648253713286b154b1b78186714061a3b061b0b4906490b960b460b72071203210a3b87385705360527032a0b1b351b051325021505310)) = box23072_9_gram34_run0 := by decide +kernel

private def box23072_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram34_run0.bind (run row23072Orientation.signs 19 0xb0a4a072a271b451405154ba71bab7a8a587a287a187a1647164a253a8b1a5b1a871a861b490))).map Grid.toRows)
private def box23072_9_gram34_run32 : Option (Grid 12) := box23072_9_gram34_run32Rows.map Grid.ofRows
private theorem box23072_9_gram34_run32_eq : (box23072_9_gram34_run0.bind (run row23072Orientation.signs 19 0xb0a4a072a271b451405154ba71bab7a8a587a287a187a1647164a253a8b1a5b1a871a861b490)) = box23072_9_gram34_run32 := by decide +kernel

private theorem box23072_9_gram34_run : box23072_9_gram33_left.bind (run row23072Orientation.signs 51 0xb0a4a072a271b451405154ba71bab7a8a587a287a187a1647164a253a8b1a5b1a871a861b490649074ba71baa187a1648253713286b154b1b78186714061a3b061b0b4906490b960b460b72071203210a3b87385705360527032a0b1b351b051325021505310) = box23072_9_gram34_run32 :=
  run_from_eq row23072Orientation.signs 32 19 0xb0a4a072a271b451405154ba71bab7a8a587a287a187a1647164a253a8b1a5b1a871a861b490649074ba71baa187a1648253713286b154b1b78186714061a3b061b0b4906490b960b460b72071203210a3b87385705360527032a0b1b351b051325021505310 box23072_9_gram34_run0_eq (box23072_9_gram34_run32_eq)

def box23072_9_gram34 : Tree 12 := .close 51 0xb0a4a072a271b451405154ba71bab7a8a587a287a187a1647164a253a8b1a5b1a871a861b490649074ba71baa187a1648253713286b154b1b78186714061a3b061b0b4906490b960b460b72071203210a3b87385705360527032a0b1b351b051325021505310
private theorem box23072_9_gram34_checked : box23072_9_gram34.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram34_run (by decide +kernel)

private def box23072_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram33_right.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074baa18771a4a164a153a5b140b1b7817461a3517120321074baa1877164215376a2a5b1b7817461a261b4906490b4607120321074baa164a253215376a2a1327032a5b140b1b781a261b4906490b46071203210a5b371532153a132703240b1a231a3b061b0b490b960b4603210a3b873852153a0b1a261b351b051325021505310))).map Grid.toRows)
private def box23072_9_gram35_run0 : Option (Grid 12) := box23072_9_gram35_run0Rows.map Grid.ofRows
private theorem box23072_9_gram35_run0_eq : (box23072_9_gram33_right.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074baa18771a4a164a153a5b140b1b7817461a3517120321074baa1877164215376a2a5b1b7817461a261b4906490b4607120321074baa164a253215376a2a1327032a5b140b1b781a261b4906490b46071203210a5b371532153a132703240b1a231a3b061b0b490b960b4603210a3b873852153a0b1a261b351b051325021505310)) = box23072_9_gram35_run0 := by decide +kernel

private def box23072_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram35_run0.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074baa18771a4a164a153a5b140b1b7817461a3517120321074baa1877164215376a2a5b1b7817461a261b4906490b4607120321074baa164a253215376a2a1327032))).map Grid.toRows)
private def box23072_9_gram35_run32 : Option (Grid 12) := box23072_9_gram35_run32Rows.map Grid.ofRows
private theorem box23072_9_gram35_run32_eq : (box23072_9_gram35_run0.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074baa18771a4a164a153a5b140b1b7817461a3517120321074baa1877164215376a2a5b1b7817461a261b4906490b4607120321074baa164a253215376a2a1327032)) = box23072_9_gram35_run32 := by decide +kernel

private def box23072_9_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram35_run32.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074ba))).map Grid.toRows)
private def box23072_9_gram35_run64 : Option (Grid 12) := box23072_9_gram35_run64Rows.map Grid.ofRows
private theorem box23072_9_gram35_run64_eq : (box23072_9_gram35_run32.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074ba)) = box23072_9_gram35_run64 := by decide +kernel

private def box23072_9_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram35_run64.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132))).map Grid.toRows)
private def box23072_9_gram35_run96 : Option (Grid 12) := box23072_9_gram35_run96Rows.map Grid.ofRows
private theorem box23072_9_gram35_run96_eq : (box23072_9_gram35_run64.bind (run row23072Orientation.signs 32 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132)) = box23072_9_gram35_run96 := by decide +kernel

private def box23072_9_gram35_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram35_run96.bind (run row23072Orientation.signs 18 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a3517621))).map Grid.toRows)
private def box23072_9_gram35_run128 : Option (Grid 12) := box23072_9_gram35_run128Rows.map Grid.ofRows
private theorem box23072_9_gram35_run128_eq : (box23072_9_gram35_run96.bind (run row23072Orientation.signs 18 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a3517621)) = box23072_9_gram35_run128 := by decide +kernel

private theorem box23072_9_gram35_run : box23072_9_gram33_right.bind (run row23072Orientation.signs 146 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074baa18771a4a164a153a5b140b1b7817461a3517120321074baa1877164215376a2a5b1b7817461a261b4906490b4607120321074baa164a253215376a2a1327032a5b140b1b781a261b4906490b46071203210a5b371532153a132703240b1a231a3b061b0b490b960b4603210a3b873852153a0b1a261b351b051325021505310) = box23072_9_gram35_run128 :=
  run_from_eq row23072Orientation.signs 32 114 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074baa18771a4a164a153a5b140b1b7817461a3517120321074baa1877164215376a2a5b1b7817461a261b4906490b4607120321074baa164a253215376a2a1327032a5b140b1b781a261b4906490b46071203210a5b371532153a132703240b1a231a3b061b0b490b960b4603210a3b873852153a0b1a261b351b051325021505310 box23072_9_gram35_run0_eq (run_from_eq row23072Orientation.signs 32 82 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074baa18771a4a164a153a5b140b1b7817461a3517120321074baa1877164215376a2a5b1b7817461a261b4906490b4607120321074baa164a253215376a2a1327032 box23072_9_gram35_run32_eq (run_from_eq row23072Orientation.signs 32 50 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074ba box23072_9_gram35_run64_eq (run_from_eq row23072Orientation.signs 32 18 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132 box23072_9_gram35_run96_eq (box23072_9_gram35_run128_eq))))

def box23072_9_gram35 : Tree 12 := .close 146 0xb0a4a07240b1a271a231b4a0b490a375a1b471a4a164a273a132a5b140b17461a351762164b0b4a0b4906490a18773a5a37571a4a354a5b3a273a253a072a132a5b154b140b17461a35143517621b4a0a18773a543a5a37571a4a5b3a273a253a072a132a5b17461a3517621712074baa18773a5a37571a4a5b3a273a2532153a5b154b17461a261a3517621b490a18773a5a37571a4a164a5b17461a3517621649074baa18771a4a164a153a5b140b1b7817461a3517120321074baa1877164215376a2a5b1b7817461a261b4906490b4607120321074baa164a253215376a2a1327032a5b140b1b781a261b4906490b46071203210a5b371532153a132703240b1a231a3b061b0b490b960b4603210a3b873852153a0b1a261b351b051325021505310
private theorem box23072_9_gram35_checked : box23072_9_gram35.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram35_run (by decide +kernel)

def box23072_9_gram33 : Tree 12 := .split 9 0xa86161b5a164651061b561b06510b05161b0 0 5 (196735764336875) box23072_9_gram34 box23072_9_gram35
private theorem box23072_9_gram33_checked : box23072_9_gram33.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram33_run box23072_9_gram33_left_eq box23072_9_gram33_right_eq box23072_9_gram34_checked box23072_9_gram35_checked

def box23072_9_gram29 : Tree 12 := .split 5 0x651061b061b57385b051 1 11 (103427988558198) box23072_9_gram30 box23072_9_gram33
private theorem box23072_9_gram29_checked : box23072_9_gram29.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram29_run box23072_9_gram29_left_eq box23072_9_gram29_right_eq box23072_9_gram30_checked box23072_9_gram33_checked

def box23072_9_gram25 : Tree 12 := .split 0 0x0 0 5 (185989286465910) box23072_9_gram26 box23072_9_gram29
private theorem box23072_9_gram25_checked : box23072_9_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram25_run box23072_9_gram25_left_eq box23072_9_gram25_right_eq box23072_9_gram26_checked box23072_9_gram29_checked

def box23072_9_gram15 : Tree 12 := .split 0 0x0 1 11 (91983619744443) box23072_9_gram16 box23072_9_gram25
private theorem box23072_9_gram15_checked : box23072_9_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram15_run box23072_9_gram15_left_eq box23072_9_gram15_right_eq box23072_9_gram16_checked box23072_9_gram25_checked

def box23072_9_gram13 : Tree 12 := .split 0 0x0 0 5 (164496330723980) box23072_9_gram14 box23072_9_gram15
private theorem box23072_9_gram13_checked : box23072_9_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram13_run box23072_9_gram13_left_eq box23072_9_gram13_right_eq box23072_9_gram14_checked box23072_9_gram15_checked

def box23072_9_gram1 : Tree 12 := .split 8 0x50212130321021533210215321303210 1 11 (69094882116933) box23072_9_gram2 box23072_9_gram13
theorem box23072_9_gram1_checked : box23072_9_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram1_run box23072_9_gram1_left_eq box23072_9_gram1_right_eq box23072_9_gram2_checked box23072_9_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
