module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box22836_6_start : Option (Grid 12) := box22836_6_startRows.map Grid.ofRows
private theorem box22836_6_start_eq : (some (angleStart row22836Pattern row22836Cuts (207482242207841, 207851678114774))) = box22836_6_start := by decide +kernel

private def box22836_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_start.bind (run row22836Orientation.signs 15 0x21303210a3b8b3a82153213032102153a062548143817351325121303210))).map Grid.toRows)
private def box22836_6_gram0_run0 : Option (Grid 12) := box22836_6_gram0_run0Rows.map Grid.ofRows
private theorem box22836_6_gram0_run0_eq : (box22836_6_start.bind (run row22836Orientation.signs 15 0x21303210a3b8b3a82153213032102153a062548143817351325121303210)) = box22836_6_gram0_run0 := by decide +kernel

private theorem box22836_6_gram0_run : box22836_6_start.bind (run row22836Orientation.signs 15 0x21303210a3b8b3a82153213032102153a062548143817351325121303210) = box22836_6_gram0_run0 :=
  box22836_6_gram0_run0_eq

private def box22836_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram0_run0 0 0 3 4 (132161589897224) false).map Grid.toRows)
private def box22836_6_gram0_left : Option (Grid 12) := box22836_6_gram0_leftRows.map Grid.ofRows
private theorem box22836_6_gram0_left_eq : splitChild? row22836Orientation.signs box22836_6_gram0_run0 0 0 3 4 (132161589897224) false = box22836_6_gram0_left := by decide +kernel

private def box22836_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram0_run0 0 0 3 4 (132161589897224) true).map Grid.toRows)
private def box22836_6_gram0_right : Option (Grid 12) := box22836_6_gram0_rightRows.map Grid.ofRows
private theorem box22836_6_gram0_right_eq : splitChild? row22836Orientation.signs box22836_6_gram0_run0 0 0 3 4 (132161589897224) true = box22836_6_gram0_right := by decide +kernel

private def box22836_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram0_left.bind (run row22836Orientation.signs 12 0x215321303210215321303210215321303210215353413210))).map Grid.toRows)
private def box22836_6_gram1_run0 : Option (Grid 12) := box22836_6_gram1_run0Rows.map Grid.ofRows
private theorem box22836_6_gram1_run0_eq : (box22836_6_gram0_left.bind (run row22836Orientation.signs 12 0x215321303210215321303210215321303210215353413210)) = box22836_6_gram1_run0 := by decide +kernel

private theorem box22836_6_gram1_run : box22836_6_gram0_left.bind (run row22836Orientation.signs 12 0x215321303210215321303210215321303210215353413210) = box22836_6_gram1_run0 :=
  box22836_6_gram1_run0_eq

private def box22836_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram1_run0 0 0 3 10 (-89150402626726) false).map Grid.toRows)
private def box22836_6_gram1_left : Option (Grid 12) := box22836_6_gram1_leftRows.map Grid.ofRows
private theorem box22836_6_gram1_left_eq : splitChild? row22836Orientation.signs box22836_6_gram1_run0 0 0 3 10 (-89150402626726) false = box22836_6_gram1_left := by decide +kernel

private def box22836_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram1_run0 0 0 3 10 (-89150402626726) true).map Grid.toRows)
private def box22836_6_gram1_right : Option (Grid 12) := box22836_6_gram1_rightRows.map Grid.ofRows
private theorem box22836_6_gram1_right_eq : splitChild? row22836Orientation.signs box22836_6_gram1_run0 0 0 3 10 (-89150402626726) true = box22836_6_gram1_right := by decide +kernel

private def box22836_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532))).map Grid.toRows)
private def box22836_6_gram2_run0 : Option (Grid 12) := box22836_6_gram2_run0Rows.map Grid.ofRows
private theorem box22836_6_gram2_run0_eq : (box22836_6_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532)) = box22836_6_gram2_run0 := by decide +kernel

private theorem box22836_6_gram2_run : box22836_6_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532) = box22836_6_gram2_run0 :=
  box22836_6_gram2_run0_eq

def box22836_6_gram2 : Tree 12 := .close 5 0x53baa3b8b3a8a583a532
private theorem box22836_6_gram2_checked : box22836_6_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_6_gram2_run (by decide +kernel)

private def box22836_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram1_right.bind (run row22836Orientation.signs 2 0x63a93210))).map Grid.toRows)
private def box22836_6_gram3_run0 : Option (Grid 12) := box22836_6_gram3_run0Rows.map Grid.ofRows
private theorem box22836_6_gram3_run0_eq : (box22836_6_gram1_right.bind (run row22836Orientation.signs 2 0x63a93210)) = box22836_6_gram3_run0 := by decide +kernel

private theorem box22836_6_gram3_run : box22836_6_gram1_right.bind (run row22836Orientation.signs 2 0x63a93210) = box22836_6_gram3_run0 :=
  box22836_6_gram3_run0_eq

private def box22836_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram3_run0 0 0 3 4 (96827914790983) false).map Grid.toRows)
private def box22836_6_gram3_left : Option (Grid 12) := box22836_6_gram3_leftRows.map Grid.ofRows
private theorem box22836_6_gram3_left_eq : splitChild? row22836Orientation.signs box22836_6_gram3_run0 0 0 3 4 (96827914790983) false = box22836_6_gram3_left := by decide +kernel

private def box22836_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram3_run0 0 0 3 4 (96827914790983) true).map Grid.toRows)
private def box22836_6_gram3_right : Option (Grid 12) := box22836_6_gram3_rightRows.map Grid.ofRows
private theorem box22836_6_gram3_right_eq : splitChild? row22836Orientation.signs box22836_6_gram3_run0 0 0 3 4 (96827914790983) true = box22836_6_gram3_right := by decide +kernel

private def box22836_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram3_left.bind (run row22836Orientation.signs 4 0x5483845385435431))).map Grid.toRows)
private def box22836_6_gram4_run0 : Option (Grid 12) := box22836_6_gram4_run0Rows.map Grid.ofRows
private theorem box22836_6_gram4_run0_eq : (box22836_6_gram3_left.bind (run row22836Orientation.signs 4 0x5483845385435431)) = box22836_6_gram4_run0 := by decide +kernel

private theorem box22836_6_gram4_run : box22836_6_gram3_left.bind (run row22836Orientation.signs 4 0x5483845385435431) = box22836_6_gram4_run0 :=
  box22836_6_gram4_run0_eq

def box22836_6_gram4 : Tree 12 := .close 4 0x5483845385435431
private theorem box22836_6_gram4_checked : box22836_6_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box22836_6_gram4_run (by decide +kernel)

private def box22836_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram3_right.bind (run row22836Orientation.signs 7 0x739497646543634076a464904031))).map Grid.toRows)
private def box22836_6_gram5_run0 : Option (Grid 12) := box22836_6_gram5_run0Rows.map Grid.ofRows
private theorem box22836_6_gram5_run0_eq : (box22836_6_gram3_right.bind (run row22836Orientation.signs 7 0x739497646543634076a464904031)) = box22836_6_gram5_run0 := by decide +kernel

private theorem box22836_6_gram5_run : box22836_6_gram3_right.bind (run row22836Orientation.signs 7 0x739497646543634076a464904031) = box22836_6_gram5_run0 :=
  box22836_6_gram5_run0_eq

private def box22836_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram5_run0 0 0 3 10 (-56778060745488) false).map Grid.toRows)
private def box22836_6_gram5_left : Option (Grid 12) := box22836_6_gram5_leftRows.map Grid.ofRows
private theorem box22836_6_gram5_left_eq : splitChild? row22836Orientation.signs box22836_6_gram5_run0 0 0 3 10 (-56778060745488) false = box22836_6_gram5_left := by decide +kernel

private def box22836_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram5_run0 0 0 3 10 (-56778060745488) true).map Grid.toRows)
private def box22836_6_gram5_right : Option (Grid 12) := box22836_6_gram5_rightRows.map Grid.ofRows
private theorem box22836_6_gram5_right_eq : splitChild? row22836Orientation.signs box22836_6_gram5_run0 0 0 3 10 (-56778060745488) true = box22836_6_gram5_right := by decide +kernel

private def box22836_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram5_left.bind (run row22836Orientation.signs 8 0x32b732b673b563b5b375b753b253b3a8))).map Grid.toRows)
private def box22836_6_gram6_run0 : Option (Grid 12) := box22836_6_gram6_run0Rows.map Grid.ofRows
private theorem box22836_6_gram6_run0_eq : (box22836_6_gram5_left.bind (run row22836Orientation.signs 8 0x32b732b673b563b5b375b753b253b3a8)) = box22836_6_gram6_run0 := by decide +kernel

private theorem box22836_6_gram6_run : box22836_6_gram5_left.bind (run row22836Orientation.signs 8 0x32b732b673b563b5b375b753b253b3a8) = box22836_6_gram6_run0 :=
  box22836_6_gram6_run0_eq

def box22836_6_gram6 : Tree 12 := .close 8 0x32b732b673b563b5b375b753b253b3a8
private theorem box22836_6_gram6_checked : box22836_6_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box22836_6_gram6_run (by decide +kernel)

private def box22836_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram5_right.bind (run row22836Orientation.signs 29 0x63a4a6b36490634063a9a3b8b3a8b37573a464a36043753263a9a3b873b5b375753273a47394976476a464a3634064a3634073b564a363a9b3a8))).map Grid.toRows)
private def box22836_6_gram7_run0 : Option (Grid 12) := box22836_6_gram7_run0Rows.map Grid.ofRows
private theorem box22836_6_gram7_run0_eq : (box22836_6_gram5_right.bind (run row22836Orientation.signs 29 0x63a4a6b36490634063a9a3b8b3a8b37573a464a36043753263a9a3b873b5b375753273a47394976476a464a3634064a3634073b564a363a9b3a8)) = box22836_6_gram7_run0 := by decide +kernel

private theorem box22836_6_gram7_run : box22836_6_gram5_right.bind (run row22836Orientation.signs 29 0x63a4a6b36490634063a9a3b8b3a8b37573a464a36043753263a9a3b873b5b375753273a47394976476a464a3634064a3634073b564a363a9b3a8) = box22836_6_gram7_run0 :=
  box22836_6_gram7_run0_eq

def box22836_6_gram7 : Tree 12 := .close 29 0x63a4a6b36490634063a9a3b8b3a8b37573a464a36043753263a9a3b873b5b375753273a47394976476a464a3634064a3634073b564a363a9b3a8
private theorem box22836_6_gram7_checked : box22836_6_gram7.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box22836_6_gram7_run (by decide +kernel)

def box22836_6_gram5 : Tree 12 := .split 7 0x739497646543634076a464904031 3 10 (-56778060745488) box22836_6_gram6 box22836_6_gram7
private theorem box22836_6_gram5_checked : box22836_6_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box22836_6_gram5_run box22836_6_gram5_left_eq box22836_6_gram5_right_eq box22836_6_gram6_checked box22836_6_gram7_checked

def box22836_6_gram3 : Tree 12 := .split 2 0x63a93210 3 4 (96827914790983) box22836_6_gram4 box22836_6_gram5
private theorem box22836_6_gram3_checked : box22836_6_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box22836_6_gram3_run box22836_6_gram3_left_eq box22836_6_gram3_right_eq box22836_6_gram4_checked box22836_6_gram5_checked

def box22836_6_gram1 : Tree 12 := .split 12 0x215321303210215321303210215321303210215353413210 3 10 (-89150402626726) box22836_6_gram2 box22836_6_gram3
private theorem box22836_6_gram1_checked : box22836_6_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_6_gram1_run box22836_6_gram1_left_eq box22836_6_gram1_right_eq box22836_6_gram2_checked box22836_6_gram3_checked

private def box22836_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram0_right.bind (run row22836Orientation.signs 22 0x42312130321042a7a2742153423121303210215321303210215321303210215321303210a394215321303210))).map Grid.toRows)
private def box22836_6_gram8_run0 : Option (Grid 12) := box22836_6_gram8_run0Rows.map Grid.ofRows
private theorem box22836_6_gram8_run0_eq : (box22836_6_gram0_right.bind (run row22836Orientation.signs 22 0x42312130321042a7a2742153423121303210215321303210215321303210215321303210a394215321303210)) = box22836_6_gram8_run0 := by decide +kernel

private theorem box22836_6_gram8_run : box22836_6_gram0_right.bind (run row22836Orientation.signs 22 0x42312130321042a7a2742153423121303210215321303210215321303210215321303210a394215321303210) = box22836_6_gram8_run0 :=
  box22836_6_gram8_run0_eq

private def box22836_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram8_run0 0 0 3 10 (-69186809767371) false).map Grid.toRows)
private def box22836_6_gram8_left : Option (Grid 12) := box22836_6_gram8_leftRows.map Grid.ofRows
private theorem box22836_6_gram8_left_eq : splitChild? row22836Orientation.signs box22836_6_gram8_run0 0 0 3 10 (-69186809767371) false = box22836_6_gram8_left := by decide +kernel

private def box22836_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram8_run0 0 0 3 10 (-69186809767371) true).map Grid.toRows)
private def box22836_6_gram8_right : Option (Grid 12) := box22836_6_gram8_rightRows.map Grid.ofRows
private theorem box22836_6_gram8_right_eq : splitChild? row22836Orientation.signs box22836_6_gram8_run0 0 0 3 10 (-69186809767371) true = box22836_6_gram8_right := by decide +kernel

private def box22836_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram8_left.bind (run row22836Orientation.signs 8 0xa274a2b3b253423143bab3a842a7a243))).map Grid.toRows)
private def box22836_6_gram9_run0 : Option (Grid 12) := box22836_6_gram9_run0Rows.map Grid.ofRows
private theorem box22836_6_gram9_run0_eq : (box22836_6_gram8_left.bind (run row22836Orientation.signs 8 0xa274a2b3b253423143bab3a842a7a243)) = box22836_6_gram9_run0 := by decide +kernel

private theorem box22836_6_gram9_run : box22836_6_gram8_left.bind (run row22836Orientation.signs 8 0xa274a2b3b253423143bab3a842a7a243) = box22836_6_gram9_run0 :=
  box22836_6_gram9_run0_eq

def box22836_6_gram9 : Tree 12 := .close 8 0xa274a2b3b253423143bab3a842a7a243
private theorem box22836_6_gram9_checked : box22836_6_gram9.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box22836_6_gram9_run (by decide +kernel)

private def box22836_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram8_right.bind (run row22836Orientation.signs 5 0xa27442a7a27442a7a274))).map Grid.toRows)
private def box22836_6_gram10_run0 : Option (Grid 12) := box22836_6_gram10_run0Rows.map Grid.ofRows
private theorem box22836_6_gram10_run0_eq : (box22836_6_gram8_right.bind (run row22836Orientation.signs 5 0xa27442a7a27442a7a274)) = box22836_6_gram10_run0 := by decide +kernel

private theorem box22836_6_gram10_run : box22836_6_gram8_right.bind (run row22836Orientation.signs 5 0xa27442a7a27442a7a274) = box22836_6_gram10_run0 :=
  box22836_6_gram10_run0_eq

private def box22836_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram10_run0 0 0 3 4 (168843118458499) false).map Grid.toRows)
private def box22836_6_gram10_left : Option (Grid 12) := box22836_6_gram10_leftRows.map Grid.ofRows
private theorem box22836_6_gram10_left_eq : splitChild? row22836Orientation.signs box22836_6_gram10_run0 0 0 3 4 (168843118458499) false = box22836_6_gram10_left := by decide +kernel

private def box22836_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram10_run0 0 0 3 4 (168843118458499) true).map Grid.toRows)
private def box22836_6_gram10_right : Option (Grid 12) := box22836_6_gram10_rightRows.map Grid.ofRows
private theorem box22836_6_gram10_right_eq : splitChild? row22836Orientation.signs box22836_6_gram10_run0 0 0 3 4 (168843118458499) true = box22836_6_gram10_right := by decide +kernel

private def box22836_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram10_left.bind (run row22836Orientation.signs 8 0xa27442a7a27442a7a27442a7a2744231))).map Grid.toRows)
private def box22836_6_gram11_run0 : Option (Grid 12) := box22836_6_gram11_run0Rows.map Grid.ofRows
private theorem box22836_6_gram11_run0_eq : (box22836_6_gram10_left.bind (run row22836Orientation.signs 8 0xa27442a7a27442a7a27442a7a2744231)) = box22836_6_gram11_run0 := by decide +kernel

private theorem box22836_6_gram11_run : box22836_6_gram10_left.bind (run row22836Orientation.signs 8 0xa27442a7a27442a7a27442a7a2744231) = box22836_6_gram11_run0 :=
  box22836_6_gram11_run0_eq

private def box22836_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram11_run0 0 0 3 10 (-46796264315811) false).map Grid.toRows)
private def box22836_6_gram11_left : Option (Grid 12) := box22836_6_gram11_leftRows.map Grid.ofRows
private theorem box22836_6_gram11_left_eq : splitChild? row22836Orientation.signs box22836_6_gram11_run0 0 0 3 10 (-46796264315811) false = box22836_6_gram11_left := by decide +kernel

private def box22836_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram11_run0 0 0 3 10 (-46796264315811) true).map Grid.toRows)
private def box22836_6_gram11_right : Option (Grid 12) := box22836_6_gram11_rightRows.map Grid.ofRows
private theorem box22836_6_gram11_right_eq : splitChild? row22836Orientation.signs box22836_6_gram11_run0 0 0 3 10 (-46796264315811) true = box22836_6_gram11_right := by decide +kernel

private def box22836_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram11_left.bind (run row22836Orientation.signs 3 0x53bab3a8a532))).map Grid.toRows)
private def box22836_6_gram12_run0 : Option (Grid 12) := box22836_6_gram12_run0Rows.map Grid.ofRows
private theorem box22836_6_gram12_run0_eq : (box22836_6_gram11_left.bind (run row22836Orientation.signs 3 0x53bab3a8a532)) = box22836_6_gram12_run0 := by decide +kernel

private theorem box22836_6_gram12_run : box22836_6_gram11_left.bind (run row22836Orientation.signs 3 0x53bab3a8a532) = box22836_6_gram12_run0 :=
  box22836_6_gram12_run0_eq

def box22836_6_gram12 : Tree 12 := .close 3 0x53bab3a8a532
private theorem box22836_6_gram12_checked : box22836_6_gram12.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box22836_6_gram12_run (by decide +kernel)

private theorem box22836_6_gram13_run : box22836_6_gram11_right.bind (run row22836Orientation.signs 0 0x0) = box22836_6_gram11_right :=
  run_from_zero row22836Orientation.signs 0 box22836_6_gram11_right

private def box22836_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram11_right 0 0 3 4 (150502354177861) false).map Grid.toRows)
private def box22836_6_gram13_left : Option (Grid 12) := box22836_6_gram13_leftRows.map Grid.ofRows
private theorem box22836_6_gram13_left_eq : splitChild? row22836Orientation.signs box22836_6_gram11_right 0 0 3 4 (150502354177861) false = box22836_6_gram13_left := by decide +kernel

private def box22836_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_6_gram11_right 0 0 3 4 (150502354177861) true).map Grid.toRows)
private def box22836_6_gram13_right : Option (Grid 12) := box22836_6_gram13_rightRows.map Grid.ofRows
private theorem box22836_6_gram13_right_eq : splitChild? row22836Orientation.signs box22836_6_gram11_right 0 0 3 4 (150502354177861) true = box22836_6_gram13_right := by decide +kernel

private def box22836_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram13_left.bind (run row22836Orientation.signs 8 0xa472a23042a7a264a064649090434031))).map Grid.toRows)
private def box22836_6_gram14_run0 : Option (Grid 12) := box22836_6_gram14_run0Rows.map Grid.ofRows
private theorem box22836_6_gram14_run0_eq : (box22836_6_gram13_left.bind (run row22836Orientation.signs 8 0xa472a23042a7a264a064649090434031)) = box22836_6_gram14_run0 := by decide +kernel

private theorem box22836_6_gram14_run : box22836_6_gram13_left.bind (run row22836Orientation.signs 8 0xa472a23042a7a264a064649090434031) = box22836_6_gram14_run0 :=
  box22836_6_gram14_run0_eq

def box22836_6_gram14 : Tree 12 := .close 8 0xa472a23042a7a264a064649090434031
private theorem box22836_6_gram14_checked : box22836_6_gram14.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box22836_6_gram14_run (by decide +kernel)

private def box22836_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram13_right.bind (run row22836Orientation.signs 9 0xa472a23042a7a264a0644231649090434031))).map Grid.toRows)
private def box22836_6_gram15_run0 : Option (Grid 12) := box22836_6_gram15_run0Rows.map Grid.ofRows
private theorem box22836_6_gram15_run0_eq : (box22836_6_gram13_right.bind (run row22836Orientation.signs 9 0xa472a23042a7a264a0644231649090434031)) = box22836_6_gram15_run0 := by decide +kernel

private theorem box22836_6_gram15_run : box22836_6_gram13_right.bind (run row22836Orientation.signs 9 0xa472a23042a7a264a0644231649090434031) = box22836_6_gram15_run0 :=
  box22836_6_gram15_run0_eq

def box22836_6_gram15 : Tree 12 := .close 9 0xa472a23042a7a264a0644231649090434031
private theorem box22836_6_gram15_checked : box22836_6_gram15.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box22836_6_gram15_run (by decide +kernel)

def box22836_6_gram13 : Tree 12 := .split 0 0x0 3 4 (150502354177861) box22836_6_gram14 box22836_6_gram15
private theorem box22836_6_gram13_checked : box22836_6_gram13.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box22836_6_gram13_run box22836_6_gram13_left_eq box22836_6_gram13_right_eq box22836_6_gram14_checked box22836_6_gram15_checked

def box22836_6_gram11 : Tree 12 := .split 8 0xa27442a7a27442a7a27442a7a2744231 3 10 (-46796264315811) box22836_6_gram12 box22836_6_gram13
private theorem box22836_6_gram11_checked : box22836_6_gram11.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box22836_6_gram11_run box22836_6_gram11_left_eq box22836_6_gram11_right_eq box22836_6_gram12_checked box22836_6_gram13_checked

private def box22836_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_6_gram10_right.bind (run row22836Orientation.signs 31 0x43212130321042a72184a274438184318240a2308230813042a7a274a243a04380434231403142a7a274a27343818431813042a773a4a394a24380434031))).map Grid.toRows)
private def box22836_6_gram16_run0 : Option (Grid 12) := box22836_6_gram16_run0Rows.map Grid.ofRows
private theorem box22836_6_gram16_run0_eq : (box22836_6_gram10_right.bind (run row22836Orientation.signs 31 0x43212130321042a72184a274438184318240a2308230813042a7a274a243a04380434231403142a7a274a27343818431813042a773a4a394a24380434031)) = box22836_6_gram16_run0 := by decide +kernel

private theorem box22836_6_gram16_run : box22836_6_gram10_right.bind (run row22836Orientation.signs 31 0x43212130321042a72184a274438184318240a2308230813042a7a274a243a04380434231403142a7a274a27343818431813042a773a4a394a24380434031) = box22836_6_gram16_run0 :=
  box22836_6_gram16_run0_eq

def box22836_6_gram16 : Tree 12 := .close 31 0x43212130321042a72184a274438184318240a2308230813042a7a274a243a04380434231403142a7a274a27343818431813042a773a4a394a24380434031
private theorem box22836_6_gram16_checked : box22836_6_gram16.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box22836_6_gram16_run (by decide +kernel)

def box22836_6_gram10 : Tree 12 := .split 5 0xa27442a7a27442a7a274 3 4 (168843118458499) box22836_6_gram11 box22836_6_gram16
private theorem box22836_6_gram10_checked : box22836_6_gram10.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box22836_6_gram10_run box22836_6_gram10_left_eq box22836_6_gram10_right_eq box22836_6_gram11_checked box22836_6_gram16_checked

def box22836_6_gram8 : Tree 12 := .split 22 0x42312130321042a7a2742153423121303210215321303210215321303210215321303210a394215321303210 3 10 (-69186809767371) box22836_6_gram9 box22836_6_gram10
private theorem box22836_6_gram8_checked : box22836_6_gram8.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_6_gram8_run box22836_6_gram8_left_eq box22836_6_gram8_right_eq box22836_6_gram9_checked box22836_6_gram10_checked

def box22836_6_gram0 : Tree 12 := .split 15 0x21303210a3b8b3a82153213032102153a062548143817351325121303210 3 4 (132161589897224) box22836_6_gram1 box22836_6_gram8
private theorem box22836_6_gram0_checked : box22836_6_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_6_start = true :=
  Tree.checkToFrom_split_eq box22836_6_gram0_run box22836_6_gram0_left_eq box22836_6_gram0_right_eq box22836_6_gram1_checked box22836_6_gram8_checked

def box22836_6 : CoherenceTree 12 := .box box22836_6_gram0

theorem box22836_6_checked : box22836_6.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22836_6_gram0)
    box22836_6_start_eq box22836_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
