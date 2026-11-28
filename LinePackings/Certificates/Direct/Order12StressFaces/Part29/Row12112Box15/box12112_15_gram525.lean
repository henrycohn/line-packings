module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram513_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_15_gram525_run0 : Option (Grid 12) := box12112_15_gram525_run0Rows.map Grid.ofRows
private theorem box12112_15_gram525_run0_eq : (box12112_15_gram513_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_15_gram525_run0 := by decide +kernel

private theorem box12112_15_gram525_run : box12112_15_gram513_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_15_gram525_run0 :=
  box12112_15_gram525_run0_eq

private def box12112_15_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram525_run0 0 0 2 3 (49707766793048) false).map Grid.toRows)
private def box12112_15_gram525_left : Option (Grid 12) := box12112_15_gram525_leftRows.map Grid.ofRows
private theorem box12112_15_gram525_left_eq : splitChild? row12112Orientation.signs box12112_15_gram525_run0 0 0 2 3 (49707766793048) false = box12112_15_gram525_left := by decide +kernel

private def box12112_15_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram525_run0 0 0 2 3 (49707766793048) true).map Grid.toRows)
private def box12112_15_gram525_right : Option (Grid 12) := box12112_15_gram525_rightRows.map Grid.ofRows
private theorem box12112_15_gram525_right_eq : splitChild? row12112Orientation.signs box12112_15_gram525_run0 0 0 2 3 (49707766793048) true = box12112_15_gram525_right := by decide +kernel

private def box12112_15_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram525_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130))).map Grid.toRows)
private def box12112_15_gram526_run0 : Option (Grid 12) := box12112_15_gram526_run0Rows.map Grid.ofRows
private theorem box12112_15_gram526_run0_eq : (box12112_15_gram525_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130)) = box12112_15_gram526_run0 := by decide +kernel

private theorem box12112_15_gram526_run : box12112_15_gram525_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130) = box12112_15_gram526_run0 :=
  box12112_15_gram526_run0_eq

private def box12112_15_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram526_run0 0 0 3 6 (87226717654262) false).map Grid.toRows)
private def box12112_15_gram526_left : Option (Grid 12) := box12112_15_gram526_leftRows.map Grid.ofRows
private theorem box12112_15_gram526_left_eq : splitChild? row12112Orientation.signs box12112_15_gram526_run0 0 0 3 6 (87226717654262) false = box12112_15_gram526_left := by decide +kernel

private def box12112_15_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram526_run0 0 0 3 6 (87226717654262) true).map Grid.toRows)
private def box12112_15_gram526_right : Option (Grid 12) := box12112_15_gram526_rightRows.map Grid.ofRows
private theorem box12112_15_gram526_right_eq : splitChild? row12112Orientation.signs box12112_15_gram526_run0 0 0 3 6 (87226717654262) true = box12112_15_gram526_right := by decide +kernel

private def box12112_15_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram526_left.bind (run row12112Orientation.signs 18 0xb873b263b372b362b263b372b263b372b263b372b3627285b1737563b263726376836532))).map Grid.toRows)
private def box12112_15_gram527_run0 : Option (Grid 12) := box12112_15_gram527_run0Rows.map Grid.ofRows
private theorem box12112_15_gram527_run0_eq : (box12112_15_gram526_left.bind (run row12112Orientation.signs 18 0xb873b263b372b362b263b372b263b372b263b372b3627285b1737563b263726376836532)) = box12112_15_gram527_run0 := by decide +kernel

private theorem box12112_15_gram527_run : box12112_15_gram526_left.bind (run row12112Orientation.signs 18 0xb873b263b372b362b263b372b263b372b263b372b3627285b1737563b263726376836532) = box12112_15_gram527_run0 :=
  box12112_15_gram527_run0_eq

private def box12112_15_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram527_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram527_left : Option (Grid 12) := box12112_15_gram527_leftRows.map Grid.ofRows
private theorem box12112_15_gram527_left_eq : splitChild? row12112Orientation.signs box12112_15_gram527_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram527_left := by decide +kernel

private def box12112_15_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram527_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram527_right : Option (Grid 12) := box12112_15_gram527_rightRows.map Grid.ofRows
private theorem box12112_15_gram527_right_eq : splitChild? row12112Orientation.signs box12112_15_gram527_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram527_right := by decide +kernel

private def box12112_15_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram527_left.bind (run row12112Orientation.signs 32 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b26351b2b372b362b132b563b263b372a28572857283b263b372b362))).map Grid.toRows)
private def box12112_15_gram528_run0 : Option (Grid 12) := box12112_15_gram528_run0Rows.map Grid.ofRows
private theorem box12112_15_gram528_run0_eq : (box12112_15_gram527_left.bind (run row12112Orientation.signs 32 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b26351b2b372b362b132b563b263b372a28572857283b263b372b362)) = box12112_15_gram528_run0 := by decide +kernel

private def box12112_15_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram528_run0.bind (run row12112Orientation.signs 32 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b87285b873b563b263b372))).map Grid.toRows)
private def box12112_15_gram528_run32 : Option (Grid 12) := box12112_15_gram528_run32Rows.map Grid.ofRows
private theorem box12112_15_gram528_run32_eq : (box12112_15_gram528_run0.bind (run row12112Orientation.signs 32 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b87285b873b563b263b372)) = box12112_15_gram528_run32 := by decide +kernel

private def box12112_15_gram528_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram528_run32.bind (run row12112Orientation.signs 27 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372))).map Grid.toRows)
private def box12112_15_gram528_run64 : Option (Grid 12) := box12112_15_gram528_run64Rows.map Grid.ofRows
private theorem box12112_15_gram528_run64_eq : (box12112_15_gram528_run32.bind (run row12112Orientation.signs 27 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372)) = box12112_15_gram528_run64 := by decide +kernel

private theorem box12112_15_gram528_run : box12112_15_gram527_left.bind (run row12112Orientation.signs 91 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b26351b2b372b362b132b563b263b372a28572857283b263b372b362) = box12112_15_gram528_run64 :=
  run_from_eq row12112Orientation.signs 32 59 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b26351b2b372b362b132b563b263b372a28572857283b263b372b362 box12112_15_gram528_run0_eq (run_from_eq row12112Orientation.signs 32 27 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b87285b873b563b263b372 box12112_15_gram528_run32_eq (box12112_15_gram528_run64_eq))

private def box12112_15_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram528_run64 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram528_left : Option (Grid 12) := box12112_15_gram528_leftRows.map Grid.ofRows
private theorem box12112_15_gram528_left_eq : splitChild? row12112Orientation.signs box12112_15_gram528_run64 0 0 2 3 (35698171143084) false = box12112_15_gram528_left := by decide +kernel

private def box12112_15_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram528_run64 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram528_right : Option (Grid 12) := box12112_15_gram528_rightRows.map Grid.ofRows
private theorem box12112_15_gram528_right_eq : splitChild? row12112Orientation.signs box12112_15_gram528_run64 0 0 2 3 (35698171143084) true = box12112_15_gram528_right := by decide +kernel

private def box12112_15_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram528_left.bind (run row12112Orientation.signs 5 0xb283b873b263b372b362))).map Grid.toRows)
private def box12112_15_gram529_run0 : Option (Grid 12) := box12112_15_gram529_run0Rows.map Grid.ofRows
private theorem box12112_15_gram529_run0_eq : (box12112_15_gram528_left.bind (run row12112Orientation.signs 5 0xb283b873b263b372b362)) = box12112_15_gram529_run0 := by decide +kernel

private theorem box12112_15_gram529_run : box12112_15_gram528_left.bind (run row12112Orientation.signs 5 0xb283b873b263b372b362) = box12112_15_gram529_run0 :=
  box12112_15_gram529_run0_eq

def box12112_15_gram529 : Tree 12 := .close 5 0xb283b873b263b372b362
private theorem box12112_15_gram529_checked : box12112_15_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram528_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram529_run (by decide +kernel)

private def box12112_15_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram528_right.bind (run row12112Orientation.signs 13 0x51bab1a5a194b563b3729172b362a1526532b132713251322130))).map Grid.toRows)
private def box12112_15_gram530_run0 : Option (Grid 12) := box12112_15_gram530_run0Rows.map Grid.ofRows
private theorem box12112_15_gram530_run0_eq : (box12112_15_gram528_right.bind (run row12112Orientation.signs 13 0x51bab1a5a194b563b3729172b362a1526532b132713251322130)) = box12112_15_gram530_run0 := by decide +kernel

private theorem box12112_15_gram530_run : box12112_15_gram528_right.bind (run row12112Orientation.signs 13 0x51bab1a5a194b563b3729172b362a1526532b132713251322130) = box12112_15_gram530_run0 :=
  box12112_15_gram530_run0_eq

def box12112_15_gram530 : Tree 12 := .close 13 0x51bab1a5a194b563b3729172b362a1526532b132713251322130
private theorem box12112_15_gram530_checked : box12112_15_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram528_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram530_run (by decide +kernel)

def box12112_15_gram528 : Tree 12 := .split 91 0xa2b8a8b5728572b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b26351b2b372b362b132b563b263b372a28572857283b263b372b362 2 3 (35698171143084) box12112_15_gram529 box12112_15_gram530
private theorem box12112_15_gram528_checked : box12112_15_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram527_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram528_run box12112_15_gram528_left_eq box12112_15_gram528_right_eq box12112_15_gram529_checked box12112_15_gram530_checked

private def box12112_15_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram527_right.bind (run row12112Orientation.signs 5 0x32b6b283b873b382b832))).map Grid.toRows)
private def box12112_15_gram531_run0 : Option (Grid 12) := box12112_15_gram531_run0Rows.map Grid.ofRows
private theorem box12112_15_gram531_run0_eq : (box12112_15_gram527_right.bind (run row12112Orientation.signs 5 0x32b6b283b873b382b832)) = box12112_15_gram531_run0 := by decide +kernel

private theorem box12112_15_gram531_run : box12112_15_gram527_right.bind (run row12112Orientation.signs 5 0x32b6b283b873b382b832) = box12112_15_gram531_run0 :=
  box12112_15_gram531_run0_eq

def box12112_15_gram531 : Tree 12 := .close 5 0x32b6b283b873b382b832
private theorem box12112_15_gram531_checked : box12112_15_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram531_run (by decide +kernel)

def box12112_15_gram527 : Tree 12 := .split 18 0xb873b263b372b362b263b372b263b372b263b372b3627285b1737563b263726376836532 2 8 (-137347822306155) box12112_15_gram528 box12112_15_gram531
private theorem box12112_15_gram527_checked : box12112_15_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram526_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram527_run box12112_15_gram527_left_eq box12112_15_gram527_right_eq box12112_15_gram528_checked box12112_15_gram531_checked

private def box12112_15_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram526_right.bind (run row12112Orientation.signs 22 0x32b6b273b372b36232b6728582b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_15_gram532_run0 : Option (Grid 12) := box12112_15_gram532_run0Rows.map Grid.ofRows
private theorem box12112_15_gram532_run0_eq : (box12112_15_gram526_right.bind (run row12112Orientation.signs 22 0x32b6b273b372b36232b6728582b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_15_gram532_run0 := by decide +kernel

private theorem box12112_15_gram532_run : box12112_15_gram526_right.bind (run row12112Orientation.signs 22 0x32b6b273b372b36232b6728582b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_15_gram532_run0 :=
  box12112_15_gram532_run0_eq

def box12112_15_gram532 : Tree 12 := .close 22 0x32b6b273b372b36232b6728582b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_15_gram532_checked : box12112_15_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram526_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram532_run (by decide +kernel)

def box12112_15_gram526 : Tree 12 := .split 5 0xb387b873b362b2632130 3 6 (87226717654262) box12112_15_gram527 box12112_15_gram532
private theorem box12112_15_gram526_checked : box12112_15_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram525_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram526_run box12112_15_gram526_left_eq box12112_15_gram526_right_eq box12112_15_gram527_checked box12112_15_gram532_checked

private def box12112_15_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram525_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_15_gram533_run0 : Option (Grid 12) := box12112_15_gram533_run0Rows.map Grid.ofRows
private theorem box12112_15_gram533_run0_eq : (box12112_15_gram525_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_15_gram533_run0 := by decide +kernel

private theorem box12112_15_gram533_run : box12112_15_gram525_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_15_gram533_run0 :=
  box12112_15_gram533_run0_eq

private def box12112_15_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram533_run0 0 0 3 6 (87226717654262) false).map Grid.toRows)
private def box12112_15_gram533_left : Option (Grid 12) := box12112_15_gram533_leftRows.map Grid.ofRows
private theorem box12112_15_gram533_left_eq : splitChild? row12112Orientation.signs box12112_15_gram533_run0 0 0 3 6 (87226717654262) false = box12112_15_gram533_left := by decide +kernel

private def box12112_15_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram533_run0 0 0 3 6 (87226717654262) true).map Grid.toRows)
private def box12112_15_gram533_right : Option (Grid 12) := box12112_15_gram533_rightRows.map Grid.ofRows
private theorem box12112_15_gram533_right_eq : splitChild? row12112Orientation.signs box12112_15_gram533_run0 0 0 3 6 (87226717654262) true = box12112_15_gram533_right := by decide +kernel

private def box12112_15_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram533_left.bind (run row12112Orientation.signs 5 0x51327683516265326132))).map Grid.toRows)
private def box12112_15_gram534_run0 : Option (Grid 12) := box12112_15_gram534_run0Rows.map Grid.ofRows
private theorem box12112_15_gram534_run0_eq : (box12112_15_gram533_left.bind (run row12112Orientation.signs 5 0x51327683516265326132)) = box12112_15_gram534_run0 := by decide +kernel

private theorem box12112_15_gram534_run : box12112_15_gram533_left.bind (run row12112Orientation.signs 5 0x51327683516265326132) = box12112_15_gram534_run0 :=
  box12112_15_gram534_run0_eq

private def box12112_15_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram534_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram534_left : Option (Grid 12) := box12112_15_gram534_leftRows.map Grid.ofRows
private theorem box12112_15_gram534_left_eq : splitChild? row12112Orientation.signs box12112_15_gram534_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram534_left := by decide +kernel

private def box12112_15_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram534_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram534_right : Option (Grid 12) := box12112_15_gram534_rightRows.map Grid.ofRows
private theorem box12112_15_gram534_right_eq : splitChild? row12112Orientation.signs box12112_15_gram534_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram534_right := by decide +kernel

private def box12112_15_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram534_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b37272857521b263b3727285b263b372b16275217285b263752172857521a2857283))).map Grid.toRows)
private def box12112_15_gram535_run0 : Option (Grid 12) := box12112_15_gram535_run0Rows.map Grid.ofRows
private theorem box12112_15_gram535_run0_eq : (box12112_15_gram534_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b37272857521b263b3727285b263b372b16275217285b263752172857521a2857283)) = box12112_15_gram535_run0 := by decide +kernel

private theorem box12112_15_gram535_run : box12112_15_gram534_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b37272857521b263b3727285b263b372b16275217285b263752172857521a2857283) = box12112_15_gram535_run0 :=
  box12112_15_gram535_run0_eq

private def box12112_15_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram535_run0 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram535_left : Option (Grid 12) := box12112_15_gram535_leftRows.map Grid.ofRows
private theorem box12112_15_gram535_left_eq : splitChild? row12112Orientation.signs box12112_15_gram535_run0 0 0 2 3 (63717362443012) false = box12112_15_gram535_left := by decide +kernel

private def box12112_15_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram535_run0 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram535_right : Option (Grid 12) := box12112_15_gram535_rightRows.map Grid.ofRows
private theorem box12112_15_gram535_right_eq : splitChild? row12112Orientation.signs box12112_15_gram535_run0 0 0 2 3 (63717362443012) true = box12112_15_gram535_right := by decide +kernel

private def box12112_15_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram535_left.bind (run row12112Orientation.signs 32 0xba32a351a251a321532151bab1a5b563a352a152a2b1a251b321a3b7b1a5a194b563b263b372b1729172a1527132a2b1a721b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130))).map Grid.toRows)
private def box12112_15_gram536_run0 : Option (Grid 12) := box12112_15_gram536_run0Rows.map Grid.ofRows
private theorem box12112_15_gram536_run0_eq : (box12112_15_gram535_left.bind (run row12112Orientation.signs 32 0xba32a351a251a321532151bab1a5b563a352a152a2b1a251b321a3b7b1a5a194b563b263b372b1729172a1527132a2b1a721b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130)) = box12112_15_gram536_run0 := by decide +kernel

private def box12112_15_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram536_run0.bind (run row12112Orientation.signs 16 0xba32a351a251a321532151bab1a5b563a352a152a2b1a251b321a3b7b1a5a194))).map Grid.toRows)
private def box12112_15_gram536_run32 : Option (Grid 12) := box12112_15_gram536_run32Rows.map Grid.ofRows
private theorem box12112_15_gram536_run32_eq : (box12112_15_gram536_run0.bind (run row12112Orientation.signs 16 0xba32a351a251a321532151bab1a5b563a352a152a2b1a251b321a3b7b1a5a194)) = box12112_15_gram536_run32 := by decide +kernel

private theorem box12112_15_gram536_run : box12112_15_gram535_left.bind (run row12112Orientation.signs 48 0xba32a351a251a321532151bab1a5b563a352a152a2b1a251b321a3b7b1a5a194b563b263b372b1729172a1527132a2b1a721b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130) = box12112_15_gram536_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xba32a351a251a321532151bab1a5b563a352a152a2b1a251b321a3b7b1a5a194b563b263b372b1729172a1527132a2b1a721b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130 box12112_15_gram536_run0_eq (box12112_15_gram536_run32_eq)

def box12112_15_gram536 : Tree 12 := .close 48 0xba32a351a251a321532151bab1a5b563a352a152a2b1a251b321a3b7b1a5a194b563b263b372b1729172a1527132a2b1a721b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130
private theorem box12112_15_gram536_checked : box12112_15_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram535_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram536_run (by decide +kernel)

private def box12112_15_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram535_right.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b7b1a5a194b563b263b372b1729172a15265325132a721a2b77285b2635382b372a2518231a72175217285a1947283718391628152813261325132927175212130))).map Grid.toRows)
private def box12112_15_gram537_run0 : Option (Grid 12) := box12112_15_gram537_run0Rows.map Grid.ofRows
private theorem box12112_15_gram537_run0_eq : (box12112_15_gram535_right.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b7b1a5a194b563b263b372b1729172a15265325132a721a2b77285b2635382b372a2518231a72175217285a1947283718391628152813261325132927175212130)) = box12112_15_gram537_run0 := by decide +kernel

private def box12112_15_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram537_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a25151baa2b7))).map Grid.toRows)
private def box12112_15_gram537_run32 : Option (Grid 12) := box12112_15_gram537_run32Rows.map Grid.ofRows
private theorem box12112_15_gram537_run32_eq : (box12112_15_gram537_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a25151baa2b7)) = box12112_15_gram537_run32 := by decide +kernel

private theorem box12112_15_gram537_run : box12112_15_gram535_right.bind (run row12112Orientation.signs 37 0xb1a2a152a25151baa2b7b1a5a194b563b263b372b1729172a15265325132a721a2b77285b2635382b372a2518231a72175217285a1947283718391628152813261325132927175212130) = box12112_15_gram537_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a2a152a25151baa2b7b1a5a194b563b263b372b1729172a15265325132a721a2b77285b2635382b372a2518231a72175217285a1947283718391628152813261325132927175212130 box12112_15_gram537_run0_eq (box12112_15_gram537_run32_eq)

def box12112_15_gram537 : Tree 12 := .close 37 0xb1a2a152a25151baa2b7b1a5a194b563b263b372b1729172a15265325132a721a2b77285b2635382b372a2518231a72175217285a1947283718391628152813261325132927175212130
private theorem box12112_15_gram537_checked : box12112_15_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram535_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram537_run (by decide +kernel)

def box12112_15_gram535 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b37272857521b263b3727285b263b372b16275217285b263752172857521a2857283 2 3 (63717362443012) box12112_15_gram536 box12112_15_gram537
private theorem box12112_15_gram535_checked : box12112_15_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram534_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram535_run box12112_15_gram535_left_eq box12112_15_gram535_right_eq box12112_15_gram536_checked box12112_15_gram537_checked

private theorem box12112_15_gram538_run : box12112_15_gram534_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram534_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram534_right

private def box12112_15_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram534_right 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram538_left : Option (Grid 12) := box12112_15_gram538_leftRows.map Grid.ofRows
private theorem box12112_15_gram538_left_eq : splitChild? row12112Orientation.signs box12112_15_gram534_right 0 0 2 3 (63717362443012) false = box12112_15_gram538_left := by decide +kernel

private def box12112_15_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram534_right 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram538_right : Option (Grid 12) := box12112_15_gram538_rightRows.map Grid.ofRows
private theorem box12112_15_gram538_right_eq : splitChild? row12112Orientation.signs box12112_15_gram534_right 0 0 2 3 (63717362443012) true = box12112_15_gram538_right := by decide +kernel

private def box12112_15_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram538_left.bind (run row12112Orientation.signs 20 0xb372b263b372b263b372b362b263b372b263b37292717285b1657563b26372638152653251322130))).map Grid.toRows)
private def box12112_15_gram539_run0 : Option (Grid 12) := box12112_15_gram539_run0Rows.map Grid.ofRows
private theorem box12112_15_gram539_run0_eq : (box12112_15_gram538_left.bind (run row12112Orientation.signs 20 0xb372b263b372b263b372b362b263b372b263b37292717285b1657563b26372638152653251322130)) = box12112_15_gram539_run0 := by decide +kernel

private theorem box12112_15_gram539_run : box12112_15_gram538_left.bind (run row12112Orientation.signs 20 0xb372b263b372b263b372b362b263b372b263b37292717285b1657563b26372638152653251322130) = box12112_15_gram539_run0 :=
  box12112_15_gram539_run0_eq

private def box12112_15_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram539_run0 0 0 3 6 (75275052380290) false).map Grid.toRows)
private def box12112_15_gram539_left : Option (Grid 12) := box12112_15_gram539_leftRows.map Grid.ofRows
private theorem box12112_15_gram539_left_eq : splitChild? row12112Orientation.signs box12112_15_gram539_run0 0 0 3 6 (75275052380290) false = box12112_15_gram539_left := by decide +kernel

private def box12112_15_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram539_run0 0 0 3 6 (75275052380290) true).map Grid.toRows)
private def box12112_15_gram539_right : Option (Grid 12) := box12112_15_gram539_rightRows.map Grid.ofRows
private theorem box12112_15_gram539_right_eq : splitChild? row12112Orientation.signs box12112_15_gram539_run0 0 0 3 6 (75275052380290) true = box12112_15_gram539_right := by decide +kernel

private def box12112_15_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram539_left.bind (run row12112Orientation.signs 18 0x51bab1a5b563b372a152a2b1b321b1a57285a194b5637563b263726391626532b1326132))).map Grid.toRows)
private def box12112_15_gram540_run0 : Option (Grid 12) := box12112_15_gram540_run0Rows.map Grid.ofRows
private theorem box12112_15_gram540_run0_eq : (box12112_15_gram539_left.bind (run row12112Orientation.signs 18 0x51bab1a5b563b372a152a2b1b321b1a57285a194b5637563b263726391626532b1326132)) = box12112_15_gram540_run0 := by decide +kernel

private theorem box12112_15_gram540_run : box12112_15_gram539_left.bind (run row12112Orientation.signs 18 0x51bab1a5b563b372a152a2b1b321b1a57285a194b5637563b263726391626532b1326132) = box12112_15_gram540_run0 :=
  box12112_15_gram540_run0_eq

def box12112_15_gram540 : Tree 12 := .close 18 0x51bab1a5b563b372a152a2b1b321b1a57285a194b5637563b263726391626532b1326132
private theorem box12112_15_gram540_checked : box12112_15_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram539_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram540_run (by decide +kernel)

private def box12112_15_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram539_right.bind (run row12112Orientation.signs 19 0xb283b873b37272b1b321b1a57285a1947183b5637563b26372638163b36291626532b1326132))).map Grid.toRows)
private def box12112_15_gram541_run0 : Option (Grid 12) := box12112_15_gram541_run0Rows.map Grid.ofRows
private theorem box12112_15_gram541_run0_eq : (box12112_15_gram539_right.bind (run row12112Orientation.signs 19 0xb283b873b37272b1b321b1a57285a1947183b5637563b26372638163b36291626532b1326132)) = box12112_15_gram541_run0 := by decide +kernel

private theorem box12112_15_gram541_run : box12112_15_gram539_right.bind (run row12112Orientation.signs 19 0xb283b873b37272b1b321b1a57285a1947183b5637563b26372638163b36291626532b1326132) = box12112_15_gram541_run0 :=
  box12112_15_gram541_run0_eq

def box12112_15_gram541 : Tree 12 := .close 19 0xb283b873b37272b1b321b1a57285a1947183b5637563b26372638163b36291626532b1326132
private theorem box12112_15_gram541_checked : box12112_15_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram539_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram541_run (by decide +kernel)

def box12112_15_gram539 : Tree 12 := .split 20 0xb372b263b372b263b372b362b263b372b263b37292717285b1657563b26372638152653251322130 3 6 (75275052380290) box12112_15_gram540 box12112_15_gram541
private theorem box12112_15_gram539_checked : box12112_15_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram538_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram539_run box12112_15_gram539_left_eq box12112_15_gram539_right_eq box12112_15_gram540_checked box12112_15_gram541_checked

private def box12112_15_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram538_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b37292717521b1607285728371837563b263b06381528132513260322130))).map Grid.toRows)
private def box12112_15_gram542_run0 : Option (Grid 12) := box12112_15_gram542_run0Rows.map Grid.ofRows
private theorem box12112_15_gram542_run0_eq : (box12112_15_gram538_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b37292717521b1607285728371837563b263b06381528132513260322130)) = box12112_15_gram542_run0 := by decide +kernel

private theorem box12112_15_gram542_run : box12112_15_gram538_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b37292717521b1607285728371837563b263b06381528132513260322130) = box12112_15_gram542_run0 :=
  box12112_15_gram542_run0_eq

private def box12112_15_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram542_run0 0 0 3 6 (75275052380290) false).map Grid.toRows)
private def box12112_15_gram542_left : Option (Grid 12) := box12112_15_gram542_leftRows.map Grid.ofRows
private theorem box12112_15_gram542_left_eq : splitChild? row12112Orientation.signs box12112_15_gram542_run0 0 0 3 6 (75275052380290) false = box12112_15_gram542_left := by decide +kernel

private def box12112_15_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram542_run0 0 0 3 6 (75275052380290) true).map Grid.toRows)
private def box12112_15_gram542_right : Option (Grid 12) := box12112_15_gram542_rightRows.map Grid.ofRows
private theorem box12112_15_gram542_right_eq : splitChild? row12112Orientation.signs box12112_15_gram542_run0 0 0 3 6 (75275052380290) true = box12112_15_gram542_right := by decide +kernel

private def box12112_15_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram542_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5a1947183b563b2638163b372b172916265326132))).map Grid.toRows)
private def box12112_15_gram543_run0 : Option (Grid 12) := box12112_15_gram543_run0Rows.map Grid.ofRows
private theorem box12112_15_gram543_run0_eq : (box12112_15_gram542_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5a1947183b563b2638163b372b172916265326132)) = box12112_15_gram543_run0 := by decide +kernel

private theorem box12112_15_gram543_run : box12112_15_gram542_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5a1947183b563b2638163b372b172916265326132) = box12112_15_gram543_run0 :=
  box12112_15_gram543_run0_eq

def box12112_15_gram543 : Tree 12 := .close 24 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5a1947183b563b2638163b372b172916265326132
private theorem box12112_15_gram543_checked : box12112_15_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram542_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram543_run (by decide +kernel)

private def box12112_15_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram542_right.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b321b1a5a194b563b263b172b362916265326132))).map Grid.toRows)
private def box12112_15_gram544_run0 : Option (Grid 12) := box12112_15_gram544_run0Rows.map Grid.ofRows
private theorem box12112_15_gram544_run0_eq : (box12112_15_gram542_right.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b321b1a5a194b563b263b172b362916265326132)) = box12112_15_gram544_run0 := by decide +kernel

private theorem box12112_15_gram544_run : box12112_15_gram542_right.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b321b1a5a194b563b263b172b362916265326132) = box12112_15_gram544_run0 :=
  box12112_15_gram544_run0_eq

def box12112_15_gram544 : Tree 12 := .close 20 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b321b1a5a194b563b263b172b362916265326132
private theorem box12112_15_gram544_checked : box12112_15_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram542_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram544_run (by decide +kernel)

def box12112_15_gram542 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b37292717521b1607285728371837563b263b06381528132513260322130 3 6 (75275052380290) box12112_15_gram543 box12112_15_gram544
private theorem box12112_15_gram542_checked : box12112_15_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram538_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram542_run box12112_15_gram542_left_eq box12112_15_gram542_right_eq box12112_15_gram543_checked box12112_15_gram544_checked

def box12112_15_gram538 : Tree 12 := .split 0 0x0 2 3 (63717362443012) box12112_15_gram539 box12112_15_gram542
private theorem box12112_15_gram538_checked : box12112_15_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram534_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram538_run box12112_15_gram538_left_eq box12112_15_gram538_right_eq box12112_15_gram539_checked box12112_15_gram542_checked

def box12112_15_gram534 : Tree 12 := .split 5 0x51327683516265326132 2 8 (-137347822306155) box12112_15_gram535 box12112_15_gram538
private theorem box12112_15_gram534_checked : box12112_15_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram533_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram534_run box12112_15_gram534_left_eq box12112_15_gram534_right_eq box12112_15_gram535_checked box12112_15_gram538_checked

private def box12112_15_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram533_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_15_gram545_run0 : Option (Grid 12) := box12112_15_gram545_run0Rows.map Grid.ofRows
private theorem box12112_15_gram545_run0_eq : (box12112_15_gram533_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_15_gram545_run0 := by decide +kernel

private theorem box12112_15_gram545_run : box12112_15_gram533_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_15_gram545_run0 :=
  box12112_15_gram545_run0_eq

private def box12112_15_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram545_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram545_left : Option (Grid 12) := box12112_15_gram545_leftRows.map Grid.ofRows
private theorem box12112_15_gram545_left_eq : splitChild? row12112Orientation.signs box12112_15_gram545_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram545_left := by decide +kernel

private def box12112_15_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram545_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram545_right : Option (Grid 12) := box12112_15_gram545_rightRows.map Grid.ofRows
private theorem box12112_15_gram545_right_eq : splitChild? row12112Orientation.signs box12112_15_gram545_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram545_right := by decide +kernel

private def box12112_15_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram545_left.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372a28572857283b263))).map Grid.toRows)
private def box12112_15_gram546_run0 : Option (Grid 12) := box12112_15_gram546_run0Rows.map Grid.ofRows
private theorem box12112_15_gram546_run0_eq : (box12112_15_gram545_left.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372a28572857283b263)) = box12112_15_gram546_run0 := by decide +kernel

private theorem box12112_15_gram546_run : box12112_15_gram545_left.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372a28572857283b263) = box12112_15_gram546_run0 :=
  box12112_15_gram546_run0_eq

private def box12112_15_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram546_run0 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram546_left : Option (Grid 12) := box12112_15_gram546_leftRows.map Grid.ofRows
private theorem box12112_15_gram546_left_eq : splitChild? row12112Orientation.signs box12112_15_gram546_run0 0 0 2 3 (63717362443012) false = box12112_15_gram546_left := by decide +kernel

private def box12112_15_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram546_run0 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram546_right : Option (Grid 12) := box12112_15_gram546_rightRows.map Grid.ofRows
private theorem box12112_15_gram546_right_eq : splitChild? row12112Orientation.signs box12112_15_gram546_run0 0 0 2 3 (63717362443012) true = box12112_15_gram546_right := by decide +kernel

private def box12112_15_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram546_left.bind (run row12112Orientation.signs 25 0x51bab1a5a194b583b873b563b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b362653251322130))).map Grid.toRows)
private def box12112_15_gram547_run0 : Option (Grid 12) := box12112_15_gram547_run0Rows.map Grid.ofRows
private theorem box12112_15_gram547_run0_eq : (box12112_15_gram546_left.bind (run row12112Orientation.signs 25 0x51bab1a5a194b583b873b563b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b362653251322130)) = box12112_15_gram547_run0 := by decide +kernel

private theorem box12112_15_gram547_run : box12112_15_gram546_left.bind (run row12112Orientation.signs 25 0x51bab1a5a194b583b873b563b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b362653251322130) = box12112_15_gram547_run0 :=
  box12112_15_gram547_run0_eq

def box12112_15_gram547 : Tree 12 := .close 25 0x51bab1a5a194b583b873b563b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b362653251322130
private theorem box12112_15_gram547_checked : box12112_15_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram546_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram547_run (by decide +kernel)

private def box12112_15_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram546_right.bind (run row12112Orientation.signs 32 0x61b5b1a5a194b5a3b563b372b1729172b362a352a941a321a3b7a2b7a3877285b263b372a1729172a2518231a72175217285a19472837183b362916281527532653281326132513292712130))).map Grid.toRows)
private def box12112_15_gram548_run0 : Option (Grid 12) := box12112_15_gram548_run0Rows.map Grid.ofRows
private theorem box12112_15_gram548_run0_eq : (box12112_15_gram546_right.bind (run row12112Orientation.signs 32 0x61b5b1a5a194b5a3b563b372b1729172b362a352a941a321a3b7a2b7a3877285b263b372a1729172a2518231a72175217285a19472837183b362916281527532653281326132513292712130)) = box12112_15_gram548_run0 := by decide +kernel

private def box12112_15_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram548_run0.bind (run row12112Orientation.signs 6 0x61b5b1a5a194b5a3b563b372))).map Grid.toRows)
private def box12112_15_gram548_run32 : Option (Grid 12) := box12112_15_gram548_run32Rows.map Grid.ofRows
private theorem box12112_15_gram548_run32_eq : (box12112_15_gram548_run0.bind (run row12112Orientation.signs 6 0x61b5b1a5a194b5a3b563b372)) = box12112_15_gram548_run32 := by decide +kernel

private theorem box12112_15_gram548_run : box12112_15_gram546_right.bind (run row12112Orientation.signs 38 0x61b5b1a5a194b5a3b563b372b1729172b362a352a941a321a3b7a2b7a3877285b263b372a1729172a2518231a72175217285a19472837183b362916281527532653281326132513292712130) = box12112_15_gram548_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61b5b1a5a194b5a3b563b372b1729172b362a352a941a321a3b7a2b7a3877285b263b372a1729172a2518231a72175217285a19472837183b362916281527532653281326132513292712130 box12112_15_gram548_run0_eq (box12112_15_gram548_run32_eq)

def box12112_15_gram548 : Tree 12 := .close 38 0x61b5b1a5a194b5a3b563b372b1729172b362a352a941a321a3b7a2b7a3877285b263b372a1729172a2518231a72175217285a19472837183b362916281527532653281326132513292712130
private theorem box12112_15_gram548_checked : box12112_15_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram546_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram548_run (by decide +kernel)

def box12112_15_gram546 : Tree 12 := .split 21 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372a28572857283b263 2 3 (63717362443012) box12112_15_gram547 box12112_15_gram548
private theorem box12112_15_gram546_checked : box12112_15_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram545_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram546_run box12112_15_gram546_left_eq box12112_15_gram546_right_eq box12112_15_gram547_checked box12112_15_gram548_checked

private def box12112_15_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram545_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b362b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_15_gram549_run0 : Option (Grid 12) := box12112_15_gram549_run0Rows.map Grid.ofRows
private theorem box12112_15_gram549_run0_eq : (box12112_15_gram545_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b362b263b372b263b372b2637285)) = box12112_15_gram549_run0 := by decide +kernel

private theorem box12112_15_gram549_run : box12112_15_gram545_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b362b263b372b263b372b2637285) = box12112_15_gram549_run0 :=
  box12112_15_gram549_run0_eq

private def box12112_15_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram549_run0 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram549_left : Option (Grid 12) := box12112_15_gram549_leftRows.map Grid.ofRows
private theorem box12112_15_gram549_left_eq : splitChild? row12112Orientation.signs box12112_15_gram549_run0 0 0 2 3 (63717362443012) false = box12112_15_gram549_left := by decide +kernel

private def box12112_15_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram549_run0 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram549_right : Option (Grid 12) := box12112_15_gram549_rightRows.map Grid.ofRows
private theorem box12112_15_gram549_right_eq : splitChild? row12112Orientation.signs box12112_15_gram549_run0 0 0 2 3 (63717362443012) true = box12112_15_gram549_right := by decide +kernel

private def box12112_15_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram549_left.bind (run row12112Orientation.signs 14 0x72b3b2837283b873b263b372b362728572b37563b263b372b3626532))).map Grid.toRows)
private def box12112_15_gram550_run0 : Option (Grid 12) := box12112_15_gram550_run0Rows.map Grid.ofRows
private theorem box12112_15_gram550_run0_eq : (box12112_15_gram549_left.bind (run row12112Orientation.signs 14 0x72b3b2837283b873b263b372b362728572b37563b263b372b3626532)) = box12112_15_gram550_run0 := by decide +kernel

private theorem box12112_15_gram550_run : box12112_15_gram549_left.bind (run row12112Orientation.signs 14 0x72b3b2837283b873b263b372b362728572b37563b263b372b3626532) = box12112_15_gram550_run0 :=
  box12112_15_gram550_run0_eq

def box12112_15_gram550 : Tree 12 := .close 14 0x72b3b2837283b873b263b372b362728572b37563b263b372b3626532
private theorem box12112_15_gram550_checked : box12112_15_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram549_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram550_run (by decide +kernel)

private def box12112_15_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram549_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172b362a1527132a2b1b1a5728572b3b563b263b372b172b36275217285a19471837563b26372638163b372b3629162815265326132513292712130))).map Grid.toRows)
private def box12112_15_gram551_run0 : Option (Grid 12) := box12112_15_gram551_run0Rows.map Grid.ofRows
private theorem box12112_15_gram551_run0_eq : (box12112_15_gram549_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172b362a1527132a2b1b1a5728572b3b563b263b372b172b36275217285a19471837563b26372638163b372b3629162815265326132513292712130)) = box12112_15_gram551_run0 := by decide +kernel

private def box12112_15_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram551_run0.bind (run row12112Orientation.signs 8 0xa1b2b1a2a152a2b1a25151bab1a5b563))).map Grid.toRows)
private def box12112_15_gram551_run32 : Option (Grid 12) := box12112_15_gram551_run32Rows.map Grid.ofRows
private theorem box12112_15_gram551_run32_eq : (box12112_15_gram551_run0.bind (run row12112Orientation.signs 8 0xa1b2b1a2a152a2b1a25151bab1a5b563)) = box12112_15_gram551_run32 := by decide +kernel

private theorem box12112_15_gram551_run : box12112_15_gram549_right.bind (run row12112Orientation.signs 40 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172b362a1527132a2b1b1a5728572b3b563b263b372b172b36275217285a19471837563b26372638163b372b3629162815265326132513292712130) = box12112_15_gram551_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172b362a1527132a2b1b1a5728572b3b563b263b372b172b36275217285a19471837563b26372638163b372b3629162815265326132513292712130 box12112_15_gram551_run0_eq (box12112_15_gram551_run32_eq)

def box12112_15_gram551 : Tree 12 := .close 40 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172b362a1527132a2b1b1a5728572b3b563b263b372b172b36275217285a19471837563b26372638163b372b3629162815265326132513292712130
private theorem box12112_15_gram551_checked : box12112_15_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram549_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram551_run (by decide +kernel)

def box12112_15_gram549 : Tree 12 := .split 11 0xb263b372b263b372b362b263b372b263b372b2637285 2 3 (63717362443012) box12112_15_gram550 box12112_15_gram551
private theorem box12112_15_gram549_checked : box12112_15_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram545_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram549_run box12112_15_gram549_left_eq box12112_15_gram549_right_eq box12112_15_gram550_checked box12112_15_gram551_checked

def box12112_15_gram545 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-137347822306155) box12112_15_gram546 box12112_15_gram549
private theorem box12112_15_gram545_checked : box12112_15_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram533_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram545_run box12112_15_gram545_left_eq box12112_15_gram545_right_eq box12112_15_gram546_checked box12112_15_gram549_checked

def box12112_15_gram533 : Tree 12 := .split 1 0x2130 3 6 (87226717654262) box12112_15_gram534 box12112_15_gram545
private theorem box12112_15_gram533_checked : box12112_15_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram525_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram533_run box12112_15_gram533_left_eq box12112_15_gram533_right_eq box12112_15_gram534_checked box12112_15_gram545_checked

def box12112_15_gram525 : Tree 12 := .split 1 0x6582 2 3 (49707766793048) box12112_15_gram526 box12112_15_gram533
theorem box12112_15_gram525_checked : box12112_15_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram513_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram525_run box12112_15_gram525_left_eq box12112_15_gram525_right_eq box12112_15_gram526_checked box12112_15_gram533_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
