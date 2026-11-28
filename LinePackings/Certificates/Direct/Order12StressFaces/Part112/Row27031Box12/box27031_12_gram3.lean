module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

/-! # Gram checks for row 27031 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_12_gram3_run : box27031_12_gram2_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram2_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram2_left

private def box27031_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram2_left 0 0 4 7 (-117589355706549) false).map Grid.toRows)
private def box27031_12_gram3_left : Option (Grid 12) := box27031_12_gram3_leftRows.map Grid.ofRows
private theorem box27031_12_gram3_left_eq : splitChild? row27031Orientation.signs box27031_12_gram2_left 0 0 4 7 (-117589355706549) false = box27031_12_gram3_left := by decide +kernel

private def box27031_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram2_left 0 0 4 7 (-117589355706549) true).map Grid.toRows)
private def box27031_12_gram3_right : Option (Grid 12) := box27031_12_gram3_rightRows.map Grid.ofRows
private theorem box27031_12_gram3_right_eq : splitChild? row27031Orientation.signs box27031_12_gram2_left 0 0 4 7 (-117589355706549) true = box27031_12_gram3_right := by decide +kernel

private def box27031_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram3_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_12_gram4_run0 : Option (Grid 12) := box27031_12_gram4_run0Rows.map Grid.ofRows
private theorem box27031_12_gram4_run0_eq : (box27031_12_gram3_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_12_gram4_run0 := by decide +kernel

private theorem box27031_12_gram4_run : box27031_12_gram3_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_12_gram4_run0 :=
  box27031_12_gram4_run0_eq

private def box27031_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram4_run0 0 0 0 10 (-161912834265274) false).map Grid.toRows)
private def box27031_12_gram4_left : Option (Grid 12) := box27031_12_gram4_leftRows.map Grid.ofRows
private theorem box27031_12_gram4_left_eq : splitChild? row27031Orientation.signs box27031_12_gram4_run0 0 0 0 10 (-161912834265274) false = box27031_12_gram4_left := by decide +kernel

private def box27031_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram4_run0 0 0 0 10 (-161912834265274) true).map Grid.toRows)
private def box27031_12_gram4_right : Option (Grid 12) := box27031_12_gram4_rightRows.map Grid.ofRows
private theorem box27031_12_gram4_right_eq : splitChild? row27031Orientation.signs box27031_12_gram4_run0 0 0 0 10 (-161912834265274) true = box27031_12_gram4_right := by decide +kernel

private def box27031_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram4_left.bind (run row27031Orientation.signs 32 0x50a1a3503250a13052105321a3502130521032105321215021305210321050a1a13021304231a350325021505210421050a1a13021303210a350215050a1a130a320a410))).map Grid.toRows)
private def box27031_12_gram5_run0 : Option (Grid 12) := box27031_12_gram5_run0Rows.map Grid.ofRows
private theorem box27031_12_gram5_run0_eq : (box27031_12_gram4_left.bind (run row27031Orientation.signs 32 0x50a1a3503250a13052105321a3502130521032105321215021305210321050a1a13021304231a350325021505210421050a1a13021303210a350215050a1a130a320a410)) = box27031_12_gram5_run0 := by decide +kernel

private def box27031_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram5_run0.bind (run row27031Orientation.signs 2 0x50a1a350))).map Grid.toRows)
private def box27031_12_gram5_run32 : Option (Grid 12) := box27031_12_gram5_run32Rows.map Grid.ofRows
private theorem box27031_12_gram5_run32_eq : (box27031_12_gram5_run0.bind (run row27031Orientation.signs 2 0x50a1a350)) = box27031_12_gram5_run32 := by decide +kernel

private theorem box27031_12_gram5_run : box27031_12_gram4_left.bind (run row27031Orientation.signs 34 0x50a1a3503250a13052105321a3502130521032105321215021305210321050a1a13021304231a350325021505210421050a1a13021303210a350215050a1a130a320a410) = box27031_12_gram5_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x50a1a3503250a13052105321a3502130521032105321215021305210321050a1a13021304231a350325021505210421050a1a13021303210a350215050a1a130a320a410 box27031_12_gram5_run0_eq (box27031_12_gram5_run32_eq)

private def box27031_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram5_run32 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27031_12_gram5_left : Option (Grid 12) := box27031_12_gram5_leftRows.map Grid.ofRows
private theorem box27031_12_gram5_left_eq : splitChild? row27031Orientation.signs box27031_12_gram5_run32 0 0 0 7 (72088758595503) false = box27031_12_gram5_left := by decide +kernel

private def box27031_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram5_run32 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27031_12_gram5_right : Option (Grid 12) := box27031_12_gram5_rightRows.map Grid.ofRows
private theorem box27031_12_gram5_right_eq : splitChild? row27031Orientation.signs box27031_12_gram5_run32 0 0 0 7 (72088758595503) true = box27031_12_gram5_right := by decide +kernel

private def box27031_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram5_left.bind (run row27031Orientation.signs 3 0x10a5507275a0))).map Grid.toRows)
private def box27031_12_gram6_run0 : Option (Grid 12) := box27031_12_gram6_run0Rows.map Grid.ofRows
private theorem box27031_12_gram6_run0_eq : (box27031_12_gram5_left.bind (run row27031Orientation.signs 3 0x10a5507275a0)) = box27031_12_gram6_run0 := by decide +kernel

private theorem box27031_12_gram6_run : box27031_12_gram5_left.bind (run row27031Orientation.signs 3 0x10a5507275a0) = box27031_12_gram6_run0 :=
  box27031_12_gram6_run0_eq

def box27031_12_gram6 : Tree 12 := .close 3 0x10a5507275a0
private theorem box27031_12_gram6_checked : box27031_12_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram6_run (by decide +kernel)

private def box27031_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram5_right.bind (run row27031Orientation.signs 32 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a130213052105321a350325021502130521050a1532132502150a13021305210))).map Grid.toRows)
private def box27031_12_gram7_run0 : Option (Grid 12) := box27031_12_gram7_run0Rows.map Grid.ofRows
private theorem box27031_12_gram7_run0_eq : (box27031_12_gram5_right.bind (run row27031Orientation.signs 32 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a130213052105321a350325021502130521050a1532132502150a13021305210)) = box27031_12_gram7_run0 := by decide +kernel

private def box27031_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram7_run0.bind (run row27031Orientation.signs 32 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a350))).map Grid.toRows)
private def box27031_12_gram7_run32 : Option (Grid 12) := box27031_12_gram7_run32Rows.map Grid.ofRows
private theorem box27031_12_gram7_run32_eq : (box27031_12_gram7_run0.bind (run row27031Orientation.signs 32 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a350)) = box27031_12_gram7_run32 := by decide +kernel

private def box27031_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram7_run32.bind (run row27031Orientation.signs 29 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321))).map Grid.toRows)
private def box27031_12_gram7_run64 : Option (Grid 12) := box27031_12_gram7_run64Rows.map Grid.ofRows
private theorem box27031_12_gram7_run64_eq : (box27031_12_gram7_run32.bind (run row27031Orientation.signs 29 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321)) = box27031_12_gram7_run64 := by decide +kernel

private theorem box27031_12_gram7_run : box27031_12_gram5_right.bind (run row27031Orientation.signs 93 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a130213052105321a350325021502130521050a1532132502150a13021305210) = box27031_12_gram7_run64 :=
  run_from_eq row27031Orientation.signs 32 61 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a130213052105321a350325021502130521050a1532132502150a13021305210 box27031_12_gram7_run0_eq (run_from_eq row27031Orientation.signs 32 29 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a350 box27031_12_gram7_run32_eq (box27031_12_gram7_run64_eq))

private def box27031_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram7_run64 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram7_left : Option (Grid 12) := box27031_12_gram7_leftRows.map Grid.ofRows
private theorem box27031_12_gram7_left_eq : splitChild? row27031Orientation.signs box27031_12_gram7_run64 0 0 4 7 (-163089952817595) false = box27031_12_gram7_left := by decide +kernel

private def box27031_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram7_run64 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram7_right : Option (Grid 12) := box27031_12_gram7_rightRows.map Grid.ofRows
private theorem box27031_12_gram7_right_eq : splitChild? row27031Orientation.signs box27031_12_gram7_run64 0 0 4 7 (-163089952817595) true = box27031_12_gram7_right := by decide +kernel

private def box27031_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram7_left.bind (run row27031Orientation.signs 13 0x2140213042a7a253a341a4315321a35032502150a13021305210))).map Grid.toRows)
private def box27031_12_gram8_run0 : Option (Grid 12) := box27031_12_gram8_run0Rows.map Grid.ofRows
private theorem box27031_12_gram8_run0_eq : (box27031_12_gram7_left.bind (run row27031Orientation.signs 13 0x2140213042a7a253a341a4315321a35032502150a13021305210)) = box27031_12_gram8_run0 := by decide +kernel

private theorem box27031_12_gram8_run : box27031_12_gram7_left.bind (run row27031Orientation.signs 13 0x2140213042a7a253a341a4315321a35032502150a13021305210) = box27031_12_gram8_run0 :=
  box27031_12_gram8_run0_eq

def box27031_12_gram8 : Tree 12 := .close 13 0x2140213042a7a253a341a4315321a35032502150a13021305210
private theorem box27031_12_gram8_checked : box27031_12_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram8_run (by decide +kernel)

private def box27031_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram7_right.bind (run row27031Orientation.signs 5 0xa472a471714071204210))).map Grid.toRows)
private def box27031_12_gram9_run0 : Option (Grid 12) := box27031_12_gram9_run0Rows.map Grid.ofRows
private theorem box27031_12_gram9_run0_eq : (box27031_12_gram7_right.bind (run row27031Orientation.signs 5 0xa472a471714071204210)) = box27031_12_gram9_run0 := by decide +kernel

private theorem box27031_12_gram9_run : box27031_12_gram7_right.bind (run row27031Orientation.signs 5 0xa472a471714071204210) = box27031_12_gram9_run0 :=
  box27031_12_gram9_run0_eq

def box27031_12_gram9 : Tree 12 := .close 5 0xa472a471714071204210
private theorem box27031_12_gram9_checked : box27031_12_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram9_run (by decide +kernel)

def box27031_12_gram7 : Tree 12 := .split 93 0x42a750a1a4315321a35032502150a1302130a210521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a1302130521050a15321a35032502150a1302130521050a15321a3503250a130213052105321a350325021502130521050a1532132502150a13021305210 4 7 (-163089952817595) box27031_12_gram8 box27031_12_gram9
private theorem box27031_12_gram7_checked : box27031_12_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram7_run box27031_12_gram7_left_eq box27031_12_gram7_right_eq box27031_12_gram8_checked box27031_12_gram9_checked

def box27031_12_gram5 : Tree 12 := .split 34 0x50a1a3503250a13052105321a3502130521032105321215021305210321050a1a13021304231a350325021505210421050a1a13021303210a350215050a1a130a320a410 0 7 (72088758595503) box27031_12_gram6 box27031_12_gram7
private theorem box27031_12_gram5_checked : box27031_12_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram5_run box27031_12_gram5_left_eq box27031_12_gram5_right_eq box27031_12_gram6_checked box27031_12_gram7_checked

private theorem box27031_12_gram10_run : box27031_12_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram4_right

private def box27031_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram4_right 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27031_12_gram10_left : Option (Grid 12) := box27031_12_gram10_leftRows.map Grid.ofRows
private theorem box27031_12_gram10_left_eq : splitChild? row27031Orientation.signs box27031_12_gram4_right 0 0 0 7 (72088758595503) false = box27031_12_gram10_left := by decide +kernel

private def box27031_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram4_right 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27031_12_gram10_right : Option (Grid 12) := box27031_12_gram10_rightRows.map Grid.ofRows
private theorem box27031_12_gram10_right_eq : splitChild? row27031Orientation.signs box27031_12_gram4_right 0 0 0 7 (72088758595503) true = box27031_12_gram10_right := by decide +kernel

private theorem box27031_12_gram11_run : box27031_12_gram10_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram10_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram10_left

private def box27031_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram10_left 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram11_left : Option (Grid 12) := box27031_12_gram11_leftRows.map Grid.ofRows
private theorem box27031_12_gram11_left_eq : splitChild? row27031Orientation.signs box27031_12_gram10_left 0 0 4 7 (-163089952817595) false = box27031_12_gram11_left := by decide +kernel

private def box27031_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram10_left 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram11_right : Option (Grid 12) := box27031_12_gram11_rightRows.map Grid.ofRows
private theorem box27031_12_gram11_right_eq : splitChild? row27031Orientation.signs box27031_12_gram10_left 0 0 4 7 (-163089952817595) true = box27031_12_gram11_right := by decide +kernel

private def box27031_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram11_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_12_gram12_run0 : Option (Grid 12) := box27031_12_gram12_run0Rows.map Grid.ofRows
private theorem box27031_12_gram12_run0_eq : (box27031_12_gram11_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_12_gram12_run0 := by decide +kernel

private theorem box27031_12_gram12_run : box27031_12_gram11_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_12_gram12_run0 :=
  box27031_12_gram12_run0_eq

private def box27031_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram12_run0 0 0 0 10 (-138573976433591) false).map Grid.toRows)
private def box27031_12_gram12_left : Option (Grid 12) := box27031_12_gram12_leftRows.map Grid.ofRows
private theorem box27031_12_gram12_left_eq : splitChild? row27031Orientation.signs box27031_12_gram12_run0 0 0 0 10 (-138573976433591) false = box27031_12_gram12_left := by decide +kernel

private def box27031_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram12_run0 0 0 0 10 (-138573976433591) true).map Grid.toRows)
private def box27031_12_gram12_right : Option (Grid 12) := box27031_12_gram12_rightRows.map Grid.ofRows
private theorem box27031_12_gram12_right_eq : splitChild? row27031Orientation.signs box27031_12_gram12_run0 0 0 0 10 (-138573976433591) true = box27031_12_gram12_right := by decide +kernel

private def box27031_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram12_left.bind (run row27031Orientation.signs 2 0x50a1a130))).map Grid.toRows)
private def box27031_12_gram13_run0 : Option (Grid 12) := box27031_12_gram13_run0Rows.map Grid.ofRows
private theorem box27031_12_gram13_run0_eq : (box27031_12_gram12_left.bind (run row27031Orientation.signs 2 0x50a1a130)) = box27031_12_gram13_run0 := by decide +kernel

private theorem box27031_12_gram13_run : box27031_12_gram12_left.bind (run row27031Orientation.signs 2 0x50a1a130) = box27031_12_gram13_run0 :=
  box27031_12_gram13_run0_eq

private def box27031_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram13_run0 0 0 0 7 (49338460039980) false).map Grid.toRows)
private def box27031_12_gram13_left : Option (Grid 12) := box27031_12_gram13_leftRows.map Grid.ofRows
private theorem box27031_12_gram13_left_eq : splitChild? row27031Orientation.signs box27031_12_gram13_run0 0 0 0 7 (49338460039980) false = box27031_12_gram13_left := by decide +kernel

private def box27031_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram13_run0 0 0 0 7 (49338460039980) true).map Grid.toRows)
private def box27031_12_gram13_right : Option (Grid 12) := box27031_12_gram13_rightRows.map Grid.ofRows
private theorem box27031_12_gram13_right_eq : splitChild? row27031Orientation.signs box27031_12_gram13_run0 0 0 0 7 (49338460039980) true = box27031_12_gram13_right := by decide +kernel

private def box27031_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram13_left.bind (run row27031Orientation.signs 3 0xa75275a0a270))).map Grid.toRows)
private def box27031_12_gram14_run0 : Option (Grid 12) := box27031_12_gram14_run0Rows.map Grid.ofRows
private theorem box27031_12_gram14_run0_eq : (box27031_12_gram13_left.bind (run row27031Orientation.signs 3 0xa75275a0a270)) = box27031_12_gram14_run0 := by decide +kernel

private theorem box27031_12_gram14_run : box27031_12_gram13_left.bind (run row27031Orientation.signs 3 0xa75275a0a270) = box27031_12_gram14_run0 :=
  box27031_12_gram14_run0_eq

def box27031_12_gram14 : Tree 12 := .close 3 0xa75275a0a270
private theorem box27031_12_gram14_checked : box27031_12_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram14_run (by decide +kernel)

private def box27031_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram13_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_12_gram15_run0 : Option (Grid 12) := box27031_12_gram15_run0Rows.map Grid.ofRows
private theorem box27031_12_gram15_run0_eq : (box27031_12_gram13_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_12_gram15_run0 := by decide +kernel

private theorem box27031_12_gram15_run : box27031_12_gram13_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_12_gram15_run0 :=
  box27031_12_gram15_run0_eq

private def box27031_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram15_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram15_left : Option (Grid 12) := box27031_12_gram15_leftRows.map Grid.ofRows
private theorem box27031_12_gram15_left_eq : splitChild? row27031Orientation.signs box27031_12_gram15_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram15_left := by decide +kernel

private def box27031_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram15_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram15_right : Option (Grid 12) := box27031_12_gram15_rightRows.map Grid.ofRows
private theorem box27031_12_gram15_right_eq : splitChild? row27031Orientation.signs box27031_12_gram15_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram15_right := by decide +kernel

private def box27031_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram15_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194))).map Grid.toRows)
private def box27031_12_gram16_run0 : Option (Grid 12) := box27031_12_gram16_run0Rows.map Grid.ofRows
private theorem box27031_12_gram16_run0_eq : (box27031_12_gram15_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194)) = box27031_12_gram16_run0 := by decide +kernel

private theorem box27031_12_gram16_run : box27031_12_gram15_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194) = box27031_12_gram16_run0 :=
  box27031_12_gram16_run0_eq

def box27031_12_gram16 : Tree 12 := .close 7 0xa752754154a0a4707140a4977194
private theorem box27031_12_gram16_checked : box27031_12_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram16_run (by decide +kernel)

private def box27031_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_12_gram17_run0 : Option (Grid 12) := box27031_12_gram17_run0Rows.map Grid.ofRows
private theorem box27031_12_gram17_run0_eq : (box27031_12_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_12_gram17_run0 := by decide +kernel

private theorem box27031_12_gram17_run : box27031_12_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_12_gram17_run0 :=
  box27031_12_gram17_run0_eq

def box27031_12_gram17 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_12_gram17_checked : box27031_12_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram17_run (by decide +kernel)

def box27031_12_gram15 : Tree 12 := .split 1 0xa270 4 7 (-185840251373118) box27031_12_gram16 box27031_12_gram17
private theorem box27031_12_gram15_checked : box27031_12_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram15_run box27031_12_gram15_left_eq box27031_12_gram15_right_eq box27031_12_gram16_checked box27031_12_gram17_checked

def box27031_12_gram13 : Tree 12 := .split 2 0x50a1a130 0 7 (49338460039980) box27031_12_gram14 box27031_12_gram15
private theorem box27031_12_gram13_checked : box27031_12_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram13_run box27031_12_gram13_left_eq box27031_12_gram13_right_eq box27031_12_gram14_checked box27031_12_gram15_checked

private def box27031_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram12_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_12_gram18_run0 : Option (Grid 12) := box27031_12_gram18_run0Rows.map Grid.ofRows
private theorem box27031_12_gram18_run0_eq : (box27031_12_gram12_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_12_gram18_run0 := by decide +kernel

private theorem box27031_12_gram18_run : box27031_12_gram12_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_12_gram18_run0 :=
  box27031_12_gram18_run0_eq

private def box27031_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram18_run0 0 0 0 7 (49338460039980) false).map Grid.toRows)
private def box27031_12_gram18_left : Option (Grid 12) := box27031_12_gram18_leftRows.map Grid.ofRows
private theorem box27031_12_gram18_left_eq : splitChild? row27031Orientation.signs box27031_12_gram18_run0 0 0 0 7 (49338460039980) false = box27031_12_gram18_left := by decide +kernel

private def box27031_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram18_run0 0 0 0 7 (49338460039980) true).map Grid.toRows)
private def box27031_12_gram18_right : Option (Grid 12) := box27031_12_gram18_rightRows.map Grid.ofRows
private theorem box27031_12_gram18_right_eq : splitChild? row27031Orientation.signs box27031_12_gram18_run0 0 0 0 7 (49338460039980) true = box27031_12_gram18_right := by decide +kernel

private def box27031_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram18_left.bind (run row27031Orientation.signs 6 0x9072325092a752a750a7a270))).map Grid.toRows)
private def box27031_12_gram19_run0 : Option (Grid 12) := box27031_12_gram19_run0Rows.map Grid.ofRows
private theorem box27031_12_gram19_run0_eq : (box27031_12_gram18_left.bind (run row27031Orientation.signs 6 0x9072325092a752a750a7a270)) = box27031_12_gram19_run0 := by decide +kernel

private theorem box27031_12_gram19_run : box27031_12_gram18_left.bind (run row27031Orientation.signs 6 0x9072325092a752a750a7a270) = box27031_12_gram19_run0 :=
  box27031_12_gram19_run0_eq

private def box27031_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram19_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram19_left : Option (Grid 12) := box27031_12_gram19_leftRows.map Grid.ofRows
private theorem box27031_12_gram19_left_eq : splitChild? row27031Orientation.signs box27031_12_gram19_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram19_left := by decide +kernel

private def box27031_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram19_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram19_right : Option (Grid 12) := box27031_12_gram19_rightRows.map Grid.ofRows
private theorem box27031_12_gram19_right_eq : splitChild? row27031Orientation.signs box27031_12_gram19_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram19_right := by decide +kernel

private def box27031_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram19_left.bind (run row27031Orientation.signs 11 0x90319321927091702170934071407194917490747140))).map Grid.toRows)
private def box27031_12_gram20_run0 : Option (Grid 12) := box27031_12_gram20_run0Rows.map Grid.ofRows
private theorem box27031_12_gram20_run0_eq : (box27031_12_gram19_left.bind (run row27031Orientation.signs 11 0x90319321927091702170934071407194917490747140)) = box27031_12_gram20_run0 := by decide +kernel

private theorem box27031_12_gram20_run : box27031_12_gram19_left.bind (run row27031Orientation.signs 11 0x90319321927091702170934071407194917490747140) = box27031_12_gram20_run0 :=
  box27031_12_gram20_run0_eq

def box27031_12_gram20 : Tree 12 := .close 11 0x90319321927091702170934071407194917490747140
private theorem box27031_12_gram20_checked : box27031_12_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram20_run (by decide +kernel)

private def box27031_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram19_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_12_gram21_run0 : Option (Grid 12) := box27031_12_gram21_run0Rows.map Grid.ofRows
private theorem box27031_12_gram21_run0_eq : (box27031_12_gram19_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_12_gram21_run0 := by decide +kernel

private theorem box27031_12_gram21_run : box27031_12_gram19_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_12_gram21_run0 :=
  box27031_12_gram21_run0_eq

def box27031_12_gram21 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_12_gram21_checked : box27031_12_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram21_run (by decide +kernel)

def box27031_12_gram19 : Tree 12 := .split 6 0x9072325092a752a750a7a270 4 7 (-185840251373118) box27031_12_gram20 box27031_12_gram21
private theorem box27031_12_gram19_checked : box27031_12_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram19_run box27031_12_gram19_left_eq box27031_12_gram19_right_eq box27031_12_gram20_checked box27031_12_gram21_checked

private theorem box27031_12_gram22_run : box27031_12_gram18_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram18_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram18_right

private def box27031_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram18_right 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram22_left : Option (Grid 12) := box27031_12_gram22_leftRows.map Grid.ofRows
private theorem box27031_12_gram22_left_eq : splitChild? row27031Orientation.signs box27031_12_gram18_right 0 0 4 7 (-185840251373118) false = box27031_12_gram22_left := by decide +kernel

private def box27031_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram18_right 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram22_right : Option (Grid 12) := box27031_12_gram22_rightRows.map Grid.ofRows
private theorem box27031_12_gram22_right_eq : splitChild? row27031Orientation.signs box27031_12_gram18_right 0 0 4 7 (-185840251373118) true = box27031_12_gram22_right := by decide +kernel

private def box27031_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram22_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_12_gram23_run0 : Option (Grid 12) := box27031_12_gram23_run0Rows.map Grid.ofRows
private theorem box27031_12_gram23_run0_eq : (box27031_12_gram22_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_12_gram23_run0 := by decide +kernel

private theorem box27031_12_gram23_run : box27031_12_gram22_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_12_gram23_run0 :=
  box27031_12_gram23_run0_eq

def box27031_12_gram23 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_12_gram23_checked : box27031_12_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram23_run (by decide +kernel)

private def box27031_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram22_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_12_gram24_run0 : Option (Grid 12) := box27031_12_gram24_run0Rows.map Grid.ofRows
private theorem box27031_12_gram24_run0_eq : (box27031_12_gram22_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_12_gram24_run0 := by decide +kernel

private theorem box27031_12_gram24_run : box27031_12_gram22_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_12_gram24_run0 :=
  box27031_12_gram24_run0_eq

def box27031_12_gram24 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_12_gram24_checked : box27031_12_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram24_run (by decide +kernel)

def box27031_12_gram22 : Tree 12 := .split 0 0x0 4 7 (-185840251373118) box27031_12_gram23 box27031_12_gram24
private theorem box27031_12_gram22_checked : box27031_12_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram22_run box27031_12_gram22_left_eq box27031_12_gram22_right_eq box27031_12_gram23_checked box27031_12_gram24_checked

def box27031_12_gram18 : Tree 12 := .split 1 0xa130 0 7 (49338460039980) box27031_12_gram19 box27031_12_gram22
private theorem box27031_12_gram18_checked : box27031_12_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram18_run box27031_12_gram18_left_eq box27031_12_gram18_right_eq box27031_12_gram19_checked box27031_12_gram22_checked

def box27031_12_gram12 : Tree 12 := .split 2 0xa4977194 0 10 (-138573976433591) box27031_12_gram13 box27031_12_gram18
private theorem box27031_12_gram12_checked : box27031_12_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram12_run box27031_12_gram12_left_eq box27031_12_gram12_right_eq box27031_12_gram13_checked box27031_12_gram18_checked

private theorem box27031_12_gram25_run : box27031_12_gram11_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram11_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram11_right

private def box27031_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram11_right 0 0 0 10 (-138573976433591) false).map Grid.toRows)
private def box27031_12_gram25_left : Option (Grid 12) := box27031_12_gram25_leftRows.map Grid.ofRows
private theorem box27031_12_gram25_left_eq : splitChild? row27031Orientation.signs box27031_12_gram11_right 0 0 0 10 (-138573976433591) false = box27031_12_gram25_left := by decide +kernel

private def box27031_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram11_right 0 0 0 10 (-138573976433591) true).map Grid.toRows)
private def box27031_12_gram25_right : Option (Grid 12) := box27031_12_gram25_rightRows.map Grid.ofRows
private theorem box27031_12_gram25_right_eq : splitChild? row27031Orientation.signs box27031_12_gram11_right 0 0 0 10 (-138573976433591) true = box27031_12_gram25_right := by decide +kernel

private def box27031_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram25_left.bind (run row27031Orientation.signs 17 0x753175407340714073107143734173a0a34071a454a150a171a0a470a430a130a410))).map Grid.toRows)
private def box27031_12_gram26_run0 : Option (Grid 12) := box27031_12_gram26_run0Rows.map Grid.ofRows
private theorem box27031_12_gram26_run0_eq : (box27031_12_gram25_left.bind (run row27031Orientation.signs 17 0x753175407340714073107143734173a0a34071a454a150a171a0a470a430a130a410)) = box27031_12_gram26_run0 := by decide +kernel

private theorem box27031_12_gram26_run : box27031_12_gram25_left.bind (run row27031Orientation.signs 17 0x753175407340714073107143734173a0a34071a454a150a171a0a470a430a130a410) = box27031_12_gram26_run0 :=
  box27031_12_gram26_run0_eq

def box27031_12_gram26 : Tree 12 := .close 17 0x753175407340714073107143734173a0a34071a454a150a171a0a470a430a130a410
private theorem box27031_12_gram26_checked : box27031_12_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram26_run (by decide +kernel)

private def box27031_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram25_right.bind (run row27031Orientation.signs 4 0xa270a430a130a410))).map Grid.toRows)
private def box27031_12_gram27_run0 : Option (Grid 12) := box27031_12_gram27_run0Rows.map Grid.ofRows
private theorem box27031_12_gram27_run0_eq : (box27031_12_gram25_right.bind (run row27031Orientation.signs 4 0xa270a430a130a410)) = box27031_12_gram27_run0 := by decide +kernel

private theorem box27031_12_gram27_run : box27031_12_gram25_right.bind (run row27031Orientation.signs 4 0xa270a430a130a410) = box27031_12_gram27_run0 :=
  box27031_12_gram27_run0_eq

private def box27031_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram27_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram27_left : Option (Grid 12) := box27031_12_gram27_leftRows.map Grid.ofRows
private theorem box27031_12_gram27_left_eq : splitChild? row27031Orientation.signs box27031_12_gram27_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram27_left := by decide +kernel

private def box27031_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram27_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram27_right : Option (Grid 12) := box27031_12_gram27_rightRows.map Grid.ofRows
private theorem box27031_12_gram27_right_eq : splitChild? row27031Orientation.signs box27031_12_gram27_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram27_right := by decide +kernel

private def box27031_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram27_left.bind (run row27031Orientation.signs 11 0x7130731071a4a174734173a0a470a42042a771947140))).map Grid.toRows)
private def box27031_12_gram28_run0 : Option (Grid 12) := box27031_12_gram28_run0Rows.map Grid.ofRows
private theorem box27031_12_gram28_run0_eq : (box27031_12_gram27_left.bind (run row27031Orientation.signs 11 0x7130731071a4a174734173a0a470a42042a771947140)) = box27031_12_gram28_run0 := by decide +kernel

private theorem box27031_12_gram28_run : box27031_12_gram27_left.bind (run row27031Orientation.signs 11 0x7130731071a4a174734173a0a470a42042a771947140) = box27031_12_gram28_run0 :=
  box27031_12_gram28_run0_eq

def box27031_12_gram28 : Tree 12 := .close 11 0x7130731071a4a174734173a0a470a42042a771947140
private theorem box27031_12_gram28_checked : box27031_12_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram28_run (by decide +kernel)

private def box27031_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram27_right.bind (run row27031Orientation.signs 7 0x7130731073a471a4a174a4707340))).map Grid.toRows)
private def box27031_12_gram29_run0 : Option (Grid 12) := box27031_12_gram29_run0Rows.map Grid.ofRows
private theorem box27031_12_gram29_run0_eq : (box27031_12_gram27_right.bind (run row27031Orientation.signs 7 0x7130731073a471a4a174a4707340)) = box27031_12_gram29_run0 := by decide +kernel

private theorem box27031_12_gram29_run : box27031_12_gram27_right.bind (run row27031Orientation.signs 7 0x7130731073a471a4a174a4707340) = box27031_12_gram29_run0 :=
  box27031_12_gram29_run0_eq

def box27031_12_gram29 : Tree 12 := .close 7 0x7130731073a471a4a174a4707340
private theorem box27031_12_gram29_checked : box27031_12_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram29_run (by decide +kernel)

def box27031_12_gram27 : Tree 12 := .split 4 0xa270a430a130a410 4 7 (-140339654262072) box27031_12_gram28 box27031_12_gram29
private theorem box27031_12_gram27_checked : box27031_12_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram27_run box27031_12_gram27_left_eq box27031_12_gram27_right_eq box27031_12_gram28_checked box27031_12_gram29_checked

def box27031_12_gram25 : Tree 12 := .split 0 0x0 0 10 (-138573976433591) box27031_12_gram26 box27031_12_gram27
private theorem box27031_12_gram25_checked : box27031_12_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram25_run box27031_12_gram25_left_eq box27031_12_gram25_right_eq box27031_12_gram26_checked box27031_12_gram27_checked

def box27031_12_gram11 : Tree 12 := .split 0 0x0 4 7 (-163089952817595) box27031_12_gram12 box27031_12_gram25
private theorem box27031_12_gram11_checked : box27031_12_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram11_run box27031_12_gram11_left_eq box27031_12_gram11_right_eq box27031_12_gram12_checked box27031_12_gram25_checked

private def box27031_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram10_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_12_gram30_run0 : Option (Grid 12) := box27031_12_gram30_run0Rows.map Grid.ofRows
private theorem box27031_12_gram30_run0_eq : (box27031_12_gram10_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_12_gram30_run0 := by decide +kernel

private theorem box27031_12_gram30_run : box27031_12_gram10_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_12_gram30_run0 :=
  box27031_12_gram30_run0_eq

private def box27031_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram30_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram30_left : Option (Grid 12) := box27031_12_gram30_leftRows.map Grid.ofRows
private theorem box27031_12_gram30_left_eq : splitChild? row27031Orientation.signs box27031_12_gram30_run0 0 0 4 7 (-163089952817595) false = box27031_12_gram30_left := by decide +kernel

private def box27031_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram30_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram30_right : Option (Grid 12) := box27031_12_gram30_rightRows.map Grid.ofRows
private theorem box27031_12_gram30_right_eq : splitChild? row27031Orientation.signs box27031_12_gram30_run0 0 0 4 7 (-163089952817595) true = box27031_12_gram30_right := by decide +kernel

private def box27031_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram30_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_12_gram31_run0 : Option (Grid 12) := box27031_12_gram31_run0Rows.map Grid.ofRows
private theorem box27031_12_gram31_run0_eq : (box27031_12_gram30_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_12_gram31_run0 := by decide +kernel

private theorem box27031_12_gram31_run : box27031_12_gram30_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_12_gram31_run0 :=
  box27031_12_gram31_run0_eq

private def box27031_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram31_run0 0 0 0 10 (-138573976433591) false).map Grid.toRows)
private def box27031_12_gram31_left : Option (Grid 12) := box27031_12_gram31_leftRows.map Grid.ofRows
private theorem box27031_12_gram31_left_eq : splitChild? row27031Orientation.signs box27031_12_gram31_run0 0 0 0 10 (-138573976433591) false = box27031_12_gram31_left := by decide +kernel

private def box27031_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram31_run0 0 0 0 10 (-138573976433591) true).map Grid.toRows)
private def box27031_12_gram31_right : Option (Grid 12) := box27031_12_gram31_rightRows.map Grid.ofRows
private theorem box27031_12_gram31_right_eq : splitChild? row27031Orientation.signs box27031_12_gram31_run0 0 0 0 10 (-138573976433591) true = box27031_12_gram31_right := by decide +kernel

private def box27031_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram31_left.bind (run row27031Orientation.signs 2 0xa130a310))).map Grid.toRows)
private def box27031_12_gram32_run0 : Option (Grid 12) := box27031_12_gram32_run0Rows.map Grid.ofRows
private theorem box27031_12_gram32_run0_eq : (box27031_12_gram31_left.bind (run row27031Orientation.signs 2 0xa130a310)) = box27031_12_gram32_run0 := by decide +kernel

private theorem box27031_12_gram32_run : box27031_12_gram31_left.bind (run row27031Orientation.signs 2 0xa130a310) = box27031_12_gram32_run0 :=
  box27031_12_gram32_run0_eq

private def box27031_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram32_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram32_left : Option (Grid 12) := box27031_12_gram32_leftRows.map Grid.ofRows
private theorem box27031_12_gram32_left_eq : splitChild? row27031Orientation.signs box27031_12_gram32_run0 0 0 0 7 (94839057151026) false = box27031_12_gram32_left := by decide +kernel

private def box27031_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram32_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram32_right : Option (Grid 12) := box27031_12_gram32_rightRows.map Grid.ofRows
private theorem box27031_12_gram32_right_eq : splitChild? row27031Orientation.signs box27031_12_gram32_run0 0 0 0 7 (94839057151026) true = box27031_12_gram32_right := by decide +kernel

private theorem box27031_12_gram33_run : box27031_12_gram32_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram32_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram32_left

private def box27031_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram32_left 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram33_left : Option (Grid 12) := box27031_12_gram33_leftRows.map Grid.ofRows
private theorem box27031_12_gram33_left_eq : splitChild? row27031Orientation.signs box27031_12_gram32_left 0 0 4 7 (-185840251373118) false = box27031_12_gram33_left := by decide +kernel

private def box27031_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram32_left 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram33_right : Option (Grid 12) := box27031_12_gram33_rightRows.map Grid.ofRows
private theorem box27031_12_gram33_right_eq : splitChild? row27031Orientation.signs box27031_12_gram32_left 0 0 4 7 (-185840251373118) true = box27031_12_gram33_right := by decide +kernel

private def box27031_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram33_left.bind (run row27031Orientation.signs 12 0xa341a470a3707340a410a197a974917473417140a4977194))).map Grid.toRows)
private def box27031_12_gram34_run0 : Option (Grid 12) := box27031_12_gram34_run0Rows.map Grid.ofRows
private theorem box27031_12_gram34_run0_eq : (box27031_12_gram33_left.bind (run row27031Orientation.signs 12 0xa341a470a3707340a410a197a974917473417140a4977194)) = box27031_12_gram34_run0 := by decide +kernel

private theorem box27031_12_gram34_run : box27031_12_gram33_left.bind (run row27031Orientation.signs 12 0xa341a470a3707340a410a197a974917473417140a4977194) = box27031_12_gram34_run0 :=
  box27031_12_gram34_run0_eq

def box27031_12_gram34 : Tree 12 := .close 12 0xa341a470a3707340a410a197a974917473417140a4977194
private theorem box27031_12_gram34_checked : box27031_12_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram34_run (by decide +kernel)

private def box27031_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram33_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_12_gram35_run0 : Option (Grid 12) := box27031_12_gram35_run0Rows.map Grid.ofRows
private theorem box27031_12_gram35_run0_eq : (box27031_12_gram33_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_12_gram35_run0 := by decide +kernel

private theorem box27031_12_gram35_run : box27031_12_gram33_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_12_gram35_run0 :=
  box27031_12_gram35_run0_eq

def box27031_12_gram35 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_12_gram35_checked : box27031_12_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram35_run (by decide +kernel)

def box27031_12_gram33 : Tree 12 := .split 0 0x0 4 7 (-185840251373118) box27031_12_gram34 box27031_12_gram35
private theorem box27031_12_gram33_checked : box27031_12_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram33_run box27031_12_gram33_left_eq box27031_12_gram33_right_eq box27031_12_gram34_checked box27031_12_gram35_checked

private def box27031_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram32_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270))).map Grid.toRows)
private def box27031_12_gram36_run0 : Option (Grid 12) := box27031_12_gram36_run0Rows.map Grid.ofRows
private theorem box27031_12_gram36_run0_eq : (box27031_12_gram32_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270)) = box27031_12_gram36_run0 := by decide +kernel

private theorem box27031_12_gram36_run : box27031_12_gram32_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270) = box27031_12_gram36_run0 :=
  box27031_12_gram36_run0_eq

private def box27031_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram36_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram36_left : Option (Grid 12) := box27031_12_gram36_leftRows.map Grid.ofRows
private theorem box27031_12_gram36_left_eq : splitChild? row27031Orientation.signs box27031_12_gram36_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram36_left := by decide +kernel

private def box27031_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram36_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram36_right : Option (Grid 12) := box27031_12_gram36_rightRows.map Grid.ofRows
private theorem box27031_12_gram36_right_eq : splitChild? row27031Orientation.signs box27031_12_gram36_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram36_right := by decide +kernel

private def box27031_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram36_left.bind (run row27031Orientation.signs 16 0x709490439310907292a1a97193419031213091749071934132a0719491747140))).map Grid.toRows)
private def box27031_12_gram37_run0 : Option (Grid 12) := box27031_12_gram37_run0Rows.map Grid.ofRows
private theorem box27031_12_gram37_run0_eq : (box27031_12_gram36_left.bind (run row27031Orientation.signs 16 0x709490439310907292a1a97193419031213091749071934132a0719491747140)) = box27031_12_gram37_run0 := by decide +kernel

private theorem box27031_12_gram37_run : box27031_12_gram36_left.bind (run row27031Orientation.signs 16 0x709490439310907292a1a97193419031213091749071934132a0719491747140) = box27031_12_gram37_run0 :=
  box27031_12_gram37_run0_eq

def box27031_12_gram37 : Tree 12 := .close 16 0x709490439310907292a1a97193419031213091749071934132a0719491747140
private theorem box27031_12_gram37_checked : box27031_12_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram37_run (by decide +kernel)

private def box27031_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram36_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a3707340a1409174a47173417140))).map Grid.toRows)
private def box27031_12_gram38_run0 : Option (Grid 12) := box27031_12_gram38_run0Rows.map Grid.ofRows
private theorem box27031_12_gram38_run0_eq : (box27031_12_gram36_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a3707340a1409174a47173417140)) = box27031_12_gram38_run0 := by decide +kernel

private theorem box27031_12_gram38_run : box27031_12_gram36_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a3707340a1409174a47173417140) = box27031_12_gram38_run0 :=
  box27031_12_gram38_run0_eq

def box27031_12_gram38 : Tree 12 := .close 16 0x90439372907292a1a9719071934173a032a0a3707340a1409174a47173417140
private theorem box27031_12_gram38_checked : box27031_12_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram38_run (by decide +kernel)

def box27031_12_gram36 : Tree 12 := .split 4 0x2130a32032a0a270 4 7 (-185840251373118) box27031_12_gram37 box27031_12_gram38
private theorem box27031_12_gram36_checked : box27031_12_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram36_run box27031_12_gram36_left_eq box27031_12_gram36_right_eq box27031_12_gram37_checked box27031_12_gram38_checked

def box27031_12_gram32 : Tree 12 := .split 2 0xa130a310 0 7 (94839057151026) box27031_12_gram33 box27031_12_gram36
private theorem box27031_12_gram32_checked : box27031_12_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram32_run box27031_12_gram32_left_eq box27031_12_gram32_right_eq box27031_12_gram33_checked box27031_12_gram36_checked

private def box27031_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram31_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_12_gram39_run0 : Option (Grid 12) := box27031_12_gram39_run0Rows.map Grid.ofRows
private theorem box27031_12_gram39_run0_eq : (box27031_12_gram31_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_12_gram39_run0 := by decide +kernel

private theorem box27031_12_gram39_run : box27031_12_gram31_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_12_gram39_run0 :=
  box27031_12_gram39_run0_eq

private def box27031_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram39_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram39_left : Option (Grid 12) := box27031_12_gram39_leftRows.map Grid.ofRows
private theorem box27031_12_gram39_left_eq : splitChild? row27031Orientation.signs box27031_12_gram39_run0 0 0 0 7 (94839057151026) false = box27031_12_gram39_left := by decide +kernel

private def box27031_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram39_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram39_right : Option (Grid 12) := box27031_12_gram39_rightRows.map Grid.ofRows
private theorem box27031_12_gram39_right_eq : splitChild? row27031Orientation.signs box27031_12_gram39_run0 0 0 0 7 (94839057151026) true = box27031_12_gram39_right := by decide +kernel

private def box27031_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram39_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_12_gram40_run0 : Option (Grid 12) := box27031_12_gram40_run0Rows.map Grid.ofRows
private theorem box27031_12_gram40_run0_eq : (box27031_12_gram39_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_12_gram40_run0 := by decide +kernel

private theorem box27031_12_gram40_run : box27031_12_gram39_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_12_gram40_run0 :=
  box27031_12_gram40_run0_eq

private def box27031_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram40_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram40_left : Option (Grid 12) := box27031_12_gram40_leftRows.map Grid.ofRows
private theorem box27031_12_gram40_left_eq : splitChild? row27031Orientation.signs box27031_12_gram40_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram40_left := by decide +kernel

private def box27031_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram40_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram40_right : Option (Grid 12) := box27031_12_gram40_rightRows.map Grid.ofRows
private theorem box27031_12_gram40_right_eq : splitChild? row27031Orientation.signs box27031_12_gram40_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram40_right := by decide +kernel

private def box27031_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram40_left.bind (run row27031Orientation.signs 19 0x9074907292a19031a13021309341904132a0a3707340a9749174a4717341a3407140a4977194))).map Grid.toRows)
private def box27031_12_gram41_run0 : Option (Grid 12) := box27031_12_gram41_run0Rows.map Grid.ofRows
private theorem box27031_12_gram41_run0_eq : (box27031_12_gram40_left.bind (run row27031Orientation.signs 19 0x9074907292a19031a13021309341904132a0a3707340a9749174a4717341a3407140a4977194)) = box27031_12_gram41_run0 := by decide +kernel

private theorem box27031_12_gram41_run : box27031_12_gram40_left.bind (run row27031Orientation.signs 19 0x9074907292a19031a13021309341904132a0a3707340a9749174a4717341a3407140a4977194) = box27031_12_gram41_run0 :=
  box27031_12_gram41_run0_eq

def box27031_12_gram41 : Tree 12 := .close 19 0x9074907292a19031a13021309341904132a0a3707340a9749174a4717341a3407140a4977194
private theorem box27031_12_gram41_checked : box27031_12_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram41_run (by decide +kernel)

private def box27031_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram40_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_12_gram42_run0 : Option (Grid 12) := box27031_12_gram42_run0Rows.map Grid.ofRows
private theorem box27031_12_gram42_run0_eq : (box27031_12_gram40_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_12_gram42_run0 := by decide +kernel

private theorem box27031_12_gram42_run : box27031_12_gram40_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_12_gram42_run0 :=
  box27031_12_gram42_run0_eq

def box27031_12_gram42 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_12_gram42_checked : box27031_12_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram42_run (by decide +kernel)

def box27031_12_gram40 : Tree 12 := .split 1 0xa270 4 7 (-185840251373118) box27031_12_gram41 box27031_12_gram42
private theorem box27031_12_gram40_checked : box27031_12_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram40_run box27031_12_gram40_left_eq box27031_12_gram40_right_eq box27031_12_gram41_checked box27031_12_gram42_checked

private def box27031_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram39_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270))).map Grid.toRows)
private def box27031_12_gram43_run0 : Option (Grid 12) := box27031_12_gram43_run0Rows.map Grid.ofRows
private theorem box27031_12_gram43_run0_eq : (box27031_12_gram39_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270)) = box27031_12_gram43_run0 := by decide +kernel

private theorem box27031_12_gram43_run : box27031_12_gram39_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270) = box27031_12_gram43_run0 :=
  box27031_12_gram43_run0_eq

private def box27031_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram43_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram43_left : Option (Grid 12) := box27031_12_gram43_leftRows.map Grid.ofRows
private theorem box27031_12_gram43_left_eq : splitChild? row27031Orientation.signs box27031_12_gram43_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram43_left := by decide +kernel

private def box27031_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram43_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram43_right : Option (Grid 12) := box27031_12_gram43_rightRows.map Grid.ofRows
private theorem box27031_12_gram43_right_eq : splitChild? row27031Orientation.signs box27031_12_gram43_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram43_right := by decide +kernel

private def box27031_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram43_left.bind (run row27031Orientation.signs 18 0x7094904393419310907292a1a9719031213091749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_12_gram44_run0 : Option (Grid 12) := box27031_12_gram44_run0Rows.map Grid.ofRows
private theorem box27031_12_gram44_run0_eq : (box27031_12_gram43_left.bind (run row27031Orientation.signs 18 0x7094904393419310907292a1a9719031213091749071934132a0a340a497719491747140)) = box27031_12_gram44_run0 := by decide +kernel

private theorem box27031_12_gram44_run : box27031_12_gram43_left.bind (run row27031Orientation.signs 18 0x7094904393419310907292a1a9719031213091749071934132a0a340a497719491747140) = box27031_12_gram44_run0 :=
  box27031_12_gram44_run0_eq

def box27031_12_gram44 : Tree 12 := .close 18 0x7094904393419310907292a1a9719031213091749071934132a0a340a497719491747140
private theorem box27031_12_gram44_checked : box27031_12_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram44_run (by decide +kernel)

private def box27031_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram43_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140))).map Grid.toRows)
private def box27031_12_gram45_run0 : Option (Grid 12) := box27031_12_gram45_run0Rows.map Grid.ofRows
private theorem box27031_12_gram45_run0_eq : (box27031_12_gram43_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140)) = box27031_12_gram45_run0 := by decide +kernel

private theorem box27031_12_gram45_run : box27031_12_gram43_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140) = box27031_12_gram45_run0 :=
  box27031_12_gram45_run0_eq

def box27031_12_gram45 : Tree 12 := .close 8 0x70949074907292a1a971907191747140
private theorem box27031_12_gram45_checked : box27031_12_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram45_run (by decide +kernel)

def box27031_12_gram43 : Tree 12 := .split 4 0x2130a32032a0a270 4 7 (-185840251373118) box27031_12_gram44 box27031_12_gram45
private theorem box27031_12_gram43_checked : box27031_12_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram43_run box27031_12_gram43_left_eq box27031_12_gram43_right_eq box27031_12_gram44_checked box27031_12_gram45_checked

def box27031_12_gram39 : Tree 12 := .split 1 0xa130 0 7 (94839057151026) box27031_12_gram40 box27031_12_gram43
private theorem box27031_12_gram39_checked : box27031_12_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram39_run box27031_12_gram39_left_eq box27031_12_gram39_right_eq box27031_12_gram40_checked box27031_12_gram43_checked

def box27031_12_gram31 : Tree 12 := .split 2 0xa4977194 0 10 (-138573976433591) box27031_12_gram32 box27031_12_gram39
private theorem box27031_12_gram31_checked : box27031_12_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram31_run box27031_12_gram31_left_eq box27031_12_gram31_right_eq box27031_12_gram32_checked box27031_12_gram39_checked

private theorem box27031_12_gram46_run : box27031_12_gram30_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram30_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram30_right

private def box27031_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram30_right 0 0 0 10 (-138573976433591) false).map Grid.toRows)
private def box27031_12_gram46_left : Option (Grid 12) := box27031_12_gram46_leftRows.map Grid.ofRows
private theorem box27031_12_gram46_left_eq : splitChild? row27031Orientation.signs box27031_12_gram30_right 0 0 0 10 (-138573976433591) false = box27031_12_gram46_left := by decide +kernel

private def box27031_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram30_right 0 0 0 10 (-138573976433591) true).map Grid.toRows)
private def box27031_12_gram46_right : Option (Grid 12) := box27031_12_gram46_rightRows.map Grid.ofRows
private theorem box27031_12_gram46_right_eq : splitChild? row27031Orientation.signs box27031_12_gram30_right 0 0 0 10 (-138573976433591) true = box27031_12_gram46_right := by decide +kernel

private def box27031_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram46_left.bind (run row27031Orientation.signs 20 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a130a410a310))).map Grid.toRows)
private def box27031_12_gram47_run0 : Option (Grid 12) := box27031_12_gram47_run0Rows.map Grid.ofRows
private theorem box27031_12_gram47_run0_eq : (box27031_12_gram46_left.bind (run row27031Orientation.signs 20 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a130a410a310)) = box27031_12_gram47_run0 := by decide +kernel

private theorem box27031_12_gram47_run : box27031_12_gram46_left.bind (run row27031Orientation.signs 20 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a130a410a310) = box27031_12_gram47_run0 :=
  box27031_12_gram47_run0_eq

def box27031_12_gram47 : Tree 12 := .close 20 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a130a410a310
private theorem box27031_12_gram47_checked : box27031_12_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram47_run (by decide +kernel)

private def box27031_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram46_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310))).map Grid.toRows)
private def box27031_12_gram48_run0 : Option (Grid 12) := box27031_12_gram48_run0Rows.map Grid.ofRows
private theorem box27031_12_gram48_run0_eq : (box27031_12_gram46_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310)) = box27031_12_gram48_run0 := by decide +kernel

private theorem box27031_12_gram48_run : box27031_12_gram46_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310) = box27031_12_gram48_run0 :=
  box27031_12_gram48_run0_eq

private def box27031_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram48_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram48_left : Option (Grid 12) := box27031_12_gram48_leftRows.map Grid.ofRows
private theorem box27031_12_gram48_left_eq : splitChild? row27031Orientation.signs box27031_12_gram48_run0 0 0 0 7 (94839057151026) false = box27031_12_gram48_left := by decide +kernel

private def box27031_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram48_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram48_right : Option (Grid 12) := box27031_12_gram48_rightRows.map Grid.ofRows
private theorem box27031_12_gram48_right_eq : splitChild? row27031Orientation.signs box27031_12_gram48_run0 0 0 0 7 (94839057151026) true = box27031_12_gram48_right := by decide +kernel

private def box27031_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram48_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270))).map Grid.toRows)
private def box27031_12_gram49_run0 : Option (Grid 12) := box27031_12_gram49_run0Rows.map Grid.ofRows
private theorem box27031_12_gram49_run0_eq : (box27031_12_gram48_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270)) = box27031_12_gram49_run0 := by decide +kernel

private theorem box27031_12_gram49_run : box27031_12_gram48_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270) = box27031_12_gram49_run0 :=
  box27031_12_gram49_run0_eq

def box27031_12_gram49 : Tree 12 := .close 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270
private theorem box27031_12_gram49_checked : box27031_12_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram49_run (by decide +kernel)

private def box27031_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram48_right.bind (run row27031Orientation.signs 3 0xa430a320a270))).map Grid.toRows)
private def box27031_12_gram50_run0 : Option (Grid 12) := box27031_12_gram50_run0Rows.map Grid.ofRows
private theorem box27031_12_gram50_run0_eq : (box27031_12_gram48_right.bind (run row27031Orientation.signs 3 0xa430a320a270)) = box27031_12_gram50_run0 := by decide +kernel

private theorem box27031_12_gram50_run : box27031_12_gram48_right.bind (run row27031Orientation.signs 3 0xa430a320a270) = box27031_12_gram50_run0 :=
  box27031_12_gram50_run0_eq

private def box27031_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram50_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram50_left : Option (Grid 12) := box27031_12_gram50_leftRows.map Grid.ofRows
private theorem box27031_12_gram50_left_eq : splitChild? row27031Orientation.signs box27031_12_gram50_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram50_left := by decide +kernel

private def box27031_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram50_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram50_right : Option (Grid 12) := box27031_12_gram50_rightRows.map Grid.ofRows
private theorem box27031_12_gram50_right_eq : splitChild? row27031Orientation.signs box27031_12_gram50_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram50_right := by decide +kernel

private def box27031_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram50_left.bind (run row27031Orientation.signs 4 0xa074a47171407194))).map Grid.toRows)
private def box27031_12_gram51_run0 : Option (Grid 12) := box27031_12_gram51_run0Rows.map Grid.ofRows
private theorem box27031_12_gram51_run0_eq : (box27031_12_gram50_left.bind (run row27031Orientation.signs 4 0xa074a47171407194)) = box27031_12_gram51_run0 := by decide +kernel

private theorem box27031_12_gram51_run : box27031_12_gram50_left.bind (run row27031Orientation.signs 4 0xa074a47171407194) = box27031_12_gram51_run0 :=
  box27031_12_gram51_run0_eq

def box27031_12_gram51 : Tree 12 := .close 4 0xa074a47171407194
private theorem box27031_12_gram51_checked : box27031_12_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram51_run (by decide +kernel)

private def box27031_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram50_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_12_gram52_run0 : Option (Grid 12) := box27031_12_gram52_run0Rows.map Grid.ofRows
private theorem box27031_12_gram52_run0_eq : (box27031_12_gram50_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_12_gram52_run0 := by decide +kernel

private theorem box27031_12_gram52_run : box27031_12_gram50_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_12_gram52_run0 :=
  box27031_12_gram52_run0_eq

def box27031_12_gram52 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_12_gram52_checked : box27031_12_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram52_run (by decide +kernel)

def box27031_12_gram50 : Tree 12 := .split 3 0xa430a320a270 4 7 (-140339654262072) box27031_12_gram51 box27031_12_gram52
private theorem box27031_12_gram50_checked : box27031_12_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram50_run box27031_12_gram50_left_eq box27031_12_gram50_right_eq box27031_12_gram51_checked box27031_12_gram52_checked

def box27031_12_gram48 : Tree 12 := .split 7 0x423032a0a270a430a130a410a310 0 7 (94839057151026) box27031_12_gram49 box27031_12_gram50
private theorem box27031_12_gram48_checked : box27031_12_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram48_run box27031_12_gram48_left_eq box27031_12_gram48_right_eq box27031_12_gram49_checked box27031_12_gram50_checked

def box27031_12_gram46 : Tree 12 := .split 0 0x0 0 10 (-138573976433591) box27031_12_gram47 box27031_12_gram48
private theorem box27031_12_gram46_checked : box27031_12_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram46_run box27031_12_gram46_left_eq box27031_12_gram46_right_eq box27031_12_gram47_checked box27031_12_gram48_checked

def box27031_12_gram30 : Tree 12 := .split 1 0x7320 4 7 (-163089952817595) box27031_12_gram31 box27031_12_gram46
private theorem box27031_12_gram30_checked : box27031_12_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram30_run box27031_12_gram30_left_eq box27031_12_gram30_right_eq box27031_12_gram31_checked box27031_12_gram46_checked

def box27031_12_gram10 : Tree 12 := .split 0 0x0 0 7 (72088758595503) box27031_12_gram11 box27031_12_gram30
private theorem box27031_12_gram10_checked : box27031_12_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram10_run box27031_12_gram10_left_eq box27031_12_gram10_right_eq box27031_12_gram11_checked box27031_12_gram30_checked

def box27031_12_gram4 : Tree 12 := .split 1 0x7194 0 10 (-161912834265274) box27031_12_gram5 box27031_12_gram10
private theorem box27031_12_gram4_checked : box27031_12_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram4_run box27031_12_gram4_left_eq box27031_12_gram4_right_eq box27031_12_gram5_checked box27031_12_gram10_checked

private theorem box27031_12_gram53_run : box27031_12_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram3_right

private def box27031_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram3_right 0 0 0 10 (-161912834265274) false).map Grid.toRows)
private def box27031_12_gram53_left : Option (Grid 12) := box27031_12_gram53_leftRows.map Grid.ofRows
private theorem box27031_12_gram53_left_eq : splitChild? row27031Orientation.signs box27031_12_gram3_right 0 0 0 10 (-161912834265274) false = box27031_12_gram53_left := by decide +kernel

private def box27031_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram3_right 0 0 0 10 (-161912834265274) true).map Grid.toRows)
private def box27031_12_gram53_right : Option (Grid 12) := box27031_12_gram53_rightRows.map Grid.ofRows
private theorem box27031_12_gram53_right_eq : splitChild? row27031Orientation.signs box27031_12_gram3_right 0 0 0 10 (-161912834265274) true = box27031_12_gram53_right := by decide +kernel

private def box27031_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram53_left.bind (run row27031Orientation.signs 21 0xa47274a1a471423132502150423021305210321042a721a771a450a1a43171a0a230a130a320a410a310))).map Grid.toRows)
private def box27031_12_gram54_run0 : Option (Grid 12) := box27031_12_gram54_run0Rows.map Grid.ofRows
private theorem box27031_12_gram54_run0_eq : (box27031_12_gram53_left.bind (run row27031Orientation.signs 21 0xa47274a1a471423132502150423021305210321042a721a771a450a1a43171a0a230a130a320a410a310)) = box27031_12_gram54_run0 := by decide +kernel

private theorem box27031_12_gram54_run : box27031_12_gram53_left.bind (run row27031Orientation.signs 21 0xa47274a1a471423132502150423021305210321042a721a771a450a1a43171a0a230a130a320a410a310) = box27031_12_gram54_run0 :=
  box27031_12_gram54_run0_eq

def box27031_12_gram54 : Tree 12 := .close 21 0xa47274a1a471423132502150423021305210321042a721a771a450a1a43171a0a230a130a320a410a310
private theorem box27031_12_gram54_checked : box27031_12_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram54_run (by decide +kernel)

private def box27031_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram53_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_12_gram55_run0 : Option (Grid 12) := box27031_12_gram55_run0Rows.map Grid.ofRows
private theorem box27031_12_gram55_run0_eq : (box27031_12_gram53_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_12_gram55_run0 := by decide +kernel

private theorem box27031_12_gram55_run : box27031_12_gram53_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_12_gram55_run0 :=
  box27031_12_gram55_run0_eq

private def box27031_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram55_run0 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27031_12_gram55_left : Option (Grid 12) := box27031_12_gram55_leftRows.map Grid.ofRows
private theorem box27031_12_gram55_left_eq : splitChild? row27031Orientation.signs box27031_12_gram55_run0 0 0 0 7 (72088758595503) false = box27031_12_gram55_left := by decide +kernel

private def box27031_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram55_run0 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27031_12_gram55_right : Option (Grid 12) := box27031_12_gram55_rightRows.map Grid.ofRows
private theorem box27031_12_gram55_right_eq : splitChild? row27031Orientation.signs box27031_12_gram55_run0 0 0 0 7 (72088758595503) true = box27031_12_gram55_right := by decide +kernel

private def box27031_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram55_left.bind (run row27031Orientation.signs 15 0xa074a073704374a1a471734173a0a34071407130734173a0a47071407120))).map Grid.toRows)
private def box27031_12_gram56_run0 : Option (Grid 12) := box27031_12_gram56_run0Rows.map Grid.ofRows
private theorem box27031_12_gram56_run0_eq : (box27031_12_gram55_left.bind (run row27031Orientation.signs 15 0xa074a073704374a1a471734173a0a34071407130734173a0a47071407120)) = box27031_12_gram56_run0 := by decide +kernel

private theorem box27031_12_gram56_run : box27031_12_gram55_left.bind (run row27031Orientation.signs 15 0xa074a073704374a1a471734173a0a34071407130734173a0a47071407120) = box27031_12_gram56_run0 :=
  box27031_12_gram56_run0_eq

def box27031_12_gram56 : Tree 12 := .close 15 0xa074a073704374a1a471734173a0a34071407130734173a0a47071407120
private theorem box27031_12_gram56_checked : box27031_12_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram56_run (by decide +kernel)

private def box27031_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram55_right.bind (run row27031Orientation.signs 8 0x7120213073a032a0a340a470a2707320))).map Grid.toRows)
private def box27031_12_gram57_run0 : Option (Grid 12) := box27031_12_gram57_run0Rows.map Grid.ofRows
private theorem box27031_12_gram57_run0_eq : (box27031_12_gram55_right.bind (run row27031Orientation.signs 8 0x7120213073a032a0a340a470a2707320)) = box27031_12_gram57_run0 := by decide +kernel

private theorem box27031_12_gram57_run : box27031_12_gram55_right.bind (run row27031Orientation.signs 8 0x7120213073a032a0a340a470a2707320) = box27031_12_gram57_run0 :=
  box27031_12_gram57_run0_eq

private def box27031_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram57_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram57_left : Option (Grid 12) := box27031_12_gram57_leftRows.map Grid.ofRows
private theorem box27031_12_gram57_left_eq : splitChild? row27031Orientation.signs box27031_12_gram57_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram57_left := by decide +kernel

private def box27031_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram57_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram57_right : Option (Grid 12) := box27031_12_gram57_rightRows.map Grid.ofRows
private theorem box27031_12_gram57_right_eq : splitChild? row27031Orientation.signs box27031_12_gram57_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram57_right := by decide +kernel

private def box27031_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram57_left.bind (run row27031Orientation.signs 9 0x712021a7a1737143734073a0a340a4707140))).map Grid.toRows)
private def box27031_12_gram58_run0 : Option (Grid 12) := box27031_12_gram58_run0Rows.map Grid.ofRows
private theorem box27031_12_gram58_run0_eq : (box27031_12_gram57_left.bind (run row27031Orientation.signs 9 0x712021a7a1737143734073a0a340a4707140)) = box27031_12_gram58_run0 := by decide +kernel

private theorem box27031_12_gram58_run : box27031_12_gram57_left.bind (run row27031Orientation.signs 9 0x712021a7a1737143734073a0a340a4707140) = box27031_12_gram58_run0 :=
  box27031_12_gram58_run0_eq

def box27031_12_gram58 : Tree 12 := .close 9 0x712021a7a1737143734073a0a340a4707140
private theorem box27031_12_gram58_checked : box27031_12_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram58_run (by decide +kernel)

private def box27031_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram57_right.bind (run row27031Orientation.signs 3 0x734173407140))).map Grid.toRows)
private def box27031_12_gram59_run0 : Option (Grid 12) := box27031_12_gram59_run0Rows.map Grid.ofRows
private theorem box27031_12_gram59_run0_eq : (box27031_12_gram57_right.bind (run row27031Orientation.signs 3 0x734173407140)) = box27031_12_gram59_run0 := by decide +kernel

private theorem box27031_12_gram59_run : box27031_12_gram57_right.bind (run row27031Orientation.signs 3 0x734173407140) = box27031_12_gram59_run0 :=
  box27031_12_gram59_run0_eq

def box27031_12_gram59 : Tree 12 := .close 3 0x734173407140
private theorem box27031_12_gram59_checked : box27031_12_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram59_run (by decide +kernel)

def box27031_12_gram57 : Tree 12 := .split 8 0x7120213073a032a0a340a470a2707320 4 7 (-72088758595504) box27031_12_gram58 box27031_12_gram59
private theorem box27031_12_gram57_checked : box27031_12_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram57_run box27031_12_gram57_left_eq box27031_12_gram57_right_eq box27031_12_gram58_checked box27031_12_gram59_checked

def box27031_12_gram55 : Tree 12 := .split 2 0xa130a410 0 7 (72088758595503) box27031_12_gram56 box27031_12_gram57
private theorem box27031_12_gram55_checked : box27031_12_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram55_run box27031_12_gram55_left_eq box27031_12_gram55_right_eq box27031_12_gram56_checked box27031_12_gram57_checked

def box27031_12_gram53 : Tree 12 := .split 0 0x0 0 10 (-161912834265274) box27031_12_gram54 box27031_12_gram55
private theorem box27031_12_gram53_checked : box27031_12_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram53_run box27031_12_gram53_left_eq box27031_12_gram53_right_eq box27031_12_gram54_checked box27031_12_gram55_checked

def box27031_12_gram3 : Tree 12 := .split 0 0x0 4 7 (-117589355706549) box27031_12_gram4 box27031_12_gram53
theorem box27031_12_gram3_checked : box27031_12_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram3_run box27031_12_gram3_left_eq box27031_12_gram3_right_eq box27031_12_gram4_checked box27031_12_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
