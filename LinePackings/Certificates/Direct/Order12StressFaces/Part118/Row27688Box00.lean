module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27688_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27688_0_start : Option (Grid 12) := box27688_0_startRows.map Grid.ofRows
private theorem box27688_0_start_eq : (some (angleStart row27688Pattern row27688Cuts (203787883138514, 204157319045446))) = box27688_0_start := by decide +kernel

private def box27688_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_start.bind (run row27688Orientation.signs 6 0x805173a8438597b450845481))).map Grid.toRows)
private def box27688_0_gram0_run0 : Option (Grid 12) := box27688_0_gram0_run0Rows.map Grid.ofRows
private theorem box27688_0_gram0_run0_eq : (box27688_0_start.bind (run row27688Orientation.signs 6 0x805173a8438597b450845481)) = box27688_0_gram0_run0 := by decide +kernel

private theorem box27688_0_gram0_run : box27688_0_start.bind (run row27688Orientation.signs 6 0x805173a8438597b450845481) = box27688_0_gram0_run0 :=
  box27688_0_gram0_run0_eq

private def box27688_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram0_run0 0 0 1 7 (-108883598559678) false).map Grid.toRows)
private def box27688_0_gram0_left : Option (Grid 12) := box27688_0_gram0_leftRows.map Grid.ofRows
private theorem box27688_0_gram0_left_eq : splitChild? row27688Orientation.signs box27688_0_gram0_run0 0 0 1 7 (-108883598559678) false = box27688_0_gram0_left := by decide +kernel

private def box27688_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram0_run0 0 0 1 7 (-108883598559678) true).map Grid.toRows)
private def box27688_0_gram0_right : Option (Grid 12) := box27688_0_gram0_rightRows.map Grid.ofRows
private theorem box27688_0_gram0_right_eq : splitChild? row27688Orientation.signs box27688_0_gram0_run0 0 0 1 7 (-108883598559678) true = box27688_0_gram0_right := by decide +kernel

private def box27688_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram0_left.bind (run row27688Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27688_0_gram1_run0 : Option (Grid 12) := box27688_0_gram1_run0Rows.map Grid.ofRows
private theorem box27688_0_gram1_run0_eq : (box27688_0_gram0_left.bind (run row27688Orientation.signs 1 0x7341)) = box27688_0_gram1_run0 := by decide +kernel

private theorem box27688_0_gram1_run : box27688_0_gram0_left.bind (run row27688Orientation.signs 1 0x7341) = box27688_0_gram1_run0 :=
  box27688_0_gram1_run0_eq

private def box27688_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram1_run0 0 0 1 7 (-156520458802562) false).map Grid.toRows)
private def box27688_0_gram1_left : Option (Grid 12) := box27688_0_gram1_leftRows.map Grid.ofRows
private theorem box27688_0_gram1_left_eq : splitChild? row27688Orientation.signs box27688_0_gram1_run0 0 0 1 7 (-156520458802562) false = box27688_0_gram1_left := by decide +kernel

private def box27688_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram1_run0 0 0 1 7 (-156520458802562) true).map Grid.toRows)
private def box27688_0_gram1_right : Option (Grid 12) := box27688_0_gram1_rightRows.map Grid.ofRows
private theorem box27688_0_gram1_right_eq : splitChild? row27688Orientation.signs box27688_0_gram1_run0 0 0 1 7 (-156520458802562) true = box27688_0_gram1_right := by decide +kernel

private def box27688_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram1_left.bind (run row27688Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27688_0_gram2_run0 : Option (Grid 12) := box27688_0_gram2_run0Rows.map Grid.ofRows
private theorem box27688_0_gram2_run0_eq : (box27688_0_gram1_left.bind (run row27688Orientation.signs 2 0x31203271)) = box27688_0_gram2_run0 := by decide +kernel

private theorem box27688_0_gram2_run : box27688_0_gram1_left.bind (run row27688Orientation.signs 2 0x31203271) = box27688_0_gram2_run0 :=
  box27688_0_gram2_run0_eq

def box27688_0_gram2 : Tree 12 := .close 2 0x31203271
private theorem box27688_0_gram2_checked : box27688_0_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27688_0_gram2_run (by decide +kernel)

private theorem box27688_0_gram3_run : box27688_0_gram1_right.bind (run row27688Orientation.signs 0 0x0) = box27688_0_gram1_right :=
  run_from_zero row27688Orientation.signs 0 box27688_0_gram1_right

private def box27688_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram1_right 0 0 3 7 (61052993708141) false).map Grid.toRows)
private def box27688_0_gram3_left : Option (Grid 12) := box27688_0_gram3_leftRows.map Grid.ofRows
private theorem box27688_0_gram3_left_eq : splitChild? row27688Orientation.signs box27688_0_gram1_right 0 0 3 7 (61052993708141) false = box27688_0_gram3_left := by decide +kernel

private def box27688_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram1_right 0 0 3 7 (61052993708141) true).map Grid.toRows)
private def box27688_0_gram3_right : Option (Grid 12) := box27688_0_gram3_rightRows.map Grid.ofRows
private theorem box27688_0_gram3_right_eq : splitChild? row27688Orientation.signs box27688_0_gram1_right 0 0 3 7 (61052993708141) true = box27688_0_gram3_right := by decide +kernel

private theorem box27688_0_gram4_run : box27688_0_gram3_left.bind (run row27688Orientation.signs 0 0x0) = box27688_0_gram3_left :=
  run_from_zero row27688Orientation.signs 0 box27688_0_gram3_left

private def box27688_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram3_left 0 0 1 7 (-132702028681120) false).map Grid.toRows)
private def box27688_0_gram4_left : Option (Grid 12) := box27688_0_gram4_leftRows.map Grid.ofRows
private theorem box27688_0_gram4_left_eq : splitChild? row27688Orientation.signs box27688_0_gram3_left 0 0 1 7 (-132702028681120) false = box27688_0_gram4_left := by decide +kernel

private def box27688_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram3_left 0 0 1 7 (-132702028681120) true).map Grid.toRows)
private def box27688_0_gram4_right : Option (Grid 12) := box27688_0_gram4_rightRows.map Grid.ofRows
private theorem box27688_0_gram4_right_eq : splitChild? row27688Orientation.signs box27688_0_gram3_left 0 0 1 7 (-132702028681120) true = box27688_0_gram4_right := by decide +kernel

private def box27688_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram4_left.bind (run row27688Orientation.signs 12 0x3210b3979740213032105281403121304371327170313210))).map Grid.toRows)
private def box27688_0_gram5_run0 : Option (Grid 12) := box27688_0_gram5_run0Rows.map Grid.ofRows
private theorem box27688_0_gram5_run0_eq : (box27688_0_gram4_left.bind (run row27688Orientation.signs 12 0x3210b3979740213032105281403121304371327170313210)) = box27688_0_gram5_run0 := by decide +kernel

private theorem box27688_0_gram5_run : box27688_0_gram4_left.bind (run row27688Orientation.signs 12 0x3210b3979740213032105281403121304371327170313210) = box27688_0_gram5_run0 :=
  box27688_0_gram5_run0_eq

private def box27688_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram5_run0 0 0 3 7 (37331435891025) false).map Grid.toRows)
private def box27688_0_gram5_left : Option (Grid 12) := box27688_0_gram5_leftRows.map Grid.ofRows
private theorem box27688_0_gram5_left_eq : splitChild? row27688Orientation.signs box27688_0_gram5_run0 0 0 3 7 (37331435891025) false = box27688_0_gram5_left := by decide +kernel

private def box27688_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram5_run0 0 0 3 7 (37331435891025) true).map Grid.toRows)
private def box27688_0_gram5_right : Option (Grid 12) := box27688_0_gram5_rightRows.map Grid.ofRows
private theorem box27688_0_gram5_right_eq : splitChild? row27688Orientation.signs box27688_0_gram5_run0 0 0 3 7 (37331435891025) true = box27688_0_gram5_right := by decide +kernel

private def box27688_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram5_left.bind (run row27688Orientation.signs 22 0x50315021213053ba32bab39752b6b3a5b265b5a352a3b573b273a3529740b397a38752b6b573b27390737031))).map Grid.toRows)
private def box27688_0_gram6_run0 : Option (Grid 12) := box27688_0_gram6_run0Rows.map Grid.ofRows
private theorem box27688_0_gram6_run0_eq : (box27688_0_gram5_left.bind (run row27688Orientation.signs 22 0x50315021213053ba32bab39752b6b3a5b265b5a352a3b573b273a3529740b397a38752b6b573b27390737031)) = box27688_0_gram6_run0 := by decide +kernel

private theorem box27688_0_gram6_run : box27688_0_gram5_left.bind (run row27688Orientation.signs 22 0x50315021213053ba32bab39752b6b3a5b265b5a352a3b573b273a3529740b397a38752b6b573b27390737031) = box27688_0_gram6_run0 :=
  box27688_0_gram6_run0_eq

def box27688_0_gram6 : Tree 12 := .close 22 0x50315021213053ba32bab39752b6b3a5b265b5a352a3b573b273a3529740b397a38752b6b573b27390737031
private theorem box27688_0_gram6_checked : box27688_0_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_0_gram6_run (by decide +kernel)

private def box27688_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram5_right.bind (run row27688Orientation.signs 3 0x53a7a3877531))).map Grid.toRows)
private def box27688_0_gram7_run0 : Option (Grid 12) := box27688_0_gram7_run0Rows.map Grid.ofRows
private theorem box27688_0_gram7_run0_eq : (box27688_0_gram5_right.bind (run row27688Orientation.signs 3 0x53a7a3877531)) = box27688_0_gram7_run0 := by decide +kernel

private theorem box27688_0_gram7_run : box27688_0_gram5_right.bind (run row27688Orientation.signs 3 0x53a7a3877531) = box27688_0_gram7_run0 :=
  box27688_0_gram7_run0_eq

def box27688_0_gram7 : Tree 12 := .close 3 0x53a7a3877531
private theorem box27688_0_gram7_checked : box27688_0_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram7_run (by decide +kernel)

def box27688_0_gram5 : Tree 12 := .split 12 0x3210b3979740213032105281403121304371327170313210 3 7 (37331435891025) box27688_0_gram6 box27688_0_gram7
private theorem box27688_0_gram5_checked : box27688_0_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_0_gram5_run box27688_0_gram5_left_eq box27688_0_gram5_right_eq box27688_0_gram6_checked box27688_0_gram7_checked

private def box27688_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram4_right.bind (run row27688Orientation.signs 2 0xa1877541))).map Grid.toRows)
private def box27688_0_gram8_run0 : Option (Grid 12) := box27688_0_gram8_run0Rows.map Grid.ofRows
private theorem box27688_0_gram8_run0_eq : (box27688_0_gram4_right.bind (run row27688Orientation.signs 2 0xa1877541)) = box27688_0_gram8_run0 := by decide +kernel

private theorem box27688_0_gram8_run : box27688_0_gram4_right.bind (run row27688Orientation.signs 2 0xa1877541) = box27688_0_gram8_run0 :=
  box27688_0_gram8_run0_eq

private def box27688_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram8_run0 0 0 3 7 (37331435891025) false).map Grid.toRows)
private def box27688_0_gram8_left : Option (Grid 12) := box27688_0_gram8_leftRows.map Grid.ofRows
private theorem box27688_0_gram8_left_eq : splitChild? row27688Orientation.signs box27688_0_gram8_run0 0 0 3 7 (37331435891025) false = box27688_0_gram8_left := by decide +kernel

private def box27688_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram8_run0 0 0 3 7 (37331435891025) true).map Grid.toRows)
private def box27688_0_gram8_right : Option (Grid 12) := box27688_0_gram8_rightRows.map Grid.ofRows
private theorem box27688_0_gram8_right_eq : splitChild? row27688Orientation.signs box27688_0_gram8_run0 0 0 3 7 (37331435891025) true = box27688_0_gram8_right := by decide +kernel

private def box27688_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram8_left.bind (run row27688Orientation.signs 14 0xb1a5b573b173b397b1939740b37575a3917340319740a38743717031))).map Grid.toRows)
private def box27688_0_gram9_run0 : Option (Grid 12) := box27688_0_gram9_run0Rows.map Grid.ofRows
private theorem box27688_0_gram9_run0_eq : (box27688_0_gram8_left.bind (run row27688Orientation.signs 14 0xb1a5b573b173b397b1939740b37575a3917340319740a38743717031)) = box27688_0_gram9_run0 := by decide +kernel

private theorem box27688_0_gram9_run : box27688_0_gram8_left.bind (run row27688Orientation.signs 14 0xb1a5b573b173b397b1939740b37575a3917340319740a38743717031) = box27688_0_gram9_run0 :=
  box27688_0_gram9_run0_eq

private def box27688_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram9_run0 0 0 1 7 (-120792813620399) false).map Grid.toRows)
private def box27688_0_gram9_left : Option (Grid 12) := box27688_0_gram9_leftRows.map Grid.ofRows
private theorem box27688_0_gram9_left_eq : splitChild? row27688Orientation.signs box27688_0_gram9_run0 0 0 1 7 (-120792813620399) false = box27688_0_gram9_left := by decide +kernel

private def box27688_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram9_run0 0 0 1 7 (-120792813620399) true).map Grid.toRows)
private def box27688_0_gram9_right : Option (Grid 12) := box27688_0_gram9_rightRows.map Grid.ofRows
private theorem box27688_0_gram9_right_eq : splitChild? row27688Orientation.signs box27688_0_gram9_run0 0 0 1 7 (-120792813620399) true = box27688_0_gram9_right := by decide +kernel

private def box27688_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram9_left.bind (run row27688Orientation.signs 14 0x734143b9b37575a3b471734143b9b375b175b174b493b47143717531))).map Grid.toRows)
private def box27688_0_gram10_run0 : Option (Grid 12) := box27688_0_gram10_run0Rows.map Grid.ofRows
private theorem box27688_0_gram10_run0_eq : (box27688_0_gram9_left.bind (run row27688Orientation.signs 14 0x734143b9b37575a3b471734143b9b375b175b174b493b47143717531)) = box27688_0_gram10_run0 := by decide +kernel

private theorem box27688_0_gram10_run : box27688_0_gram9_left.bind (run row27688Orientation.signs 14 0x734143b9b37575a3b471734143b9b375b175b174b493b47143717531) = box27688_0_gram10_run0 :=
  box27688_0_gram10_run0_eq

def box27688_0_gram10 : Tree 12 := .close 14 0x734143b9b37575a3b471734143b9b375b175b174b493b47143717531
private theorem box27688_0_gram10_checked : box27688_0_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27688_0_gram10_run (by decide +kernel)

private def box27688_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram9_right.bind (run row27688Orientation.signs 8 0xa15252b6b273527321733270a1877031))).map Grid.toRows)
private def box27688_0_gram11_run0 : Option (Grid 12) := box27688_0_gram11_run0Rows.map Grid.ofRows
private theorem box27688_0_gram11_run0_eq : (box27688_0_gram9_right.bind (run row27688Orientation.signs 8 0xa15252b6b273527321733270a1877031)) = box27688_0_gram11_run0 := by decide +kernel

private theorem box27688_0_gram11_run : box27688_0_gram9_right.bind (run row27688Orientation.signs 8 0xa15252b6b273527321733270a1877031) = box27688_0_gram11_run0 :=
  box27688_0_gram11_run0_eq

def box27688_0_gram11 : Tree 12 := .close 8 0xa15252b6b273527321733270a1877031
private theorem box27688_0_gram11_checked : box27688_0_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram11_run (by decide +kernel)

def box27688_0_gram9 : Tree 12 := .split 14 0xb1a5b573b173b397b1939740b37575a3917340319740a38743717031 1 7 (-120792813620399) box27688_0_gram10 box27688_0_gram11
private theorem box27688_0_gram9_checked : box27688_0_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27688_0_gram9_run box27688_0_gram9_left_eq box27688_0_gram9_right_eq box27688_0_gram10_checked box27688_0_gram11_checked

private def box27688_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram8_right.bind (run row27688Orientation.signs 4 0x75a353a7a3877531))).map Grid.toRows)
private def box27688_0_gram12_run0 : Option (Grid 12) := box27688_0_gram12_run0Rows.map Grid.ofRows
private theorem box27688_0_gram12_run0_eq : (box27688_0_gram8_right.bind (run row27688Orientation.signs 4 0x75a353a7a3877531)) = box27688_0_gram12_run0 := by decide +kernel

private theorem box27688_0_gram12_run : box27688_0_gram8_right.bind (run row27688Orientation.signs 4 0x75a353a7a3877531) = box27688_0_gram12_run0 :=
  box27688_0_gram12_run0_eq

def box27688_0_gram12 : Tree 12 := .close 4 0x75a353a7a3877531
private theorem box27688_0_gram12_checked : box27688_0_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram12_run (by decide +kernel)

def box27688_0_gram8 : Tree 12 := .split 2 0xa1877541 3 7 (37331435891025) box27688_0_gram9 box27688_0_gram12
private theorem box27688_0_gram8_checked : box27688_0_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27688_0_gram8_run box27688_0_gram8_left_eq box27688_0_gram8_right_eq box27688_0_gram9_checked box27688_0_gram12_checked

def box27688_0_gram4 : Tree 12 := .split 0 0x0 1 7 (-132702028681120) box27688_0_gram5 box27688_0_gram8
private theorem box27688_0_gram4_checked : box27688_0_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27688_0_gram4_run box27688_0_gram4_left_eq box27688_0_gram4_right_eq box27688_0_gram5_checked box27688_0_gram8_checked

private def box27688_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram3_right.bind (run row27688Orientation.signs 6 0x703171307310708380737031))).map Grid.toRows)
private def box27688_0_gram13_run0 : Option (Grid 12) := box27688_0_gram13_run0Rows.map Grid.ofRows
private theorem box27688_0_gram13_run0_eq : (box27688_0_gram3_right.bind (run row27688Orientation.signs 6 0x703171307310708380737031)) = box27688_0_gram13_run0 := by decide +kernel

private theorem box27688_0_gram13_run : box27688_0_gram3_right.bind (run row27688Orientation.signs 6 0x703171307310708380737031) = box27688_0_gram13_run0 :=
  box27688_0_gram13_run0_eq

def box27688_0_gram13 : Tree 12 := .close 6 0x703171307310708380737031
private theorem box27688_0_gram13_checked : box27688_0_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram13_run (by decide +kernel)

def box27688_0_gram3 : Tree 12 := .split 0 0x0 3 7 (61052993708141) box27688_0_gram4 box27688_0_gram13
private theorem box27688_0_gram3_checked : box27688_0_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27688_0_gram3_run box27688_0_gram3_left_eq box27688_0_gram3_right_eq box27688_0_gram4_checked box27688_0_gram13_checked

def box27688_0_gram1 : Tree 12 := .split 1 0x7341 1 7 (-156520458802562) box27688_0_gram2 box27688_0_gram3
private theorem box27688_0_gram1_checked : box27688_0_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_0_gram1_run box27688_0_gram1_left_eq box27688_0_gram1_right_eq box27688_0_gram2_checked box27688_0_gram3_checked

private def box27688_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram0_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_0_gram14_run0 : Option (Grid 12) := box27688_0_gram14_run0Rows.map Grid.ofRows
private theorem box27688_0_gram14_run0_eq : (box27688_0_gram0_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_0_gram14_run0 := by decide +kernel

private theorem box27688_0_gram14_run : box27688_0_gram0_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_0_gram14_run0 :=
  box27688_0_gram14_run0_eq

private def box27688_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram14_run0 0 0 3 7 (92857791537020) false).map Grid.toRows)
private def box27688_0_gram14_left : Option (Grid 12) := box27688_0_gram14_leftRows.map Grid.ofRows
private theorem box27688_0_gram14_left_eq : splitChild? row27688Orientation.signs box27688_0_gram14_run0 0 0 3 7 (92857791537020) false = box27688_0_gram14_left := by decide +kernel

private def box27688_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram14_run0 0 0 3 7 (92857791537020) true).map Grid.toRows)
private def box27688_0_gram14_right : Option (Grid 12) := box27688_0_gram14_rightRows.map Grid.ofRows
private theorem box27688_0_gram14_right_eq : splitChild? row27688Orientation.signs box27688_0_gram14_run0 0 0 3 7 (92857791537020) true = box27688_0_gram14_right := by decide +kernel

private theorem box27688_0_gram15_run : box27688_0_gram14_left.bind (run row27688Orientation.signs 0 0x0) = box27688_0_gram14_left :=
  run_from_zero row27688Orientation.signs 0 box27688_0_gram14_left

private def box27688_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram14_left 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27688_0_gram15_left : Option (Grid 12) := box27688_0_gram15_leftRows.map Grid.ofRows
private theorem box27688_0_gram15_left_eq : splitChild? row27688Orientation.signs box27688_0_gram14_left 0 0 1 7 (-61246738316794) false = box27688_0_gram15_left := by decide +kernel

private def box27688_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram14_left 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27688_0_gram15_right : Option (Grid 12) := box27688_0_gram15_rightRows.map Grid.ofRows
private theorem box27688_0_gram15_right_eq : splitChild? row27688Orientation.signs box27688_0_gram14_left 0 0 1 7 (-61246738316794) true = box27688_0_gram15_right := by decide +kernel

private theorem box27688_0_gram16_run : box27688_0_gram15_left.bind (run row27688Orientation.signs 0 0x0) = box27688_0_gram15_left :=
  run_from_zero row27688Orientation.signs 0 box27688_0_gram15_left

private def box27688_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram15_left 0 0 3 7 (53233834805465) false).map Grid.toRows)
private def box27688_0_gram16_left : Option (Grid 12) := box27688_0_gram16_leftRows.map Grid.ofRows
private theorem box27688_0_gram16_left_eq : splitChild? row27688Orientation.signs box27688_0_gram15_left 0 0 3 7 (53233834805465) false = box27688_0_gram16_left := by decide +kernel

private def box27688_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram15_left 0 0 3 7 (53233834805465) true).map Grid.toRows)
private def box27688_0_gram16_right : Option (Grid 12) := box27688_0_gram16_rightRows.map Grid.ofRows
private theorem box27688_0_gram16_right_eq : splitChild? row27688Orientation.signs box27688_0_gram15_left 0 0 3 7 (53233834805465) true = box27688_0_gram16_right := by decide +kernel

private theorem box27688_0_gram17_run : box27688_0_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_0_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_0_gram16_left

private def box27688_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram16_left 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27688_0_gram17_left : Option (Grid 12) := box27688_0_gram17_leftRows.map Grid.ofRows
private theorem box27688_0_gram17_left_eq : splitChild? row27688Orientation.signs box27688_0_gram16_left 0 0 1 7 (-85065168438236) false = box27688_0_gram17_left := by decide +kernel

private def box27688_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram16_left 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27688_0_gram17_right : Option (Grid 12) := box27688_0_gram17_rightRows.map Grid.ofRows
private theorem box27688_0_gram17_right_eq : splitChild? row27688Orientation.signs box27688_0_gram16_left 0 0 1 7 (-85065168438236) true = box27688_0_gram17_right := by decide +kernel

private def box27688_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram17_left.bind (run row27688Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27688_0_gram18_run0 : Option (Grid 12) := box27688_0_gram18_run0Rows.map Grid.ofRows
private theorem box27688_0_gram18_run0_eq : (box27688_0_gram17_left.bind (run row27688Orientation.signs 1 0xa187)) = box27688_0_gram18_run0 := by decide +kernel

private theorem box27688_0_gram18_run : box27688_0_gram17_left.bind (run row27688Orientation.signs 1 0xa187) = box27688_0_gram18_run0 :=
  box27688_0_gram18_run0_eq

private def box27688_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram18_run0 0 0 3 7 (33421856439687) false).map Grid.toRows)
private def box27688_0_gram18_left : Option (Grid 12) := box27688_0_gram18_leftRows.map Grid.ofRows
private theorem box27688_0_gram18_left_eq : splitChild? row27688Orientation.signs box27688_0_gram18_run0 0 0 3 7 (33421856439687) false = box27688_0_gram18_left := by decide +kernel

private def box27688_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram18_run0 0 0 3 7 (33421856439687) true).map Grid.toRows)
private def box27688_0_gram18_right : Option (Grid 12) := box27688_0_gram18_rightRows.map Grid.ofRows
private theorem box27688_0_gram18_right_eq : splitChild? row27688Orientation.signs box27688_0_gram18_run0 0 0 3 7 (33421856439687) true = box27688_0_gram18_right := by decide +kernel

private def box27688_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram18_left.bind (run row27688Orientation.signs 5 0xb37575a3a387b1a5b573))).map Grid.toRows)
private def box27688_0_gram19_run0 : Option (Grid 12) := box27688_0_gram19_run0Rows.map Grid.ofRows
private theorem box27688_0_gram19_run0_eq : (box27688_0_gram18_left.bind (run row27688Orientation.signs 5 0xb37575a3a387b1a5b573)) = box27688_0_gram19_run0 := by decide +kernel

private theorem box27688_0_gram19_run : box27688_0_gram18_left.bind (run row27688Orientation.signs 5 0xb37575a3a387b1a5b573) = box27688_0_gram19_run0 :=
  box27688_0_gram19_run0_eq

private def box27688_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram19_run0 0 0 1 7 (-96974383498957) false).map Grid.toRows)
private def box27688_0_gram19_left : Option (Grid 12) := box27688_0_gram19_leftRows.map Grid.ofRows
private theorem box27688_0_gram19_left_eq : splitChild? row27688Orientation.signs box27688_0_gram19_run0 0 0 1 7 (-96974383498957) false = box27688_0_gram19_left := by decide +kernel

private def box27688_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram19_run0 0 0 1 7 (-96974383498957) true).map Grid.toRows)
private def box27688_0_gram19_right : Option (Grid 12) := box27688_0_gram19_rightRows.map Grid.ofRows
private theorem box27688_0_gram19_right_eq : splitChild? row27688Orientation.signs box27688_0_gram19_run0 0 0 1 7 (-96974383498957) true = box27688_0_gram19_right := by decide +kernel

private def box27688_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram19_left.bind (run row27688Orientation.signs 10 0x52b6b573b2735273b39797404031327043717031))).map Grid.toRows)
private def box27688_0_gram20_run0 : Option (Grid 12) := box27688_0_gram20_run0Rows.map Grid.ofRows
private theorem box27688_0_gram20_run0_eq : (box27688_0_gram19_left.bind (run row27688Orientation.signs 10 0x52b6b573b2735273b39797404031327043717031)) = box27688_0_gram20_run0 := by decide +kernel

private theorem box27688_0_gram20_run : box27688_0_gram19_left.bind (run row27688Orientation.signs 10 0x52b6b573b2735273b39797404031327043717031) = box27688_0_gram20_run0 :=
  box27688_0_gram20_run0_eq

def box27688_0_gram20 : Tree 12 := .close 10 0x52b6b573b2735273b39797404031327043717031
private theorem box27688_0_gram20_checked : box27688_0_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27688_0_gram20_run (by decide +kernel)

private def box27688_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram19_right.bind (run row27688Orientation.signs 10 0x43b9b375b394b493b471b175b573b17375814371))).map Grid.toRows)
private def box27688_0_gram21_run0 : Option (Grid 12) := box27688_0_gram21_run0Rows.map Grid.ofRows
private theorem box27688_0_gram21_run0_eq : (box27688_0_gram19_right.bind (run row27688Orientation.signs 10 0x43b9b375b394b493b471b175b573b17375814371)) = box27688_0_gram21_run0 := by decide +kernel

private theorem box27688_0_gram21_run : box27688_0_gram19_right.bind (run row27688Orientation.signs 10 0x43b9b375b394b493b471b175b573b17375814371) = box27688_0_gram21_run0 :=
  box27688_0_gram21_run0_eq

def box27688_0_gram21 : Tree 12 := .close 10 0x43b9b375b394b493b471b175b573b17375814371
private theorem box27688_0_gram21_checked : box27688_0_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram21_run (by decide +kernel)

def box27688_0_gram19 : Tree 12 := .split 5 0xb37575a3a387b1a5b573 1 7 (-96974383498957) box27688_0_gram20 box27688_0_gram21
private theorem box27688_0_gram19_checked : box27688_0_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_0_gram19_run box27688_0_gram19_left_eq box27688_0_gram19_right_eq box27688_0_gram20_checked box27688_0_gram21_checked

private def box27688_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram18_right.bind (run row27688Orientation.signs 8 0x43b9b475b3754375b573547175a3a387))).map Grid.toRows)
private def box27688_0_gram22_run0 : Option (Grid 12) := box27688_0_gram22_run0Rows.map Grid.ofRows
private theorem box27688_0_gram22_run0_eq : (box27688_0_gram18_right.bind (run row27688Orientation.signs 8 0x43b9b475b3754375b573547175a3a387)) = box27688_0_gram22_run0 := by decide +kernel

private theorem box27688_0_gram22_run : box27688_0_gram18_right.bind (run row27688Orientation.signs 8 0x43b9b475b3754375b573547175a3a387) = box27688_0_gram22_run0 :=
  box27688_0_gram22_run0_eq

def box27688_0_gram22 : Tree 12 := .close 8 0x43b9b475b3754375b573547175a3a387
private theorem box27688_0_gram22_checked : box27688_0_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram22_run (by decide +kernel)

def box27688_0_gram18 : Tree 12 := .split 1 0xa187 3 7 (33421856439687) box27688_0_gram19 box27688_0_gram22
private theorem box27688_0_gram18_checked : box27688_0_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_0_gram18_run box27688_0_gram18_left_eq box27688_0_gram18_right_eq box27688_0_gram19_checked box27688_0_gram22_checked

private def box27688_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram17_right.bind (run row27688Orientation.signs 15 0xb083a940a471a051403143b9a187a087b875b375a175b573758175417031))).map Grid.toRows)
private def box27688_0_gram23_run0 : Option (Grid 12) := box27688_0_gram23_run0Rows.map Grid.ofRows
private theorem box27688_0_gram23_run0_eq : (box27688_0_gram17_right.bind (run row27688Orientation.signs 15 0xb083a940a471a051403143b9a187a087b875b375a175b573758175417031)) = box27688_0_gram23_run0 := by decide +kernel

private theorem box27688_0_gram23_run : box27688_0_gram17_right.bind (run row27688Orientation.signs 15 0xb083a940a471a051403143b9a187a087b875b375a175b573758175417031) = box27688_0_gram23_run0 :=
  box27688_0_gram23_run0_eq

private def box27688_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram23_run0 0 0 3 7 (33421856439687) false).map Grid.toRows)
private def box27688_0_gram23_left : Option (Grid 12) := box27688_0_gram23_leftRows.map Grid.ofRows
private theorem box27688_0_gram23_left_eq : splitChild? row27688Orientation.signs box27688_0_gram23_run0 0 0 3 7 (33421856439687) false = box27688_0_gram23_left := by decide +kernel

private def box27688_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_0_gram23_run0 0 0 3 7 (33421856439687) true).map Grid.toRows)
private def box27688_0_gram23_right : Option (Grid 12) := box27688_0_gram23_rightRows.map Grid.ofRows
private theorem box27688_0_gram23_right_eq : splitChild? row27688Orientation.signs box27688_0_gram23_run0 0 0 3 7 (33421856439687) true = box27688_0_gram23_right := by decide +kernel

private def box27688_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram23_left.bind (run row27688Orientation.signs 26 0x52b6b574b2735273b4903210b394b072b49021303210b26552732173b07340313270213043b952b6b375b5735371437170313270))).map Grid.toRows)
private def box27688_0_gram24_run0 : Option (Grid 12) := box27688_0_gram24_run0Rows.map Grid.ofRows
private theorem box27688_0_gram24_run0_eq : (box27688_0_gram23_left.bind (run row27688Orientation.signs 26 0x52b6b574b2735273b4903210b394b072b49021303210b26552732173b07340313270213043b952b6b375b5735371437170313270)) = box27688_0_gram24_run0 := by decide +kernel

private theorem box27688_0_gram24_run : box27688_0_gram23_left.bind (run row27688Orientation.signs 26 0x52b6b574b2735273b4903210b394b072b49021303210b26552732173b07340313270213043b952b6b375b5735371437170313270) = box27688_0_gram24_run0 :=
  box27688_0_gram24_run0_eq

def box27688_0_gram24 : Tree 12 := .close 26 0x52b6b574b2735273b4903210b394b072b49021303210b26552732173b07340313270213043b952b6b375b5735371437170313270
private theorem box27688_0_gram24_checked : box27688_0_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box27688_0_gram24_run (by decide +kernel)

private def box27688_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram23_right.bind (run row27688Orientation.signs 14 0x753252b6b26575a352a3b573b273a2733270b3a9a387b37575837031))).map Grid.toRows)
private def box27688_0_gram25_run0 : Option (Grid 12) := box27688_0_gram25_run0Rows.map Grid.ofRows
private theorem box27688_0_gram25_run0_eq : (box27688_0_gram23_right.bind (run row27688Orientation.signs 14 0x753252b6b26575a352a3b573b273a2733270b3a9a387b37575837031)) = box27688_0_gram25_run0 := by decide +kernel

private theorem box27688_0_gram25_run : box27688_0_gram23_right.bind (run row27688Orientation.signs 14 0x753252b6b26575a352a3b573b273a2733270b3a9a387b37575837031) = box27688_0_gram25_run0 :=
  box27688_0_gram25_run0_eq

def box27688_0_gram25 : Tree 12 := .close 14 0x753252b6b26575a352a3b573b273a2733270b3a9a387b37575837031
private theorem box27688_0_gram25_checked : box27688_0_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram25_run (by decide +kernel)

def box27688_0_gram23 : Tree 12 := .split 15 0xb083a940a471a051403143b9a187a087b875b375a175b573758175417031 3 7 (33421856439687) box27688_0_gram24 box27688_0_gram25
private theorem box27688_0_gram23_checked : box27688_0_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_0_gram23_run box27688_0_gram23_left_eq box27688_0_gram23_right_eq box27688_0_gram24_checked box27688_0_gram25_checked

def box27688_0_gram17 : Tree 12 := .split 0 0x0 1 7 (-85065168438236) box27688_0_gram18 box27688_0_gram23
private theorem box27688_0_gram17_checked : box27688_0_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_0_gram17_run box27688_0_gram17_left_eq box27688_0_gram17_right_eq box27688_0_gram18_checked box27688_0_gram23_checked

private def box27688_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram16_right.bind (run row27688Orientation.signs 4 0x7583538775a3a387))).map Grid.toRows)
private def box27688_0_gram26_run0 : Option (Grid 12) := box27688_0_gram26_run0Rows.map Grid.ofRows
private theorem box27688_0_gram26_run0_eq : (box27688_0_gram16_right.bind (run row27688Orientation.signs 4 0x7583538775a3a387)) = box27688_0_gram26_run0 := by decide +kernel

private theorem box27688_0_gram26_run : box27688_0_gram16_right.bind (run row27688Orientation.signs 4 0x7583538775a3a387) = box27688_0_gram26_run0 :=
  box27688_0_gram26_run0_eq

def box27688_0_gram26 : Tree 12 := .close 4 0x7583538775a3a387
private theorem box27688_0_gram26_checked : box27688_0_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram26_run (by decide +kernel)

def box27688_0_gram16 : Tree 12 := .split 0 0x0 3 7 (53233834805465) box27688_0_gram17 box27688_0_gram26
private theorem box27688_0_gram16_checked : box27688_0_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box27688_0_gram16_run box27688_0_gram16_left_eq box27688_0_gram16_right_eq box27688_0_gram17_checked box27688_0_gram26_checked

private def box27688_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram15_right.bind (run row27688Orientation.signs 32 0x735253717341534132a043b9a08752b6a38573857185b375b2655273758154814381b5718571b4715471a37153717051803170313270b1a7a18773857185b1758175b1747581857175417031))).map Grid.toRows)
private def box27688_0_gram27_run0 : Option (Grid 12) := box27688_0_gram27_run0Rows.map Grid.ofRows
private theorem box27688_0_gram27_run0_eq : (box27688_0_gram15_right.bind (run row27688Orientation.signs 32 0x735253717341534132a043b9a08752b6a38573857185b375b2655273758154814381b5718571b4715471a37153717051803170313270b1a7a18773857185b1758175b1747581857175417031)) = box27688_0_gram27_run0 := by decide +kernel

private def box27688_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram27_run0.bind (run row27688Orientation.signs 6 0x735253717341534132a043b9))).map Grid.toRows)
private def box27688_0_gram27_run32 : Option (Grid 12) := box27688_0_gram27_run32Rows.map Grid.ofRows
private theorem box27688_0_gram27_run32_eq : (box27688_0_gram27_run0.bind (run row27688Orientation.signs 6 0x735253717341534132a043b9)) = box27688_0_gram27_run32 := by decide +kernel

private theorem box27688_0_gram27_run : box27688_0_gram15_right.bind (run row27688Orientation.signs 38 0x735253717341534132a043b9a08752b6a38573857185b375b2655273758154814381b5718571b4715471a37153717051803170313270b1a7a18773857185b1758175b1747581857175417031) = box27688_0_gram27_run32 :=
  run_from_eq row27688Orientation.signs 32 6 0x735253717341534132a043b9a08752b6a38573857185b375b2655273758154814381b5718571b4715471a37153717051803170313270b1a7a18773857185b1758175b1747581857175417031 box27688_0_gram27_run0_eq (box27688_0_gram27_run32_eq)

def box27688_0_gram27 : Tree 12 := .close 38 0x735253717341534132a043b9a08752b6a38573857185b375b2655273758154814381b5718571b4715471a37153717051803170313270b1a7a18773857185b1758175b1747581857175417031
private theorem box27688_0_gram27_checked : box27688_0_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram27_run (by decide +kernel)

def box27688_0_gram15 : Tree 12 := .split 0 0x0 1 7 (-61246738316794) box27688_0_gram16 box27688_0_gram27
private theorem box27688_0_gram15_checked : box27688_0_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box27688_0_gram15_run box27688_0_gram15_left_eq box27688_0_gram15_right_eq box27688_0_gram16_checked box27688_0_gram27_checked

private def box27688_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_0_gram14_right.bind (run row27688Orientation.signs 5 0xa1877185a17571547583))).map Grid.toRows)
private def box27688_0_gram28_run0 : Option (Grid 12) := box27688_0_gram28_run0Rows.map Grid.ofRows
private theorem box27688_0_gram28_run0_eq : (box27688_0_gram14_right.bind (run row27688Orientation.signs 5 0xa1877185a17571547583)) = box27688_0_gram28_run0 := by decide +kernel

private theorem box27688_0_gram28_run : box27688_0_gram14_right.bind (run row27688Orientation.signs 5 0xa1877185a17571547583) = box27688_0_gram28_run0 :=
  box27688_0_gram28_run0_eq

def box27688_0_gram28 : Tree 12 := .close 5 0xa1877185a17571547583
private theorem box27688_0_gram28_checked : box27688_0_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27688_0_gram28_run (by decide +kernel)

def box27688_0_gram14 : Tree 12 := .split 1 0x7541 3 7 (92857791537020) box27688_0_gram15 box27688_0_gram28
private theorem box27688_0_gram14_checked : box27688_0_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_0_gram14_run box27688_0_gram14_left_eq box27688_0_gram14_right_eq box27688_0_gram15_checked box27688_0_gram28_checked

def box27688_0_gram0 : Tree 12 := .split 6 0x805173a8438597b450845481 1 7 (-108883598559678) box27688_0_gram1 box27688_0_gram14
private theorem box27688_0_gram0_checked : box27688_0_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_0_start = true :=
  Tree.checkToFrom_split_eq box27688_0_gram0_run box27688_0_gram0_left_eq box27688_0_gram0_right_eq box27688_0_gram1_checked box27688_0_gram14_checked

def box27688_0 : CoherenceTree 12 := .box box27688_0_gram0

theorem box27688_0_checked : box27688_0.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27688_0_gram0)
    box27688_0_start_eq box27688_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
