module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box17501_5_start : Option (Grid 12) := box17501_5_startRows.map Grid.ofRows
private theorem box17501_5_start_eq : (some (angleStart row17501Pattern row17501Cuts (205635062673177, 206004498580110))) = box17501_5_start := by decide +kernel

private def box17501_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_start.bind (run row17501Orientation.signs 4 0x97a5426573824031))).map Grid.toRows)
private def box17501_5_gram0_run0 : Option (Grid 12) := box17501_5_gram0_run0Rows.map Grid.ofRows
private theorem box17501_5_gram0_run0_eq : (box17501_5_start.bind (run row17501Orientation.signs 4 0x97a5426573824031)) = box17501_5_gram0_run0 := by decide +kernel

private theorem box17501_5_gram0_run : box17501_5_start.bind (run row17501Orientation.signs 4 0x97a5426573824031) = box17501_5_gram0_run0 :=
  box17501_5_gram0_run0_eq

private def box17501_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram0_run0 0 0 3 6 (-112494026408898) false).map Grid.toRows)
private def box17501_5_gram0_left : Option (Grid 12) := box17501_5_gram0_leftRows.map Grid.ofRows
private theorem box17501_5_gram0_left_eq : splitChild? row17501Orientation.signs box17501_5_gram0_run0 0 0 3 6 (-112494026408898) false = box17501_5_gram0_left := by decide +kernel

private def box17501_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram0_run0 0 0 3 6 (-112494026408898) true).map Grid.toRows)
private def box17501_5_gram0_right : Option (Grid 12) := box17501_5_gram0_rightRows.map Grid.ofRows
private theorem box17501_5_gram0_right_eq : splitChild? row17501Orientation.signs box17501_5_gram0_run0 0 0 3 6 (-112494026408898) true = box17501_5_gram0_right := by decide +kernel

private def box17501_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_5_gram1_run0 : Option (Grid 12) := box17501_5_gram1_run0Rows.map Grid.ofRows
private theorem box17501_5_gram1_run0_eq : (box17501_5_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_5_gram1_run0 := by decide +kernel

private theorem box17501_5_gram1_run : box17501_5_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_5_gram1_run0 :=
  box17501_5_gram1_run0_eq

private def box17501_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram1_run0 0 0 2 3 (77946171322582) false).map Grid.toRows)
private def box17501_5_gram1_left : Option (Grid 12) := box17501_5_gram1_leftRows.map Grid.ofRows
private theorem box17501_5_gram1_left_eq : splitChild? row17501Orientation.signs box17501_5_gram1_run0 0 0 2 3 (77946171322582) false = box17501_5_gram1_left := by decide +kernel

private def box17501_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram1_run0 0 0 2 3 (77946171322582) true).map Grid.toRows)
private def box17501_5_gram1_right : Option (Grid 12) := box17501_5_gram1_rightRows.map Grid.ofRows
private theorem box17501_5_gram1_right_eq : splitChild? row17501Orientation.signs box17501_5_gram1_run0 0 0 2 3 (77946171322582) true = box17501_5_gram1_right := by decide +kernel

private theorem box17501_5_gram2_run : box17501_5_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_5_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_5_gram1_left

private def box17501_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram1_left 0 0 3 6 (-159249262494504) false).map Grid.toRows)
private def box17501_5_gram2_left : Option (Grid 12) := box17501_5_gram2_leftRows.map Grid.ofRows
private theorem box17501_5_gram2_left_eq : splitChild? row17501Orientation.signs box17501_5_gram1_left 0 0 3 6 (-159249262494504) false = box17501_5_gram2_left := by decide +kernel

private def box17501_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram1_left 0 0 3 6 (-159249262494504) true).map Grid.toRows)
private def box17501_5_gram2_right : Option (Grid 12) := box17501_5_gram2_rightRows.map Grid.ofRows
private theorem box17501_5_gram2_right_eq : splitChild? row17501Orientation.signs box17501_5_gram1_left 0 0 3 6 (-159249262494504) true = box17501_5_gram2_right := by decide +kernel

private def box17501_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram2_left.bind (run row17501Orientation.signs 1 0x9863))).map Grid.toRows)
private def box17501_5_gram3_run0 : Option (Grid 12) := box17501_5_gram3_run0Rows.map Grid.ofRows
private theorem box17501_5_gram3_run0_eq : (box17501_5_gram2_left.bind (run row17501Orientation.signs 1 0x9863)) = box17501_5_gram3_run0 := by decide +kernel

private theorem box17501_5_gram3_run : box17501_5_gram2_left.bind (run row17501Orientation.signs 1 0x9863) = box17501_5_gram3_run0 :=
  box17501_5_gram3_run0_eq

private def box17501_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram3_run0 0 0 2 3 (47262800260315) false).map Grid.toRows)
private def box17501_5_gram3_left : Option (Grid 12) := box17501_5_gram3_leftRows.map Grid.ofRows
private theorem box17501_5_gram3_left_eq : splitChild? row17501Orientation.signs box17501_5_gram3_run0 0 0 2 3 (47262800260315) false = box17501_5_gram3_left := by decide +kernel

private def box17501_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram3_run0 0 0 2 3 (47262800260315) true).map Grid.toRows)
private def box17501_5_gram3_right : Option (Grid 12) := box17501_5_gram3_rightRows.map Grid.ofRows
private theorem box17501_5_gram3_right_eq : splitChild? row17501Orientation.signs box17501_5_gram3_run0 0 0 2 3 (47262800260315) true = box17501_5_gram3_right := by decide +kernel

private def box17501_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram3_left.bind (run row17501Orientation.signs 6 0x918053628132613280322130))).map Grid.toRows)
private def box17501_5_gram4_run0 : Option (Grid 12) := box17501_5_gram4_run0Rows.map Grid.ofRows
private theorem box17501_5_gram4_run0_eq : (box17501_5_gram3_left.bind (run row17501Orientation.signs 6 0x918053628132613280322130)) = box17501_5_gram4_run0 := by decide +kernel

private theorem box17501_5_gram4_run : box17501_5_gram3_left.bind (run row17501Orientation.signs 6 0x918053628132613280322130) = box17501_5_gram4_run0 :=
  box17501_5_gram4_run0_eq

private def box17501_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram4_run0 0 0 3 6 (-182626880537307) false).map Grid.toRows)
private def box17501_5_gram4_left : Option (Grid 12) := box17501_5_gram4_leftRows.map Grid.ofRows
private theorem box17501_5_gram4_left_eq : splitChild? row17501Orientation.signs box17501_5_gram4_run0 0 0 3 6 (-182626880537307) false = box17501_5_gram4_left := by decide +kernel

private def box17501_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram4_run0 0 0 3 6 (-182626880537307) true).map Grid.toRows)
private def box17501_5_gram4_right : Option (Grid 12) := box17501_5_gram4_rightRows.map Grid.ofRows
private theorem box17501_5_gram4_right_eq : splitChild? row17501Orientation.signs box17501_5_gram4_run0 0 0 3 6 (-182626880537307) true = box17501_5_gram4_right := by decide +kernel

private def box17501_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram4_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_5_gram5_run0 : Option (Grid 12) := box17501_5_gram5_run0Rows.map Grid.ofRows
private theorem box17501_5_gram5_run0_eq : (box17501_5_gram4_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_5_gram5_run0 := by decide +kernel

private theorem box17501_5_gram5_run : box17501_5_gram4_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_5_gram5_run0 :=
  box17501_5_gram5_run0_eq

def box17501_5_gram5 : Tree 12 := .close 1 0x6130
private theorem box17501_5_gram5_checked : box17501_5_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box17501_5_gram5_run (by decide +kernel)

private def box17501_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram4_right.bind (run row17501Orientation.signs 15 0x7395b28753868795853253868532b9865386b68185966193809392839863))).map Grid.toRows)
private def box17501_5_gram6_run0 : Option (Grid 12) := box17501_5_gram6_run0Rows.map Grid.ofRows
private theorem box17501_5_gram6_run0_eq : (box17501_5_gram4_right.bind (run row17501Orientation.signs 15 0x7395b28753868795853253868532b9865386b68185966193809392839863)) = box17501_5_gram6_run0 := by decide +kernel

private theorem box17501_5_gram6_run : box17501_5_gram4_right.bind (run row17501Orientation.signs 15 0x7395b28753868795853253868532b9865386b68185966193809392839863) = box17501_5_gram6_run0 :=
  box17501_5_gram6_run0_eq

private def box17501_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram6_run0 0 0 2 3 (33123177249000) false).map Grid.toRows)
private def box17501_5_gram6_left : Option (Grid 12) := box17501_5_gram6_leftRows.map Grid.ofRows
private theorem box17501_5_gram6_left_eq : splitChild? row17501Orientation.signs box17501_5_gram6_run0 0 0 2 3 (33123177249000) false = box17501_5_gram6_left := by decide +kernel

private def box17501_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram6_run0 0 0 2 3 (33123177249000) true).map Grid.toRows)
private def box17501_5_gram6_right : Option (Grid 12) := box17501_5_gram6_rightRows.map Grid.ofRows
private theorem box17501_5_gram6_right_eq : splitChild? row17501Orientation.signs box17501_5_gram6_run0 0 0 2 3 (33123177249000) true = box17501_5_gram6_right := by decide +kernel

private def box17501_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram6_left.bind (run row17501Orientation.signs 26 0x976276b192b7b283975373827182b972b37287b1b981b681b28192317120739587b2918253628132713261327032b28121307320))).map Grid.toRows)
private def box17501_5_gram7_run0 : Option (Grid 12) := box17501_5_gram7_run0Rows.map Grid.ofRows
private theorem box17501_5_gram7_run0_eq : (box17501_5_gram6_left.bind (run row17501Orientation.signs 26 0x976276b192b7b283975373827182b972b37287b1b981b681b28192317120739587b2918253628132713261327032b28121307320)) = box17501_5_gram7_run0 := by decide +kernel

private theorem box17501_5_gram7_run : box17501_5_gram6_left.bind (run row17501Orientation.signs 26 0x976276b192b7b283975373827182b972b37287b1b981b681b28192317120739587b2918253628132713261327032b28121307320) = box17501_5_gram7_run0 :=
  box17501_5_gram7_run0_eq

def box17501_5_gram7 : Tree 12 := .close 26 0x976276b192b7b283975373827182b972b37287b1b981b681b28192317120739587b2918253628132713261327032b28121307320
private theorem box17501_5_gram7_checked : box17501_5_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_5_gram7_run (by decide +kernel)

private def box17501_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram6_right.bind (run row17501Orientation.signs 6 0x82b787958562b28182302130))).map Grid.toRows)
private def box17501_5_gram8_run0 : Option (Grid 12) := box17501_5_gram8_run0Rows.map Grid.ofRows
private theorem box17501_5_gram8_run0_eq : (box17501_5_gram6_right.bind (run row17501Orientation.signs 6 0x82b787958562b28182302130)) = box17501_5_gram8_run0 := by decide +kernel

private theorem box17501_5_gram8_run : box17501_5_gram6_right.bind (run row17501Orientation.signs 6 0x82b787958562b28182302130) = box17501_5_gram8_run0 :=
  box17501_5_gram8_run0_eq

def box17501_5_gram8 : Tree 12 := .close 6 0x82b787958562b28182302130
private theorem box17501_5_gram8_checked : box17501_5_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram8_run (by decide +kernel)

def box17501_5_gram6 : Tree 12 := .split 15 0x7395b28753868795853253868532b9865386b68185966193809392839863 2 3 (33123177249000) box17501_5_gram7 box17501_5_gram8
private theorem box17501_5_gram6_checked : box17501_5_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box17501_5_gram6_run box17501_5_gram6_left_eq box17501_5_gram6_right_eq box17501_5_gram7_checked box17501_5_gram8_checked

def box17501_5_gram4 : Tree 12 := .split 6 0x918053628132613280322130 3 6 (-182626880537307) box17501_5_gram5 box17501_5_gram6
private theorem box17501_5_gram4_checked : box17501_5_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box17501_5_gram4_run box17501_5_gram4_left_eq box17501_5_gram4_right_eq box17501_5_gram5_checked box17501_5_gram6_checked

private def box17501_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram3_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_5_gram9_run0 : Option (Grid 12) := box17501_5_gram9_run0Rows.map Grid.ofRows
private theorem box17501_5_gram9_run0_eq : (box17501_5_gram3_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_5_gram9_run0 := by decide +kernel

private theorem box17501_5_gram9_run : box17501_5_gram3_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_5_gram9_run0 :=
  box17501_5_gram9_run0_eq

def box17501_5_gram9 : Tree 12 := .close 1 0x6032
private theorem box17501_5_gram9_checked : box17501_5_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram9_run (by decide +kernel)

def box17501_5_gram3 : Tree 12 := .split 1 0x9863 2 3 (47262800260315) box17501_5_gram4 box17501_5_gram9
private theorem box17501_5_gram3_checked : box17501_5_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_5_gram3_run box17501_5_gram3_left_eq box17501_5_gram3_right_eq box17501_5_gram4_checked box17501_5_gram9_checked

private theorem box17501_5_gram10_run : box17501_5_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_5_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_5_gram2_right

private def box17501_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram2_right 0 0 2 3 (48464862780134) false).map Grid.toRows)
private def box17501_5_gram10_left : Option (Grid 12) := box17501_5_gram10_leftRows.map Grid.ofRows
private theorem box17501_5_gram10_left_eq : splitChild? row17501Orientation.signs box17501_5_gram2_right 0 0 2 3 (48464862780134) false = box17501_5_gram10_left := by decide +kernel

private def box17501_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram2_right 0 0 2 3 (48464862780134) true).map Grid.toRows)
private def box17501_5_gram10_right : Option (Grid 12) := box17501_5_gram10_rightRows.map Grid.ofRows
private theorem box17501_5_gram10_right_eq : splitChild? row17501Orientation.signs box17501_5_gram2_right 0 0 2 3 (48464862780134) true = box17501_5_gram10_right := by decide +kernel

private def box17501_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram10_left.bind (run row17501Orientation.signs 4 0xb287613221305320))).map Grid.toRows)
private def box17501_5_gram11_run0 : Option (Grid 12) := box17501_5_gram11_run0Rows.map Grid.ofRows
private theorem box17501_5_gram11_run0_eq : (box17501_5_gram10_left.bind (run row17501Orientation.signs 4 0xb287613221305320)) = box17501_5_gram11_run0 := by decide +kernel

private theorem box17501_5_gram11_run : box17501_5_gram10_left.bind (run row17501Orientation.signs 4 0xb287613221305320) = box17501_5_gram11_run0 :=
  box17501_5_gram11_run0_eq

private def box17501_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram11_run0 0 0 3 6 (-135871644451701) false).map Grid.toRows)
private def box17501_5_gram11_left : Option (Grid 12) := box17501_5_gram11_leftRows.map Grid.ofRows
private theorem box17501_5_gram11_left_eq : splitChild? row17501Orientation.signs box17501_5_gram11_run0 0 0 3 6 (-135871644451701) false = box17501_5_gram11_left := by decide +kernel

private def box17501_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram11_run0 0 0 3 6 (-135871644451701) true).map Grid.toRows)
private def box17501_5_gram11_right : Option (Grid 12) := box17501_5_gram11_rightRows.map Grid.ofRows
private theorem box17501_5_gram11_right_eq : splitChild? row17501Orientation.signs box17501_5_gram11_run0 0 0 3 6 (-135871644451701) true = box17501_5_gram11_right := by decide +kernel

private def box17501_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram11_left.bind (run row17501Orientation.signs 7 0x7395538661938596928398635362))).map Grid.toRows)
private def box17501_5_gram12_run0 : Option (Grid 12) := box17501_5_gram12_run0Rows.map Grid.ofRows
private theorem box17501_5_gram12_run0_eq : (box17501_5_gram11_left.bind (run row17501Orientation.signs 7 0x7395538661938596928398635362)) = box17501_5_gram12_run0 := by decide +kernel

private theorem box17501_5_gram12_run : box17501_5_gram11_left.bind (run row17501Orientation.signs 7 0x7395538661938596928398635362) = box17501_5_gram12_run0 :=
  box17501_5_gram12_run0_eq

private def box17501_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram12_run0 0 0 2 3 (33724208508910) false).map Grid.toRows)
private def box17501_5_gram12_left : Option (Grid 12) := box17501_5_gram12_leftRows.map Grid.ofRows
private theorem box17501_5_gram12_left_eq : splitChild? row17501Orientation.signs box17501_5_gram12_run0 0 0 2 3 (33724208508910) false = box17501_5_gram12_left := by decide +kernel

private def box17501_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram12_run0 0 0 2 3 (33724208508910) true).map Grid.toRows)
private def box17501_5_gram12_right : Option (Grid 12) := box17501_5_gram12_rightRows.map Grid.ofRows
private theorem box17501_5_gram12_right_eq : splitChild? row17501Orientation.signs box17501_5_gram12_run0 0 0 2 3 (33724208508910) true = box17501_5_gram12_right := by decide +kernel

private def box17501_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram12_left.bind (run row17501Orientation.signs 17 0x968398737382873287b17382718287b1712087b271327032b2817395536281322130))).map Grid.toRows)
private def box17501_5_gram13_run0 : Option (Grid 12) := box17501_5_gram13_run0Rows.map Grid.ofRows
private theorem box17501_5_gram13_run0_eq : (box17501_5_gram12_left.bind (run row17501Orientation.signs 17 0x968398737382873287b17382718287b1712087b271327032b2817395536281322130)) = box17501_5_gram13_run0 := by decide +kernel

private theorem box17501_5_gram13_run : box17501_5_gram12_left.bind (run row17501Orientation.signs 17 0x968398737382873287b17382718287b1712087b271327032b2817395536281322130) = box17501_5_gram13_run0 :=
  box17501_5_gram13_run0_eq

def box17501_5_gram13 : Tree 12 := .close 17 0x968398737382873287b17382718287b1712087b271327032b2817395536281322130
private theorem box17501_5_gram13_checked : box17501_5_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box17501_5_gram13_run (by decide +kernel)

private def box17501_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram12_right.bind (run row17501Orientation.signs 31 0x9873975387b273b287929782b38273829762956287b176b1b681b281826192317120b28773957095819361939283916387b29182536271326132b2812130))).map Grid.toRows)
private def box17501_5_gram14_run0 : Option (Grid 12) := box17501_5_gram14_run0Rows.map Grid.ofRows
private theorem box17501_5_gram14_run0_eq : (box17501_5_gram12_right.bind (run row17501Orientation.signs 31 0x9873975387b273b287929782b38273829762956287b176b1b681b281826192317120b28773957095819361939283916387b29182536271326132b2812130)) = box17501_5_gram14_run0 := by decide +kernel

private theorem box17501_5_gram14_run : box17501_5_gram12_right.bind (run row17501Orientation.signs 31 0x9873975387b273b287929782b38273829762956287b176b1b681b281826192317120b28773957095819361939283916387b29182536271326132b2812130) = box17501_5_gram14_run0 :=
  box17501_5_gram14_run0_eq

def box17501_5_gram14 : Tree 12 := .close 31 0x9873975387b273b287929782b38273829762956287b176b1b681b281826192317120b28773957095819361939283916387b29182536271326132b2812130
private theorem box17501_5_gram14_checked : box17501_5_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram14_run (by decide +kernel)

def box17501_5_gram12 : Tree 12 := .split 7 0x7395538661938596928398635362 2 3 (33724208508910) box17501_5_gram13 box17501_5_gram14
private theorem box17501_5_gram12_checked : box17501_5_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box17501_5_gram12_run box17501_5_gram12_left_eq box17501_5_gram12_right_eq box17501_5_gram13_checked box17501_5_gram14_checked

private def box17501_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram11_right.bind (run row17501Orientation.signs 22 0x50324381739584b2b3825362516242b1b2817396538661937692856281329180829692638032859692839863))).map Grid.toRows)
private def box17501_5_gram15_run0 : Option (Grid 12) := box17501_5_gram15_run0Rows.map Grid.ofRows
private theorem box17501_5_gram15_run0_eq : (box17501_5_gram11_right.bind (run row17501Orientation.signs 22 0x50324381739584b2b3825362516242b1b2817396538661937692856281329180829692638032859692839863)) = box17501_5_gram15_run0 := by decide +kernel

private theorem box17501_5_gram15_run : box17501_5_gram11_right.bind (run row17501Orientation.signs 22 0x50324381739584b2b3825362516242b1b2817396538661937692856281329180829692638032859692839863) = box17501_5_gram15_run0 :=
  box17501_5_gram15_run0_eq

private def box17501_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram15_run0 0 0 2 3 (33724208508910) false).map Grid.toRows)
private def box17501_5_gram15_left : Option (Grid 12) := box17501_5_gram15_leftRows.map Grid.ofRows
private theorem box17501_5_gram15_left_eq : splitChild? row17501Orientation.signs box17501_5_gram15_run0 0 0 2 3 (33724208508910) false = box17501_5_gram15_left := by decide +kernel

private def box17501_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram15_run0 0 0 2 3 (33724208508910) true).map Grid.toRows)
private def box17501_5_gram15_right : Option (Grid 12) := box17501_5_gram15_rightRows.map Grid.ofRows
private theorem box17501_5_gram15_right_eq : splitChild? row17501Orientation.signs box17501_5_gram15_run0 0 0 2 3 (33724208508910) true = box17501_5_gram15_right := by decide +kernel

private def box17501_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram15_left.bind (run row17501Orientation.signs 32 0xb17671a461547693978398737453a14373827182645274326432513287b1b6814321712061208296a3957395709592839263425387b2536281327132432121305320))).map Grid.toRows)
private def box17501_5_gram16_run0 : Option (Grid 12) := box17501_5_gram16_run0Rows.map Grid.ofRows
private theorem box17501_5_gram16_run0_eq : (box17501_5_gram15_left.bind (run row17501Orientation.signs 32 0xb17671a461547693978398737453a14373827182645274326432513287b1b6814321712061208296a3957395709592839263425387b2536281327132432121305320)) = box17501_5_gram16_run0 := by decide +kernel

private def box17501_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram16_run0.bind (run row17501Orientation.signs 1 0xb176))).map Grid.toRows)
private def box17501_5_gram16_run32 : Option (Grid 12) := box17501_5_gram16_run32Rows.map Grid.ofRows
private theorem box17501_5_gram16_run32_eq : (box17501_5_gram16_run0.bind (run row17501Orientation.signs 1 0xb176)) = box17501_5_gram16_run32 := by decide +kernel

private theorem box17501_5_gram16_run : box17501_5_gram15_left.bind (run row17501Orientation.signs 33 0xb17671a461547693978398737453a14373827182645274326432513287b1b6814321712061208296a3957395709592839263425387b2536281327132432121305320) = box17501_5_gram16_run32 :=
  run_from_eq row17501Orientation.signs 32 1 0xb17671a461547693978398737453a14373827182645274326432513287b1b6814321712061208296a3957395709592839263425387b2536281327132432121305320 box17501_5_gram16_run0_eq (box17501_5_gram16_run32_eq)

def box17501_5_gram16 : Tree 12 := .close 33 0xb17671a461547693978398737453a14373827182645274326432513287b1b6814321712061208296a3957395709592839263425387b2536281327132432121305320
private theorem box17501_5_gram16_checked : box17501_5_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box17501_5_gram16_run (by decide +kernel)

private def box17501_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram15_right.bind (run row17501Orientation.signs 17 0xa4324321a2b7ba95a395b98398634253b97253626352b532b281b321432121305320))).map Grid.toRows)
private def box17501_5_gram17_run0 : Option (Grid 12) := box17501_5_gram17_run0Rows.map Grid.ofRows
private theorem box17501_5_gram17_run0_eq : (box17501_5_gram15_right.bind (run row17501Orientation.signs 17 0xa4324321a2b7ba95a395b98398634253b97253626352b532b281b321432121305320)) = box17501_5_gram17_run0 := by decide +kernel

private theorem box17501_5_gram17_run : box17501_5_gram15_right.bind (run row17501Orientation.signs 17 0xa4324321a2b7ba95a395b98398634253b97253626352b532b281b321432121305320) = box17501_5_gram17_run0 :=
  box17501_5_gram17_run0_eq

def box17501_5_gram17 : Tree 12 := .close 17 0xa4324321a2b7ba95a395b98398634253b97253626352b532b281b321432121305320
private theorem box17501_5_gram17_checked : box17501_5_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram17_run (by decide +kernel)

def box17501_5_gram15 : Tree 12 := .split 22 0x50324381739584b2b3825362516242b1b2817396538661937692856281329180829692638032859692839863 2 3 (33724208508910) box17501_5_gram16 box17501_5_gram17
private theorem box17501_5_gram15_checked : box17501_5_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box17501_5_gram15_run box17501_5_gram15_left_eq box17501_5_gram15_right_eq box17501_5_gram16_checked box17501_5_gram17_checked

def box17501_5_gram11 : Tree 12 := .split 4 0xb287613221305320 3 6 (-135871644451701) box17501_5_gram12 box17501_5_gram15
private theorem box17501_5_gram11_checked : box17501_5_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box17501_5_gram11_run box17501_5_gram11_left_eq box17501_5_gram11_right_eq box17501_5_gram12_checked box17501_5_gram15_checked

private def box17501_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_5_gram18_run0 : Option (Grid 12) := box17501_5_gram18_run0Rows.map Grid.ofRows
private theorem box17501_5_gram18_run0_eq : (box17501_5_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_5_gram18_run0 := by decide +kernel

private theorem box17501_5_gram18_run : box17501_5_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_5_gram18_run0 :=
  box17501_5_gram18_run0_eq

def box17501_5_gram18 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_5_gram18_checked : box17501_5_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram18_run (by decide +kernel)

def box17501_5_gram10 : Tree 12 := .split 0 0x0 2 3 (48464862780134) box17501_5_gram11 box17501_5_gram18
private theorem box17501_5_gram10_checked : box17501_5_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_5_gram10_run box17501_5_gram10_left_eq box17501_5_gram10_right_eq box17501_5_gram11_checked box17501_5_gram18_checked

def box17501_5_gram2 : Tree 12 := .split 0 0x0 3 6 (-159249262494504) box17501_5_gram3 box17501_5_gram10
private theorem box17501_5_gram2_checked : box17501_5_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_5_gram2_run box17501_5_gram2_left_eq box17501_5_gram2_right_eq box17501_5_gram3_checked box17501_5_gram10_checked

private def box17501_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320))).map Grid.toRows)
private def box17501_5_gram19_run0 : Option (Grid 12) := box17501_5_gram19_run0Rows.map Grid.ofRows
private theorem box17501_5_gram19_run0_eq : (box17501_5_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320)) = box17501_5_gram19_run0 := by decide +kernel

private theorem box17501_5_gram19_run : box17501_5_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320) = box17501_5_gram19_run0 :=
  box17501_5_gram19_run0_eq

def box17501_5_gram19 : Tree 12 := .close 4 0x3241432121304320
private theorem box17501_5_gram19_checked : box17501_5_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram19_run (by decide +kernel)

def box17501_5_gram1 : Tree 12 := .split 1 0x3260 2 3 (77946171322582) box17501_5_gram2 box17501_5_gram19
private theorem box17501_5_gram1_checked : box17501_5_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_5_gram1_run box17501_5_gram1_left_eq box17501_5_gram1_right_eq box17501_5_gram2_checked box17501_5_gram19_checked

private def box17501_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863))).map Grid.toRows)
private def box17501_5_gram20_run0 : Option (Grid 12) := box17501_5_gram20_run0Rows.map Grid.ofRows
private theorem box17501_5_gram20_run0_eq : (box17501_5_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863)) = box17501_5_gram20_run0 := by decide +kernel

private theorem box17501_5_gram20_run : box17501_5_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863) = box17501_5_gram20_run0 :=
  box17501_5_gram20_run0_eq

private def box17501_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram20_run0 0 0 2 3 (78043079191119) false).map Grid.toRows)
private def box17501_5_gram20_left : Option (Grid 12) := box17501_5_gram20_leftRows.map Grid.ofRows
private theorem box17501_5_gram20_left_eq : splitChild? row17501Orientation.signs box17501_5_gram20_run0 0 0 2 3 (78043079191119) false = box17501_5_gram20_left := by decide +kernel

private def box17501_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram20_run0 0 0 2 3 (78043079191119) true).map Grid.toRows)
private def box17501_5_gram20_right : Option (Grid 12) := box17501_5_gram20_rightRows.map Grid.ofRows
private theorem box17501_5_gram20_right_eq : splitChild? row17501Orientation.signs box17501_5_gram20_run0 0 0 2 3 (78043079191119) true = box17501_5_gram20_right := by decide +kernel

private def box17501_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram20_left.bind (run row17501Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box17501_5_gram21_run0 : Option (Grid 12) := box17501_5_gram21_run0Rows.map Grid.ofRows
private theorem box17501_5_gram21_run0_eq : (box17501_5_gram20_left.bind (run row17501Orientation.signs 2 0x61202130)) = box17501_5_gram21_run0 := by decide +kernel

private theorem box17501_5_gram21_run : box17501_5_gram20_left.bind (run row17501Orientation.signs 2 0x61202130) = box17501_5_gram21_run0 :=
  box17501_5_gram21_run0_eq

private def box17501_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram21_run0 0 0 3 6 (-65738790323292) false).map Grid.toRows)
private def box17501_5_gram21_left : Option (Grid 12) := box17501_5_gram21_leftRows.map Grid.ofRows
private theorem box17501_5_gram21_left_eq : splitChild? row17501Orientation.signs box17501_5_gram21_run0 0 0 3 6 (-65738790323292) false = box17501_5_gram21_left := by decide +kernel

private def box17501_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram21_run0 0 0 3 6 (-65738790323292) true).map Grid.toRows)
private def box17501_5_gram21_right : Option (Grid 12) := box17501_5_gram21_rightRows.map Grid.ofRows
private theorem box17501_5_gram21_right_eq : splitChild? row17501Orientation.signs box17501_5_gram21_run0 0 0 3 6 (-65738790323292) true = box17501_5_gram21_right := by decide +kernel

private def box17501_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram21_left.bind (run row17501Orientation.signs 2 0x80969863))).map Grid.toRows)
private def box17501_5_gram22_run0 : Option (Grid 12) := box17501_5_gram22_run0Rows.map Grid.ofRows
private theorem box17501_5_gram22_run0_eq : (box17501_5_gram21_left.bind (run row17501Orientation.signs 2 0x80969863)) = box17501_5_gram22_run0 := by decide +kernel

private theorem box17501_5_gram22_run : box17501_5_gram21_left.bind (run row17501Orientation.signs 2 0x80969863) = box17501_5_gram22_run0 :=
  box17501_5_gram22_run0_eq

private def box17501_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram22_run0 0 0 2 3 (48513316714402) false).map Grid.toRows)
private def box17501_5_gram22_left : Option (Grid 12) := box17501_5_gram22_leftRows.map Grid.ofRows
private theorem box17501_5_gram22_left_eq : splitChild? row17501Orientation.signs box17501_5_gram22_run0 0 0 2 3 (48513316714402) false = box17501_5_gram22_left := by decide +kernel

private def box17501_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram22_run0 0 0 2 3 (48513316714402) true).map Grid.toRows)
private def box17501_5_gram22_right : Option (Grid 12) := box17501_5_gram22_rightRows.map Grid.ofRows
private theorem box17501_5_gram22_right_eq : splitChild? row17501Orientation.signs box17501_5_gram22_run0 0 0 2 3 (48513316714402) true = box17501_5_gram22_right := by decide +kernel

private def box17501_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram22_left.bind (run row17501Orientation.signs 11 0x50315130503151325182853250325362803221305320))).map Grid.toRows)
private def box17501_5_gram23_run0 : Option (Grid 12) := box17501_5_gram23_run0Rows.map Grid.ofRows
private theorem box17501_5_gram23_run0_eq : (box17501_5_gram22_left.bind (run row17501Orientation.signs 11 0x50315130503151325182853250325362803221305320)) = box17501_5_gram23_run0 := by decide +kernel

private theorem box17501_5_gram23_run : box17501_5_gram22_left.bind (run row17501Orientation.signs 11 0x50315130503151325182853250325362803221305320) = box17501_5_gram23_run0 :=
  box17501_5_gram23_run0_eq

private def box17501_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram23_run0 0 0 3 6 (-93852354845408) false).map Grid.toRows)
private def box17501_5_gram23_left : Option (Grid 12) := box17501_5_gram23_leftRows.map Grid.ofRows
private theorem box17501_5_gram23_left_eq : splitChild? row17501Orientation.signs box17501_5_gram23_run0 0 0 3 6 (-93852354845408) false = box17501_5_gram23_left := by decide +kernel

private def box17501_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_5_gram23_run0 0 0 3 6 (-93852354845408) true).map Grid.toRows)
private def box17501_5_gram23_right : Option (Grid 12) := box17501_5_gram23_rightRows.map Grid.ofRows
private theorem box17501_5_gram23_right_eq : splitChild? row17501Orientation.signs box17501_5_gram23_run0 0 0 3 6 (-93852354845408) true = box17501_5_gram23_right := by decide +kernel

private def box17501_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram23_left.bind (run row17501Orientation.signs 8 0x10636152216061306180813080636052))).map Grid.toRows)
private def box17501_5_gram24_run0 : Option (Grid 12) := box17501_5_gram24_run0Rows.map Grid.ofRows
private theorem box17501_5_gram24_run0_eq : (box17501_5_gram23_left.bind (run row17501Orientation.signs 8 0x10636152216061306180813080636052)) = box17501_5_gram24_run0 := by decide +kernel

private theorem box17501_5_gram24_run : box17501_5_gram23_left.bind (run row17501Orientation.signs 8 0x10636152216061306180813080636052) = box17501_5_gram24_run0 :=
  box17501_5_gram24_run0_eq

def box17501_5_gram24 : Tree 12 := .close 8 0x10636152216061306180813080636052
private theorem box17501_5_gram24_checked : box17501_5_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box17501_5_gram24_run (by decide +kernel)

private def box17501_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram23_right.bind (run row17501Orientation.signs 3 0x105353625130))).map Grid.toRows)
private def box17501_5_gram25_run0 : Option (Grid 12) := box17501_5_gram25_run0Rows.map Grid.ofRows
private theorem box17501_5_gram25_run0_eq : (box17501_5_gram23_right.bind (run row17501Orientation.signs 3 0x105353625130)) = box17501_5_gram25_run0 := by decide +kernel

private theorem box17501_5_gram25_run : box17501_5_gram23_right.bind (run row17501Orientation.signs 3 0x105353625130) = box17501_5_gram25_run0 :=
  box17501_5_gram25_run0_eq

def box17501_5_gram25 : Tree 12 := .close 3 0x105353625130
private theorem box17501_5_gram25_checked : box17501_5_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram25_run (by decide +kernel)

def box17501_5_gram23 : Tree 12 := .split 11 0x50315130503151325182853250325362803221305320 3 6 (-93852354845408) box17501_5_gram24 box17501_5_gram25
private theorem box17501_5_gram23_checked : box17501_5_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box17501_5_gram23_run box17501_5_gram23_left_eq box17501_5_gram23_right_eq box17501_5_gram24_checked box17501_5_gram25_checked

private def box17501_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram22_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_5_gram26_run0 : Option (Grid 12) := box17501_5_gram26_run0Rows.map Grid.ofRows
private theorem box17501_5_gram26_run0_eq : (box17501_5_gram22_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_5_gram26_run0 := by decide +kernel

private theorem box17501_5_gram26_run : box17501_5_gram22_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_5_gram26_run0 :=
  box17501_5_gram26_run0_eq

def box17501_5_gram26 : Tree 12 := .close 1 0x8230
private theorem box17501_5_gram26_checked : box17501_5_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram26_run (by decide +kernel)

def box17501_5_gram22 : Tree 12 := .split 2 0x80969863 2 3 (48513316714402) box17501_5_gram23 box17501_5_gram26
private theorem box17501_5_gram22_checked : box17501_5_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box17501_5_gram22_run box17501_5_gram22_left_eq box17501_5_gram22_right_eq box17501_5_gram23_checked box17501_5_gram26_checked

private def box17501_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183))).map Grid.toRows)
private def box17501_5_gram27_run0 : Option (Grid 12) := box17501_5_gram27_run0Rows.map Grid.ofRows
private theorem box17501_5_gram27_run0_eq : (box17501_5_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183)) = box17501_5_gram27_run0 := by decide +kernel

private theorem box17501_5_gram27_run : box17501_5_gram21_right.bind (run row17501Orientation.signs 3 0x603161306183) = box17501_5_gram27_run0 :=
  box17501_5_gram27_run0_eq

def box17501_5_gram27 : Tree 12 := .close 3 0x603161306183
private theorem box17501_5_gram27_checked : box17501_5_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram27_run (by decide +kernel)

def box17501_5_gram21 : Tree 12 := .split 2 0x61202130 3 6 (-65738790323292) box17501_5_gram22 box17501_5_gram27
private theorem box17501_5_gram21_checked : box17501_5_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box17501_5_gram21_run box17501_5_gram21_left_eq box17501_5_gram21_right_eq box17501_5_gram22_checked box17501_5_gram27_checked

private def box17501_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_5_gram20_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_5_gram28_run0 : Option (Grid 12) := box17501_5_gram28_run0Rows.map Grid.ofRows
private theorem box17501_5_gram28_run0_eq : (box17501_5_gram20_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_5_gram28_run0 := by decide +kernel

private theorem box17501_5_gram28_run : box17501_5_gram20_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_5_gram28_run0 :=
  box17501_5_gram28_run0_eq

def box17501_5_gram28 : Tree 12 := .close 1 0x8230
private theorem box17501_5_gram28_checked : box17501_5_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box17501_5_gram28_run (by decide +kernel)

def box17501_5_gram20 : Tree 12 := .split 3 0x539680969863 2 3 (78043079191119) box17501_5_gram21 box17501_5_gram28
private theorem box17501_5_gram20_checked : box17501_5_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_5_gram20_run box17501_5_gram20_left_eq box17501_5_gram20_right_eq box17501_5_gram21_checked box17501_5_gram28_checked

def box17501_5_gram0 : Tree 12 := .split 4 0x97a5426573824031 3 6 (-112494026408898) box17501_5_gram1 box17501_5_gram20
private theorem box17501_5_gram0_checked : box17501_5_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_5_start = true :=
  Tree.checkToFrom_split_eq box17501_5_gram0_run box17501_5_gram0_left_eq box17501_5_gram0_right_eq box17501_5_gram1_checked box17501_5_gram20_checked

def box17501_5 : CoherenceTree 12 := .box box17501_5_gram0

theorem box17501_5_checked : box17501_5.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box17501_5_gram0)
    box17501_5_start_eq box17501_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
