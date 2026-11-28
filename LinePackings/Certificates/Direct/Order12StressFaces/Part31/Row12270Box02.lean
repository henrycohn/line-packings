module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12270 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12270_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12270Pattern row12270Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12270_2_start : Option (Grid 12) := box12270_2_startRows.map Grid.ofRows
private theorem box12270_2_start_eq : (some (angleStart row12270Pattern row12270Cuts (204896190859312, 205265626766245))) = box12270_2_start := by decide +kernel

private def box12270_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_2_start.bind (run row12270Orientation.signs 10 0x612091a4a1942130321091a4a1942130321097b6))).map Grid.toRows)
private def box12270_2_gram0_run0 : Option (Grid 12) := box12270_2_gram0_run0Rows.map Grid.ofRows
private theorem box12270_2_gram0_run0_eq : (box12270_2_start.bind (run row12270Orientation.signs 10 0x612091a4a1942130321091a4a1942130321097b6)) = box12270_2_gram0_run0 := by decide +kernel

private theorem box12270_2_gram0_run : box12270_2_start.bind (run row12270Orientation.signs 10 0x612091a4a1942130321091a4a1942130321097b6) = box12270_2_gram0_run0 :=
  box12270_2_gram0_run0_eq

private def box12270_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_2_gram0_run0 0 0 3 9 (106287899987994) false).map Grid.toRows)
private def box12270_2_gram0_left : Option (Grid 12) := box12270_2_gram0_leftRows.map Grid.ofRows
private theorem box12270_2_gram0_left_eq : splitChild? row12270Orientation.signs box12270_2_gram0_run0 0 0 3 9 (106287899987994) false = box12270_2_gram0_left := by decide +kernel

private def box12270_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_2_gram0_run0 0 0 3 9 (106287899987994) true).map Grid.toRows)
private def box12270_2_gram0_right : Option (Grid 12) := box12270_2_gram0_rightRows.map Grid.ofRows
private theorem box12270_2_gram0_right_eq : splitChild? row12270Orientation.signs box12270_2_gram0_run0 0 0 3 9 (106287899987994) true = box12270_2_gram0_right := by decide +kernel

private theorem box12270_2_gram1_run : box12270_2_gram0_left.bind (run row12270Orientation.signs 0 0x0) = box12270_2_gram0_left :=
  run_from_zero row12270Orientation.signs 0 box12270_2_gram0_left

private def box12270_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_2_gram0_left 0 0 7 9 (-126192800193955) false).map Grid.toRows)
private def box12270_2_gram1_left : Option (Grid 12) := box12270_2_gram1_leftRows.map Grid.ofRows
private theorem box12270_2_gram1_left_eq : splitChild? row12270Orientation.signs box12270_2_gram0_left 0 0 7 9 (-126192800193955) false = box12270_2_gram1_left := by decide +kernel

private def box12270_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_2_gram0_left 0 0 7 9 (-126192800193955) true).map Grid.toRows)
private def box12270_2_gram1_right : Option (Grid 12) := box12270_2_gram1_rightRows.map Grid.ofRows
private theorem box12270_2_gram1_right_eq : splitChild? row12270Orientation.signs box12270_2_gram0_left 0 0 7 9 (-126192800193955) true = box12270_2_gram1_right := by decide +kernel

private theorem box12270_2_gram2_run : box12270_2_gram1_left.bind (run row12270Orientation.signs 0 0x0) = box12270_2_gram1_left :=
  run_from_zero row12270Orientation.signs 0 box12270_2_gram1_left

private def box12270_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_2_gram1_left 0 0 3 9 (61558082572318) false).map Grid.toRows)
private def box12270_2_gram2_left : Option (Grid 12) := box12270_2_gram2_leftRows.map Grid.ofRows
private theorem box12270_2_gram2_left_eq : splitChild? row12270Orientation.signs box12270_2_gram1_left 0 0 3 9 (61558082572318) false = box12270_2_gram2_left := by decide +kernel

private def box12270_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_2_gram1_left 0 0 3 9 (61558082572318) true).map Grid.toRows)
private def box12270_2_gram2_right : Option (Grid 12) := box12270_2_gram2_rightRows.map Grid.ofRows
private theorem box12270_2_gram2_right_eq : splitChild? row12270Orientation.signs box12270_2_gram1_left 0 0 3 9 (61558082572318) true = box12270_2_gram2_right := by decide +kernel

private def box12270_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_2_gram2_left.bind (run row12270Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12270_2_gram3_run0 : Option (Grid 12) := box12270_2_gram3_run0Rows.map Grid.ofRows
private theorem box12270_2_gram3_run0_eq : (box12270_2_gram2_left.bind (run row12270Orientation.signs 2 0x304143a9)) = box12270_2_gram3_run0 := by decide +kernel

private theorem box12270_2_gram3_run : box12270_2_gram2_left.bind (run row12270Orientation.signs 2 0x304143a9) = box12270_2_gram3_run0 :=
  box12270_2_gram3_run0_eq

def box12270_2_gram3 : Tree 12 := .close 2 0x304143a9
private theorem box12270_2_gram3_checked : box12270_2_gram3.checkToFrom row12270Orientation.signs (fun _ => false) box12270_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box12270_2_gram3_run (by decide +kernel)

private def box12270_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_2_gram2_right.bind (run row12270Orientation.signs 4 0x91a791a4a1949173))).map Grid.toRows)
private def box12270_2_gram4_run0 : Option (Grid 12) := box12270_2_gram4_run0Rows.map Grid.ofRows
private theorem box12270_2_gram4_run0_eq : (box12270_2_gram2_right.bind (run row12270Orientation.signs 4 0x91a791a4a1949173)) = box12270_2_gram4_run0 := by decide +kernel

private theorem box12270_2_gram4_run : box12270_2_gram2_right.bind (run row12270Orientation.signs 4 0x91a791a4a1949173) = box12270_2_gram4_run0 :=
  box12270_2_gram4_run0_eq

def box12270_2_gram4 : Tree 12 := .close 4 0x91a791a4a1949173
private theorem box12270_2_gram4_checked : box12270_2_gram4.checkToFrom row12270Orientation.signs (fun _ => false) box12270_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12270_2_gram4_run (by decide +kernel)

def box12270_2_gram2 : Tree 12 := .split 0 0x0 3 9 (61558082572318) box12270_2_gram3 box12270_2_gram4
private theorem box12270_2_gram2_checked : box12270_2_gram2.checkToFrom row12270Orientation.signs (fun _ => false) box12270_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12270_2_gram2_run box12270_2_gram2_left_eq box12270_2_gram2_right_eq box12270_2_gram3_checked box12270_2_gram4_checked

private def box12270_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_2_gram1_right.bind (run row12270Orientation.signs 28 0x612060b92197906260329271213032102197729692717296b0a3a08163719271a0987296617481a381939271903161a9a697a19461949174))).map Grid.toRows)
private def box12270_2_gram5_run0 : Option (Grid 12) := box12270_2_gram5_run0Rows.map Grid.ofRows
private theorem box12270_2_gram5_run0_eq : (box12270_2_gram1_right.bind (run row12270Orientation.signs 28 0x612060b92197906260329271213032102197729692717296b0a3a08163719271a0987296617481a381939271903161a9a697a19461949174)) = box12270_2_gram5_run0 := by decide +kernel

private theorem box12270_2_gram5_run : box12270_2_gram1_right.bind (run row12270Orientation.signs 28 0x612060b92197906260329271213032102197729692717296b0a3a08163719271a0987296617481a381939271903161a9a697a19461949174) = box12270_2_gram5_run0 :=
  box12270_2_gram5_run0_eq

def box12270_2_gram5 : Tree 12 := .close 28 0x612060b92197906260329271213032102197729692717296b0a3a08163719271a0987296617481a381939271903161a9a697a19461949174
private theorem box12270_2_gram5_checked : box12270_2_gram5.checkToFrom row12270Orientation.signs (fun _ => false) box12270_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box12270_2_gram5_run (by decide +kernel)

def box12270_2_gram1 : Tree 12 := .split 0 0x0 7 9 (-126192800193955) box12270_2_gram2 box12270_2_gram5
private theorem box12270_2_gram1_checked : box12270_2_gram1.checkToFrom row12270Orientation.signs (fun _ => false) box12270_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12270_2_gram1_run box12270_2_gram1_left_eq box12270_2_gram1_right_eq box12270_2_gram2_checked box12270_2_gram5_checked

private def box12270_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_2_gram0_right.bind (run row12270Orientation.signs 8 0x61a7a194719461949174a69391739731))).map Grid.toRows)
private def box12270_2_gram6_run0 : Option (Grid 12) := box12270_2_gram6_run0Rows.map Grid.ofRows
private theorem box12270_2_gram6_run0_eq : (box12270_2_gram0_right.bind (run row12270Orientation.signs 8 0x61a7a194719461949174a69391739731)) = box12270_2_gram6_run0 := by decide +kernel

private theorem box12270_2_gram6_run : box12270_2_gram0_right.bind (run row12270Orientation.signs 8 0x61a7a194719461949174a69391739731) = box12270_2_gram6_run0 :=
  box12270_2_gram6_run0_eq

def box12270_2_gram6 : Tree 12 := .close 8 0x61a7a194719461949174a69391739731
private theorem box12270_2_gram6_checked : box12270_2_gram6.checkToFrom row12270Orientation.signs (fun _ => false) box12270_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12270_2_gram6_run (by decide +kernel)

def box12270_2_gram0 : Tree 12 := .split 10 0x612091a4a1942130321091a4a1942130321097b6 3 9 (106287899987994) box12270_2_gram1 box12270_2_gram6
private theorem box12270_2_gram0_checked : box12270_2_gram0.checkToFrom row12270Orientation.signs (fun _ => false) box12270_2_start = true :=
  Tree.checkToFrom_split_eq box12270_2_gram0_run box12270_2_gram0_left_eq box12270_2_gram0_right_eq box12270_2_gram1_checked box12270_2_gram6_checked

def box12270_2 : CoherenceTree 12 := .box box12270_2_gram0

theorem box12270_2_checked : box12270_2.withAngles row12270Pattern row12270Orientation.signs row12270Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12270Pattern) (s := row12270Orientation.signs) (cuts := row12270Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12270_2_gram0)
    box12270_2_start_eq box12270_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
