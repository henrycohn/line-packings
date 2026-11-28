module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12263_11_start : Option (Grid 12) := box12263_11_startRows.map Grid.ofRows
private theorem box12263_11_start_eq : (some (angleStart row12263Pattern row12263Cuts (207851678114774, 208221114021707))) = box12263_11_start := by decide +kernel

private def box12263_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_start.bind (run row12263Orientation.signs 13 0x927121303210439193712130321072b6b976a974917421303210))).map Grid.toRows)
private def box12263_11_gram0_run0 : Option (Grid 12) := box12263_11_gram0_run0Rows.map Grid.ofRows
private theorem box12263_11_gram0_run0_eq : (box12263_11_start.bind (run row12263Orientation.signs 13 0x927121303210439193712130321072b6b976a974917421303210)) = box12263_11_gram0_run0 := by decide +kernel

private theorem box12263_11_gram0_run : box12263_11_start.bind (run row12263Orientation.signs 13 0x927121303210439193712130321072b6b976a974917421303210) = box12263_11_gram0_run0 :=
  box12263_11_gram0_run0_eq

private def box12263_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram0_run0 0 0 6 8 (-116858542213403) false).map Grid.toRows)
private def box12263_11_gram0_left : Option (Grid 12) := box12263_11_gram0_leftRows.map Grid.ofRows
private theorem box12263_11_gram0_left_eq : splitChild? row12263Orientation.signs box12263_11_gram0_run0 0 0 6 8 (-116858542213403) false = box12263_11_gram0_left := by decide +kernel

private def box12263_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram0_run0 0 0 6 8 (-116858542213403) true).map Grid.toRows)
private def box12263_11_gram0_right : Option (Grid 12) := box12263_11_gram0_rightRows.map Grid.ofRows
private theorem box12263_11_gram0_right_eq : splitChild? row12263Orientation.signs box12263_11_gram0_run0 0 0 6 8 (-116858542213403) true = box12263_11_gram0_right := by decide +kernel

private def box12263_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram0_left.bind (run row12263Orientation.signs 18 0x328082969271213032808296927121303280829692712130328082969271213032808296))).map Grid.toRows)
private def box12263_11_gram1_run0 : Option (Grid 12) := box12263_11_gram1_run0Rows.map Grid.ofRows
private theorem box12263_11_gram1_run0_eq : (box12263_11_gram0_left.bind (run row12263Orientation.signs 18 0x328082969271213032808296927121303280829692712130328082969271213032808296)) = box12263_11_gram1_run0 := by decide +kernel

private theorem box12263_11_gram1_run : box12263_11_gram0_left.bind (run row12263Orientation.signs 18 0x328082969271213032808296927121303280829692712130328082969271213032808296) = box12263_11_gram1_run0 :=
  box12263_11_gram1_run0_eq

private def box12263_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram1_run0 0 0 8 11 (-116858542213403) false).map Grid.toRows)
private def box12263_11_gram1_left : Option (Grid 12) := box12263_11_gram1_leftRows.map Grid.ofRows
private theorem box12263_11_gram1_left_eq : splitChild? row12263Orientation.signs box12263_11_gram1_run0 0 0 8 11 (-116858542213403) false = box12263_11_gram1_left := by decide +kernel

private def box12263_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram1_run0 0 0 8 11 (-116858542213403) true).map Grid.toRows)
private def box12263_11_gram1_right : Option (Grid 12) := box12263_11_gram1_rightRows.map Grid.ofRows
private theorem box12263_11_gram1_right_eq : splitChild? row12263Orientation.signs box12263_11_gram1_run0 0 0 8 11 (-116858542213403) true = box12263_11_gram1_right := by decide +kernel

private def box12263_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram1_left.bind (run row12263Orientation.signs 17 0x519881975197958775b251a29582876272b68296b285b852927172baa2b682b5b285))).map Grid.toRows)
private def box12263_11_gram2_run0 : Option (Grid 12) := box12263_11_gram2_run0Rows.map Grid.ofRows
private theorem box12263_11_gram2_run0_eq : (box12263_11_gram1_left.bind (run row12263Orientation.signs 17 0x519881975197958775b251a29582876272b68296b285b852927172baa2b682b5b285)) = box12263_11_gram2_run0 := by decide +kernel

private theorem box12263_11_gram2_run : box12263_11_gram1_left.bind (run row12263Orientation.signs 17 0x519881975197958775b251a29582876272b68296b285b852927172baa2b682b5b285) = box12263_11_gram2_run0 :=
  box12263_11_gram2_run0_eq

def box12263_11_gram2 : Tree 12 := .close 17 0x519881975197958775b251a29582876272b68296b285b852927172baa2b682b5b285
private theorem box12263_11_gram2_checked : box12263_11_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram2_run (by decide +kernel)

private def box12263_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram1_right.bind (run row12263Orientation.signs 28 0x8296927121307283328082969271213072833280829692712130728332808296927121303280829692712130328087b6829686b792712130))).map Grid.toRows)
private def box12263_11_gram3_run0 : Option (Grid 12) := box12263_11_gram3_run0Rows.map Grid.ofRows
private theorem box12263_11_gram3_run0_eq : (box12263_11_gram1_right.bind (run row12263Orientation.signs 28 0x8296927121307283328082969271213072833280829692712130728332808296927121303280829692712130328087b6829686b792712130)) = box12263_11_gram3_run0 := by decide +kernel

private theorem box12263_11_gram3_run : box12263_11_gram1_right.bind (run row12263Orientation.signs 28 0x8296927121307283328082969271213072833280829692712130728332808296927121303280829692712130328087b6829686b792712130) = box12263_11_gram3_run0 :=
  box12263_11_gram3_run0_eq

private def box12263_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram3_run0 0 0 8 11 (-71177256309251) false).map Grid.toRows)
private def box12263_11_gram3_left : Option (Grid 12) := box12263_11_gram3_leftRows.map Grid.ofRows
private theorem box12263_11_gram3_left_eq : splitChild? row12263Orientation.signs box12263_11_gram3_run0 0 0 8 11 (-71177256309251) false = box12263_11_gram3_left := by decide +kernel

private def box12263_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram3_run0 0 0 8 11 (-71177256309251) true).map Grid.toRows)
private def box12263_11_gram3_right : Option (Grid 12) := box12263_11_gram3_rightRows.map Grid.ofRows
private theorem box12263_11_gram3_right_eq : splitChild? row12263Orientation.signs box12263_11_gram3_run0 0 0 8 11 (-71177256309251) true = box12263_11_gram3_right := by decide +kernel

private def box12263_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram3_left.bind (run row12263Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12263_11_gram4_run0 : Option (Grid 12) := box12263_11_gram4_run0Rows.map Grid.ofRows
private theorem box12263_11_gram4_run0_eq : (box12263_11_gram3_left.bind (run row12263Orientation.signs 1 0x8120)) = box12263_11_gram4_run0 := by decide +kernel

private theorem box12263_11_gram4_run : box12263_11_gram3_left.bind (run row12263Orientation.signs 1 0x8120) = box12263_11_gram4_run0 :=
  box12263_11_gram4_run0_eq

def box12263_11_gram4 : Tree 12 := .close 1 0x8120
private theorem box12263_11_gram4_checked : box12263_11_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram4_run (by decide +kernel)

private def box12263_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram3_right.bind (run row12263Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12263_11_gram5_run0 : Option (Grid 12) := box12263_11_gram5_run0Rows.map Grid.ofRows
private theorem box12263_11_gram5_run0_eq : (box12263_11_gram3_right.bind (run row12263Orientation.signs 1 0x8120)) = box12263_11_gram5_run0 := by decide +kernel

private theorem box12263_11_gram5_run : box12263_11_gram3_right.bind (run row12263Orientation.signs 1 0x8120) = box12263_11_gram5_run0 :=
  box12263_11_gram5_run0_eq

def box12263_11_gram5 : Tree 12 := .close 1 0x8120
private theorem box12263_11_gram5_checked : box12263_11_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram5_run (by decide +kernel)

def box12263_11_gram3 : Tree 12 := .split 28 0x8296927121307283328082969271213072833280829692712130728332808296927121303280829692712130328087b6829686b792712130 8 11 (-71177256309251) box12263_11_gram4 box12263_11_gram5
private theorem box12263_11_gram3_checked : box12263_11_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram3_run box12263_11_gram3_left_eq box12263_11_gram3_right_eq box12263_11_gram4_checked box12263_11_gram5_checked

def box12263_11_gram1 : Tree 12 := .split 18 0x328082969271213032808296927121303280829692712130328082969271213032808296 8 11 (-116858542213403) box12263_11_gram2 box12263_11_gram3
private theorem box12263_11_gram1_checked : box12263_11_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram1_run box12263_11_gram1_left_eq box12263_11_gram1_right_eq box12263_11_gram2_checked box12263_11_gram3_checked

private def box12263_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram0_right.bind (run row12263Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12263_11_gram6_run0 : Option (Grid 12) := box12263_11_gram6_run0Rows.map Grid.ofRows
private theorem box12263_11_gram6_run0_eq : (box12263_11_gram0_right.bind (run row12263Orientation.signs 2 0x43104031)) = box12263_11_gram6_run0 := by decide +kernel

private theorem box12263_11_gram6_run : box12263_11_gram0_right.bind (run row12263Orientation.signs 2 0x43104031) = box12263_11_gram6_run0 :=
  box12263_11_gram6_run0_eq

private def box12263_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram6_run0 0 0 8 11 (-116858542213403) false).map Grid.toRows)
private def box12263_11_gram6_left : Option (Grid 12) := box12263_11_gram6_leftRows.map Grid.ofRows
private theorem box12263_11_gram6_left_eq : splitChild? row12263Orientation.signs box12263_11_gram6_run0 0 0 8 11 (-116858542213403) false = box12263_11_gram6_left := by decide +kernel

private def box12263_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram6_run0 0 0 8 11 (-116858542213403) true).map Grid.toRows)
private def box12263_11_gram6_right : Option (Grid 12) := box12263_11_gram6_rightRows.map Grid.ofRows
private theorem box12263_11_gram6_right_eq : splitChild? row12263Orientation.signs box12263_11_gram6_run0 0 0 8 11 (-116858542213403) true = box12263_11_gram6_right := by decide +kernel

private def box12263_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram6_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_11_gram7_run0 : Option (Grid 12) := box12263_11_gram7_run0Rows.map Grid.ofRows
private theorem box12263_11_gram7_run0_eq : (box12263_11_gram6_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_11_gram7_run0 := by decide +kernel

private theorem box12263_11_gram7_run : box12263_11_gram6_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_11_gram7_run0 :=
  box12263_11_gram7_run0_eq

private def box12263_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram7_run0 0 0 6 8 (-71177256309251) false).map Grid.toRows)
private def box12263_11_gram7_left : Option (Grid 12) := box12263_11_gram7_leftRows.map Grid.ofRows
private theorem box12263_11_gram7_left_eq : splitChild? row12263Orientation.signs box12263_11_gram7_run0 0 0 6 8 (-71177256309251) false = box12263_11_gram7_left := by decide +kernel

private def box12263_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram7_run0 0 0 6 8 (-71177256309251) true).map Grid.toRows)
private def box12263_11_gram7_right : Option (Grid 12) := box12263_11_gram7_rightRows.map Grid.ofRows
private theorem box12263_11_gram7_right_eq : splitChild? row12263Orientation.signs box12263_11_gram7_run0 0 0 6 8 (-71177256309251) true = box12263_11_gram7_right := by decide +kernel

private def box12263_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram7_left.bind (run row12263Orientation.signs 1 0x8296))).map Grid.toRows)
private def box12263_11_gram8_run0 : Option (Grid 12) := box12263_11_gram8_run0Rows.map Grid.ofRows
private theorem box12263_11_gram8_run0_eq : (box12263_11_gram7_left.bind (run row12263Orientation.signs 1 0x8296)) = box12263_11_gram8_run0 := by decide +kernel

private theorem box12263_11_gram8_run : box12263_11_gram7_left.bind (run row12263Orientation.signs 1 0x8296) = box12263_11_gram8_run0 :=
  box12263_11_gram8_run0_eq

private def box12263_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram8_run0 0 0 8 11 (-162539828117555) false).map Grid.toRows)
private def box12263_11_gram8_left : Option (Grid 12) := box12263_11_gram8_leftRows.map Grid.ofRows
private theorem box12263_11_gram8_left_eq : splitChild? row12263Orientation.signs box12263_11_gram8_run0 0 0 8 11 (-162539828117555) false = box12263_11_gram8_left := by decide +kernel

private def box12263_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram8_run0 0 0 8 11 (-162539828117555) true).map Grid.toRows)
private def box12263_11_gram8_right : Option (Grid 12) := box12263_11_gram8_rightRows.map Grid.ofRows
private theorem box12263_11_gram8_right_eq : splitChild? row12263Orientation.signs box12263_11_gram8_run0 0 0 8 11 (-162539828117555) true = box12263_11_gram8_right := by decide +kernel

private def box12263_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram8_left.bind (run row12263Orientation.signs 22 0x7321213032102197928682b5b285917482a32173a8637192637272919271213032102197a8b6928682b5b285))).map Grid.toRows)
private def box12263_11_gram9_run0 : Option (Grid 12) := box12263_11_gram9_run0Rows.map Grid.ofRows
private theorem box12263_11_gram9_run0_eq : (box12263_11_gram8_left.bind (run row12263Orientation.signs 22 0x7321213032102197928682b5b285917482a32173a8637192637272919271213032102197a8b6928682b5b285)) = box12263_11_gram9_run0 := by decide +kernel

private theorem box12263_11_gram9_run : box12263_11_gram8_left.bind (run row12263Orientation.signs 22 0x7321213032102197928682b5b285917482a32173a8637192637272919271213032102197a8b6928682b5b285) = box12263_11_gram9_run0 :=
  box12263_11_gram9_run0_eq

def box12263_11_gram9 : Tree 12 := .close 22 0x7321213032102197928682b5b285917482a32173a8637192637272919271213032102197a8b6928682b5b285
private theorem box12263_11_gram9_checked : box12263_11_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram9_run (by decide +kernel)

private def box12263_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram8_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_11_gram10_run0 : Option (Grid 12) := box12263_11_gram10_run0Rows.map Grid.ofRows
private theorem box12263_11_gram10_run0_eq : (box12263_11_gram8_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_11_gram10_run0 := by decide +kernel

private theorem box12263_11_gram10_run : box12263_11_gram8_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_11_gram10_run0 :=
  box12263_11_gram10_run0_eq

private def box12263_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram10_run0 0 0 6 8 (-94017899261327) false).map Grid.toRows)
private def box12263_11_gram10_left : Option (Grid 12) := box12263_11_gram10_leftRows.map Grid.ofRows
private theorem box12263_11_gram10_left_eq : splitChild? row12263Orientation.signs box12263_11_gram10_run0 0 0 6 8 (-94017899261327) false = box12263_11_gram10_left := by decide +kernel

private def box12263_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram10_run0 0 0 6 8 (-94017899261327) true).map Grid.toRows)
private def box12263_11_gram10_right : Option (Grid 12) := box12263_11_gram10_rightRows.map Grid.ofRows
private theorem box12263_11_gram10_right_eq : splitChild? row12263Orientation.signs box12263_11_gram10_run0 0 0 6 8 (-94017899261327) true = box12263_11_gram10_right := by decide +kernel

private def box12263_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram10_left.bind (run row12263Orientation.signs 12 0xb296b986b985b285956292712130321065b8219782969286))).map Grid.toRows)
private def box12263_11_gram11_run0 : Option (Grid 12) := box12263_11_gram11_run0Rows.map Grid.ofRows
private theorem box12263_11_gram11_run0_eq : (box12263_11_gram10_left.bind (run row12263Orientation.signs 12 0xb296b986b985b285956292712130321065b8219782969286)) = box12263_11_gram11_run0 := by decide +kernel

private theorem box12263_11_gram11_run : box12263_11_gram10_left.bind (run row12263Orientation.signs 12 0xb296b986b985b285956292712130321065b8219782969286) = box12263_11_gram11_run0 :=
  box12263_11_gram11_run0_eq

def box12263_11_gram11 : Tree 12 := .close 12 0xb296b986b985b285956292712130321065b8219782969286
private theorem box12263_11_gram11_checked : box12263_11_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram11_run (by decide +kernel)

private theorem box12263_11_gram12_run : box12263_11_gram10_right.bind (run row12263Orientation.signs 0 0x0) = box12263_11_gram10_right :=
  run_from_zero row12263Orientation.signs 0 box12263_11_gram10_right

private def box12263_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram10_right 0 0 8 11 (-139699185165479) false).map Grid.toRows)
private def box12263_11_gram12_left : Option (Grid 12) := box12263_11_gram12_leftRows.map Grid.ofRows
private theorem box12263_11_gram12_left_eq : splitChild? row12263Orientation.signs box12263_11_gram10_right 0 0 8 11 (-139699185165479) false = box12263_11_gram12_left := by decide +kernel

private def box12263_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram10_right 0 0 8 11 (-139699185165479) true).map Grid.toRows)
private def box12263_11_gram12_right : Option (Grid 12) := box12263_11_gram12_rightRows.map Grid.ofRows
private theorem box12263_11_gram12_right_eq : splitChild? row12263Orientation.signs box12263_11_gram10_right 0 0 8 11 (-139699185165479) true = box12263_11_gram12_right := by decide +kernel

private def box12263_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram12_left.bind (run row12263Orientation.signs 14 0xb296b986b985b28582a3956292712130321065b82197a8b6928682b5))).map Grid.toRows)
private def box12263_11_gram13_run0 : Option (Grid 12) := box12263_11_gram13_run0Rows.map Grid.ofRows
private theorem box12263_11_gram13_run0_eq : (box12263_11_gram12_left.bind (run row12263Orientation.signs 14 0xb296b986b985b28582a3956292712130321065b82197a8b6928682b5)) = box12263_11_gram13_run0 := by decide +kernel

private theorem box12263_11_gram13_run : box12263_11_gram12_left.bind (run row12263Orientation.signs 14 0xb296b986b985b28582a3956292712130321065b82197a8b6928682b5) = box12263_11_gram13_run0 :=
  box12263_11_gram13_run0_eq

def box12263_11_gram13 : Tree 12 := .close 14 0xb296b986b985b28582a3956292712130321065b82197a8b6928682b5
private theorem box12263_11_gram13_checked : box12263_11_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram13_run (by decide +kernel)

private def box12263_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram12_right.bind (run row12263Orientation.signs 5 0xb698b986b985956265b8))).map Grid.toRows)
private def box12263_11_gram14_run0 : Option (Grid 12) := box12263_11_gram14_run0Rows.map Grid.ofRows
private theorem box12263_11_gram14_run0_eq : (box12263_11_gram12_right.bind (run row12263Orientation.signs 5 0xb698b986b985956265b8)) = box12263_11_gram14_run0 := by decide +kernel

private theorem box12263_11_gram14_run : box12263_11_gram12_right.bind (run row12263Orientation.signs 5 0xb698b986b985956265b8) = box12263_11_gram14_run0 :=
  box12263_11_gram14_run0_eq

def box12263_11_gram14 : Tree 12 := .close 5 0xb698b986b985956265b8
private theorem box12263_11_gram14_checked : box12263_11_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram14_run (by decide +kernel)

def box12263_11_gram12 : Tree 12 := .split 0 0x0 8 11 (-139699185165479) box12263_11_gram13 box12263_11_gram14
private theorem box12263_11_gram12_checked : box12263_11_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram12_run box12263_11_gram12_left_eq box12263_11_gram12_right_eq box12263_11_gram13_checked box12263_11_gram14_checked

def box12263_11_gram10 : Tree 12 := .split 2 0xa8b787b6 6 8 (-94017899261327) box12263_11_gram11 box12263_11_gram12
private theorem box12263_11_gram10_checked : box12263_11_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram10_run box12263_11_gram10_left_eq box12263_11_gram10_right_eq box12263_11_gram11_checked box12263_11_gram12_checked

def box12263_11_gram8 : Tree 12 := .split 1 0x8296 8 11 (-162539828117555) box12263_11_gram9 box12263_11_gram10
private theorem box12263_11_gram8_checked : box12263_11_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram8_run box12263_11_gram8_left_eq box12263_11_gram8_right_eq box12263_11_gram9_checked box12263_11_gram10_checked

private theorem box12263_11_gram15_run : box12263_11_gram7_right.bind (run row12263Orientation.signs 0 0x0) = box12263_11_gram7_right :=
  run_from_zero row12263Orientation.signs 0 box12263_11_gram7_right

private def box12263_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram7_right 0 0 8 11 (-162539828117555) false).map Grid.toRows)
private def box12263_11_gram15_left : Option (Grid 12) := box12263_11_gram15_leftRows.map Grid.ofRows
private theorem box12263_11_gram15_left_eq : splitChild? row12263Orientation.signs box12263_11_gram7_right 0 0 8 11 (-162539828117555) false = box12263_11_gram15_left := by decide +kernel

private def box12263_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram7_right 0 0 8 11 (-162539828117555) true).map Grid.toRows)
private def box12263_11_gram15_right : Option (Grid 12) := box12263_11_gram15_rightRows.map Grid.ofRows
private theorem box12263_11_gram15_right_eq : splitChild? row12263Orientation.signs box12263_11_gram7_right 0 0 8 11 (-162539828117555) true = box12263_11_gram15_right := by decide +kernel

private theorem box12263_11_gram16_run : box12263_11_gram15_left.bind (run row12263Orientation.signs 0 0x0) = box12263_11_gram15_left :=
  run_from_zero row12263Orientation.signs 0 box12263_11_gram15_left

private def box12263_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram15_left 0 0 6 8 (-48336613357175) false).map Grid.toRows)
private def box12263_11_gram16_left : Option (Grid 12) := box12263_11_gram16_leftRows.map Grid.ofRows
private theorem box12263_11_gram16_left_eq : splitChild? row12263Orientation.signs box12263_11_gram15_left 0 0 6 8 (-48336613357175) false = box12263_11_gram16_left := by decide +kernel

private def box12263_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram15_left 0 0 6 8 (-48336613357175) true).map Grid.toRows)
private def box12263_11_gram16_right : Option (Grid 12) := box12263_11_gram16_rightRows.map Grid.ofRows
private theorem box12263_11_gram16_right_eq : splitChild? row12263Orientation.signs box12263_11_gram15_left 0 0 6 8 (-48336613357175) true = box12263_11_gram16_right := by decide +kernel

private theorem box12263_11_gram17_run : box12263_11_gram16_left.bind (run row12263Orientation.signs 0 0x0) = box12263_11_gram16_left :=
  run_from_zero row12263Orientation.signs 0 box12263_11_gram16_left

private def box12263_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram16_left 0 0 8 11 (-185380471069631) false).map Grid.toRows)
private def box12263_11_gram17_left : Option (Grid 12) := box12263_11_gram17_leftRows.map Grid.ofRows
private theorem box12263_11_gram17_left_eq : splitChild? row12263Orientation.signs box12263_11_gram16_left 0 0 8 11 (-185380471069631) false = box12263_11_gram17_left := by decide +kernel

private def box12263_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram16_left 0 0 8 11 (-185380471069631) true).map Grid.toRows)
private def box12263_11_gram17_right : Option (Grid 12) := box12263_11_gram17_rightRows.map Grid.ofRows
private theorem box12263_11_gram17_right_eq : splitChild? row12263Orientation.signs box12263_11_gram16_left 0 0 8 11 (-185380471069631) true = box12263_11_gram17_right := by decide +kernel

private def box12263_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram17_left.bind (run row12263Orientation.signs 5 0x87b582b5b2a575b665b8))).map Grid.toRows)
private def box12263_11_gram18_run0 : Option (Grid 12) := box12263_11_gram18_run0Rows.map Grid.ofRows
private theorem box12263_11_gram18_run0_eq : (box12263_11_gram17_left.bind (run row12263Orientation.signs 5 0x87b582b5b2a575b665b8)) = box12263_11_gram18_run0 := by decide +kernel

private theorem box12263_11_gram18_run : box12263_11_gram17_left.bind (run row12263Orientation.signs 5 0x87b582b5b2a575b665b8) = box12263_11_gram18_run0 :=
  box12263_11_gram18_run0_eq

private def box12263_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram18_run0 0 0 6 8 (-59756934833213) false).map Grid.toRows)
private def box12263_11_gram18_left : Option (Grid 12) := box12263_11_gram18_leftRows.map Grid.ofRows
private theorem box12263_11_gram18_left_eq : splitChild? row12263Orientation.signs box12263_11_gram18_run0 0 0 6 8 (-59756934833213) false = box12263_11_gram18_left := by decide +kernel

private def box12263_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram18_run0 0 0 6 8 (-59756934833213) true).map Grid.toRows)
private def box12263_11_gram18_right : Option (Grid 12) := box12263_11_gram18_rightRows.map Grid.ofRows
private theorem box12263_11_gram18_right_eq : splitChild? row12263Orientation.signs box12263_11_gram18_run0 0 0 6 8 (-59756934833213) true = box12263_11_gram18_right := by decide +kernel

private def box12263_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram18_left.bind (run row12263Orientation.signs 8 0x82b6b28582a33210a8b7219787b69286))).map Grid.toRows)
private def box12263_11_gram19_run0 : Option (Grid 12) := box12263_11_gram19_run0Rows.map Grid.ofRows
private theorem box12263_11_gram19_run0_eq : (box12263_11_gram18_left.bind (run row12263Orientation.signs 8 0x82b6b28582a33210a8b7219787b69286)) = box12263_11_gram19_run0 := by decide +kernel

private theorem box12263_11_gram19_run : box12263_11_gram18_left.bind (run row12263Orientation.signs 8 0x82b6b28582a33210a8b7219787b69286) = box12263_11_gram19_run0 :=
  box12263_11_gram19_run0_eq

def box12263_11_gram19 : Tree 12 := .close 8 0x82b6b28582a33210a8b7219787b69286
private theorem box12263_11_gram19_checked : box12263_11_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram19_run (by decide +kernel)

private def box12263_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram18_right.bind (run row12263Orientation.signs 27 0x321032a82197a8b6a2b682b6928682b5b28582a321303210a8b7219787b6928687b582b5b2a59271213032102197a5b675b665b89286))).map Grid.toRows)
private def box12263_11_gram20_run0 : Option (Grid 12) := box12263_11_gram20_run0Rows.map Grid.ofRows
private theorem box12263_11_gram20_run0_eq : (box12263_11_gram18_right.bind (run row12263Orientation.signs 27 0x321032a82197a8b6a2b682b6928682b5b28582a321303210a8b7219787b6928687b582b5b2a59271213032102197a5b675b665b89286)) = box12263_11_gram20_run0 := by decide +kernel

private theorem box12263_11_gram20_run : box12263_11_gram18_right.bind (run row12263Orientation.signs 27 0x321032a82197a8b6a2b682b6928682b5b28582a321303210a8b7219787b6928687b582b5b2a59271213032102197a5b675b665b89286) = box12263_11_gram20_run0 :=
  box12263_11_gram20_run0_eq

def box12263_11_gram20 : Tree 12 := .close 27 0x321032a82197a8b6a2b682b6928682b5b28582a321303210a8b7219787b6928687b582b5b2a59271213032102197a5b675b665b89286
private theorem box12263_11_gram20_checked : box12263_11_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram20_run (by decide +kernel)

def box12263_11_gram18 : Tree 12 := .split 5 0x87b582b5b2a575b665b8 6 8 (-59756934833213) box12263_11_gram19 box12263_11_gram20
private theorem box12263_11_gram18_checked : box12263_11_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram18_run box12263_11_gram18_left_eq box12263_11_gram18_right_eq box12263_11_gram19_checked box12263_11_gram20_checked

private def box12263_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram17_right.bind (run row12263Orientation.signs 8 0x82b5b2a5b985a586958665b8a8b787b6))).map Grid.toRows)
private def box12263_11_gram21_run0 : Option (Grid 12) := box12263_11_gram21_run0Rows.map Grid.ofRows
private theorem box12263_11_gram21_run0_eq : (box12263_11_gram17_right.bind (run row12263Orientation.signs 8 0x82b5b2a5b985a586958665b8a8b787b6)) = box12263_11_gram21_run0 := by decide +kernel

private theorem box12263_11_gram21_run : box12263_11_gram17_right.bind (run row12263Orientation.signs 8 0x82b5b2a5b985a586958665b8a8b787b6) = box12263_11_gram21_run0 :=
  box12263_11_gram21_run0_eq

private def box12263_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram21_run0 0 0 6 8 (-59756934833213) false).map Grid.toRows)
private def box12263_11_gram21_left : Option (Grid 12) := box12263_11_gram21_leftRows.map Grid.ofRows
private theorem box12263_11_gram21_left_eq : splitChild? row12263Orientation.signs box12263_11_gram21_run0 0 0 6 8 (-59756934833213) false = box12263_11_gram21_left := by decide +kernel

private def box12263_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram21_run0 0 0 6 8 (-59756934833213) true).map Grid.toRows)
private def box12263_11_gram21_right : Option (Grid 12) := box12263_11_gram21_rightRows.map Grid.ofRows
private theorem box12263_11_gram21_right_eq : splitChild? row12263Orientation.signs box12263_11_gram21_run0 0 0 6 8 (-59756934833213) true = box12263_11_gram21_right := by decide +kernel

private def box12263_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram21_left.bind (run row12263Orientation.signs 10 0x972121303210219797b672b6b2967296b9869286))).map Grid.toRows)
private def box12263_11_gram22_run0 : Option (Grid 12) := box12263_11_gram22_run0Rows.map Grid.ofRows
private theorem box12263_11_gram22_run0_eq : (box12263_11_gram21_left.bind (run row12263Orientation.signs 10 0x972121303210219797b672b6b2967296b9869286)) = box12263_11_gram22_run0 := by decide +kernel

private theorem box12263_11_gram22_run : box12263_11_gram21_left.bind (run row12263Orientation.signs 10 0x972121303210219797b672b6b2967296b9869286) = box12263_11_gram22_run0 :=
  box12263_11_gram22_run0_eq

def box12263_11_gram22 : Tree 12 := .close 10 0x972121303210219797b672b6b2967296b9869286
private theorem box12263_11_gram22_checked : box12263_11_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram22_run (by decide +kernel)

private def box12263_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram21_right.bind (run row12263Orientation.signs 12 0xb28682b5b28582a332102197a8b697b672b6b296b9869286))).map Grid.toRows)
private def box12263_11_gram23_run0 : Option (Grid 12) := box12263_11_gram23_run0Rows.map Grid.ofRows
private theorem box12263_11_gram23_run0_eq : (box12263_11_gram21_right.bind (run row12263Orientation.signs 12 0xb28682b5b28582a332102197a8b697b672b6b296b9869286)) = box12263_11_gram23_run0 := by decide +kernel

private theorem box12263_11_gram23_run : box12263_11_gram21_right.bind (run row12263Orientation.signs 12 0xb28682b5b28582a332102197a8b697b672b6b296b9869286) = box12263_11_gram23_run0 :=
  box12263_11_gram23_run0_eq

def box12263_11_gram23 : Tree 12 := .close 12 0xb28682b5b28582a332102197a8b697b672b6b296b9869286
private theorem box12263_11_gram23_checked : box12263_11_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram23_run (by decide +kernel)

def box12263_11_gram21 : Tree 12 := .split 8 0x82b5b2a5b985a586958665b8a8b787b6 6 8 (-59756934833213) box12263_11_gram22 box12263_11_gram23
private theorem box12263_11_gram21_checked : box12263_11_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram21_run box12263_11_gram21_left_eq box12263_11_gram21_right_eq box12263_11_gram22_checked box12263_11_gram23_checked

def box12263_11_gram17 : Tree 12 := .split 0 0x0 8 11 (-185380471069631) box12263_11_gram18 box12263_11_gram21
private theorem box12263_11_gram17_checked : box12263_11_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram17_run box12263_11_gram17_left_eq box12263_11_gram17_right_eq box12263_11_gram18_checked box12263_11_gram21_checked

private theorem box12263_11_gram24_run : box12263_11_gram16_right.bind (run row12263Orientation.signs 0 0x0) = box12263_11_gram16_right :=
  run_from_zero row12263Orientation.signs 0 box12263_11_gram16_right

private def box12263_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram16_right 0 0 8 11 (-185380471069631) false).map Grid.toRows)
private def box12263_11_gram24_left : Option (Grid 12) := box12263_11_gram24_leftRows.map Grid.ofRows
private theorem box12263_11_gram24_left_eq : splitChild? row12263Orientation.signs box12263_11_gram16_right 0 0 8 11 (-185380471069631) false = box12263_11_gram24_left := by decide +kernel

private def box12263_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram16_right 0 0 8 11 (-185380471069631) true).map Grid.toRows)
private def box12263_11_gram24_right : Option (Grid 12) := box12263_11_gram24_rightRows.map Grid.ofRows
private theorem box12263_11_gram24_right_eq : splitChild? row12263Orientation.signs box12263_11_gram16_right 0 0 8 11 (-185380471069631) true = box12263_11_gram24_right := by decide +kernel

private def box12263_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram24_left.bind (run row12263Orientation.signs 1 0x65b8))).map Grid.toRows)
private def box12263_11_gram25_run0 : Option (Grid 12) := box12263_11_gram25_run0Rows.map Grid.ofRows
private theorem box12263_11_gram25_run0_eq : (box12263_11_gram24_left.bind (run row12263Orientation.signs 1 0x65b8)) = box12263_11_gram25_run0 := by decide +kernel

private theorem box12263_11_gram25_run : box12263_11_gram24_left.bind (run row12263Orientation.signs 1 0x65b8) = box12263_11_gram25_run0 :=
  box12263_11_gram25_run0_eq

private def box12263_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram25_run0 0 0 6 8 (-36916291881137) false).map Grid.toRows)
private def box12263_11_gram25_left : Option (Grid 12) := box12263_11_gram25_leftRows.map Grid.ofRows
private theorem box12263_11_gram25_left_eq : splitChild? row12263Orientation.signs box12263_11_gram25_run0 0 0 6 8 (-36916291881137) false = box12263_11_gram25_left := by decide +kernel

private def box12263_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram25_run0 0 0 6 8 (-36916291881137) true).map Grid.toRows)
private def box12263_11_gram25_right : Option (Grid 12) := box12263_11_gram25_rightRows.map Grid.ofRows
private theorem box12263_11_gram25_right_eq : splitChild? row12263Orientation.signs box12263_11_gram25_run0 0 0 6 8 (-36916291881137) true = box12263_11_gram25_right := by decide +kernel

private def box12263_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram25_left.bind (run row12263Orientation.signs 1 0x75b6))).map Grid.toRows)
private def box12263_11_gram26_run0 : Option (Grid 12) := box12263_11_gram26_run0Rows.map Grid.ofRows
private theorem box12263_11_gram26_run0_eq : (box12263_11_gram25_left.bind (run row12263Orientation.signs 1 0x75b6)) = box12263_11_gram26_run0 := by decide +kernel

private theorem box12263_11_gram26_run : box12263_11_gram25_left.bind (run row12263Orientation.signs 1 0x75b6) = box12263_11_gram26_run0 :=
  box12263_11_gram26_run0_eq

private def box12263_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram26_run0 0 0 8 11 (-196800792545669) false).map Grid.toRows)
private def box12263_11_gram26_left : Option (Grid 12) := box12263_11_gram26_leftRows.map Grid.ofRows
private theorem box12263_11_gram26_left_eq : splitChild? row12263Orientation.signs box12263_11_gram26_run0 0 0 8 11 (-196800792545669) false = box12263_11_gram26_left := by decide +kernel

private def box12263_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram26_run0 0 0 8 11 (-196800792545669) true).map Grid.toRows)
private def box12263_11_gram26_right : Option (Grid 12) := box12263_11_gram26_rightRows.map Grid.ofRows
private theorem box12263_11_gram26_right_eq : splitChild? row12263Orientation.signs box12263_11_gram26_run0 0 0 8 11 (-196800792545669) true = box12263_11_gram26_right := by decide +kernel

private def box12263_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram26_left.bind (run row12263Orientation.signs 9 0x312032a821979286826565b8a8b787b687b5))).map Grid.toRows)
private def box12263_11_gram27_run0 : Option (Grid 12) := box12263_11_gram27_run0Rows.map Grid.ofRows
private theorem box12263_11_gram27_run0_eq : (box12263_11_gram26_left.bind (run row12263Orientation.signs 9 0x312032a821979286826565b8a8b787b687b5)) = box12263_11_gram27_run0 := by decide +kernel

private theorem box12263_11_gram27_run : box12263_11_gram26_left.bind (run row12263Orientation.signs 9 0x312032a821979286826565b8a8b787b687b5) = box12263_11_gram27_run0 :=
  box12263_11_gram27_run0_eq

def box12263_11_gram27 : Tree 12 := .close 9 0x312032a821979286826565b8a8b787b687b5
private theorem box12263_11_gram27_checked : box12263_11_gram27.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram27_run (by decide +kernel)

private def box12263_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram26_right.bind (run row12263Orientation.signs 11 0x321032a82197a8b672b6b2869286826565b8a8b787b6))).map Grid.toRows)
private def box12263_11_gram28_run0 : Option (Grid 12) := box12263_11_gram28_run0Rows.map Grid.ofRows
private theorem box12263_11_gram28_run0_eq : (box12263_11_gram26_right.bind (run row12263Orientation.signs 11 0x321032a82197a8b672b6b2869286826565b8a8b787b6)) = box12263_11_gram28_run0 := by decide +kernel

private theorem box12263_11_gram28_run : box12263_11_gram26_right.bind (run row12263Orientation.signs 11 0x321032a82197a8b672b6b2869286826565b8a8b787b6) = box12263_11_gram28_run0 :=
  box12263_11_gram28_run0_eq

def box12263_11_gram28 : Tree 12 := .close 11 0x321032a82197a8b672b6b2869286826565b8a8b787b6
private theorem box12263_11_gram28_checked : box12263_11_gram28.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram28_run (by decide +kernel)

def box12263_11_gram26 : Tree 12 := .split 1 0x75b6 8 11 (-196800792545669) box12263_11_gram27 box12263_11_gram28
private theorem box12263_11_gram26_checked : box12263_11_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram26_run box12263_11_gram26_left_eq box12263_11_gram26_right_eq box12263_11_gram27_checked box12263_11_gram28_checked

private def box12263_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram25_right.bind (run row12263Orientation.signs 26 0x97212130321032a8a8b672b6b286a28682b5213032a8a8b787b68796b28682b5b2a597b6a5b6b286b985826565b86598b9869586))).map Grid.toRows)
private def box12263_11_gram29_run0 : Option (Grid 12) := box12263_11_gram29_run0Rows.map Grid.ofRows
private theorem box12263_11_gram29_run0_eq : (box12263_11_gram25_right.bind (run row12263Orientation.signs 26 0x97212130321032a8a8b672b6b286a28682b5213032a8a8b787b68796b28682b5b2a597b6a5b6b286b985826565b86598b9869586)) = box12263_11_gram29_run0 := by decide +kernel

private theorem box12263_11_gram29_run : box12263_11_gram25_right.bind (run row12263Orientation.signs 26 0x97212130321032a8a8b672b6b286a28682b5213032a8a8b787b68796b28682b5b2a597b6a5b6b286b985826565b86598b9869586) = box12263_11_gram29_run0 :=
  box12263_11_gram29_run0_eq

def box12263_11_gram29 : Tree 12 := .close 26 0x97212130321032a8a8b672b6b286a28682b5213032a8a8b787b68796b28682b5b2a597b6a5b6b286b985826565b86598b9869586
private theorem box12263_11_gram29_checked : box12263_11_gram29.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram29_run (by decide +kernel)

def box12263_11_gram25 : Tree 12 := .split 1 0x65b8 6 8 (-36916291881137) box12263_11_gram26 box12263_11_gram29
private theorem box12263_11_gram25_checked : box12263_11_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram25_run box12263_11_gram25_left_eq box12263_11_gram25_right_eq box12263_11_gram26_checked box12263_11_gram29_checked

private def box12263_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram24_right.bind (run row12263Orientation.signs 22 0x719272912130321032a872b6b286a28682b5b2a59271213032a872b6b286a286826565a8a8b665b8a8b787b6))).map Grid.toRows)
private def box12263_11_gram30_run0 : Option (Grid 12) := box12263_11_gram30_run0Rows.map Grid.ofRows
private theorem box12263_11_gram30_run0_eq : (box12263_11_gram24_right.bind (run row12263Orientation.signs 22 0x719272912130321032a872b6b286a28682b5b2a59271213032a872b6b286a286826565a8a8b665b8a8b787b6)) = box12263_11_gram30_run0 := by decide +kernel

private theorem box12263_11_gram30_run : box12263_11_gram24_right.bind (run row12263Orientation.signs 22 0x719272912130321032a872b6b286a28682b5b2a59271213032a872b6b286a286826565a8a8b665b8a8b787b6) = box12263_11_gram30_run0 :=
  box12263_11_gram30_run0_eq

def box12263_11_gram30 : Tree 12 := .close 22 0x719272912130321032a872b6b286a28682b5b2a59271213032a872b6b286a286826565a8a8b665b8a8b787b6
private theorem box12263_11_gram30_checked : box12263_11_gram30.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram30_run (by decide +kernel)

def box12263_11_gram24 : Tree 12 := .split 0 0x0 8 11 (-185380471069631) box12263_11_gram25 box12263_11_gram30
private theorem box12263_11_gram24_checked : box12263_11_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram24_run box12263_11_gram24_left_eq box12263_11_gram24_right_eq box12263_11_gram25_checked box12263_11_gram30_checked

def box12263_11_gram16 : Tree 12 := .split 0 0x0 6 8 (-48336613357175) box12263_11_gram17 box12263_11_gram24
private theorem box12263_11_gram16_checked : box12263_11_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram16_run box12263_11_gram16_left_eq box12263_11_gram16_right_eq box12263_11_gram17_checked box12263_11_gram24_checked

private def box12263_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram15_right.bind (run row12263Orientation.signs 3 0x65b8a8b787b6))).map Grid.toRows)
private def box12263_11_gram31_run0 : Option (Grid 12) := box12263_11_gram31_run0Rows.map Grid.ofRows
private theorem box12263_11_gram31_run0_eq : (box12263_11_gram15_right.bind (run row12263Orientation.signs 3 0x65b8a8b787b6)) = box12263_11_gram31_run0 := by decide +kernel

private theorem box12263_11_gram31_run : box12263_11_gram15_right.bind (run row12263Orientation.signs 3 0x65b8a8b787b6) = box12263_11_gram31_run0 :=
  box12263_11_gram31_run0_eq

private def box12263_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram31_run0 0 0 6 8 (-48336613357175) false).map Grid.toRows)
private def box12263_11_gram31_left : Option (Grid 12) := box12263_11_gram31_leftRows.map Grid.ofRows
private theorem box12263_11_gram31_left_eq : splitChild? row12263Orientation.signs box12263_11_gram31_run0 0 0 6 8 (-48336613357175) false = box12263_11_gram31_left := by decide +kernel

private def box12263_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram31_run0 0 0 6 8 (-48336613357175) true).map Grid.toRows)
private def box12263_11_gram31_right : Option (Grid 12) := box12263_11_gram31_rightRows.map Grid.ofRows
private theorem box12263_11_gram31_right_eq : splitChild? row12263Orientation.signs box12263_11_gram31_run0 0 0 6 8 (-48336613357175) true = box12263_11_gram31_right := by decide +kernel

private def box12263_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram31_left.bind (run row12263Orientation.signs 4 0x958665b865a8a8b6))).map Grid.toRows)
private def box12263_11_gram32_run0 : Option (Grid 12) := box12263_11_gram32_run0Rows.map Grid.ofRows
private theorem box12263_11_gram32_run0_eq : (box12263_11_gram31_left.bind (run row12263Orientation.signs 4 0x958665b865a8a8b6)) = box12263_11_gram32_run0 := by decide +kernel

private theorem box12263_11_gram32_run : box12263_11_gram31_left.bind (run row12263Orientation.signs 4 0x958665b865a8a8b6) = box12263_11_gram32_run0 :=
  box12263_11_gram32_run0_eq

private def box12263_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram32_run0 0 0 8 11 (-139699185165479) false).map Grid.toRows)
private def box12263_11_gram32_left : Option (Grid 12) := box12263_11_gram32_leftRows.map Grid.ofRows
private theorem box12263_11_gram32_left_eq : splitChild? row12263Orientation.signs box12263_11_gram32_run0 0 0 8 11 (-139699185165479) false = box12263_11_gram32_left := by decide +kernel

private def box12263_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram32_run0 0 0 8 11 (-139699185165479) true).map Grid.toRows)
private def box12263_11_gram32_right : Option (Grid 12) := box12263_11_gram32_rightRows.map Grid.ofRows
private theorem box12263_11_gram32_right_eq : splitChild? row12263Orientation.signs box12263_11_gram32_run0 0 0 8 11 (-139699185165479) true = box12263_11_gram32_right := by decide +kernel

private def box12263_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram32_left.bind (run row12263Orientation.signs 25 0x217661949174617371926372729192712130321064ba64b7b497219797b672b6b296b9869286b9858265956265b865a8a8b6))).map Grid.toRows)
private def box12263_11_gram33_run0 : Option (Grid 12) := box12263_11_gram33_run0Rows.map Grid.ofRows
private theorem box12263_11_gram33_run0_eq : (box12263_11_gram32_left.bind (run row12263Orientation.signs 25 0x217661949174617371926372729192712130321064ba64b7b497219797b672b6b296b9869286b9858265956265b865a8a8b6)) = box12263_11_gram33_run0 := by decide +kernel

private theorem box12263_11_gram33_run : box12263_11_gram32_left.bind (run row12263Orientation.signs 25 0x217661949174617371926372729192712130321064ba64b7b497219797b672b6b296b9869286b9858265956265b865a8a8b6) = box12263_11_gram33_run0 :=
  box12263_11_gram33_run0_eq

def box12263_11_gram33 : Tree 12 := .close 25 0x217661949174617371926372729192712130321064ba64b7b497219797b672b6b296b9869286b9858265956265b865a8a8b6
private theorem box12263_11_gram33_checked : box12263_11_gram33.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram33_run (by decide +kernel)

private def box12263_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram32_right.bind (run row12263Orientation.signs 15 0x219792b672b6b296b28582a3927121303210219797b672b6b296b986b985))).map Grid.toRows)
private def box12263_11_gram34_run0 : Option (Grid 12) := box12263_11_gram34_run0Rows.map Grid.ofRows
private theorem box12263_11_gram34_run0_eq : (box12263_11_gram32_right.bind (run row12263Orientation.signs 15 0x219792b672b6b296b28582a3927121303210219797b672b6b296b986b985)) = box12263_11_gram34_run0 := by decide +kernel

private theorem box12263_11_gram34_run : box12263_11_gram32_right.bind (run row12263Orientation.signs 15 0x219792b672b6b296b28582a3927121303210219797b672b6b296b986b985) = box12263_11_gram34_run0 :=
  box12263_11_gram34_run0_eq

def box12263_11_gram34 : Tree 12 := .close 15 0x219792b672b6b296b28582a3927121303210219797b672b6b296b986b985
private theorem box12263_11_gram34_checked : box12263_11_gram34.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram34_run (by decide +kernel)

def box12263_11_gram32 : Tree 12 := .split 4 0x958665b865a8a8b6 8 11 (-139699185165479) box12263_11_gram33 box12263_11_gram34
private theorem box12263_11_gram32_checked : box12263_11_gram32.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram32_run box12263_11_gram32_left_eq box12263_11_gram32_right_eq box12263_11_gram33_checked box12263_11_gram34_checked

private def box12263_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram31_right.bind (run row12263Orientation.signs 18 0x917497a661b7b197a9b6b985b1838173a9b7b38787a69586b98565b865a8a8b695869286))).map Grid.toRows)
private def box12263_11_gram35_run0 : Option (Grid 12) := box12263_11_gram35_run0Rows.map Grid.ofRows
private theorem box12263_11_gram35_run0_eq : (box12263_11_gram31_right.bind (run row12263Orientation.signs 18 0x917497a661b7b197a9b6b985b1838173a9b7b38787a69586b98565b865a8a8b695869286)) = box12263_11_gram35_run0 := by decide +kernel

private theorem box12263_11_gram35_run : box12263_11_gram31_right.bind (run row12263Orientation.signs 18 0x917497a661b7b197a9b6b985b1838173a9b7b38787a69586b98565b865a8a8b695869286) = box12263_11_gram35_run0 :=
  box12263_11_gram35_run0_eq

private def box12263_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram35_run0 0 0 8 11 (-139699185165479) false).map Grid.toRows)
private def box12263_11_gram35_left : Option (Grid 12) := box12263_11_gram35_leftRows.map Grid.ofRows
private theorem box12263_11_gram35_left_eq : splitChild? row12263Orientation.signs box12263_11_gram35_run0 0 0 8 11 (-139699185165479) false = box12263_11_gram35_left := by decide +kernel

private def box12263_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram35_run0 0 0 8 11 (-139699185165479) true).map Grid.toRows)
private def box12263_11_gram35_right : Option (Grid 12) := box12263_11_gram35_rightRows.map Grid.ofRows
private theorem box12263_11_gram35_right_eq : splitChild? row12263Orientation.signs box12263_11_gram35_run0 0 0 8 11 (-139699185165479) true = box12263_11_gram35_right := by decide +kernel

private def box12263_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram35_left.bind (run row12263Orientation.signs 24 0x7162615251327291927197212130321051ba61b932a8b197219772b697a6b286a2868265a19465b865a8a9b6a8b6b985))).map Grid.toRows)
private def box12263_11_gram36_run0 : Option (Grid 12) := box12263_11_gram36_run0Rows.map Grid.ofRows
private theorem box12263_11_gram36_run0_eq : (box12263_11_gram35_left.bind (run row12263Orientation.signs 24 0x7162615251327291927197212130321051ba61b932a8b197219772b697a6b286a2868265a19465b865a8a9b6a8b6b985)) = box12263_11_gram36_run0 := by decide +kernel

private theorem box12263_11_gram36_run : box12263_11_gram35_left.bind (run row12263Orientation.signs 24 0x7162615251327291927197212130321051ba61b932a8b197219772b697a6b286a2868265a19465b865a8a9b6a8b6b985) = box12263_11_gram36_run0 :=
  box12263_11_gram36_run0_eq

def box12263_11_gram36 : Tree 12 := .close 24 0x7162615251327291927197212130321051ba61b932a8b197219772b697a6b286a2868265a19465b865a8a9b6a8b6b985
private theorem box12263_11_gram36_checked : box12263_11_gram36.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram36_run (by decide +kernel)

private def box12263_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram35_right.bind (run row12263Orientation.signs 23 0x716261527291927197212130321051ba61b932a8b197219772b697a6b286a2868265a19465b865a8a9b6a8b6b985))).map Grid.toRows)
private def box12263_11_gram37_run0 : Option (Grid 12) := box12263_11_gram37_run0Rows.map Grid.ofRows
private theorem box12263_11_gram37_run0_eq : (box12263_11_gram35_right.bind (run row12263Orientation.signs 23 0x716261527291927197212130321051ba61b932a8b197219772b697a6b286a2868265a19465b865a8a9b6a8b6b985)) = box12263_11_gram37_run0 := by decide +kernel

private theorem box12263_11_gram37_run : box12263_11_gram35_right.bind (run row12263Orientation.signs 23 0x716261527291927197212130321051ba61b932a8b197219772b697a6b286a2868265a19465b865a8a9b6a8b6b985) = box12263_11_gram37_run0 :=
  box12263_11_gram37_run0_eq

def box12263_11_gram37 : Tree 12 := .close 23 0x716261527291927197212130321051ba61b932a8b197219772b697a6b286a2868265a19465b865a8a9b6a8b6b985
private theorem box12263_11_gram37_checked : box12263_11_gram37.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram37_run (by decide +kernel)

def box12263_11_gram35 : Tree 12 := .split 18 0x917497a661b7b197a9b6b985b1838173a9b7b38787a69586b98565b865a8a8b695869286 8 11 (-139699185165479) box12263_11_gram36 box12263_11_gram37
private theorem box12263_11_gram35_checked : box12263_11_gram35.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram35_run box12263_11_gram35_left_eq box12263_11_gram35_right_eq box12263_11_gram36_checked box12263_11_gram37_checked

def box12263_11_gram31 : Tree 12 := .split 3 0x65b8a8b787b6 6 8 (-48336613357175) box12263_11_gram32 box12263_11_gram35
private theorem box12263_11_gram31_checked : box12263_11_gram31.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram31_run box12263_11_gram31_left_eq box12263_11_gram31_right_eq box12263_11_gram32_checked box12263_11_gram35_checked

def box12263_11_gram15 : Tree 12 := .split 0 0x0 8 11 (-162539828117555) box12263_11_gram16 box12263_11_gram31
private theorem box12263_11_gram15_checked : box12263_11_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram15_run box12263_11_gram15_left_eq box12263_11_gram15_right_eq box12263_11_gram16_checked box12263_11_gram31_checked

def box12263_11_gram7 : Tree 12 := .split 1 0x82b5 6 8 (-71177256309251) box12263_11_gram8 box12263_11_gram15
private theorem box12263_11_gram7_checked : box12263_11_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram7_run box12263_11_gram7_left_eq box12263_11_gram7_right_eq box12263_11_gram8_checked box12263_11_gram15_checked

private def box12263_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram6_right.bind (run row12263Orientation.signs 1 0xb085))).map Grid.toRows)
private def box12263_11_gram38_run0 : Option (Grid 12) := box12263_11_gram38_run0Rows.map Grid.ofRows
private theorem box12263_11_gram38_run0_eq : (box12263_11_gram6_right.bind (run row12263Orientation.signs 1 0xb085)) = box12263_11_gram38_run0 := by decide +kernel

private theorem box12263_11_gram38_run : box12263_11_gram6_right.bind (run row12263Orientation.signs 1 0xb085) = box12263_11_gram38_run0 :=
  box12263_11_gram38_run0_eq

private def box12263_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram38_run0 0 0 6 8 (-71177256309251) false).map Grid.toRows)
private def box12263_11_gram38_left : Option (Grid 12) := box12263_11_gram38_leftRows.map Grid.ofRows
private theorem box12263_11_gram38_left_eq : splitChild? row12263Orientation.signs box12263_11_gram38_run0 0 0 6 8 (-71177256309251) false = box12263_11_gram38_left := by decide +kernel

private def box12263_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram38_run0 0 0 6 8 (-71177256309251) true).map Grid.toRows)
private def box12263_11_gram38_right : Option (Grid 12) := box12263_11_gram38_rightRows.map Grid.ofRows
private theorem box12263_11_gram38_right_eq : splitChild? row12263Orientation.signs box12263_11_gram38_run0 0 0 6 8 (-71177256309251) true = box12263_11_gram38_right := by decide +kernel

private def box12263_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram38_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_11_gram39_run0 : Option (Grid 12) := box12263_11_gram39_run0Rows.map Grid.ofRows
private theorem box12263_11_gram39_run0_eq : (box12263_11_gram38_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_11_gram39_run0 := by decide +kernel

private theorem box12263_11_gram39_run : box12263_11_gram38_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_11_gram39_run0 :=
  box12263_11_gram39_run0_eq

private def box12263_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram39_run0 0 0 8 11 (-71626144582916) false).map Grid.toRows)
private def box12263_11_gram39_left : Option (Grid 12) := box12263_11_gram39_leftRows.map Grid.ofRows
private theorem box12263_11_gram39_left_eq : splitChild? row12263Orientation.signs box12263_11_gram39_run0 0 0 8 11 (-71626144582916) false = box12263_11_gram39_left := by decide +kernel

private def box12263_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram39_run0 0 0 8 11 (-71626144582916) true).map Grid.toRows)
private def box12263_11_gram39_right : Option (Grid 12) := box12263_11_gram39_rightRows.map Grid.ofRows
private theorem box12263_11_gram39_right_eq : splitChild? row12263Orientation.signs box12263_11_gram39_run0 0 0 8 11 (-71626144582916) true = box12263_11_gram39_right := by decide +kernel

private def box12263_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram39_left.bind (run row12263Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box12263_11_gram40_run0 : Option (Grid 12) := box12263_11_gram40_run0Rows.map Grid.ofRows
private theorem box12263_11_gram40_run0_eq : (box12263_11_gram39_left.bind (run row12263Orientation.signs 1 0xa8b6)) = box12263_11_gram40_run0 := by decide +kernel

private theorem box12263_11_gram40_run : box12263_11_gram39_left.bind (run row12263Orientation.signs 1 0xa8b6) = box12263_11_gram40_run0 :=
  box12263_11_gram40_run0_eq

private def box12263_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram40_run0 0 0 6 8 (-94017899261327) false).map Grid.toRows)
private def box12263_11_gram40_left : Option (Grid 12) := box12263_11_gram40_leftRows.map Grid.ofRows
private theorem box12263_11_gram40_left_eq : splitChild? row12263Orientation.signs box12263_11_gram40_run0 0 0 6 8 (-94017899261327) false = box12263_11_gram40_left := by decide +kernel

private def box12263_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram40_run0 0 0 6 8 (-94017899261327) true).map Grid.toRows)
private def box12263_11_gram40_right : Option (Grid 12) := box12263_11_gram40_rightRows.map Grid.ofRows
private theorem box12263_11_gram40_right_eq : splitChild? row12263Orientation.signs box12263_11_gram40_run0 0 0 6 8 (-94017899261327) true = box12263_11_gram40_right := by decide +kernel

private def box12263_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram40_left.bind (run row12263Orientation.signs 8 0x82a992a8a9b6a8b6a8968296b9869286))).map Grid.toRows)
private def box12263_11_gram41_run0 : Option (Grid 12) := box12263_11_gram41_run0Rows.map Grid.ofRows
private theorem box12263_11_gram41_run0_eq : (box12263_11_gram40_left.bind (run row12263Orientation.signs 8 0x82a992a8a9b6a8b6a8968296b9869286)) = box12263_11_gram41_run0 := by decide +kernel

private theorem box12263_11_gram41_run : box12263_11_gram40_left.bind (run row12263Orientation.signs 8 0x82a992a8a9b6a8b6a8968296b9869286) = box12263_11_gram41_run0 :=
  box12263_11_gram41_run0_eq

def box12263_11_gram41 : Tree 12 := .close 8 0x82a992a8a9b6a8b6a8968296b9869286
private theorem box12263_11_gram41_checked : box12263_11_gram41.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram41_run (by decide +kernel)

private def box12263_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram40_right.bind (run row12263Orientation.signs 8 0xa694649884b7b497a9b687a6a896b986))).map Grid.toRows)
private def box12263_11_gram42_run0 : Option (Grid 12) := box12263_11_gram42_run0Rows.map Grid.ofRows
private theorem box12263_11_gram42_run0_eq : (box12263_11_gram40_right.bind (run row12263Orientation.signs 8 0xa694649884b7b497a9b687a6a896b986)) = box12263_11_gram42_run0 := by decide +kernel

private theorem box12263_11_gram42_run : box12263_11_gram40_right.bind (run row12263Orientation.signs 8 0xa694649884b7b497a9b687a6a896b986) = box12263_11_gram42_run0 :=
  box12263_11_gram42_run0_eq

def box12263_11_gram42 : Tree 12 := .close 8 0xa694649884b7b497a9b687a6a896b986
private theorem box12263_11_gram42_checked : box12263_11_gram42.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram42_run (by decide +kernel)

def box12263_11_gram40 : Tree 12 := .split 1 0xa8b6 6 8 (-94017899261327) box12263_11_gram41 box12263_11_gram42
private theorem box12263_11_gram40_checked : box12263_11_gram40.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram40_run box12263_11_gram40_left_eq box12263_11_gram40_right_eq box12263_11_gram41_checked box12263_11_gram42_checked

private def box12263_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram39_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986))).map Grid.toRows)
private def box12263_11_gram43_run0 : Option (Grid 12) := box12263_11_gram43_run0Rows.map Grid.ofRows
private theorem box12263_11_gram43_run0_eq : (box12263_11_gram39_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986)) = box12263_11_gram43_run0 := by decide +kernel

private theorem box12263_11_gram43_run : box12263_11_gram39_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986) = box12263_11_gram43_run0 :=
  box12263_11_gram43_run0_eq

def box12263_11_gram43 : Tree 12 := .close 4 0xa896a9b6a8b6b986
private theorem box12263_11_gram43_checked : box12263_11_gram43.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram43_run (by decide +kernel)

def box12263_11_gram39 : Tree 12 := .split 2 0xa8b787b6 8 11 (-71626144582916) box12263_11_gram40 box12263_11_gram43
private theorem box12263_11_gram39_checked : box12263_11_gram39.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram39_run box12263_11_gram39_left_eq box12263_11_gram39_right_eq box12263_11_gram40_checked box12263_11_gram43_checked

private def box12263_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram38_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_11_gram44_run0 : Option (Grid 12) := box12263_11_gram44_run0Rows.map Grid.ofRows
private theorem box12263_11_gram44_run0_eq : (box12263_11_gram38_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_11_gram44_run0 := by decide +kernel

private theorem box12263_11_gram44_run : box12263_11_gram38_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_11_gram44_run0 :=
  box12263_11_gram44_run0_eq

private def box12263_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram44_run0 0 0 8 11 (-71177256309251) false).map Grid.toRows)
private def box12263_11_gram44_left : Option (Grid 12) := box12263_11_gram44_leftRows.map Grid.ofRows
private theorem box12263_11_gram44_left_eq : splitChild? row12263Orientation.signs box12263_11_gram44_run0 0 0 8 11 (-71177256309251) false = box12263_11_gram44_left := by decide +kernel

private def box12263_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram44_run0 0 0 8 11 (-71177256309251) true).map Grid.toRows)
private def box12263_11_gram44_right : Option (Grid 12) := box12263_11_gram44_rightRows.map Grid.ofRows
private theorem box12263_11_gram44_right_eq : splitChild? row12263Orientation.signs box12263_11_gram44_run0 0 0 8 11 (-71177256309251) true = box12263_11_gram44_right := by decide +kernel

private theorem box12263_11_gram45_run : box12263_11_gram44_left.bind (run row12263Orientation.signs 0 0x0) = box12263_11_gram44_left :=
  run_from_zero row12263Orientation.signs 0 box12263_11_gram44_left

private def box12263_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram44_left 0 0 6 8 (-48336613357175) false).map Grid.toRows)
private def box12263_11_gram45_left : Option (Grid 12) := box12263_11_gram45_leftRows.map Grid.ofRows
private theorem box12263_11_gram45_left_eq : splitChild? row12263Orientation.signs box12263_11_gram44_left 0 0 6 8 (-48336613357175) false = box12263_11_gram45_left := by decide +kernel

private def box12263_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram44_left 0 0 6 8 (-48336613357175) true).map Grid.toRows)
private def box12263_11_gram45_right : Option (Grid 12) := box12263_11_gram45_rightRows.map Grid.ofRows
private theorem box12263_11_gram45_right_eq : splitChild? row12263Orientation.signs box12263_11_gram44_left 0 0 6 8 (-48336613357175) true = box12263_11_gram45_right := by decide +kernel

private def box12263_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram45_left.bind (run row12263Orientation.signs 32 0x7461612074ba64ba61b960b960b8b09861b7b497b197219797b672b6b896b296b986b9859271903172b6b8969586b28682b5b2a5b985826565b893b865a8b896a896a5869586b98565b865a8a9b7b387b8a687a6a896b985a9b79586b98565b8b8a6a896a9869586b183817365b865a8a8b687b6a896))).map Grid.toRows)
private def box12263_11_gram46_run0 : Option (Grid 12) := box12263_11_gram46_run0Rows.map Grid.ofRows
private theorem box12263_11_gram46_run0_eq : (box12263_11_gram45_left.bind (run row12263Orientation.signs 32 0x7461612074ba64ba61b960b960b8b09861b7b497b197219797b672b6b896b296b986b9859271903172b6b8969586b28682b5b2a5b985826565b893b865a8b896a896a5869586b98565b865a8a9b7b387b8a687a6a896b985a9b79586b98565b8b8a6a896a9869586b183817365b865a8a8b687b6a896)) = box12263_11_gram46_run0 := by decide +kernel

private def box12263_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram46_run0.bind (run row12263Orientation.signs 27 0x7461612074ba64ba61b960b960b8b09861b7b497b197219797b672b6b896b296b986b9859271903172b6b8969586b28682b5b2a5b985))).map Grid.toRows)
private def box12263_11_gram46_run32 : Option (Grid 12) := box12263_11_gram46_run32Rows.map Grid.ofRows
private theorem box12263_11_gram46_run32_eq : (box12263_11_gram46_run0.bind (run row12263Orientation.signs 27 0x7461612074ba64ba61b960b960b8b09861b7b497b197219797b672b6b896b296b986b9859271903172b6b8969586b28682b5b2a5b985)) = box12263_11_gram46_run32 := by decide +kernel

private theorem box12263_11_gram46_run : box12263_11_gram45_left.bind (run row12263Orientation.signs 59 0x7461612074ba64ba61b960b960b8b09861b7b497b197219797b672b6b896b296b986b9859271903172b6b8969586b28682b5b2a5b985826565b893b865a8b896a896a5869586b98565b865a8a9b7b387b8a687a6a896b985a9b79586b98565b8b8a6a896a9869586b183817365b865a8a8b687b6a896) = box12263_11_gram46_run32 :=
  run_from_eq row12263Orientation.signs 32 27 0x7461612074ba64ba61b960b960b8b09861b7b497b197219797b672b6b896b296b986b9859271903172b6b8969586b28682b5b2a5b985826565b893b865a8b896a896a5869586b98565b865a8a9b7b387b8a687a6a896b985a9b79586b98565b8b8a6a896a9869586b183817365b865a8a8b687b6a896 box12263_11_gram46_run0_eq (box12263_11_gram46_run32_eq)

def box12263_11_gram46 : Tree 12 := .close 59 0x7461612074ba64ba61b960b960b8b09861b7b497b197219797b672b6b896b296b986b9859271903172b6b8969586b28682b5b2a5b985826565b893b865a8b896a896a5869586b98565b865a8a9b7b387b8a687a6a896b985a9b79586b98565b8b8a6a896a9869586b183817365b865a8a8b687b6a896
private theorem box12263_11_gram46_checked : box12263_11_gram46.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram46_run (by decide +kernel)

private def box12263_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram45_right.bind (run row12263Orientation.signs 13 0x40314391917497a6a9b6b2a5b985a986a586958665b865a8a8b6))).map Grid.toRows)
private def box12263_11_gram47_run0 : Option (Grid 12) := box12263_11_gram47_run0Rows.map Grid.ofRows
private theorem box12263_11_gram47_run0_eq : (box12263_11_gram45_right.bind (run row12263Orientation.signs 13 0x40314391917497a6a9b6b2a5b985a986a586958665b865a8a8b6)) = box12263_11_gram47_run0 := by decide +kernel

private theorem box12263_11_gram47_run : box12263_11_gram45_right.bind (run row12263Orientation.signs 13 0x40314391917497a6a9b6b2a5b985a986a586958665b865a8a8b6) = box12263_11_gram47_run0 :=
  box12263_11_gram47_run0_eq

private def box12263_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram47_run0 0 0 8 11 (-94017899261327) false).map Grid.toRows)
private def box12263_11_gram47_left : Option (Grid 12) := box12263_11_gram47_leftRows.map Grid.ofRows
private theorem box12263_11_gram47_left_eq : splitChild? row12263Orientation.signs box12263_11_gram47_run0 0 0 8 11 (-94017899261327) false = box12263_11_gram47_left := by decide +kernel

private def box12263_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram47_run0 0 0 8 11 (-94017899261327) true).map Grid.toRows)
private def box12263_11_gram47_right : Option (Grid 12) := box12263_11_gram47_rightRows.map Grid.ofRows
private theorem box12263_11_gram47_right_eq : splitChild? row12263Orientation.signs box12263_11_gram47_run0 0 0 8 11 (-94017899261327) true = box12263_11_gram47_right := by decide +kernel

private def box12263_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram47_left.bind (run row12263Orientation.signs 18 0x82b682b5b28582733210219772b697a6b286928682b5826565b865a8a9b6a8b687b6b985))).map Grid.toRows)
private def box12263_11_gram48_run0 : Option (Grid 12) := box12263_11_gram48_run0Rows.map Grid.ofRows
private theorem box12263_11_gram48_run0_eq : (box12263_11_gram47_left.bind (run row12263Orientation.signs 18 0x82b682b5b28582733210219772b697a6b286928682b5826565b865a8a9b6a8b687b6b985)) = box12263_11_gram48_run0 := by decide +kernel

private theorem box12263_11_gram48_run : box12263_11_gram47_left.bind (run row12263Orientation.signs 18 0x82b682b5b28582733210219772b697a6b286928682b5826565b865a8a9b6a8b687b6b985) = box12263_11_gram48_run0 :=
  box12263_11_gram48_run0_eq

def box12263_11_gram48 : Tree 12 := .close 18 0x82b682b5b28582733210219772b697a6b286928682b5826565b865a8a9b6a8b687b6b985
private theorem box12263_11_gram48_checked : box12263_11_gram48.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram48_run (by decide +kernel)

private def box12263_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram47_right.bind (run row12263Orientation.signs 32 0xa086a0b5a09490625062a0426032923142319031403121304310321042972197a9b672b6b2964296b98591749231403121304310321064974397219772b697a69586b28682b5b2a58265a5b3403121304310321064a965b893b863b853b82197b387a9b6a8b687b672b6b2969286b08682b5b98540314310))).map Grid.toRows)
private def box12263_11_gram49_run0 : Option (Grid 12) := box12263_11_gram49_run0Rows.map Grid.ofRows
private theorem box12263_11_gram49_run0_eq : (box12263_11_gram47_right.bind (run row12263Orientation.signs 32 0xa086a0b5a09490625062a0426032923142319031403121304310321042972197a9b672b6b2964296b98591749231403121304310321064974397219772b697a69586b28682b5b2a58265a5b3403121304310321064a965b893b863b853b82197b387a9b6a8b687b672b6b2969286b08682b5b98540314310)) = box12263_11_gram49_run0 := by decide +kernel

private def box12263_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram49_run0.bind (run row12263Orientation.signs 28 0xa086a0b5a09490625062a0426032923142319031403121304310321042972197a9b672b6b2964296b9859174923140312130431032106497))).map Grid.toRows)
private def box12263_11_gram49_run32 : Option (Grid 12) := box12263_11_gram49_run32Rows.map Grid.ofRows
private theorem box12263_11_gram49_run32_eq : (box12263_11_gram49_run0.bind (run row12263Orientation.signs 28 0xa086a0b5a09490625062a0426032923142319031403121304310321042972197a9b672b6b2964296b9859174923140312130431032106497)) = box12263_11_gram49_run32 := by decide +kernel

private theorem box12263_11_gram49_run : box12263_11_gram47_right.bind (run row12263Orientation.signs 60 0xa086a0b5a09490625062a0426032923142319031403121304310321042972197a9b672b6b2964296b98591749231403121304310321064974397219772b697a69586b28682b5b2a58265a5b3403121304310321064a965b893b863b853b82197b387a9b6a8b687b672b6b2969286b08682b5b98540314310) = box12263_11_gram49_run32 :=
  run_from_eq row12263Orientation.signs 32 28 0xa086a0b5a09490625062a0426032923142319031403121304310321042972197a9b672b6b2964296b98591749231403121304310321064974397219772b697a69586b28682b5b2a58265a5b3403121304310321064a965b893b863b853b82197b387a9b6a8b687b672b6b2969286b08682b5b98540314310 box12263_11_gram49_run0_eq (box12263_11_gram49_run32_eq)

def box12263_11_gram49 : Tree 12 := .close 60 0xa086a0b5a09490625062a0426032923142319031403121304310321042972197a9b672b6b2964296b98591749231403121304310321064974397219772b697a69586b28682b5b2a58265a5b3403121304310321064a965b893b863b853b82197b387a9b6a8b687b672b6b2969286b08682b5b98540314310
private theorem box12263_11_gram49_checked : box12263_11_gram49.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram49_run (by decide +kernel)

def box12263_11_gram47 : Tree 12 := .split 13 0x40314391917497a6a9b6b2a5b985a986a586958665b865a8a8b6 8 11 (-94017899261327) box12263_11_gram48 box12263_11_gram49
private theorem box12263_11_gram47_checked : box12263_11_gram47.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram47_run box12263_11_gram47_left_eq box12263_11_gram47_right_eq box12263_11_gram48_checked box12263_11_gram49_checked

def box12263_11_gram45 : Tree 12 := .split 0 0x0 6 8 (-48336613357175) box12263_11_gram46 box12263_11_gram47
private theorem box12263_11_gram45_checked : box12263_11_gram45.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box12263_11_gram45_run box12263_11_gram45_left_eq box12263_11_gram45_right_eq box12263_11_gram46_checked box12263_11_gram47_checked

private def box12263_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram44_right.bind (run row12263Orientation.signs 3 0xa586a8b6b083))).map Grid.toRows)
private def box12263_11_gram50_run0 : Option (Grid 12) := box12263_11_gram50_run0Rows.map Grid.ofRows
private theorem box12263_11_gram50_run0_eq : (box12263_11_gram44_right.bind (run row12263Orientation.signs 3 0xa586a8b6b083)) = box12263_11_gram50_run0 := by decide +kernel

private theorem box12263_11_gram50_run : box12263_11_gram44_right.bind (run row12263Orientation.signs 3 0xa586a8b6b083) = box12263_11_gram50_run0 :=
  box12263_11_gram50_run0_eq

private def box12263_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram50_run0 0 0 6 8 (-48336613357175) false).map Grid.toRows)
private def box12263_11_gram50_left : Option (Grid 12) := box12263_11_gram50_leftRows.map Grid.ofRows
private theorem box12263_11_gram50_left_eq : splitChild? row12263Orientation.signs box12263_11_gram50_run0 0 0 6 8 (-48336613357175) false = box12263_11_gram50_left := by decide +kernel

private def box12263_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_11_gram50_run0 0 0 6 8 (-48336613357175) true).map Grid.toRows)
private def box12263_11_gram50_right : Option (Grid 12) := box12263_11_gram50_rightRows.map Grid.ofRows
private theorem box12263_11_gram50_right_eq : splitChild? row12263Orientation.signs box12263_11_gram50_run0 0 0 6 8 (-48336613357175) true = box12263_11_gram50_right := by decide +kernel

private def box12263_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram50_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986))).map Grid.toRows)
private def box12263_11_gram51_run0 : Option (Grid 12) := box12263_11_gram51_run0Rows.map Grid.ofRows
private theorem box12263_11_gram51_run0_eq : (box12263_11_gram50_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986)) = box12263_11_gram51_run0 := by decide +kernel

private theorem box12263_11_gram51_run : box12263_11_gram50_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986) = box12263_11_gram51_run0 :=
  box12263_11_gram51_run0_eq

def box12263_11_gram51 : Tree 12 := .close 3 0xb8a6a896a986
private theorem box12263_11_gram51_checked : box12263_11_gram51.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box12263_11_gram51_run (by decide +kernel)

private def box12263_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram50_right.bind (run row12263Orientation.signs 32 0x906260529231903191302130321050ba93b860a8a5b765b72197b38775b672b687a6b286b086a08687b5826580a4a894a0849062403184a0431075ba60b8a5b765b7b08775b6a086a894403184a0431075baa5b765b7a08670914031849075baa5b74397a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6b986a986a5869286b08682b5b2a5))).map Grid.toRows)
private def box12263_11_gram52_run0 : Option (Grid 12) := box12263_11_gram52_run0Rows.map Grid.ofRows
private theorem box12263_11_gram52_run0_eq : (box12263_11_gram50_right.bind (run row12263Orientation.signs 32 0x906260529231903191302130321050ba93b860a8a5b765b72197b38775b672b687a6b286b086a08687b5826580a4a894a0849062403184a0431075ba60b8a5b765b7b08775b6a086a894403184a0431075baa5b765b7a08670914031849075baa5b74397a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6b986a986a5869286b08682b5b2a5)) = box12263_11_gram52_run0 := by decide +kernel

private def box12263_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram52_run0.bind (run row12263Orientation.signs 32 0x906260529231903191302130321050ba93b860a8a5b765b72197b38775b672b687a6b286b086a08687b5826580a4a894a0849062403184a0431075ba60b8a5b765b7b08775b6a086a8944031))).map Grid.toRows)
private def box12263_11_gram52_run32 : Option (Grid 12) := box12263_11_gram52_run32Rows.map Grid.ofRows
private theorem box12263_11_gram52_run32_eq : (box12263_11_gram52_run0.bind (run row12263Orientation.signs 32 0x906260529231903191302130321050ba93b860a8a5b765b72197b38775b672b687a6b286b086a08687b5826580a4a894a0849062403184a0431075ba60b8a5b765b7b08775b6a086a8944031)) = box12263_11_gram52_run32 := by decide +kernel

private def box12263_11_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_11_gram52_run32.bind (run row12263Orientation.signs 6 0x906260529231903191302130))).map Grid.toRows)
private def box12263_11_gram52_run64 : Option (Grid 12) := box12263_11_gram52_run64Rows.map Grid.ofRows
private theorem box12263_11_gram52_run64_eq : (box12263_11_gram52_run32.bind (run row12263Orientation.signs 6 0x906260529231903191302130)) = box12263_11_gram52_run64 := by decide +kernel

private theorem box12263_11_gram52_run : box12263_11_gram50_right.bind (run row12263Orientation.signs 70 0x906260529231903191302130321050ba93b860a8a5b765b72197b38775b672b687a6b286b086a08687b5826580a4a894a0849062403184a0431075ba60b8a5b765b7b08775b6a086a894403184a0431075baa5b765b7a08670914031849075baa5b74397a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6b986a986a5869286b08682b5b2a5) = box12263_11_gram52_run64 :=
  run_from_eq row12263Orientation.signs 32 38 0x906260529231903191302130321050ba93b860a8a5b765b72197b38775b672b687a6b286b086a08687b5826580a4a894a0849062403184a0431075ba60b8a5b765b7b08775b6a086a894403184a0431075baa5b765b7a08670914031849075baa5b74397a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6b986a986a5869286b08682b5b2a5 box12263_11_gram52_run0_eq (run_from_eq row12263Orientation.signs 32 6 0x906260529231903191302130321050ba93b860a8a5b765b72197b38775b672b687a6b286b086a08687b5826580a4a894a0849062403184a0431075ba60b8a5b765b7b08775b6a086a8944031 box12263_11_gram52_run32_eq (box12263_11_gram52_run64_eq))

def box12263_11_gram52 : Tree 12 := .close 70 0x906260529231903191302130321050ba93b860a8a5b765b72197b38775b672b687a6b286b086a08687b5826580a4a894a0849062403184a0431075ba60b8a5b765b7b08775b6a086a894403184a0431075baa5b765b7a08670914031849075baa5b74397a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6b986a986a5869286b08682b5b2a5
private theorem box12263_11_gram52_checked : box12263_11_gram52.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box12263_11_gram52_run (by decide +kernel)

def box12263_11_gram50 : Tree 12 := .split 3 0xa586a8b6b083 6 8 (-48336613357175) box12263_11_gram51 box12263_11_gram52
private theorem box12263_11_gram50_checked : box12263_11_gram50.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram50_run box12263_11_gram50_left_eq box12263_11_gram50_right_eq box12263_11_gram51_checked box12263_11_gram52_checked

def box12263_11_gram44 : Tree 12 := .split 2 0xa8b787b6 8 11 (-71177256309251) box12263_11_gram45 box12263_11_gram50
private theorem box12263_11_gram44_checked : box12263_11_gram44.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram44_run box12263_11_gram44_left_eq box12263_11_gram44_right_eq box12263_11_gram45_checked box12263_11_gram50_checked

def box12263_11_gram38 : Tree 12 := .split 1 0xb085 6 8 (-71177256309251) box12263_11_gram39 box12263_11_gram44
private theorem box12263_11_gram38_checked : box12263_11_gram38.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram38_run box12263_11_gram38_left_eq box12263_11_gram38_right_eq box12263_11_gram39_checked box12263_11_gram44_checked

def box12263_11_gram6 : Tree 12 := .split 2 0x43104031 8 11 (-116858542213403) box12263_11_gram7 box12263_11_gram38
private theorem box12263_11_gram6_checked : box12263_11_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_11_gram6_run box12263_11_gram6_left_eq box12263_11_gram6_right_eq box12263_11_gram7_checked box12263_11_gram38_checked

def box12263_11_gram0 : Tree 12 := .split 13 0x927121303210439193712130321072b6b976a974917421303210 6 8 (-116858542213403) box12263_11_gram1 box12263_11_gram6
private theorem box12263_11_gram0_checked : box12263_11_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_11_start = true :=
  Tree.checkToFrom_split_eq box12263_11_gram0_run box12263_11_gram0_left_eq box12263_11_gram0_right_eq box12263_11_gram1_checked box12263_11_gram6_checked

def box12263_11 : CoherenceTree 12 := .box box12263_11_gram0

theorem box12263_11_checked : box12263_11.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12263_11_gram0)
    box12263_11_start_eq box12263_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
