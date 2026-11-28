module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7225_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box7225_7_start : Option (Grid 12) := box7225_7_startRows.map Grid.ofRows
private theorem box7225_7_start_eq : (some (angleStart row7225Pattern row7225Cuts (206373934487043, 206743370393976))) = box7225_7_start := by decide +kernel

private def box7225_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_start.bind (run row7225Orientation.signs 9 0xb28682657263516365825062326140312130))).map Grid.toRows)
private def box7225_7_gram0_run0 : Option (Grid 12) := box7225_7_gram0_run0Rows.map Grid.ofRows
private theorem box7225_7_gram0_run0_eq : (box7225_7_start.bind (run row7225Orientation.signs 9 0xb28682657263516365825062326140312130)) = box7225_7_gram0_run0 := by decide +kernel

private theorem box7225_7_gram0_run : box7225_7_start.bind (run row7225Orientation.signs 9 0xb28682657263516365825062326140312130) = box7225_7_gram0_run0 :=
  box7225_7_gram0_run0_eq

private def box7225_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram0_run0 0 0 3 5 (-113944985933378) false).map Grid.toRows)
private def box7225_7_gram0_left : Option (Grid 12) := box7225_7_gram0_leftRows.map Grid.ofRows
private theorem box7225_7_gram0_left_eq : splitChild? row7225Orientation.signs box7225_7_gram0_run0 0 0 3 5 (-113944985933378) false = box7225_7_gram0_left := by decide +kernel

private def box7225_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram0_run0 0 0 3 5 (-113944985933378) true).map Grid.toRows)
private def box7225_7_gram0_right : Option (Grid 12) := box7225_7_gram0_rightRows.map Grid.ofRows
private theorem box7225_7_gram0_right_eq : splitChild? row7225Orientation.signs box7225_7_gram0_run0 0 0 3 5 (-113944985933378) true = box7225_7_gram0_right := by decide +kernel

private def box7225_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram0_left.bind (run row7225Orientation.signs 10 0x6185867387536153536165315183536151835163))).map Grid.toRows)
private def box7225_7_gram1_run0 : Option (Grid 12) := box7225_7_gram1_run0Rows.map Grid.ofRows
private theorem box7225_7_gram1_run0_eq : (box7225_7_gram0_left.bind (run row7225Orientation.signs 10 0x6185867387536153536165315183536151835163)) = box7225_7_gram1_run0 := by decide +kernel

private theorem box7225_7_gram1_run : box7225_7_gram0_left.bind (run row7225Orientation.signs 10 0x6185867387536153536165315183536151835163) = box7225_7_gram1_run0 :=
  box7225_7_gram1_run0_eq

def box7225_7_gram1 : Tree 12 := .close 10 0x6185867387536153536165315183536151835163
private theorem box7225_7_gram1_checked : box7225_7_gram1.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram1_run (by decide +kernel)

private def box7225_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram0_right.bind (run row7225Orientation.signs 16 0x7261a32121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box7225_7_gram2_run0 : Option (Grid 12) := box7225_7_gram2_run0Rows.map Grid.ofRows
private theorem box7225_7_gram2_run0_eq : (box7225_7_gram0_right.bind (run row7225Orientation.signs 16 0x7261a32121303210326121303210326121303210326121303210326121303210)) = box7225_7_gram2_run0 := by decide +kernel

private theorem box7225_7_gram2_run : box7225_7_gram0_right.bind (run row7225Orientation.signs 16 0x7261a32121303210326121303210326121303210326121303210326121303210) = box7225_7_gram2_run0 :=
  box7225_7_gram2_run0_eq

private def box7225_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram2_run0 0 0 3 10 (-109877010316947) false).map Grid.toRows)
private def box7225_7_gram2_left : Option (Grid 12) := box7225_7_gram2_leftRows.map Grid.ofRows
private theorem box7225_7_gram2_left_eq : splitChild? row7225Orientation.signs box7225_7_gram2_run0 0 0 3 10 (-109877010316947) false = box7225_7_gram2_left := by decide +kernel

private def box7225_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram2_run0 0 0 3 10 (-109877010316947) true).map Grid.toRows)
private def box7225_7_gram2_right : Option (Grid 12) := box7225_7_gram2_rightRows.map Grid.ofRows
private theorem box7225_7_gram2_right_eq : splitChild? row7225Orientation.signs box7225_7_gram2_run0 0 0 3 10 (-109877010316947) true = box7225_7_gram2_right := by decide +kernel

private def box7225_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram2_left.bind (run row7225Orientation.signs 10 0x806260323210218682a5a261a285a183a873a673))).map Grid.toRows)
private def box7225_7_gram3_run0 : Option (Grid 12) := box7225_7_gram3_run0Rows.map Grid.ofRows
private theorem box7225_7_gram3_run0_eq : (box7225_7_gram2_left.bind (run row7225Orientation.signs 10 0x806260323210218682a5a261a285a183a873a673)) = box7225_7_gram3_run0 := by decide +kernel

private theorem box7225_7_gram3_run : box7225_7_gram2_left.bind (run row7225Orientation.signs 10 0x806260323210218682a5a261a285a183a873a673) = box7225_7_gram3_run0 :=
  box7225_7_gram3_run0_eq

def box7225_7_gram3 : Tree 12 := .close 10 0x806260323210218682a5a261a285a183a873a673
private theorem box7225_7_gram3_checked : box7225_7_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram3_run (by decide +kernel)

private theorem box7225_7_gram4_run : box7225_7_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_7_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_7_gram2_right

private def box7225_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram2_right 0 0 0 5 (98286092665889) false).map Grid.toRows)
private def box7225_7_gram4_left : Option (Grid 12) := box7225_7_gram4_leftRows.map Grid.ofRows
private theorem box7225_7_gram4_left_eq : splitChild? row7225Orientation.signs box7225_7_gram2_right 0 0 0 5 (98286092665889) false = box7225_7_gram4_left := by decide +kernel

private def box7225_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram2_right 0 0 0 5 (98286092665889) true).map Grid.toRows)
private def box7225_7_gram4_right : Option (Grid 12) := box7225_7_gram4_rightRows.map Grid.ofRows
private theorem box7225_7_gram4_right_eq : splitChild? row7225Orientation.signs box7225_7_gram2_right 0 0 0 5 (98286092665889) true = box7225_7_gram4_right := by decide +kernel

private theorem box7225_7_gram5_run : box7225_7_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_7_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_7_gram4_left

private def box7225_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram4_left 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box7225_7_gram5_left : Option (Grid 12) := box7225_7_gram5_leftRows.map Grid.ofRows
private theorem box7225_7_gram5_left_eq : splitChild? row7225Orientation.signs box7225_7_gram4_left 0 0 3 5 (-67545793703079) false = box7225_7_gram5_left := by decide +kernel

private def box7225_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram4_left 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box7225_7_gram5_right : Option (Grid 12) := box7225_7_gram5_rightRows.map Grid.ofRows
private theorem box7225_7_gram5_right_eq : splitChild? row7225Orientation.signs box7225_7_gram4_left 0 0 3 5 (-67545793703079) true = box7225_7_gram5_right := by decide +kernel

private def box7225_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram5_left.bind (run row7225Orientation.signs 12 0x605265805086608560526580865050866521517051835163))).map Grid.toRows)
private def box7225_7_gram6_run0 : Option (Grid 12) := box7225_7_gram6_run0Rows.map Grid.ofRows
private theorem box7225_7_gram6_run0_eq : (box7225_7_gram5_left.bind (run row7225Orientation.signs 12 0x605265805086608560526580865050866521517051835163)) = box7225_7_gram6_run0 := by decide +kernel

private theorem box7225_7_gram6_run : box7225_7_gram5_left.bind (run row7225Orientation.signs 12 0x605265805086608560526580865050866521517051835163) = box7225_7_gram6_run0 :=
  box7225_7_gram6_run0_eq

def box7225_7_gram6 : Tree 12 := .close 12 0x605265805086608560526580865050866521517051835163
private theorem box7225_7_gram6_checked : box7225_7_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram6_run (by decide +kernel)

private theorem box7225_7_gram7_run : box7225_7_gram5_right.bind (run row7225Orientation.signs 0 0x0) = box7225_7_gram5_right :=
  run_from_zero row7225Orientation.signs 0 box7225_7_gram5_right

private def box7225_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram5_right 0 0 3 10 (-65511805894864) false).map Grid.toRows)
private def box7225_7_gram7_left : Option (Grid 12) := box7225_7_gram7_leftRows.map Grid.ofRows
private theorem box7225_7_gram7_left_eq : splitChild? row7225Orientation.signs box7225_7_gram5_right 0 0 3 10 (-65511805894864) false = box7225_7_gram7_left := by decide +kernel

private def box7225_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram5_right 0 0 3 10 (-65511805894864) true).map Grid.toRows)
private def box7225_7_gram7_right : Option (Grid 12) := box7225_7_gram7_rightRows.map Grid.ofRows
private theorem box7225_7_gram7_right_eq : splitChild? row7225Orientation.signs box7225_7_gram5_right 0 0 3 10 (-65511805894864) true = box7225_7_gram7_right := by decide +kernel

private def box7225_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram7_left.bind (run row7225Orientation.signs 14 0x813221303210218682a532a5a261a621a1535170a28575a3a873a673))).map Grid.toRows)
private def box7225_7_gram8_run0 : Option (Grid 12) := box7225_7_gram8_run0Rows.map Grid.ofRows
private theorem box7225_7_gram8_run0_eq : (box7225_7_gram7_left.bind (run row7225Orientation.signs 14 0x813221303210218682a532a5a261a621a1535170a28575a3a873a673)) = box7225_7_gram8_run0 := by decide +kernel

private theorem box7225_7_gram8_run : box7225_7_gram7_left.bind (run row7225Orientation.signs 14 0x813221303210218682a532a5a261a621a1535170a28575a3a873a673) = box7225_7_gram8_run0 :=
  box7225_7_gram8_run0_eq

def box7225_7_gram8 : Tree 12 := .close 14 0x813221303210218682a532a5a261a621a1535170a28575a3a873a673
private theorem box7225_7_gram8_checked : box7225_7_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram8_run (by decide +kernel)

private theorem box7225_7_gram9_run : box7225_7_gram7_right.bind (run row7225Orientation.signs 0 0x0) = box7225_7_gram7_right :=
  run_from_zero row7225Orientation.signs 0 box7225_7_gram7_right

private def box7225_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram7_right 0 0 0 5 (59716347069334) false).map Grid.toRows)
private def box7225_7_gram9_left : Option (Grid 12) := box7225_7_gram9_leftRows.map Grid.ofRows
private theorem box7225_7_gram9_left_eq : splitChild? row7225Orientation.signs box7225_7_gram7_right 0 0 0 5 (59716347069334) false = box7225_7_gram9_left := by decide +kernel

private def box7225_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram7_right 0 0 0 5 (59716347069334) true).map Grid.toRows)
private def box7225_7_gram9_right : Option (Grid 12) := box7225_7_gram9_rightRows.map Grid.ofRows
private theorem box7225_7_gram9_right_eq : splitChild? row7225Orientation.signs box7225_7_gram7_right 0 0 0 5 (59716347069334) true = box7225_7_gram9_right := by decide +kernel

private def box7225_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram9_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120))).map Grid.toRows)
private def box7225_7_gram10_run0 : Option (Grid 12) := box7225_7_gram10_run0Rows.map Grid.ofRows
private theorem box7225_7_gram10_run0_eq : (box7225_7_gram9_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120)) = box7225_7_gram10_run0 := by decide +kernel

private theorem box7225_7_gram10_run : box7225_7_gram9_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120) = box7225_7_gram10_run0 :=
  box7225_7_gram10_run0_eq

def box7225_7_gram10 : Tree 12 := .close 5 0x708575a1753151305120
private theorem box7225_7_gram10_checked : box7225_7_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram10_run (by decide +kernel)

private def box7225_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram9_right.bind (run row7225Orientation.signs 6 0x518353414310405151305120))).map Grid.toRows)
private def box7225_7_gram11_run0 : Option (Grid 12) := box7225_7_gram11_run0Rows.map Grid.ofRows
private theorem box7225_7_gram11_run0_eq : (box7225_7_gram9_right.bind (run row7225Orientation.signs 6 0x518353414310405151305120)) = box7225_7_gram11_run0 := by decide +kernel

private theorem box7225_7_gram11_run : box7225_7_gram9_right.bind (run row7225Orientation.signs 6 0x518353414310405151305120) = box7225_7_gram11_run0 :=
  box7225_7_gram11_run0_eq

def box7225_7_gram11 : Tree 12 := .close 6 0x518353414310405151305120
private theorem box7225_7_gram11_checked : box7225_7_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box7225_7_gram11_run (by decide +kernel)

def box7225_7_gram9 : Tree 12 := .split 0 0x0 0 5 (59716347069334) box7225_7_gram10 box7225_7_gram11
private theorem box7225_7_gram9_checked : box7225_7_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram9_run box7225_7_gram9_left_eq box7225_7_gram9_right_eq box7225_7_gram10_checked box7225_7_gram11_checked

def box7225_7_gram7 : Tree 12 := .split 0 0x0 3 10 (-65511805894864) box7225_7_gram8 box7225_7_gram9
private theorem box7225_7_gram7_checked : box7225_7_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram7_run box7225_7_gram7_left_eq box7225_7_gram7_right_eq box7225_7_gram8_checked box7225_7_gram9_checked

def box7225_7_gram5 : Tree 12 := .split 0 0x0 3 5 (-67545793703079) box7225_7_gram6 box7225_7_gram7
private theorem box7225_7_gram5_checked : box7225_7_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_7_gram5_run box7225_7_gram5_left_eq box7225_7_gram5_right_eq box7225_7_gram6_checked box7225_7_gram7_checked

private def box7225_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram4_right.bind (run row7225Orientation.signs 1 0x5120))).map Grid.toRows)
private def box7225_7_gram12_run0 : Option (Grid 12) := box7225_7_gram12_run0Rows.map Grid.ofRows
private theorem box7225_7_gram12_run0_eq : (box7225_7_gram4_right.bind (run row7225Orientation.signs 1 0x5120)) = box7225_7_gram12_run0 := by decide +kernel

private theorem box7225_7_gram12_run : box7225_7_gram4_right.bind (run row7225Orientation.signs 1 0x5120) = box7225_7_gram12_run0 :=
  box7225_7_gram12_run0_eq

private def box7225_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram12_run0 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box7225_7_gram12_left : Option (Grid 12) := box7225_7_gram12_leftRows.map Grid.ofRows
private theorem box7225_7_gram12_left_eq : splitChild? row7225Orientation.signs box7225_7_gram12_run0 0 0 3 5 (-67545793703079) false = box7225_7_gram12_left := by decide +kernel

private def box7225_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram12_run0 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box7225_7_gram12_right : Option (Grid 12) := box7225_7_gram12_rightRows.map Grid.ofRows
private theorem box7225_7_gram12_right_eq : splitChild? row7225Orientation.signs box7225_7_gram12_run0 0 0 3 5 (-67545793703079) true = box7225_7_gram12_right := by decide +kernel

private def box7225_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram12_left.bind (run row7225Orientation.signs 2 0x75835163))).map Grid.toRows)
private def box7225_7_gram13_run0 : Option (Grid 12) := box7225_7_gram13_run0Rows.map Grid.ofRows
private theorem box7225_7_gram13_run0_eq : (box7225_7_gram12_left.bind (run row7225Orientation.signs 2 0x75835163)) = box7225_7_gram13_run0 := by decide +kernel

private theorem box7225_7_gram13_run : box7225_7_gram12_left.bind (run row7225Orientation.signs 2 0x75835163) = box7225_7_gram13_run0 :=
  box7225_7_gram13_run0_eq

private def box7225_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram13_run0 0 0 3 10 (-65511805894864) false).map Grid.toRows)
private def box7225_7_gram13_left : Option (Grid 12) := box7225_7_gram13_leftRows.map Grid.ofRows
private theorem box7225_7_gram13_left_eq : splitChild? row7225Orientation.signs box7225_7_gram13_run0 0 0 3 10 (-65511805894864) false = box7225_7_gram13_left := by decide +kernel

private def box7225_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram13_run0 0 0 3 10 (-65511805894864) true).map Grid.toRows)
private def box7225_7_gram13_right : Option (Grid 12) := box7225_7_gram13_rightRows.map Grid.ofRows
private theorem box7225_7_gram13_right_eq : splitChild? row7225Orientation.signs box7225_7_gram13_run0 0 0 3 10 (-65511805894864) true = box7225_7_gram13_right := by decide +kernel

private def box7225_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram13_left.bind (run row7225Orientation.signs 4 0x53a7a38575a3a873))).map Grid.toRows)
private def box7225_7_gram14_run0 : Option (Grid 12) := box7225_7_gram14_run0Rows.map Grid.ofRows
private theorem box7225_7_gram14_run0_eq : (box7225_7_gram13_left.bind (run row7225Orientation.signs 4 0x53a7a38575a3a873)) = box7225_7_gram14_run0 := by decide +kernel

private theorem box7225_7_gram14_run : box7225_7_gram13_left.bind (run row7225Orientation.signs 4 0x53a7a38575a3a873) = box7225_7_gram14_run0 :=
  box7225_7_gram14_run0_eq

def box7225_7_gram14 : Tree 12 := .close 4 0x53a7a38575a3a873
private theorem box7225_7_gram14_checked : box7225_7_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram14_run (by decide +kernel)

private def box7225_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram13_right.bind (run row7225Orientation.signs 1 0xa073))).map Grid.toRows)
private def box7225_7_gram15_run0 : Option (Grid 12) := box7225_7_gram15_run0Rows.map Grid.ofRows
private theorem box7225_7_gram15_run0_eq : (box7225_7_gram13_right.bind (run row7225Orientation.signs 1 0xa073)) = box7225_7_gram15_run0 := by decide +kernel

private theorem box7225_7_gram15_run : box7225_7_gram13_right.bind (run row7225Orientation.signs 1 0xa073) = box7225_7_gram15_run0 :=
  box7225_7_gram15_run0_eq

private def box7225_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram15_run0 0 0 0 5 (136855838262443) false).map Grid.toRows)
private def box7225_7_gram15_left : Option (Grid 12) := box7225_7_gram15_leftRows.map Grid.ofRows
private theorem box7225_7_gram15_left_eq : splitChild? row7225Orientation.signs box7225_7_gram15_run0 0 0 0 5 (136855838262443) false = box7225_7_gram15_left := by decide +kernel

private def box7225_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram15_run0 0 0 0 5 (136855838262443) true).map Grid.toRows)
private def box7225_7_gram15_right : Option (Grid 12) := box7225_7_gram15_rightRows.map Grid.ofRows
private theorem box7225_7_gram15_right_eq : splitChild? row7225Orientation.signs box7225_7_gram15_run0 0 0 0 5 (136855838262443) true = box7225_7_gram15_right := by decide +kernel

private theorem box7225_7_gram16_run : box7225_7_gram15_left.bind (run row7225Orientation.signs 0 0x0) = box7225_7_gram15_left :=
  run_from_zero row7225Orientation.signs 0 box7225_7_gram15_left

private def box7225_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram15_left 0 0 3 5 (-90745389818229) false).map Grid.toRows)
private def box7225_7_gram16_left : Option (Grid 12) := box7225_7_gram16_leftRows.map Grid.ofRows
private theorem box7225_7_gram16_left_eq : splitChild? row7225Orientation.signs box7225_7_gram15_left 0 0 3 5 (-90745389818229) false = box7225_7_gram16_left := by decide +kernel

private def box7225_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram15_left 0 0 3 5 (-90745389818229) true).map Grid.toRows)
private def box7225_7_gram16_right : Option (Grid 12) := box7225_7_gram16_rightRows.map Grid.ofRows
private theorem box7225_7_gram16_right_eq : splitChild? row7225Orientation.signs box7225_7_gram15_left 0 0 3 5 (-90745389818229) true = box7225_7_gram16_right := by decide +kernel

private def box7225_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram16_left.bind (run row7225Orientation.signs 32 0xb0868465916596b895b8b870b0866430431054a1b571b071643140314310b165a154843180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053))).map Grid.toRows)
private def box7225_7_gram17_run0 : Option (Grid 12) := box7225_7_gram17_run0Rows.map Grid.ofRows
private theorem box7225_7_gram17_run0_eq : (box7225_7_gram16_left.bind (run row7225Orientation.signs 32 0xb0868465916596b895b8b870b0866430431054a1b571b071643140314310b165a154843180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053)) = box7225_7_gram17_run0 := by decide +kernel

private def box7225_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram17_run0.bind (run row7225Orientation.signs 8 0xb0868465916596b895b8b870b0866430))).map Grid.toRows)
private def box7225_7_gram17_run32 : Option (Grid 12) := box7225_7_gram17_run32Rows.map Grid.ofRows
private theorem box7225_7_gram17_run32_eq : (box7225_7_gram17_run0.bind (run row7225Orientation.signs 8 0xb0868465916596b895b8b870b0866430)) = box7225_7_gram17_run32 := by decide +kernel

private theorem box7225_7_gram17_run : box7225_7_gram16_left.bind (run row7225Orientation.signs 40 0xb0868465916596b895b8b870b0866430431054a1b571b071643140314310b165a154843180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053) = box7225_7_gram17_run32 :=
  run_from_eq row7225Orientation.signs 32 8 0xb0868465916596b895b8b870b0866430431054a1b571b071643140314310b165a154843180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053 box7225_7_gram17_run0_eq (box7225_7_gram17_run32_eq)

private def box7225_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram17_run32 0 0 3 10 (-43329203683822) false).map Grid.toRows)
private def box7225_7_gram17_left : Option (Grid 12) := box7225_7_gram17_leftRows.map Grid.ofRows
private theorem box7225_7_gram17_left_eq : splitChild? row7225Orientation.signs box7225_7_gram17_run32 0 0 3 10 (-43329203683822) false = box7225_7_gram17_left := by decide +kernel

private def box7225_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram17_run32 0 0 3 10 (-43329203683822) true).map Grid.toRows)
private def box7225_7_gram17_right : Option (Grid 12) := box7225_7_gram17_rightRows.map Grid.ofRows
private theorem box7225_7_gram17_right_eq : splitChild? row7225Orientation.signs box7225_7_gram17_run32 0 0 3 10 (-43329203683822) true = box7225_7_gram17_right := by decide +kernel

private def box7225_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram17_left.bind (run row7225Orientation.signs 6 0xa38787a5a38587a375a3a873))).map Grid.toRows)
private def box7225_7_gram18_run0 : Option (Grid 12) := box7225_7_gram18_run0Rows.map Grid.ofRows
private theorem box7225_7_gram18_run0_eq : (box7225_7_gram17_left.bind (run row7225Orientation.signs 6 0xa38787a5a38587a375a3a873)) = box7225_7_gram18_run0 := by decide +kernel

private theorem box7225_7_gram18_run : box7225_7_gram17_left.bind (run row7225Orientation.signs 6 0xa38787a5a38587a375a3a873) = box7225_7_gram18_run0 :=
  box7225_7_gram18_run0_eq

def box7225_7_gram18 : Tree 12 := .close 6 0xa38787a5a38587a375a3a873
private theorem box7225_7_gram18_checked : box7225_7_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram18_run (by decide +kernel)

private def box7225_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram17_right.bind (run row7225Orientation.signs 9 0xb651b541b15454a3b4514351b19454a3b480))).map Grid.toRows)
private def box7225_7_gram19_run0 : Option (Grid 12) := box7225_7_gram19_run0Rows.map Grid.ofRows
private theorem box7225_7_gram19_run0_eq : (box7225_7_gram17_right.bind (run row7225Orientation.signs 9 0xb651b541b15454a3b4514351b19454a3b480)) = box7225_7_gram19_run0 := by decide +kernel

private theorem box7225_7_gram19_run : box7225_7_gram17_right.bind (run row7225Orientation.signs 9 0xb651b541b15454a3b4514351b19454a3b480) = box7225_7_gram19_run0 :=
  box7225_7_gram19_run0_eq

def box7225_7_gram19 : Tree 12 := .close 9 0xb651b541b15454a3b4514351b19454a3b480
private theorem box7225_7_gram19_checked : box7225_7_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box7225_7_gram19_run (by decide +kernel)

def box7225_7_gram17 : Tree 12 := .split 40 0xb0868465916596b895b8b870b0866430431054a1b571b071643140314310b165a154843180314031652121704310b1878153615372514051b8a7b5a7b5867583a1837183518386735163a85387536053 3 10 (-43329203683822) box7225_7_gram18 box7225_7_gram19
private theorem box7225_7_gram17_checked : box7225_7_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box7225_7_gram17_run box7225_7_gram17_left_eq box7225_7_gram17_right_eq box7225_7_gram18_checked box7225_7_gram19_checked

private def box7225_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram16_right.bind (run row7225Orientation.signs 3 0xa1835183a853))).map Grid.toRows)
private def box7225_7_gram20_run0 : Option (Grid 12) := box7225_7_gram20_run0Rows.map Grid.ofRows
private theorem box7225_7_gram20_run0_eq : (box7225_7_gram16_right.bind (run row7225Orientation.signs 3 0xa1835183a853)) = box7225_7_gram20_run0 := by decide +kernel

private theorem box7225_7_gram20_run : box7225_7_gram16_right.bind (run row7225Orientation.signs 3 0xa1835183a853) = box7225_7_gram20_run0 :=
  box7225_7_gram20_run0_eq

private def box7225_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram20_run0 0 0 3 10 (-43329203683822) false).map Grid.toRows)
private def box7225_7_gram20_left : Option (Grid 12) := box7225_7_gram20_leftRows.map Grid.ofRows
private theorem box7225_7_gram20_left_eq : splitChild? row7225Orientation.signs box7225_7_gram20_run0 0 0 3 10 (-43329203683822) false = box7225_7_gram20_left := by decide +kernel

private def box7225_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram20_run0 0 0 3 10 (-43329203683822) true).map Grid.toRows)
private def box7225_7_gram20_right : Option (Grid 12) := box7225_7_gram20_rightRows.map Grid.ofRows
private theorem box7225_7_gram20_right_eq : splitChild? row7225Orientation.signs box7225_7_gram20_run0 0 0 3 10 (-43329203683822) true = box7225_7_gram20_right := by decide +kernel

private def box7225_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram20_left.bind (run row7225Orientation.signs 10 0x80737063605287a365a3a673a853a653a6316521))).map Grid.toRows)
private def box7225_7_gram21_run0 : Option (Grid 12) := box7225_7_gram21_run0Rows.map Grid.ofRows
private theorem box7225_7_gram21_run0_eq : (box7225_7_gram20_left.bind (run row7225Orientation.signs 10 0x80737063605287a365a3a673a853a653a6316521)) = box7225_7_gram21_run0 := by decide +kernel

private theorem box7225_7_gram21_run : box7225_7_gram20_left.bind (run row7225Orientation.signs 10 0x80737063605287a365a3a673a853a653a6316521) = box7225_7_gram21_run0 :=
  box7225_7_gram21_run0_eq

def box7225_7_gram21 : Tree 12 := .close 10 0x80737063605287a365a3a673a853a653a6316521
private theorem box7225_7_gram21_checked : box7225_7_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram21_run (by decide +kernel)

private def box7225_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram20_right.bind (run row7225Orientation.signs 1 0xa673))).map Grid.toRows)
private def box7225_7_gram22_run0 : Option (Grid 12) := box7225_7_gram22_run0Rows.map Grid.ofRows
private theorem box7225_7_gram22_run0_eq : (box7225_7_gram20_right.bind (run row7225Orientation.signs 1 0xa673)) = box7225_7_gram22_run0 := by decide +kernel

private theorem box7225_7_gram22_run : box7225_7_gram20_right.bind (run row7225Orientation.signs 1 0xa673) = box7225_7_gram22_run0 :=
  box7225_7_gram22_run0_eq

private def box7225_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram22_run0 0 0 0 5 (117570965464166) false).map Grid.toRows)
private def box7225_7_gram22_left : Option (Grid 12) := box7225_7_gram22_leftRows.map Grid.ofRows
private theorem box7225_7_gram22_left_eq : splitChild? row7225Orientation.signs box7225_7_gram22_run0 0 0 0 5 (117570965464166) false = box7225_7_gram22_left := by decide +kernel

private def box7225_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram22_run0 0 0 0 5 (117570965464166) true).map Grid.toRows)
private def box7225_7_gram22_right : Option (Grid 12) := box7225_7_gram22_rightRows.map Grid.ofRows
private theorem box7225_7_gram22_right_eq : splitChild? row7225Orientation.signs box7225_7_gram22_run0 0 0 0 5 (117570965464166) true = box7225_7_gram22_right := by decide +kernel

private theorem box7225_7_gram23_run : box7225_7_gram22_left.bind (run row7225Orientation.signs 0 0x0) = box7225_7_gram22_left :=
  run_from_zero row7225Orientation.signs 0 box7225_7_gram22_left

private def box7225_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram22_left 0 0 3 5 (-79145591760654) false).map Grid.toRows)
private def box7225_7_gram23_left : Option (Grid 12) := box7225_7_gram23_leftRows.map Grid.ofRows
private theorem box7225_7_gram23_left_eq : splitChild? row7225Orientation.signs box7225_7_gram22_left 0 0 3 5 (-79145591760654) false = box7225_7_gram23_left := by decide +kernel

private def box7225_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram22_left 0 0 3 5 (-79145591760654) true).map Grid.toRows)
private def box7225_7_gram23_right : Option (Grid 12) := box7225_7_gram23_rightRows.map Grid.ofRows
private theorem box7225_7_gram23_right_eq : splitChild? row7225Orientation.signs box7225_7_gram22_left 0 0 3 5 (-79145591760654) true = box7225_7_gram23_right := by decide +kernel

private def box7225_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram23_left.bind (run row7225Orientation.signs 32 0xb561b541654164b5b465b1a454a3b571b45164514351b45064a5b065b1a454a3ba71b571b07143514310b16554a1b571403165804310b187b586a15475837183a6538653815354a1605140516521a15487a3a18351835163a85364536153))).map Grid.toRows)
private def box7225_7_gram24_run0 : Option (Grid 12) := box7225_7_gram24_run0Rows.map Grid.ofRows
private theorem box7225_7_gram24_run0_eq : (box7225_7_gram23_left.bind (run row7225Orientation.signs 32 0xb561b541654164b5b465b1a454a3b571b45164514351b45064a5b065b1a454a3ba71b571b07143514310b16554a1b571403165804310b187b586a15475837183a6538653815354a1605140516521a15487a3a18351835163a85364536153)) = box7225_7_gram24_run0 := by decide +kernel

private def box7225_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram24_run0.bind (run row7225Orientation.signs 15 0xb561b541654164b5b465b1a454a3b571b45164514351b45064a5b065b1a4))).map Grid.toRows)
private def box7225_7_gram24_run32 : Option (Grid 12) := box7225_7_gram24_run32Rows.map Grid.ofRows
private theorem box7225_7_gram24_run32_eq : (box7225_7_gram24_run0.bind (run row7225Orientation.signs 15 0xb561b541654164b5b465b1a454a3b571b45164514351b45064a5b065b1a4)) = box7225_7_gram24_run32 := by decide +kernel

private theorem box7225_7_gram24_run : box7225_7_gram23_left.bind (run row7225Orientation.signs 47 0xb561b541654164b5b465b1a454a3b571b45164514351b45064a5b065b1a454a3ba71b571b07143514310b16554a1b571403165804310b187b586a15475837183a6538653815354a1605140516521a15487a3a18351835163a85364536153) = box7225_7_gram24_run32 :=
  run_from_eq row7225Orientation.signs 32 15 0xb561b541654164b5b465b1a454a3b571b45164514351b45064a5b065b1a454a3ba71b571b07143514310b16554a1b571403165804310b187b586a15475837183a6538653815354a1605140516521a15487a3a18351835163a85364536153 box7225_7_gram24_run0_eq (box7225_7_gram24_run32_eq)

def box7225_7_gram24 : Tree 12 := .close 47 0xb561b541654164b5b465b1a454a3b571b45164514351b45064a5b065b1a454a3ba71b571b07143514310b16554a1b571403165804310b187b586a15475837183a6538653815354a1605140516521a15487a3a18351835163a85364536153
private theorem box7225_7_gram24_checked : box7225_7_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram24_run (by decide +kernel)

private def box7225_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram23_right.bind (run row7225Orientation.signs 7 0x8053538080538031815350315130))).map Grid.toRows)
private def box7225_7_gram25_run0 : Option (Grid 12) := box7225_7_gram25_run0Rows.map Grid.ofRows
private theorem box7225_7_gram25_run0_eq : (box7225_7_gram23_right.bind (run row7225Orientation.signs 7 0x8053538080538031815350315130)) = box7225_7_gram25_run0 := by decide +kernel

private theorem box7225_7_gram25_run : box7225_7_gram23_right.bind (run row7225Orientation.signs 7 0x8053538080538031815350315130) = box7225_7_gram25_run0 :=
  box7225_7_gram25_run0_eq

def box7225_7_gram25 : Tree 12 := .close 7 0x8053538080538031815350315130
private theorem box7225_7_gram25_checked : box7225_7_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box7225_7_gram25_run (by decide +kernel)

def box7225_7_gram23 : Tree 12 := .split 0 0x0 3 5 (-79145591760654) box7225_7_gram24 box7225_7_gram25
private theorem box7225_7_gram23_checked : box7225_7_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box7225_7_gram23_run box7225_7_gram23_left_eq box7225_7_gram23_right_eq box7225_7_gram24_checked box7225_7_gram25_checked

private def box7225_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram22_right.bind (run row7225Orientation.signs 22 0x7251425140514031217043105163726172514031217061304310a0637063a653615360536052725140515120))).map Grid.toRows)
private def box7225_7_gram26_run0 : Option (Grid 12) := box7225_7_gram26_run0Rows.map Grid.ofRows
private theorem box7225_7_gram26_run0_eq : (box7225_7_gram22_right.bind (run row7225Orientation.signs 22 0x7251425140514031217043105163726172514031217061304310a0637063a653615360536052725140515120)) = box7225_7_gram26_run0 := by decide +kernel

private theorem box7225_7_gram26_run : box7225_7_gram22_right.bind (run row7225Orientation.signs 22 0x7251425140514031217043105163726172514031217061304310a0637063a653615360536052725140515120) = box7225_7_gram26_run0 :=
  box7225_7_gram26_run0_eq

private def box7225_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram26_run0 0 0 3 5 (-79145591760654) false).map Grid.toRows)
private def box7225_7_gram26_left : Option (Grid 12) := box7225_7_gram26_leftRows.map Grid.ofRows
private theorem box7225_7_gram26_left_eq : splitChild? row7225Orientation.signs box7225_7_gram26_run0 0 0 3 5 (-79145591760654) false = box7225_7_gram26_left := by decide +kernel

private def box7225_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram26_run0 0 0 3 5 (-79145591760654) true).map Grid.toRows)
private def box7225_7_gram26_right : Option (Grid 12) := box7225_7_gram26_rightRows.map Grid.ofRows
private theorem box7225_7_gram26_right_eq : splitChild? row7225Orientation.signs box7225_7_gram26_run0 0 0 3 5 (-79145591760654) true = box7225_7_gram26_right := by decide +kernel

private def box7225_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram26_left.bind (run row7225Orientation.signs 32 0xb15454a3b1727261b45143517251b570b4502130b586b286b086b16554a351638063865354a1432142a0b870b570217082603260a2508730613065204310b187b586b086a285a154a183718351835163a063a8538753a653865381536053b0624031b8703250753065304310))).map Grid.toRows)
private def box7225_7_gram27_run0 : Option (Grid 12) := box7225_7_gram27_run0Rows.map Grid.ofRows
private theorem box7225_7_gram27_run0_eq : (box7225_7_gram26_left.bind (run row7225Orientation.signs 32 0xb15454a3b1727261b45143517251b570b4502130b586b286b086b16554a351638063865354a1432142a0b870b570217082603260a2508730613065204310b187b586b086a285a154a183718351835163a063a8538753a653865381536053b0624031b8703250753065304310)) = box7225_7_gram27_run0 := by decide +kernel

private def box7225_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram27_run0.bind (run row7225Orientation.signs 22 0xb15454a3b1727261b45143517251b570b4502130b586b286b086b16554a351638063865354a1432142a0b870))).map Grid.toRows)
private def box7225_7_gram27_run32 : Option (Grid 12) := box7225_7_gram27_run32Rows.map Grid.ofRows
private theorem box7225_7_gram27_run32_eq : (box7225_7_gram27_run0.bind (run row7225Orientation.signs 22 0xb15454a3b1727261b45143517251b570b4502130b586b286b086b16554a351638063865354a1432142a0b870)) = box7225_7_gram27_run32 := by decide +kernel

private theorem box7225_7_gram27_run : box7225_7_gram26_left.bind (run row7225Orientation.signs 54 0xb15454a3b1727261b45143517251b570b4502130b586b286b086b16554a351638063865354a1432142a0b870b570217082603260a2508730613065204310b187b586b086a285a154a183718351835163a063a8538753a653865381536053b0624031b8703250753065304310) = box7225_7_gram27_run32 :=
  run_from_eq row7225Orientation.signs 32 22 0xb15454a3b1727261b45143517251b570b4502130b586b286b086b16554a351638063865354a1432142a0b870b570217082603260a2508730613065204310b187b586b086a285a154a183718351835163a063a8538753a653865381536053b0624031b8703250753065304310 box7225_7_gram27_run0_eq (box7225_7_gram27_run32_eq)

def box7225_7_gram27 : Tree 12 := .close 54 0xb15454a3b1727261b45143517251b570b4502130b586b286b086b16554a351638063865354a1432142a0b870b570217082603260a2508730613065204310b187b586b086a285a154a183718351835163a063a8538753a653865381536053b0624031b8703250753065304310
private theorem box7225_7_gram27_checked : box7225_7_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram27_run (by decide +kernel)

private def box7225_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram26_right.bind (run row7225Orientation.signs 32 0x65b4b56454a3b57164514351b541b465b16554a3b1737563b453b17264514351b586b36554a36521432154a021703210b586b37642a3a063a6538653765372617251643140316521432142a02170a2857183a063a6537653a25372613261725140316521b8a787a375a3a85364532170a25043103210))).map Grid.toRows)
private def box7225_7_gram28_run0 : Option (Grid 12) := box7225_7_gram28_run0Rows.map Grid.ofRows
private theorem box7225_7_gram28_run0_eq : (box7225_7_gram26_right.bind (run row7225Orientation.signs 32 0x65b4b56454a3b57164514351b541b465b16554a3b1737563b453b17264514351b586b36554a36521432154a021703210b586b37642a3a063a6538653765372617251643140316521432142a02170a2857183a063a6537653a25372613261725140316521b8a787a375a3a85364532170a25043103210)) = box7225_7_gram28_run0 := by decide +kernel

private def box7225_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram28_run0.bind (run row7225Orientation.signs 27 0x65b4b56454a3b57164514351b541b465b16554a3b1737563b453b17264514351b586b36554a36521432154a021703210b586b37642a3))).map Grid.toRows)
private def box7225_7_gram28_run32 : Option (Grid 12) := box7225_7_gram28_run32Rows.map Grid.ofRows
private theorem box7225_7_gram28_run32_eq : (box7225_7_gram28_run0.bind (run row7225Orientation.signs 27 0x65b4b56454a3b57164514351b541b465b16554a3b1737563b453b17264514351b586b36554a36521432154a021703210b586b37642a3)) = box7225_7_gram28_run32 := by decide +kernel

private theorem box7225_7_gram28_run : box7225_7_gram26_right.bind (run row7225Orientation.signs 59 0x65b4b56454a3b57164514351b541b465b16554a3b1737563b453b17264514351b586b36554a36521432154a021703210b586b37642a3a063a6538653765372617251643140316521432142a02170a2857183a063a6537653a25372613261725140316521b8a787a375a3a85364532170a25043103210) = box7225_7_gram28_run32 :=
  run_from_eq row7225Orientation.signs 32 27 0x65b4b56454a3b57164514351b541b465b16554a3b1737563b453b17264514351b586b36554a36521432154a021703210b586b37642a3a063a6538653765372617251643140316521432142a02170a2857183a063a6537653a25372613261725140316521b8a787a375a3a85364532170a25043103210 box7225_7_gram28_run0_eq (box7225_7_gram28_run32_eq)

def box7225_7_gram28 : Tree 12 := .close 59 0x65b4b56454a3b57164514351b541b465b16554a3b1737563b453b17264514351b586b36554a36521432154a021703210b586b37642a3a063a6538653765372617251643140316521432142a02170a2857183a063a6537653a25372613261725140316521b8a787a375a3a85364532170a25043103210
private theorem box7225_7_gram28_checked : box7225_7_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box7225_7_gram28_run (by decide +kernel)

def box7225_7_gram26 : Tree 12 := .split 22 0x7251425140514031217043105163726172514031217061304310a0637063a653615360536052725140515120 3 5 (-79145591760654) box7225_7_gram27 box7225_7_gram28
private theorem box7225_7_gram26_checked : box7225_7_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram26_run box7225_7_gram26_left_eq box7225_7_gram26_right_eq box7225_7_gram27_checked box7225_7_gram28_checked

def box7225_7_gram22 : Tree 12 := .split 1 0xa673 0 5 (117570965464166) box7225_7_gram23 box7225_7_gram26
private theorem box7225_7_gram22_checked : box7225_7_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram22_run box7225_7_gram22_left_eq box7225_7_gram22_right_eq box7225_7_gram23_checked box7225_7_gram26_checked

def box7225_7_gram20 : Tree 12 := .split 3 0xa1835183a853 3 10 (-43329203683822) box7225_7_gram21 box7225_7_gram22
private theorem box7225_7_gram20_checked : box7225_7_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram20_run box7225_7_gram20_left_eq box7225_7_gram20_right_eq box7225_7_gram21_checked box7225_7_gram22_checked

def box7225_7_gram16 : Tree 12 := .split 0 0x0 3 5 (-90745389818229) box7225_7_gram17 box7225_7_gram20
private theorem box7225_7_gram16_checked : box7225_7_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box7225_7_gram16_run box7225_7_gram16_left_eq box7225_7_gram16_right_eq box7225_7_gram17_checked box7225_7_gram20_checked

private def box7225_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram15_right.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_7_gram29_run0 : Option (Grid 12) := box7225_7_gram29_run0Rows.map Grid.ofRows
private theorem box7225_7_gram29_run0_eq : (box7225_7_gram15_right.bind (run row7225Orientation.signs 1 0x5130)) = box7225_7_gram29_run0 := by decide +kernel

private theorem box7225_7_gram29_run : box7225_7_gram15_right.bind (run row7225Orientation.signs 1 0x5130) = box7225_7_gram29_run0 :=
  box7225_7_gram29_run0_eq

def box7225_7_gram29 : Tree 12 := .close 1 0x5130
private theorem box7225_7_gram29_checked : box7225_7_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box7225_7_gram29_run (by decide +kernel)

def box7225_7_gram15 : Tree 12 := .split 1 0xa073 0 5 (136855838262443) box7225_7_gram16 box7225_7_gram29
private theorem box7225_7_gram15_checked : box7225_7_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram15_run box7225_7_gram15_left_eq box7225_7_gram15_right_eq box7225_7_gram16_checked box7225_7_gram29_checked

def box7225_7_gram13 : Tree 12 := .split 2 0x75835163 3 10 (-65511805894864) box7225_7_gram14 box7225_7_gram15
private theorem box7225_7_gram13_checked : box7225_7_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box7225_7_gram13_run box7225_7_gram13_left_eq box7225_7_gram13_right_eq box7225_7_gram14_checked box7225_7_gram15_checked

private theorem box7225_7_gram30_run : box7225_7_gram12_right.bind (run row7225Orientation.signs 0 0x0) = box7225_7_gram12_right :=
  run_from_zero row7225Orientation.signs 0 box7225_7_gram12_right

private def box7225_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram12_right 0 0 3 10 (-65511805894864) false).map Grid.toRows)
private def box7225_7_gram30_left : Option (Grid 12) := box7225_7_gram30_leftRows.map Grid.ofRows
private theorem box7225_7_gram30_left_eq : splitChild? row7225Orientation.signs box7225_7_gram12_right 0 0 3 10 (-65511805894864) false = box7225_7_gram30_left := by decide +kernel

private def box7225_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram12_right 0 0 3 10 (-65511805894864) true).map Grid.toRows)
private def box7225_7_gram30_right : Option (Grid 12) := box7225_7_gram30_rightRows.map Grid.ofRows
private theorem box7225_7_gram30_right_eq : splitChild? row7225Orientation.signs box7225_7_gram12_right 0 0 3 10 (-65511805894864) true = box7225_7_gram30_right := by decide +kernel

private def box7225_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram30_left.bind (run row7225Orientation.signs 13 0x705272617251217051a6a685a16372516521517075a3a873a673))).map Grid.toRows)
private def box7225_7_gram31_run0 : Option (Grid 12) := box7225_7_gram31_run0Rows.map Grid.ofRows
private theorem box7225_7_gram31_run0_eq : (box7225_7_gram30_left.bind (run row7225Orientation.signs 13 0x705272617251217051a6a685a16372516521517075a3a873a673)) = box7225_7_gram31_run0 := by decide +kernel

private theorem box7225_7_gram31_run : box7225_7_gram30_left.bind (run row7225Orientation.signs 13 0x705272617251217051a6a685a16372516521517075a3a873a673) = box7225_7_gram31_run0 :=
  box7225_7_gram31_run0_eq

def box7225_7_gram31 : Tree 12 := .close 13 0x705272617251217051a6a685a16372516521517075a3a873a673
private theorem box7225_7_gram31_checked : box7225_7_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram31_run (by decide +kernel)

private def box7225_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram30_right.bind (run row7225Orientation.signs 2 0xa073a853))).map Grid.toRows)
private def box7225_7_gram32_run0 : Option (Grid 12) := box7225_7_gram32_run0Rows.map Grid.ofRows
private theorem box7225_7_gram32_run0_eq : (box7225_7_gram30_right.bind (run row7225Orientation.signs 2 0xa073a853)) = box7225_7_gram32_run0 := by decide +kernel

private theorem box7225_7_gram32_run : box7225_7_gram30_right.bind (run row7225Orientation.signs 2 0xa073a853) = box7225_7_gram32_run0 :=
  box7225_7_gram32_run0_eq

private def box7225_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram32_run0 0 0 0 5 (136855838262443) false).map Grid.toRows)
private def box7225_7_gram32_left : Option (Grid 12) := box7225_7_gram32_leftRows.map Grid.ofRows
private theorem box7225_7_gram32_left_eq : splitChild? row7225Orientation.signs box7225_7_gram32_run0 0 0 0 5 (136855838262443) false = box7225_7_gram32_left := by decide +kernel

private def box7225_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram32_run0 0 0 0 5 (136855838262443) true).map Grid.toRows)
private def box7225_7_gram32_right : Option (Grid 12) := box7225_7_gram32_rightRows.map Grid.ofRows
private theorem box7225_7_gram32_right_eq : splitChild? row7225Orientation.signs box7225_7_gram32_run0 0 0 0 5 (136855838262443) true = box7225_7_gram32_right := by decide +kernel

private theorem box7225_7_gram33_run : box7225_7_gram32_left.bind (run row7225Orientation.signs 0 0x0) = box7225_7_gram32_left :=
  run_from_zero row7225Orientation.signs 0 box7225_7_gram32_left

private def box7225_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram32_left 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box7225_7_gram33_left : Option (Grid 12) := box7225_7_gram33_leftRows.map Grid.ofRows
private theorem box7225_7_gram33_left_eq : splitChild? row7225Orientation.signs box7225_7_gram32_left 0 0 3 5 (-44346197587930) false = box7225_7_gram33_left := by decide +kernel

private def box7225_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram32_left 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box7225_7_gram33_right : Option (Grid 12) := box7225_7_gram33_rightRows.map Grid.ofRows
private theorem box7225_7_gram33_right_eq : splitChild? row7225Orientation.signs box7225_7_gram32_left 0 0 3 5 (-44346197587930) true = box7225_7_gram33_right := by decide +kernel

private def box7225_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram33_left.bind (run row7225Orientation.signs 3 0x652151835163))).map Grid.toRows)
private def box7225_7_gram34_run0 : Option (Grid 12) := box7225_7_gram34_run0Rows.map Grid.ofRows
private theorem box7225_7_gram34_run0_eq : (box7225_7_gram33_left.bind (run row7225Orientation.signs 3 0x652151835163)) = box7225_7_gram34_run0 := by decide +kernel

private theorem box7225_7_gram34_run : box7225_7_gram33_left.bind (run row7225Orientation.signs 3 0x652151835163) = box7225_7_gram34_run0 :=
  box7225_7_gram34_run0_eq

private def box7225_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram34_run0 0 0 3 10 (-43329203683822) false).map Grid.toRows)
private def box7225_7_gram34_left : Option (Grid 12) := box7225_7_gram34_leftRows.map Grid.ofRows
private theorem box7225_7_gram34_left_eq : splitChild? row7225Orientation.signs box7225_7_gram34_run0 0 0 3 10 (-43329203683822) false = box7225_7_gram34_left := by decide +kernel

private def box7225_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram34_run0 0 0 3 10 (-43329203683822) true).map Grid.toRows)
private def box7225_7_gram34_right : Option (Grid 12) := box7225_7_gram34_rightRows.map Grid.ofRows
private theorem box7225_7_gram34_right_eq : splitChild? row7225Orientation.signs box7225_7_gram34_run0 0 0 3 10 (-43329203683822) true = box7225_7_gram34_right := by decide +kernel

private def box7225_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram34_left.bind (run row7225Orientation.signs 14 0x321032858265216565a38273a653725165215170a68575a3a673a853))).map Grid.toRows)
private def box7225_7_gram35_run0 : Option (Grid 12) := box7225_7_gram35_run0Rows.map Grid.ofRows
private theorem box7225_7_gram35_run0_eq : (box7225_7_gram34_left.bind (run row7225Orientation.signs 14 0x321032858265216565a38273a653725165215170a68575a3a673a853)) = box7225_7_gram35_run0 := by decide +kernel

private theorem box7225_7_gram35_run : box7225_7_gram34_left.bind (run row7225Orientation.signs 14 0x321032858265216565a38273a653725165215170a68575a3a673a853) = box7225_7_gram35_run0 :=
  box7225_7_gram35_run0_eq

def box7225_7_gram35 : Tree 12 := .close 14 0x321032858265216565a38273a653725165215170a68575a3a673a853
private theorem box7225_7_gram35_checked : box7225_7_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram35_run (by decide +kernel)

private def box7225_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram34_right.bind (run row7225Orientation.signs 2 0x517075a3))).map Grid.toRows)
private def box7225_7_gram36_run0 : Option (Grid 12) := box7225_7_gram36_run0Rows.map Grid.ofRows
private theorem box7225_7_gram36_run0_eq : (box7225_7_gram34_right.bind (run row7225Orientation.signs 2 0x517075a3)) = box7225_7_gram36_run0 := by decide +kernel

private theorem box7225_7_gram36_run : box7225_7_gram34_right.bind (run row7225Orientation.signs 2 0x517075a3) = box7225_7_gram36_run0 :=
  box7225_7_gram36_run0_eq

private def box7225_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram36_run0 0 0 0 5 (117570965464166) false).map Grid.toRows)
private def box7225_7_gram36_left : Option (Grid 12) := box7225_7_gram36_leftRows.map Grid.ofRows
private theorem box7225_7_gram36_left_eq : splitChild? row7225Orientation.signs box7225_7_gram36_run0 0 0 0 5 (117570965464166) false = box7225_7_gram36_left := by decide +kernel

private def box7225_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram36_run0 0 0 0 5 (117570965464166) true).map Grid.toRows)
private def box7225_7_gram36_right : Option (Grid 12) := box7225_7_gram36_rightRows.map Grid.ofRows
private theorem box7225_7_gram36_right_eq : splitChild? row7225Orientation.signs box7225_7_gram36_run0 0 0 0 5 (117570965464166) true = box7225_7_gram36_right := by decide +kernel

private def box7225_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram36_left.bind (run row7225Orientation.signs 7 0x5032325032102153325150315130))).map Grid.toRows)
private def box7225_7_gram37_run0 : Option (Grid 12) := box7225_7_gram37_run0Rows.map Grid.ofRows
private theorem box7225_7_gram37_run0_eq : (box7225_7_gram36_left.bind (run row7225Orientation.signs 7 0x5032325032102153325150315130)) = box7225_7_gram37_run0 := by decide +kernel

private theorem box7225_7_gram37_run : box7225_7_gram36_left.bind (run row7225Orientation.signs 7 0x5032325032102153325150315130) = box7225_7_gram37_run0 :=
  box7225_7_gram37_run0_eq

def box7225_7_gram37 : Tree 12 := .close 7 0x5032325032102153325150315130
private theorem box7225_7_gram37_checked : box7225_7_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram37_run (by decide +kernel)

private def box7225_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram36_right.bind (run row7225Orientation.signs 25 0x3210b163b365b573756365212170b586b3767653826172617251652121707653726172516521517021707063605272515120))).map Grid.toRows)
private def box7225_7_gram38_run0 : Option (Grid 12) := box7225_7_gram38_run0Rows.map Grid.ofRows
private theorem box7225_7_gram38_run0_eq : (box7225_7_gram36_right.bind (run row7225Orientation.signs 25 0x3210b163b365b573756365212170b586b3767653826172617251652121707653726172516521517021707063605272515120)) = box7225_7_gram38_run0 := by decide +kernel

private theorem box7225_7_gram38_run : box7225_7_gram36_right.bind (run row7225Orientation.signs 25 0x3210b163b365b573756365212170b586b3767653826172617251652121707653726172516521517021707063605272515120) = box7225_7_gram38_run0 :=
  box7225_7_gram38_run0_eq

private def box7225_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram38_run0 0 0 3 5 (-55945995645505) false).map Grid.toRows)
private def box7225_7_gram38_left : Option (Grid 12) := box7225_7_gram38_leftRows.map Grid.ofRows
private theorem box7225_7_gram38_left_eq : splitChild? row7225Orientation.signs box7225_7_gram38_run0 0 0 3 5 (-55945995645505) false = box7225_7_gram38_left := by decide +kernel

private def box7225_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram38_run0 0 0 3 5 (-55945995645505) true).map Grid.toRows)
private def box7225_7_gram38_right : Option (Grid 12) := box7225_7_gram38_rightRows.map Grid.ofRows
private theorem box7225_7_gram38_right_eq : splitChild? row7225Orientation.signs box7225_7_gram38_run0 0 0 3 5 (-55945995645505) true = box7225_7_gram38_right := by decide +kernel

private def box7225_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram38_left.bind (run row7225Orientation.signs 32 0x4031431040313210b3657563a25360326521217043103210a6b7b5a7ba737563a65376537261326172514031652121704310b3658265b5a7ba7375637261725142514031a285b365652121704310a6b7b5a7ba737563726172514031652121704310b36576537251405165215170b5a775a3ba737563a8536153))).map Grid.toRows)
private def box7225_7_gram39_run0 : Option (Grid 12) := box7225_7_gram39_run0Rows.map Grid.ofRows
private theorem box7225_7_gram39_run0_eq : (box7225_7_gram38_left.bind (run row7225Orientation.signs 32 0x4031431040313210b3657563a25360326521217043103210a6b7b5a7ba737563a65376537261326172514031652121704310b3658265b5a7ba7375637261725142514031a285b365652121704310a6b7b5a7ba737563726172514031652121704310b36576537251405165215170b5a775a3ba737563a8536153)) = box7225_7_gram39_run0 := by decide +kernel

private def box7225_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram39_run0.bind (run row7225Orientation.signs 29 0x4031431040313210b3657563a25360326521217043103210a6b7b5a7ba737563a65376537261326172514031652121704310b3658265b5a7ba73))).map Grid.toRows)
private def box7225_7_gram39_run32 : Option (Grid 12) := box7225_7_gram39_run32Rows.map Grid.ofRows
private theorem box7225_7_gram39_run32_eq : (box7225_7_gram39_run0.bind (run row7225Orientation.signs 29 0x4031431040313210b3657563a25360326521217043103210a6b7b5a7ba737563a65376537261326172514031652121704310b3658265b5a7ba73)) = box7225_7_gram39_run32 := by decide +kernel

private theorem box7225_7_gram39_run : box7225_7_gram38_left.bind (run row7225Orientation.signs 61 0x4031431040313210b3657563a25360326521217043103210a6b7b5a7ba737563a65376537261326172514031652121704310b3658265b5a7ba7375637261725142514031a285b365652121704310a6b7b5a7ba737563726172514031652121704310b36576537251405165215170b5a775a3ba737563a8536153) = box7225_7_gram39_run32 :=
  run_from_eq row7225Orientation.signs 32 29 0x4031431040313210b3657563a25360326521217043103210a6b7b5a7ba737563a65376537261326172514031652121704310b3658265b5a7ba7375637261725142514031a285b365652121704310a6b7b5a7ba737563726172514031652121704310b36576537251405165215170b5a775a3ba737563a8536153 box7225_7_gram39_run0_eq (box7225_7_gram39_run32_eq)

private def box7225_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram39_run32 0 0 3 10 (-32237902578301) false).map Grid.toRows)
private def box7225_7_gram39_left : Option (Grid 12) := box7225_7_gram39_leftRows.map Grid.ofRows
private theorem box7225_7_gram39_left_eq : splitChild? row7225Orientation.signs box7225_7_gram39_run32 0 0 3 10 (-32237902578301) false = box7225_7_gram39_left := by decide +kernel

private def box7225_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_7_gram39_run32 0 0 3 10 (-32237902578301) true).map Grid.toRows)
private def box7225_7_gram39_right : Option (Grid 12) := box7225_7_gram39_rightRows.map Grid.ofRows
private theorem box7225_7_gram39_right_eq : splitChild? row7225Orientation.signs box7225_7_gram39_run32 0 0 3 10 (-32237902578301) true = box7225_7_gram39_right := by decide +kernel

private def box7225_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram39_left.bind (run row7225Orientation.signs 3 0x216565a3a673))).map Grid.toRows)
private def box7225_7_gram40_run0 : Option (Grid 12) := box7225_7_gram40_run0Rows.map Grid.ofRows
private theorem box7225_7_gram40_run0_eq : (box7225_7_gram39_left.bind (run row7225Orientation.signs 3 0x216565a3a673)) = box7225_7_gram40_run0 := by decide +kernel

private theorem box7225_7_gram40_run : box7225_7_gram39_left.bind (run row7225Orientation.signs 3 0x216565a3a673) = box7225_7_gram40_run0 :=
  box7225_7_gram40_run0_eq

def box7225_7_gram40 : Tree 12 := .close 3 0x216565a3a673
private theorem box7225_7_gram40_checked : box7225_7_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box7225_7_gram40_run (by decide +kernel)

private def box7225_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram39_right.bind (run row7225Orientation.signs 32 0x6052603265b13261b5412170b450b165b1a4a154b5a354a3ba73b563b063b45372516521432154a042a051704310b5a7b3a7a285b365b5a375a340a3a183ba73a063a85340314310))).map Grid.toRows)
private def box7225_7_gram41_run0 : Option (Grid 12) := box7225_7_gram41_run0Rows.map Grid.ofRows
private theorem box7225_7_gram41_run0_eq : (box7225_7_gram39_right.bind (run row7225Orientation.signs 32 0x6052603265b13261b5412170b450b165b1a4a154b5a354a3ba73b563b063b45372516521432154a042a051704310b5a7b3a7a285b365b5a375a340a3a183ba73a063a85340314310)) = box7225_7_gram41_run0 := by decide +kernel

private def box7225_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram41_run0.bind (run row7225Orientation.signs 4 0x6052603265b13261))).map Grid.toRows)
private def box7225_7_gram41_run32 : Option (Grid 12) := box7225_7_gram41_run32Rows.map Grid.ofRows
private theorem box7225_7_gram41_run32_eq : (box7225_7_gram41_run0.bind (run row7225Orientation.signs 4 0x6052603265b13261)) = box7225_7_gram41_run32 := by decide +kernel

private theorem box7225_7_gram41_run : box7225_7_gram39_right.bind (run row7225Orientation.signs 36 0x6052603265b13261b5412170b450b165b1a4a154b5a354a3ba73b563b063b45372516521432154a042a051704310b5a7b3a7a285b365b5a375a340a3a183ba73a063a85340314310) = box7225_7_gram41_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0x6052603265b13261b5412170b450b165b1a4a154b5a354a3ba73b563b063b45372516521432154a042a051704310b5a7b3a7a285b365b5a375a340a3a183ba73a063a85340314310 box7225_7_gram41_run0_eq (box7225_7_gram41_run32_eq)

def box7225_7_gram41 : Tree 12 := .close 36 0x6052603265b13261b5412170b450b165b1a4a154b5a354a3ba73b563b063b45372516521432154a042a051704310b5a7b3a7a285b365b5a375a340a3a183ba73a063a85340314310
private theorem box7225_7_gram41_checked : box7225_7_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box7225_7_gram41_run (by decide +kernel)

def box7225_7_gram39 : Tree 12 := .split 61 0x4031431040313210b3657563a25360326521217043103210a6b7b5a7ba737563a65376537261326172514031652121704310b3658265b5a7ba7375637261725142514031a285b365652121704310a6b7b5a7ba737563726172514031652121704310b36576537251405165215170b5a775a3ba737563a8536153 3 10 (-32237902578301) box7225_7_gram40 box7225_7_gram41
private theorem box7225_7_gram39_checked : box7225_7_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box7225_7_gram39_run box7225_7_gram39_left_eq box7225_7_gram39_right_eq box7225_7_gram40_checked box7225_7_gram41_checked

private def box7225_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram38_right.bind (run row7225Orientation.signs 3 0x205332515130))).map Grid.toRows)
private def box7225_7_gram42_run0 : Option (Grid 12) := box7225_7_gram42_run0Rows.map Grid.ofRows
private theorem box7225_7_gram42_run0_eq : (box7225_7_gram38_right.bind (run row7225Orientation.signs 3 0x205332515130)) = box7225_7_gram42_run0 := by decide +kernel

private theorem box7225_7_gram42_run : box7225_7_gram38_right.bind (run row7225Orientation.signs 3 0x205332515130) = box7225_7_gram42_run0 :=
  box7225_7_gram42_run0_eq

def box7225_7_gram42 : Tree 12 := .close 3 0x205332515130
private theorem box7225_7_gram42_checked : box7225_7_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box7225_7_gram42_run (by decide +kernel)

def box7225_7_gram38 : Tree 12 := .split 25 0x3210b163b365b573756365212170b586b3767653826172617251652121707653726172516521517021707063605272515120 3 5 (-55945995645505) box7225_7_gram39 box7225_7_gram42
private theorem box7225_7_gram38_checked : box7225_7_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram38_run box7225_7_gram38_left_eq box7225_7_gram38_right_eq box7225_7_gram39_checked box7225_7_gram42_checked

def box7225_7_gram36 : Tree 12 := .split 2 0x517075a3 0 5 (117570965464166) box7225_7_gram37 box7225_7_gram38
private theorem box7225_7_gram36_checked : box7225_7_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram36_run box7225_7_gram36_left_eq box7225_7_gram36_right_eq box7225_7_gram37_checked box7225_7_gram38_checked

def box7225_7_gram34 : Tree 12 := .split 3 0x652151835163 3 10 (-43329203683822) box7225_7_gram35 box7225_7_gram36
private theorem box7225_7_gram34_checked : box7225_7_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box7225_7_gram34_run box7225_7_gram34_left_eq box7225_7_gram34_right_eq box7225_7_gram35_checked box7225_7_gram36_checked

private def box7225_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram33_right.bind (run row7225Orientation.signs 13 0x5310513250323251217051307063605372516521517075a35183))).map Grid.toRows)
private def box7225_7_gram43_run0 : Option (Grid 12) := box7225_7_gram43_run0Rows.map Grid.ofRows
private theorem box7225_7_gram43_run0_eq : (box7225_7_gram33_right.bind (run row7225Orientation.signs 13 0x5310513250323251217051307063605372516521517075a35183)) = box7225_7_gram43_run0 := by decide +kernel

private theorem box7225_7_gram43_run : box7225_7_gram33_right.bind (run row7225Orientation.signs 13 0x5310513250323251217051307063605372516521517075a35183) = box7225_7_gram43_run0 :=
  box7225_7_gram43_run0_eq

def box7225_7_gram43 : Tree 12 := .close 13 0x5310513250323251217051307063605372516521517075a35183
private theorem box7225_7_gram43_checked : box7225_7_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box7225_7_gram43_run (by decide +kernel)

def box7225_7_gram33 : Tree 12 := .split 0 0x0 3 5 (-44346197587930) box7225_7_gram34 box7225_7_gram43
private theorem box7225_7_gram33_checked : box7225_7_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box7225_7_gram33_run box7225_7_gram33_left_eq box7225_7_gram33_right_eq box7225_7_gram34_checked box7225_7_gram43_checked

private def box7225_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram32_right.bind (run row7225Orientation.signs 32 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370b270326051607230613021303210a6b7ba86b086a865b365b165a16575a37563a6535362506260326521b87032605160873071306130213076103210a6b7b0867063ba535062603221303210b586b36540316521b380b87021303210b187b586b086b8704370217032605160873061307610a68580637063b062605265215120))).map Grid.toRows)
private def box7225_7_gram44_run0 : Option (Grid 12) := box7225_7_gram44_run0Rows.map Grid.ofRows
private theorem box7225_7_gram44_run0_eq : (box7225_7_gram32_right.bind (run row7225Orientation.signs 32 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370b270326051607230613021303210a6b7ba86b086a865b365b165a16575a37563a6535362506260326521b87032605160873071306130213076103210a6b7b0867063ba535062603221303210b586b36540316521b380b87021303210b187b586b086b8704370217032605160873061307610a68580637063b062605265215120)) = box7225_7_gram44_run0 := by decide +kernel

private def box7225_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram44_run0.bind (run row7225Orientation.signs 32 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370b270326051607230613021303210a6b7ba86b086a865b365b165a16575a37563a6535362506260326521b87032605160873071306130213076103210a6b7b086))).map Grid.toRows)
private def box7225_7_gram44_run32 : Option (Grid 12) := box7225_7_gram44_run32Rows.map Grid.ofRows
private theorem box7225_7_gram44_run32_eq : (box7225_7_gram44_run0.bind (run row7225Orientation.signs 32 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370b270326051607230613021303210a6b7ba86b086a865b365b165a16575a37563a6535362506260326521b87032605160873071306130213076103210a6b7b086)) = box7225_7_gram44_run32 := by decide +kernel

private def box7225_7_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram44_run32.bind (run row7225Orientation.signs 32 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370))).map Grid.toRows)
private def box7225_7_gram44_run64 : Option (Grid 12) := box7225_7_gram44_run64Rows.map Grid.ofRows
private theorem box7225_7_gram44_run64_eq : (box7225_7_gram44_run32.bind (run row7225Orientation.signs 32 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370)) = box7225_7_gram44_run64 := by decide +kernel

private def box7225_7_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_7_gram44_run64.bind (run row7225Orientation.signs 18 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b2705160))).map Grid.toRows)
private def box7225_7_gram44_run96 : Option (Grid 12) := box7225_7_gram44_run96Rows.map Grid.ofRows
private theorem box7225_7_gram44_run96_eq : (box7225_7_gram44_run64.bind (run row7225Orientation.signs 18 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b2705160)) = box7225_7_gram44_run96 := by decide +kernel

private theorem box7225_7_gram44_run : box7225_7_gram32_right.bind (run row7225Orientation.signs 114 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370b270326051607230613021303210a6b7ba86b086a865b365b165a16575a37563a6535362506260326521b87032605160873071306130213076103210a6b7b0867063ba535062603221303210b586b36540316521b380b87021303210b187b586b086b8704370217032605160873061307610a68580637063b062605265215120) = box7225_7_gram44_run96 :=
  run_from_eq row7225Orientation.signs 32 82 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370b270326051607230613021303210a6b7ba86b086a865b365b165a16575a37563a6535362506260326521b87032605160873071306130213076103210a6b7b0867063ba535062603221303210b586b36540316521b380b87021303210b187b586b086b8704370217032605160873061307610a68580637063b062605265215120 box7225_7_gram44_run0_eq (run_from_eq row7225Orientation.signs 32 50 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370b270326051607230613021303210a6b7ba86b086a865b365b165a16575a37563a6535362506260326521b87032605160873071306130213076103210a6b7b086 box7225_7_gram44_run32_eq (run_from_eq row7225Orientation.signs 32 18 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370 box7225_7_gram44_run64_eq (box7225_7_gram44_run96_eq)))

def box7225_7_gram44 : Tree 12 := .close 114 0xb154b5a3b4a354a3b453b172536254a1ba71b571b251725175216521432142a0b27051607230213043103210a285a865b365a3658265b165a165a065b5a375a3a1838163a063a653a253b172536250626032ba71a26172514251405140316521b5704370b270326051607230613021303210a6b7ba86b086a865b365b165a16575a37563a6535362506260326521b87032605160873071306130213076103210a6b7b0867063ba535062603221303210b586b36540316521b380b87021303210b187b586b086b8704370217032605160873061307610a68580637063b062605265215120
private theorem box7225_7_gram44_checked : box7225_7_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box7225_7_gram44_run (by decide +kernel)

def box7225_7_gram32 : Tree 12 := .split 2 0xa073a853 0 5 (136855838262443) box7225_7_gram33 box7225_7_gram44
private theorem box7225_7_gram32_checked : box7225_7_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram32_run box7225_7_gram32_left_eq box7225_7_gram32_right_eq box7225_7_gram33_checked box7225_7_gram44_checked

def box7225_7_gram30 : Tree 12 := .split 0 0x0 3 10 (-65511805894864) box7225_7_gram31 box7225_7_gram32
private theorem box7225_7_gram30_checked : box7225_7_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram30_run box7225_7_gram30_left_eq box7225_7_gram30_right_eq box7225_7_gram31_checked box7225_7_gram32_checked

def box7225_7_gram12 : Tree 12 := .split 1 0x5120 3 5 (-67545793703079) box7225_7_gram13 box7225_7_gram30
private theorem box7225_7_gram12_checked : box7225_7_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram12_run box7225_7_gram12_left_eq box7225_7_gram12_right_eq box7225_7_gram13_checked box7225_7_gram30_checked

def box7225_7_gram4 : Tree 12 := .split 0 0x0 0 5 (98286092665889) box7225_7_gram5 box7225_7_gram12
private theorem box7225_7_gram4_checked : box7225_7_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram4_run box7225_7_gram4_left_eq box7225_7_gram4_right_eq box7225_7_gram5_checked box7225_7_gram12_checked

def box7225_7_gram2 : Tree 12 := .split 16 0x7261a32121303210326121303210326121303210326121303210326121303210 3 10 (-109877010316947) box7225_7_gram3 box7225_7_gram4
private theorem box7225_7_gram2_checked : box7225_7_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_7_gram2_run box7225_7_gram2_left_eq box7225_7_gram2_right_eq box7225_7_gram3_checked box7225_7_gram4_checked

def box7225_7_gram0 : Tree 12 := .split 9 0xb28682657263516365825062326140312130 3 5 (-113944985933378) box7225_7_gram1 box7225_7_gram2
private theorem box7225_7_gram0_checked : box7225_7_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_7_start = true :=
  Tree.checkToFrom_split_eq box7225_7_gram0_run box7225_7_gram0_left_eq box7225_7_gram0_right_eq box7225_7_gram1_checked box7225_7_gram2_checked

def box7225_7 : CoherenceTree 12 := .box box7225_7_gram0

theorem box7225_7_checked : box7225_7.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box7225_7_gram0)
    box7225_7_start_eq box7225_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
