module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box29527_4_start : Option (Grid 12) := box29527_4_startRows.map Grid.ofRows
private theorem box29527_4_start_eq : (some (angleStart row29527Pattern row29527Cuts (206373934487043, 206743370393976))) = box29527_4_start := by decide +kernel

private def box29527_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_4_start.bind (run row29527Orientation.signs 8 0xb071b4979473b092b791327073407310))).map Grid.toRows)
private def box29527_4_gram0_run0 : Option (Grid 12) := box29527_4_gram0_run0Rows.map Grid.ofRows
private theorem box29527_4_gram0_run0_eq : (box29527_4_start.bind (run row29527Orientation.signs 8 0xb071b4979473b092b791327073407310)) = box29527_4_gram0_run0 := by decide +kernel

private theorem box29527_4_gram0_run : box29527_4_start.bind (run row29527Orientation.signs 8 0xb071b4979473b092b791327073407310) = box29527_4_gram0_run0 :=
  box29527_4_gram0_run0_eq

private def box29527_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_4_gram0_run0 0 0 2 4 (-104410886267335) false).map Grid.toRows)
private def box29527_4_gram0_left : Option (Grid 12) := box29527_4_gram0_leftRows.map Grid.ofRows
private theorem box29527_4_gram0_left_eq : splitChild? row29527Orientation.signs box29527_4_gram0_run0 0 0 2 4 (-104410886267335) false = box29527_4_gram0_left := by decide +kernel

private def box29527_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_4_gram0_run0 0 0 2 4 (-104410886267335) true).map Grid.toRows)
private def box29527_4_gram0_right : Option (Grid 12) := box29527_4_gram0_rightRows.map Grid.ofRows
private theorem box29527_4_gram0_right_eq : splitChild? row29527Orientation.signs box29527_4_gram0_run0 0 0 2 4 (-104410886267335) true = box29527_4_gram0_right := by decide +kernel

private theorem box29527_4_gram1_run : box29527_4_gram0_left.bind (run row29527Orientation.signs 0 0x0) = box29527_4_gram0_left :=
  run_from_zero row29527Orientation.signs 0 box29527_4_gram0_left

private def box29527_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_4_gram0_left 0 0 2 4 (-142790167469906) false).map Grid.toRows)
private def box29527_4_gram1_left : Option (Grid 12) := box29527_4_gram1_leftRows.map Grid.ofRows
private theorem box29527_4_gram1_left_eq : splitChild? row29527Orientation.signs box29527_4_gram0_left 0 0 2 4 (-142790167469906) false = box29527_4_gram1_left := by decide +kernel

private def box29527_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_4_gram0_left 0 0 2 4 (-142790167469906) true).map Grid.toRows)
private def box29527_4_gram1_right : Option (Grid 12) := box29527_4_gram1_rightRows.map Grid.ofRows
private theorem box29527_4_gram1_right_eq : splitChild? row29527Orientation.signs box29527_4_gram0_left 0 0 2 4 (-142790167469906) true = box29527_4_gram1_right := by decide +kernel

private def box29527_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_4_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_4_gram2_run0 : Option (Grid 12) := box29527_4_gram2_run0Rows.map Grid.ofRows
private theorem box29527_4_gram2_run0_eq : (box29527_4_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_4_gram2_run0 := by decide +kernel

private theorem box29527_4_gram2_run : box29527_4_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_4_gram2_run0 :=
  box29527_4_gram2_run0_eq

def box29527_4_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_4_gram2_checked : box29527_4_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_4_gram2_run (by decide +kernel)

private def box29527_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_4_gram1_right.bind (run row29527Orientation.signs 6 0xa0828140b298806484a66472))).map Grid.toRows)
private def box29527_4_gram3_run0 : Option (Grid 12) := box29527_4_gram3_run0Rows.map Grid.ofRows
private theorem box29527_4_gram3_run0_eq : (box29527_4_gram1_right.bind (run row29527Orientation.signs 6 0xa0828140b298806484a66472)) = box29527_4_gram3_run0 := by decide +kernel

private theorem box29527_4_gram3_run : box29527_4_gram1_right.bind (run row29527Orientation.signs 6 0xa0828140b298806484a66472) = box29527_4_gram3_run0 :=
  box29527_4_gram3_run0_eq

private def box29527_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_4_gram3_run0 0 0 2 4 (-123600526868621) false).map Grid.toRows)
private def box29527_4_gram3_left : Option (Grid 12) := box29527_4_gram3_leftRows.map Grid.ofRows
private theorem box29527_4_gram3_left_eq : splitChild? row29527Orientation.signs box29527_4_gram3_run0 0 0 2 4 (-123600526868621) false = box29527_4_gram3_left := by decide +kernel

private def box29527_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_4_gram3_run0 0 0 2 4 (-123600526868621) true).map Grid.toRows)
private def box29527_4_gram3_right : Option (Grid 12) := box29527_4_gram3_rightRows.map Grid.ofRows
private theorem box29527_4_gram3_right_eq : splitChild? row29527Orientation.signs box29527_4_gram3_run0 0 0 2 4 (-123600526868621) true = box29527_4_gram3_right := by decide +kernel

private def box29527_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_4_gram3_left.bind (run row29527Orientation.signs 14 0xb482b472b2818170714081b784a681b48064b48264728742b2912140))).map Grid.toRows)
private def box29527_4_gram4_run0 : Option (Grid 12) := box29527_4_gram4_run0Rows.map Grid.ofRows
private theorem box29527_4_gram4_run0_eq : (box29527_4_gram3_left.bind (run row29527Orientation.signs 14 0xb482b472b2818170714081b784a681b48064b48264728742b2912140)) = box29527_4_gram4_run0 := by decide +kernel

private theorem box29527_4_gram4_run : box29527_4_gram3_left.bind (run row29527Orientation.signs 14 0xb482b472b2818170714081b784a681b48064b48264728742b2912140) = box29527_4_gram4_run0 :=
  box29527_4_gram4_run0_eq

def box29527_4_gram4 : Tree 12 := .close 14 0xb482b472b2818170714081b784a681b48064b48264728742b2912140
private theorem box29527_4_gram4_checked : box29527_4_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box29527_4_gram4_run (by decide +kernel)

private def box29527_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_4_gram3_right.bind (run row29527Orientation.signs 26 0x73b9b7a8b3a5a784a3648742634287b1ba708170a74073406340814071408420632084a6a086a064806464728742864270426042))).map Grid.toRows)
private def box29527_4_gram5_run0 : Option (Grid 12) := box29527_4_gram5_run0Rows.map Grid.ofRows
private theorem box29527_4_gram5_run0_eq : (box29527_4_gram3_right.bind (run row29527Orientation.signs 26 0x73b9b7a8b3a5a784a3648742634287b1ba708170a74073406340814071408420632084a6a086a064806464728742864270426042)) = box29527_4_gram5_run0 := by decide +kernel

private theorem box29527_4_gram5_run : box29527_4_gram3_right.bind (run row29527Orientation.signs 26 0x73b9b7a8b3a5a784a3648742634287b1ba708170a74073406340814071408420632084a6a086a064806464728742864270426042) = box29527_4_gram5_run0 :=
  box29527_4_gram5_run0_eq

def box29527_4_gram5 : Tree 12 := .close 26 0x73b9b7a8b3a5a784a3648742634287b1ba708170a74073406340814071408420632084a6a086a064806464728742864270426042
private theorem box29527_4_gram5_checked : box29527_4_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box29527_4_gram5_run (by decide +kernel)

def box29527_4_gram3 : Tree 12 := .split 6 0xa0828140b298806484a66472 2 4 (-123600526868621) box29527_4_gram4 box29527_4_gram5
private theorem box29527_4_gram3_checked : box29527_4_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box29527_4_gram3_run box29527_4_gram3_left_eq box29527_4_gram3_right_eq box29527_4_gram4_checked box29527_4_gram5_checked

def box29527_4_gram1 : Tree 12 := .split 0 0x0 2 4 (-142790167469906) box29527_4_gram2 box29527_4_gram3
private theorem box29527_4_gram1_checked : box29527_4_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_4_gram1_run box29527_4_gram1_left_eq box29527_4_gram1_right_eq box29527_4_gram2_checked box29527_4_gram3_checked

private theorem box29527_4_gram6_run : box29527_4_gram0_right.bind (run row29527Orientation.signs 0 0x0) = box29527_4_gram0_right :=
  run_from_zero row29527Orientation.signs 0 box29527_4_gram0_right

private def box29527_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_4_gram0_right 0 0 2 4 (-64973550815674) false).map Grid.toRows)
private def box29527_4_gram6_left : Option (Grid 12) := box29527_4_gram6_leftRows.map Grid.ofRows
private theorem box29527_4_gram6_left_eq : splitChild? row29527Orientation.signs box29527_4_gram0_right 0 0 2 4 (-64973550815674) false = box29527_4_gram6_left := by decide +kernel

private def box29527_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_4_gram0_right 0 0 2 4 (-64973550815674) true).map Grid.toRows)
private def box29527_4_gram6_right : Option (Grid 12) := box29527_4_gram6_rightRows.map Grid.ofRows
private theorem box29527_4_gram6_right_eq : splitChild? row29527Orientation.signs box29527_4_gram0_right 0 0 2 4 (-64973550815674) true = box29527_4_gram6_right := by decide +kernel

private def box29527_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_4_gram6_left.bind (run row29527Orientation.signs 8 0x824084a6864284208064604284a66472))).map Grid.toRows)
private def box29527_4_gram7_run0 : Option (Grid 12) := box29527_4_gram7_run0Rows.map Grid.ofRows
private theorem box29527_4_gram7_run0_eq : (box29527_4_gram6_left.bind (run row29527Orientation.signs 8 0x824084a6864284208064604284a66472)) = box29527_4_gram7_run0 := by decide +kernel

private theorem box29527_4_gram7_run : box29527_4_gram6_left.bind (run row29527Orientation.signs 8 0x824084a6864284208064604284a66472) = box29527_4_gram7_run0 :=
  box29527_4_gram7_run0_eq

def box29527_4_gram7 : Tree 12 := .close 8 0x824084a6864284208064604284a66472
private theorem box29527_4_gram7_checked : box29527_4_gram7.checkToFrom row29527Orientation.signs (fun _ => false) box29527_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box29527_4_gram7_run (by decide +kernel)

private def box29527_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_4_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240))).map Grid.toRows)
private def box29527_4_gram8_run0 : Option (Grid 12) := box29527_4_gram8_run0Rows.map Grid.ofRows
private theorem box29527_4_gram8_run0_eq : (box29527_4_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240)) = box29527_4_gram8_run0 := by decide +kernel

private theorem box29527_4_gram8_run : box29527_4_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240) = box29527_4_gram8_run0 :=
  box29527_4_gram8_run0_eq

def box29527_4_gram8 : Tree 12 := .close 3 0x947294323240
private theorem box29527_4_gram8_checked : box29527_4_gram8.checkToFrom row29527Orientation.signs (fun _ => false) box29527_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box29527_4_gram8_run (by decide +kernel)

def box29527_4_gram6 : Tree 12 := .split 0 0x0 2 4 (-64973550815674) box29527_4_gram7 box29527_4_gram8
private theorem box29527_4_gram6_checked : box29527_4_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_4_gram6_run box29527_4_gram6_left_eq box29527_4_gram6_right_eq box29527_4_gram7_checked box29527_4_gram8_checked

def box29527_4_gram0 : Tree 12 := .split 8 0xb071b4979473b092b791327073407310 2 4 (-104410886267335) box29527_4_gram1 box29527_4_gram6
private theorem box29527_4_gram0_checked : box29527_4_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_4_start = true :=
  Tree.checkToFrom_split_eq box29527_4_gram0_run box29527_4_gram0_left_eq box29527_4_gram0_right_eq box29527_4_gram1_checked box29527_4_gram6_checked

def box29527_4 : CoherenceTree 12 := .box box29527_4_gram0

theorem box29527_4_checked : box29527_4.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box29527_4_gram0)
    box29527_4_start_eq box29527_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
