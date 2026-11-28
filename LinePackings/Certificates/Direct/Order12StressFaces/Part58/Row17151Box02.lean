module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17151 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17151_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17151Pattern row17151Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box17151_2_start : Option (Grid 12) := box17151_2_startRows.map Grid.ofRows
private theorem box17151_2_start_eq : (some (angleStart row17151Pattern row17151Cuts (205635062673177, 206004498580110))) = box17151_2_start := by decide +kernel

private def box17151_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_start.bind (run row17151Orientation.signs 21 0x4286321074a676a484b25142214074a6b786428676a484b284624021214082b674a6b2864286b1867642))).map Grid.toRows)
private def box17151_2_gram0_run0 : Option (Grid 12) := box17151_2_gram0_run0Rows.map Grid.ofRows
private theorem box17151_2_gram0_run0_eq : (box17151_2_start.bind (run row17151Orientation.signs 21 0x4286321074a676a484b25142214074a6b786428676a484b284624021214082b674a6b2864286b1867642)) = box17151_2_gram0_run0 := by decide +kernel

private theorem box17151_2_gram0_run : box17151_2_start.bind (run row17151Orientation.signs 21 0x4286321074a676a484b25142214074a6b786428676a484b284624021214082b674a6b2864286b1867642) = box17151_2_gram0_run0 :=
  box17151_2_gram0_run0_eq

private def box17151_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_2_gram0_run0 0 0 2 9 (-113899416333021) false).map Grid.toRows)
private def box17151_2_gram0_left : Option (Grid 12) := box17151_2_gram0_leftRows.map Grid.ofRows
private theorem box17151_2_gram0_left_eq : splitChild? row17151Orientation.signs box17151_2_gram0_run0 0 0 2 9 (-113899416333021) false = box17151_2_gram0_left := by decide +kernel

private def box17151_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_2_gram0_run0 0 0 2 9 (-113899416333021) true).map Grid.toRows)
private def box17151_2_gram0_right : Option (Grid 12) := box17151_2_gram0_rightRows.map Grid.ofRows
private theorem box17151_2_gram0_right_eq : splitChild? row17151Orientation.signs box17151_2_gram0_run0 0 0 2 9 (-113899416333021) true = box17151_2_gram0_right := by decide +kernel

private def box17151_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_gram0_left.bind (run row17151Orientation.signs 32 0x74a9b295735454b394539460431074a9945340724031431074a9945340724031431074a940319460431040724031431074a940319460431040724031431054b27092407274a994b674a676a492837092b9823290))).map Grid.toRows)
private def box17151_2_gram1_run0 : Option (Grid 12) := box17151_2_gram1_run0Rows.map Grid.ofRows
private theorem box17151_2_gram1_run0_eq : (box17151_2_gram0_left.bind (run row17151Orientation.signs 32 0x74a9b295735454b394539460431074a9945340724031431074a9945340724031431074a940319460431040724031431074a940319460431040724031431054b27092407274a994b674a676a492837092b9823290)) = box17151_2_gram1_run0 := by decide +kernel

private def box17151_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_gram1_run0.bind (run row17151Orientation.signs 10 0x74a9b295735454b394539460431074a994534072))).map Grid.toRows)
private def box17151_2_gram1_run32 : Option (Grid 12) := box17151_2_gram1_run32Rows.map Grid.ofRows
private theorem box17151_2_gram1_run32_eq : (box17151_2_gram1_run0.bind (run row17151Orientation.signs 10 0x74a9b295735454b394539460431074a994534072)) = box17151_2_gram1_run32 := by decide +kernel

private theorem box17151_2_gram1_run : box17151_2_gram0_left.bind (run row17151Orientation.signs 42 0x74a9b295735454b394539460431074a9945340724031431074a9945340724031431074a940319460431040724031431074a940319460431040724031431054b27092407274a994b674a676a492837092b9823290) = box17151_2_gram1_run32 :=
  run_from_eq row17151Orientation.signs 32 10 0x74a9b295735454b394539460431074a9945340724031431074a9945340724031431074a940319460431040724031431074a940319460431040724031431054b27092407274a994b674a676a492837092b9823290 box17151_2_gram1_run0_eq (box17151_2_gram1_run32_eq)

private def box17151_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_2_gram1_run32 0 0 2 3 (77307976456515) false).map Grid.toRows)
private def box17151_2_gram1_left : Option (Grid 12) := box17151_2_gram1_leftRows.map Grid.ofRows
private theorem box17151_2_gram1_left_eq : splitChild? row17151Orientation.signs box17151_2_gram1_run32 0 0 2 3 (77307976456515) false = box17151_2_gram1_left := by decide +kernel

private def box17151_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_2_gram1_run32 0 0 2 3 (77307976456515) true).map Grid.toRows)
private def box17151_2_gram1_right : Option (Grid 12) := box17151_2_gram1_rightRows.map Grid.ofRows
private theorem box17151_2_gram1_right_eq : splitChild? row17151Orientation.signs box17151_2_gram1_run32 0 0 2 3 (77307976456515) true = box17151_2_gram1_right := by decide +kernel

private def box17151_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_gram1_left.bind (run row17151Orientation.signs 4 0x304143b240727032))).map Grid.toRows)
private def box17151_2_gram2_run0 : Option (Grid 12) := box17151_2_gram2_run0Rows.map Grid.ofRows
private theorem box17151_2_gram2_run0_eq : (box17151_2_gram1_left.bind (run row17151Orientation.signs 4 0x304143b240727032)) = box17151_2_gram2_run0 := by decide +kernel

private theorem box17151_2_gram2_run : box17151_2_gram1_left.bind (run row17151Orientation.signs 4 0x304143b240727032) = box17151_2_gram2_run0 :=
  box17151_2_gram2_run0_eq

def box17151_2_gram2 : Tree 12 := .close 4 0x304143b240727032
private theorem box17151_2_gram2_checked : box17151_2_gram2.checkToFrom row17151Orientation.signs (fun _ => false) box17151_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box17151_2_gram2_run (by decide +kernel)

private def box17151_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_gram1_right.bind (run row17151Orientation.signs 8 0x428774a676a482647453842143212130))).map Grid.toRows)
private def box17151_2_gram3_run0 : Option (Grid 12) := box17151_2_gram3_run0Rows.map Grid.ofRows
private theorem box17151_2_gram3_run0_eq : (box17151_2_gram1_right.bind (run row17151Orientation.signs 8 0x428774a676a482647453842143212130)) = box17151_2_gram3_run0 := by decide +kernel

private theorem box17151_2_gram3_run : box17151_2_gram1_right.bind (run row17151Orientation.signs 8 0x428774a676a482647453842143212130) = box17151_2_gram3_run0 :=
  box17151_2_gram3_run0_eq

def box17151_2_gram3 : Tree 12 := .close 8 0x428774a676a482647453842143212130
private theorem box17151_2_gram3_checked : box17151_2_gram3.checkToFrom row17151Orientation.signs (fun _ => false) box17151_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17151_2_gram3_run (by decide +kernel)

def box17151_2_gram1 : Tree 12 := .split 42 0x74a9b295735454b394539460431074a9945340724031431074a9945340724031431074a940319460431040724031431074a940319460431040724031431054b27092407274a994b674a676a492837092b9823290 2 3 (77307976456515) box17151_2_gram2 box17151_2_gram3
private theorem box17151_2_gram1_checked : box17151_2_gram1.checkToFrom row17151Orientation.signs (fun _ => false) box17151_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17151_2_gram1_run box17151_2_gram1_left_eq box17151_2_gram1_right_eq box17151_2_gram2_checked box17151_2_gram3_checked

private def box17151_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_gram0_right.bind (run row17151Orientation.signs 1 0x6592))).map Grid.toRows)
private def box17151_2_gram4_run0 : Option (Grid 12) := box17151_2_gram4_run0Rows.map Grid.ofRows
private theorem box17151_2_gram4_run0_eq : (box17151_2_gram0_right.bind (run row17151Orientation.signs 1 0x6592)) = box17151_2_gram4_run0 := by decide +kernel

private theorem box17151_2_gram4_run : box17151_2_gram0_right.bind (run row17151Orientation.signs 1 0x6592) = box17151_2_gram4_run0 :=
  box17151_2_gram4_run0_eq

private def box17151_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_2_gram4_run0 0 0 2 3 (82162714480767) false).map Grid.toRows)
private def box17151_2_gram4_left : Option (Grid 12) := box17151_2_gram4_leftRows.map Grid.ofRows
private theorem box17151_2_gram4_left_eq : splitChild? row17151Orientation.signs box17151_2_gram4_run0 0 0 2 3 (82162714480767) false = box17151_2_gram4_left := by decide +kernel

private def box17151_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_2_gram4_run0 0 0 2 3 (82162714480767) true).map Grid.toRows)
private def box17151_2_gram4_right : Option (Grid 12) := box17151_2_gram4_rightRows.map Grid.ofRows
private theorem box17151_2_gram4_right_eq : splitChild? row17151Orientation.signs box17151_2_gram4_run0 0 0 2 3 (82162714480767) true = box17151_2_gram4_right := by decide +kernel

private def box17151_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_gram4_left.bind (run row17151Orientation.signs 3 0x94624310b253))).map Grid.toRows)
private def box17151_2_gram5_run0 : Option (Grid 12) := box17151_2_gram5_run0Rows.map Grid.ofRows
private theorem box17151_2_gram5_run0_eq : (box17151_2_gram4_left.bind (run row17151Orientation.signs 3 0x94624310b253)) = box17151_2_gram5_run0 := by decide +kernel

private theorem box17151_2_gram5_run : box17151_2_gram4_left.bind (run row17151Orientation.signs 3 0x94624310b253) = box17151_2_gram5_run0 :=
  box17151_2_gram5_run0_eq

private def box17151_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_2_gram5_run0 0 0 2 3 (50573134359226) false).map Grid.toRows)
private def box17151_2_gram5_left : Option (Grid 12) := box17151_2_gram5_leftRows.map Grid.ofRows
private theorem box17151_2_gram5_left_eq : splitChild? row17151Orientation.signs box17151_2_gram5_run0 0 0 2 3 (50573134359226) false = box17151_2_gram5_left := by decide +kernel

private def box17151_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_2_gram5_run0 0 0 2 3 (50573134359226) true).map Grid.toRows)
private def box17151_2_gram5_right : Option (Grid 12) := box17151_2_gram5_rightRows.map Grid.ofRows
private theorem box17151_2_gram5_right_eq : splitChild? row17151Orientation.signs box17151_2_gram5_run0 0 0 2 3 (50573134359226) true = box17151_2_gram5_right := by decide +kernel

private def box17151_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_gram5_left.bind (run row17151Orientation.signs 10 0x43b2b39243929452b942b9329432543243212130))).map Grid.toRows)
private def box17151_2_gram6_run0 : Option (Grid 12) := box17151_2_gram6_run0Rows.map Grid.ofRows
private theorem box17151_2_gram6_run0_eq : (box17151_2_gram5_left.bind (run row17151Orientation.signs 10 0x43b2b39243929452b942b9329432543243212130)) = box17151_2_gram6_run0 := by decide +kernel

private theorem box17151_2_gram6_run : box17151_2_gram5_left.bind (run row17151Orientation.signs 10 0x43b2b39243929452b942b9329432543243212130) = box17151_2_gram6_run0 :=
  box17151_2_gram6_run0_eq

def box17151_2_gram6 : Tree 12 := .close 10 0x43b2b39243929452b942b9329432543243212130
private theorem box17151_2_gram6_checked : box17151_2_gram6.checkToFrom row17151Orientation.signs (fun _ => false) box17151_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box17151_2_gram6_run (by decide +kernel)

private def box17151_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_gram5_right.bind (run row17151Orientation.signs 6 0x824384628241842143212130))).map Grid.toRows)
private def box17151_2_gram7_run0 : Option (Grid 12) := box17151_2_gram7_run0Rows.map Grid.ofRows
private theorem box17151_2_gram7_run0_eq : (box17151_2_gram5_right.bind (run row17151Orientation.signs 6 0x824384628241842143212130)) = box17151_2_gram7_run0 := by decide +kernel

private theorem box17151_2_gram7_run : box17151_2_gram5_right.bind (run row17151Orientation.signs 6 0x824384628241842143212130) = box17151_2_gram7_run0 :=
  box17151_2_gram7_run0_eq

def box17151_2_gram7 : Tree 12 := .close 6 0x824384628241842143212130
private theorem box17151_2_gram7_checked : box17151_2_gram7.checkToFrom row17151Orientation.signs (fun _ => false) box17151_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box17151_2_gram7_run (by decide +kernel)

def box17151_2_gram5 : Tree 12 := .split 3 0x94624310b253 2 3 (50573134359226) box17151_2_gram6 box17151_2_gram7
private theorem box17151_2_gram5_checked : box17151_2_gram5.checkToFrom row17151Orientation.signs (fun _ => false) box17151_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box17151_2_gram5_run box17151_2_gram5_left_eq box17151_2_gram5_right_eq box17151_2_gram6_checked box17151_2_gram7_checked

private def box17151_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_2_gram4_right.bind (run row17151Orientation.signs 19 0xa2712130321071a9719871a571b4b7845193918391a2a562b1428142a2818241a82184212130))).map Grid.toRows)
private def box17151_2_gram8_run0 : Option (Grid 12) := box17151_2_gram8_run0Rows.map Grid.ofRows
private theorem box17151_2_gram8_run0_eq : (box17151_2_gram4_right.bind (run row17151Orientation.signs 19 0xa2712130321071a9719871a571b4b7845193918391a2a562b1428142a2818241a82184212130)) = box17151_2_gram8_run0 := by decide +kernel

private theorem box17151_2_gram8_run : box17151_2_gram4_right.bind (run row17151Orientation.signs 19 0xa2712130321071a9719871a571b4b7845193918391a2a562b1428142a2818241a82184212130) = box17151_2_gram8_run0 :=
  box17151_2_gram8_run0_eq

def box17151_2_gram8 : Tree 12 := .close 19 0xa2712130321071a9719871a571b4b7845193918391a2a562b1428142a2818241a82184212130
private theorem box17151_2_gram8_checked : box17151_2_gram8.checkToFrom row17151Orientation.signs (fun _ => false) box17151_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box17151_2_gram8_run (by decide +kernel)

def box17151_2_gram4 : Tree 12 := .split 1 0x6592 2 3 (82162714480767) box17151_2_gram5 box17151_2_gram8
private theorem box17151_2_gram4_checked : box17151_2_gram4.checkToFrom row17151Orientation.signs (fun _ => false) box17151_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17151_2_gram4_run box17151_2_gram4_left_eq box17151_2_gram4_right_eq box17151_2_gram5_checked box17151_2_gram8_checked

def box17151_2_gram0 : Tree 12 := .split 21 0x4286321074a676a484b25142214074a6b786428676a484b284624021214082b674a6b2864286b1867642 2 9 (-113899416333021) box17151_2_gram1 box17151_2_gram4
private theorem box17151_2_gram0_checked : box17151_2_gram0.checkToFrom row17151Orientation.signs (fun _ => false) box17151_2_start = true :=
  Tree.checkToFrom_split_eq box17151_2_gram0_run box17151_2_gram0_left_eq box17151_2_gram0_right_eq box17151_2_gram1_checked box17151_2_gram4_checked

def box17151_2 : CoherenceTree 12 := .box box17151_2_gram0

theorem box17151_2_checked : box17151_2.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17151Pattern) (s := row17151Orientation.signs) (cuts := row17151Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box17151_2_gram0)
    box17151_2_start_eq box17151_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
