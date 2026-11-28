module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30233_2_start : Option (Grid 12) := box30233_2_startRows.map Grid.ofRows
private theorem box30233_2_start_eq : (some (angleStart row30233Pattern row30233Cuts (204526754952379, 204896190859312))) = box30233_2_start := by decide +kernel

private def box30233_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_2_start.bind (run row30233Orientation.signs 8 0x32a7a36232a7a36232a7a38660723270))).map Grid.toRows)
private def box30233_2_gram0_run0 : Option (Grid 12) := box30233_2_gram0_run0Rows.map Grid.ofRows
private theorem box30233_2_gram0_run0_eq : (box30233_2_start.bind (run row30233Orientation.signs 8 0x32a7a36232a7a36232a7a38660723270)) = box30233_2_gram0_run0 := by decide +kernel

private theorem box30233_2_gram0_run : box30233_2_start.bind (run row30233Orientation.signs 8 0x32a7a36232a7a36232a7a38660723270) = box30233_2_gram0_run0 :=
  box30233_2_gram0_run0_eq

private def box30233_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_2_gram0_run0 0 0 0 6 (125560671960009) false).map Grid.toRows)
private def box30233_2_gram0_left : Option (Grid 12) := box30233_2_gram0_leftRows.map Grid.ofRows
private theorem box30233_2_gram0_left_eq : splitChild? row30233Orientation.signs box30233_2_gram0_run0 0 0 0 6 (125560671960009) false = box30233_2_gram0_left := by decide +kernel

private def box30233_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_2_gram0_run0 0 0 0 6 (125560671960009) true).map Grid.toRows)
private def box30233_2_gram0_right : Option (Grid 12) := box30233_2_gram0_rightRows.map Grid.ofRows
private theorem box30233_2_gram0_right_eq : splitChild? row30233Orientation.signs box30233_2_gram0_run0 0 0 0 6 (125560671960009) true = box30233_2_gram0_right := by decide +kernel

private def box30233_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_2_gram0_left.bind (run row30233Orientation.signs 32 0xb18331808130b31031b8b3a8a38787a6b08387a286a2ba82a68231808270813087a2807281b08270b08387a28230b39882a680a6a086823080a6a072a062a083a0638063))).map Grid.toRows)
private def box30233_2_gram1_run0 : Option (Grid 12) := box30233_2_gram1_run0Rows.map Grid.ofRows
private theorem box30233_2_gram1_run0_eq : (box30233_2_gram0_left.bind (run row30233Orientation.signs 32 0xb18331808130b31031b8b3a8a38787a6b08387a286a2ba82a68231808270813087a2807281b08270b08387a28230b39882a680a6a086823080a6a072a062a083a0638063)) = box30233_2_gram1_run0 := by decide +kernel

private def box30233_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_2_gram1_run0.bind (run row30233Orientation.signs 2 0xb1833180))).map Grid.toRows)
private def box30233_2_gram1_run32 : Option (Grid 12) := box30233_2_gram1_run32Rows.map Grid.ofRows
private theorem box30233_2_gram1_run32_eq : (box30233_2_gram1_run0.bind (run row30233Orientation.signs 2 0xb1833180)) = box30233_2_gram1_run32 := by decide +kernel

private theorem box30233_2_gram1_run : box30233_2_gram0_left.bind (run row30233Orientation.signs 34 0xb18331808130b31031b8b3a8a38787a6b08387a286a2ba82a68231808270813087a2807281b08270b08387a28230b39882a680a6a086823080a6a072a062a083a0638063) = box30233_2_gram1_run32 :=
  run_from_eq row30233Orientation.signs 32 2 0xb18331808130b31031b8b3a8a38787a6b08387a286a2ba82a68231808270813087a2807281b08270b08387a28230b39882a680a6a086823080a6a072a062a083a0638063 box30233_2_gram1_run0_eq (box30233_2_gram1_run32_eq)

def box30233_2_gram1 : Tree 12 := .close 34 0xb18331808130b31031b8b3a8a38787a6b08387a286a2ba82a68231808270813087a2807281b08270b08387a28230b39882a680a6a086823080a6a072a062a083a0638063
private theorem box30233_2_gram1_checked : box30233_2_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box30233_2_gram1_run (by decide +kernel)

private def box30233_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_2_gram0_right.bind (run row30233Orientation.signs 1 0x5062))).map Grid.toRows)
private def box30233_2_gram2_run0 : Option (Grid 12) := box30233_2_gram2_run0Rows.map Grid.ofRows
private theorem box30233_2_gram2_run0_eq : (box30233_2_gram0_right.bind (run row30233Orientation.signs 1 0x5062)) = box30233_2_gram2_run0 := by decide +kernel

private theorem box30233_2_gram2_run : box30233_2_gram0_right.bind (run row30233Orientation.signs 1 0x5062) = box30233_2_gram2_run0 :=
  box30233_2_gram2_run0_eq

private def box30233_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_2_gram2_run0 0 0 1 3 (77448641622966) false).map Grid.toRows)
private def box30233_2_gram2_left : Option (Grid 12) := box30233_2_gram2_leftRows.map Grid.ofRows
private theorem box30233_2_gram2_left_eq : splitChild? row30233Orientation.signs box30233_2_gram2_run0 0 0 1 3 (77448641622966) false = box30233_2_gram2_left := by decide +kernel

private def box30233_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_2_gram2_run0 0 0 1 3 (77448641622966) true).map Grid.toRows)
private def box30233_2_gram2_right : Option (Grid 12) := box30233_2_gram2_rightRows.map Grid.ofRows
private theorem box30233_2_gram2_right_eq : splitChild? row30233Orientation.signs box30233_2_gram2_run0 0 0 1 3 (77448641622966) true = box30233_2_gram2_right := by decide +kernel

private theorem box30233_2_gram3_run : box30233_2_gram2_left.bind (run row30233Orientation.signs 0 0x0) = box30233_2_gram2_left :=
  run_from_zero row30233Orientation.signs 0 box30233_2_gram2_left

private def box30233_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_2_gram2_left 0 0 0 6 (165228431409660) false).map Grid.toRows)
private def box30233_2_gram3_left : Option (Grid 12) := box30233_2_gram3_leftRows.map Grid.ofRows
private theorem box30233_2_gram3_left_eq : splitChild? row30233Orientation.signs box30233_2_gram2_left 0 0 0 6 (165228431409660) false = box30233_2_gram3_left := by decide +kernel

private def box30233_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_2_gram2_left 0 0 0 6 (165228431409660) true).map Grid.toRows)
private def box30233_2_gram3_right : Option (Grid 12) := box30233_2_gram3_rightRows.map Grid.ofRows
private theorem box30233_2_gram3_right_eq : splitChild? row30233Orientation.signs box30233_2_gram2_left 0 0 0 6 (165228431409660) true = box30233_2_gram3_right := by decide +kernel

private def box30233_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_2_gram3_left.bind (run row30233Orientation.signs 12 0xa083807387a2a062823080a6a07687a3a0737063a3723260))).map Grid.toRows)
private def box30233_2_gram4_run0 : Option (Grid 12) := box30233_2_gram4_run0Rows.map Grid.ofRows
private theorem box30233_2_gram4_run0_eq : (box30233_2_gram3_left.bind (run row30233Orientation.signs 12 0xa083807387a2a062823080a6a07687a3a0737063a3723260)) = box30233_2_gram4_run0 := by decide +kernel

private theorem box30233_2_gram4_run : box30233_2_gram3_left.bind (run row30233Orientation.signs 12 0xa083807387a2a062823080a6a07687a3a0737063a3723260) = box30233_2_gram4_run0 :=
  box30233_2_gram4_run0_eq

def box30233_2_gram4 : Tree 12 := .close 12 0xa083807387a2a062823080a6a07687a3a0737063a3723260
private theorem box30233_2_gram4_checked : box30233_2_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box30233_2_gram4_run (by decide +kernel)

private def box30233_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_2_gram3_right.bind (run row30233Orientation.signs 3 0x306260323260))).map Grid.toRows)
private def box30233_2_gram5_run0 : Option (Grid 12) := box30233_2_gram5_run0Rows.map Grid.ofRows
private theorem box30233_2_gram5_run0_eq : (box30233_2_gram3_right.bind (run row30233Orientation.signs 3 0x306260323260)) = box30233_2_gram5_run0 := by decide +kernel

private theorem box30233_2_gram5_run : box30233_2_gram3_right.bind (run row30233Orientation.signs 3 0x306260323260) = box30233_2_gram5_run0 :=
  box30233_2_gram5_run0_eq

def box30233_2_gram5 : Tree 12 := .close 3 0x306260323260
private theorem box30233_2_gram5_checked : box30233_2_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box30233_2_gram5_run (by decide +kernel)

def box30233_2_gram3 : Tree 12 := .split 0 0x0 0 6 (165228431409660) box30233_2_gram4 box30233_2_gram5
private theorem box30233_2_gram3_checked : box30233_2_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box30233_2_gram3_run box30233_2_gram3_left_eq box30233_2_gram3_right_eq box30233_2_gram4_checked box30233_2_gram5_checked

private def box30233_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_2_gram2_right.bind (run row30233Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box30233_2_gram6_run0 : Option (Grid 12) := box30233_2_gram6_run0Rows.map Grid.ofRows
private theorem box30233_2_gram6_run0_eq : (box30233_2_gram2_right.bind (run row30233Orientation.signs 2 0x50212130)) = box30233_2_gram6_run0 := by decide +kernel

private theorem box30233_2_gram6_run : box30233_2_gram2_right.bind (run row30233Orientation.signs 2 0x50212130) = box30233_2_gram6_run0 :=
  box30233_2_gram6_run0_eq

def box30233_2_gram6 : Tree 12 := .close 2 0x50212130
private theorem box30233_2_gram6_checked : box30233_2_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box30233_2_gram6_run (by decide +kernel)

def box30233_2_gram2 : Tree 12 := .split 1 0x5062 1 3 (77448641622966) box30233_2_gram3 box30233_2_gram6
private theorem box30233_2_gram2_checked : box30233_2_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_2_gram2_run box30233_2_gram2_left_eq box30233_2_gram2_right_eq box30233_2_gram3_checked box30233_2_gram6_checked

def box30233_2_gram0 : Tree 12 := .split 8 0x32a7a36232a7a36232a7a38660723270 0 6 (125560671960009) box30233_2_gram1 box30233_2_gram2
private theorem box30233_2_gram0_checked : box30233_2_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_2_start = true :=
  Tree.checkToFrom_split_eq box30233_2_gram0_run box30233_2_gram0_left_eq box30233_2_gram0_right_eq box30233_2_gram1_checked box30233_2_gram2_checked

def box30233_2 : CoherenceTree 12 := .box box30233_2_gram0

theorem box30233_2_checked : box30233_2.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30233_2_gram0)
    box30233_2_start_eq box30233_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
