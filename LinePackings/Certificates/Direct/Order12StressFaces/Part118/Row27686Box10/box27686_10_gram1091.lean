module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1090_left.bind (run row27686Orientation.signs 12 0x321021303210a273213032108230213075a1437132718731))).map Grid.toRows)
private def box27686_10_gram1091_run0 : Option (Grid 12) := box27686_10_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1091_run0_eq : (box27686_10_gram1090_left.bind (run row27686Orientation.signs 12 0x321021303210a273213032108230213075a1437132718731)) = box27686_10_gram1091_run0 := by decide +kernel

private theorem box27686_10_gram1091_run : box27686_10_gram1090_left.bind (run row27686Orientation.signs 12 0x321021303210a273213032108230213075a1437132718731) = box27686_10_gram1091_run0 :=
  box27686_10_gram1091_run0_eq

private def box27686_10_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1091_run0 0 0 3 7 (133689719042721) false).map Grid.toRows)
private def box27686_10_gram1091_left : Option (Grid 12) := box27686_10_gram1091_leftRows.map Grid.ofRows
private theorem box27686_10_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1091_run0 0 0 3 7 (133689719042721) false = box27686_10_gram1091_left := by decide +kernel

private def box27686_10_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1091_run0 0 0 3 7 (133689719042721) true).map Grid.toRows)
private def box27686_10_gram1091_right : Option (Grid 12) := box27686_10_gram1091_rightRows.map Grid.ofRows
private theorem box27686_10_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1091_run0 0 0 3 7 (133689719042721) true = box27686_10_gram1091_right := by decide +kernel

private def box27686_10_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1091_left.bind (run row27686Orientation.signs 5 0x84939830827380737031))).map Grid.toRows)
private def box27686_10_gram1092_run0 : Option (Grid 12) := box27686_10_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1092_run0_eq : (box27686_10_gram1091_left.bind (run row27686Orientation.signs 5 0x84939830827380737031)) = box27686_10_gram1092_run0 := by decide +kernel

private theorem box27686_10_gram1092_run : box27686_10_gram1091_left.bind (run row27686Orientation.signs 5 0x84939830827380737031) = box27686_10_gram1092_run0 :=
  box27686_10_gram1092_run0_eq

private def box27686_10_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1092_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram1092_left : Option (Grid 12) := box27686_10_gram1092_leftRows.map Grid.ofRows
private theorem box27686_10_gram1092_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1092_run0 0 0 1 10 (89047139133544) false = box27686_10_gram1092_left := by decide +kernel

private def box27686_10_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1092_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram1092_right : Option (Grid 12) := box27686_10_gram1092_rightRows.map Grid.ofRows
private theorem box27686_10_gram1092_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1092_run0 0 0 1 10 (89047139133544) true = box27686_10_gram1092_right := by decide +kernel

private def box27686_10_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1092_left.bind (run row27686Orientation.signs 10 0x8174817387a1849084a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_10_gram1093_run0 : Option (Grid 12) := box27686_10_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1093_run0_eq : (box27686_10_gram1092_left.bind (run row27686Orientation.signs 10 0x8174817387a1849084a7807387a282a1a471a271)) = box27686_10_gram1093_run0 := by decide +kernel

private theorem box27686_10_gram1093_run : box27686_10_gram1092_left.bind (run row27686Orientation.signs 10 0x8174817387a1849084a7807387a282a1a471a271) = box27686_10_gram1093_run0 :=
  box27686_10_gram1093_run0_eq

def box27686_10_gram1093 : Tree 12 := .close 10 0x8174817387a1849084a7807387a282a1a471a271
private theorem box27686_10_gram1093_checked : box27686_10_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1092_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1093_run (by decide +kernel)

private def box27686_10_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1092_right.bind (run row27686Orientation.signs 22 0x8174817387a184908193917381734081983084a791749783807387a18490984084a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_10_gram1094_run0 : Option (Grid 12) := box27686_10_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1094_run0_eq : (box27686_10_gram1092_right.bind (run row27686Orientation.signs 22 0x8174817387a184908193917381734081983084a791749783807387a18490984084a7807387a282a1a471a271)) = box27686_10_gram1094_run0 := by decide +kernel

private theorem box27686_10_gram1094_run : box27686_10_gram1092_right.bind (run row27686Orientation.signs 22 0x8174817387a184908193917381734081983084a791749783807387a18490984084a7807387a282a1a471a271) = box27686_10_gram1094_run0 :=
  box27686_10_gram1094_run0_eq

def box27686_10_gram1094 : Tree 12 := .close 22 0x8174817387a184908193917381734081983084a791749783807387a18490984084a7807387a282a1a471a271
private theorem box27686_10_gram1094_checked : box27686_10_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1092_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1094_run (by decide +kernel)

def box27686_10_gram1092 : Tree 12 := .split 5 0x84939830827380737031 1 10 (89047139133544) box27686_10_gram1093 box27686_10_gram1094
private theorem box27686_10_gram1092_checked : box27686_10_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1091_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1092_run box27686_10_gram1092_left_eq box27686_10_gram1092_right_eq box27686_10_gram1093_checked box27686_10_gram1094_checked

private def box27686_10_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1091_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531))).map Grid.toRows)
private def box27686_10_gram1095_run0 : Option (Grid 12) := box27686_10_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1095_run0_eq : (box27686_10_gram1091_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531)) = box27686_10_gram1095_run0 := by decide +kernel

private theorem box27686_10_gram1095_run : box27686_10_gram1091_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531) = box27686_10_gram1095_run0 :=
  box27686_10_gram1095_run0_eq

def box27686_10_gram1095 : Tree 12 := .close 10 0xa18787a571a5a1758573713287a1327187317531
private theorem box27686_10_gram1095_checked : box27686_10_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1091_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1095_run (by decide +kernel)

def box27686_10_gram1091 : Tree 12 := .split 12 0x321021303210a273213032108230213075a1437132718731 3 7 (133689719042721) box27686_10_gram1092 box27686_10_gram1095
theorem box27686_10_gram1091_checked : box27686_10_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1090_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1091_run box27686_10_gram1091_left_eq box27686_10_gram1091_right_eq box27686_10_gram1092_checked box27686_10_gram1095_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
