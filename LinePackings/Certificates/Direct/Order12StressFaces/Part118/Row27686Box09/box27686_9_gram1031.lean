module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1030_left.bind (run row27686Orientation.signs 16 0x21303210703221303210a27321303210823021303210217375a1437132718731))).map Grid.toRows)
private def box27686_9_gram1031_run0 : Option (Grid 12) := box27686_9_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1031_run0_eq : (box27686_9_gram1030_left.bind (run row27686Orientation.signs 16 0x21303210703221303210a27321303210823021303210217375a1437132718731)) = box27686_9_gram1031_run0 := by decide +kernel

private theorem box27686_9_gram1031_run : box27686_9_gram1030_left.bind (run row27686Orientation.signs 16 0x21303210703221303210a27321303210823021303210217375a1437132718731) = box27686_9_gram1031_run0 :=
  box27686_9_gram1031_run0_eq

private def box27686_9_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1031_run0 0 0 3 7 (133422183341826) false).map Grid.toRows)
private def box27686_9_gram1031_left : Option (Grid 12) := box27686_9_gram1031_leftRows.map Grid.ofRows
private theorem box27686_9_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1031_run0 0 0 3 7 (133422183341826) false = box27686_9_gram1031_left := by decide +kernel

private def box27686_9_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1031_run0 0 0 3 7 (133422183341826) true).map Grid.toRows)
private def box27686_9_gram1031_right : Option (Grid 12) := box27686_9_gram1031_rightRows.map Grid.ofRows
private theorem box27686_9_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1031_run0 0 0 3 7 (133422183341826) true = box27686_9_gram1031_right := by decide +kernel

private def box27686_9_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1031_left.bind (run row27686Orientation.signs 5 0x84939830827380737031))).map Grid.toRows)
private def box27686_9_gram1032_run0 : Option (Grid 12) := box27686_9_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1032_run0_eq : (box27686_9_gram1031_left.bind (run row27686Orientation.signs 5 0x84939830827380737031)) = box27686_9_gram1032_run0 := by decide +kernel

private theorem box27686_9_gram1032_run : box27686_9_gram1031_left.bind (run row27686Orientation.signs 5 0x84939830827380737031) = box27686_9_gram1032_run0 :=
  box27686_9_gram1032_run0_eq

private def box27686_9_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1032_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram1032_left : Option (Grid 12) := box27686_9_gram1032_leftRows.map Grid.ofRows
private theorem box27686_9_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1032_run0 0 0 1 10 (88640651402743) false = box27686_9_gram1032_left := by decide +kernel

private def box27686_9_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1032_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram1032_right : Option (Grid 12) := box27686_9_gram1032_rightRows.map Grid.ofRows
private theorem box27686_9_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1032_run0 0 0 1 10 (88640651402743) true = box27686_9_gram1032_right := by decide +kernel

private def box27686_9_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1032_left.bind (run row27686Orientation.signs 12 0x81748493817387a14371984071a884a787a282a1a471a271))).map Grid.toRows)
private def box27686_9_gram1033_run0 : Option (Grid 12) := box27686_9_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1033_run0_eq : (box27686_9_gram1032_left.bind (run row27686Orientation.signs 12 0x81748493817387a14371984071a884a787a282a1a471a271)) = box27686_9_gram1033_run0 := by decide +kernel

private theorem box27686_9_gram1033_run : box27686_9_gram1032_left.bind (run row27686Orientation.signs 12 0x81748493817387a14371984071a884a787a282a1a471a271) = box27686_9_gram1033_run0 :=
  box27686_9_gram1033_run0_eq

def box27686_9_gram1033 : Tree 12 := .close 12 0x81748493817387a14371984071a884a787a282a1a471a271
private theorem box27686_9_gram1033_checked : box27686_9_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1032_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1033_run (by decide +kernel)

private def box27686_9_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1032_right.bind (run row27686Orientation.signs 32 0x87a187418490984084a7a4877184819391738173807387a1a4814081a47184718490984084a79174978371838173807387a1984084a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_9_gram1034_run0 : Option (Grid 12) := box27686_9_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1034_run0_eq : (box27686_9_gram1032_right.bind (run row27686Orientation.signs 32 0x87a187418490984084a7a4877184819391738173807387a1a4814081a47184718490984084a79174978371838173807387a1984084a7807387a282a1a471a271)) = box27686_9_gram1034_run0 := by decide +kernel

private theorem box27686_9_gram1034_run : box27686_9_gram1032_right.bind (run row27686Orientation.signs 32 0x87a187418490984084a7a4877184819391738173807387a1a4814081a47184718490984084a79174978371838173807387a1984084a7807387a282a1a471a271) = box27686_9_gram1034_run0 :=
  box27686_9_gram1034_run0_eq

def box27686_9_gram1034 : Tree 12 := .close 32 0x87a187418490984084a7a4877184819391738173807387a1a4814081a47184718490984084a79174978371838173807387a1984084a7807387a282a1a471a271
private theorem box27686_9_gram1034_checked : box27686_9_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1032_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1034_run (by decide +kernel)

def box27686_9_gram1032 : Tree 12 := .split 5 0x84939830827380737031 1 10 (88640651402743) box27686_9_gram1033 box27686_9_gram1034
private theorem box27686_9_gram1032_checked : box27686_9_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1031_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1032_run box27686_9_gram1032_left_eq box27686_9_gram1032_right_eq box27686_9_gram1033_checked box27686_9_gram1034_checked

private def box27686_9_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1031_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531))).map Grid.toRows)
private def box27686_9_gram1035_run0 : Option (Grid 12) := box27686_9_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1035_run0_eq : (box27686_9_gram1031_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531)) = box27686_9_gram1035_run0 := by decide +kernel

private theorem box27686_9_gram1035_run : box27686_9_gram1031_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531) = box27686_9_gram1035_run0 :=
  box27686_9_gram1035_run0_eq

def box27686_9_gram1035 : Tree 12 := .close 10 0xa18787a571a5a1758573713287a1327187317531
private theorem box27686_9_gram1035_checked : box27686_9_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1031_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1035_run (by decide +kernel)

def box27686_9_gram1031 : Tree 12 := .split 16 0x21303210703221303210a27321303210823021303210217375a1437132718731 3 7 (133422183341826) box27686_9_gram1032 box27686_9_gram1035
theorem box27686_9_gram1031_checked : box27686_9_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1030_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1031_run box27686_9_gram1031_left_eq box27686_9_gram1031_right_eq box27686_9_gram1032_checked box27686_9_gram1035_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
