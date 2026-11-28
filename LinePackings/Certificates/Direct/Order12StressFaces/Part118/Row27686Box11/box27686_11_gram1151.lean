module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1150_left.bind (run row27686Orientation.signs 14 0x21303210703221303210a27321303210213082a775a1437132718731))).map Grid.toRows)
private def box27686_11_gram1151_run0 : Option (Grid 12) := box27686_11_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1151_run0_eq : (box27686_11_gram1150_left.bind (run row27686Orientation.signs 14 0x21303210703221303210a27321303210213082a775a1437132718731)) = box27686_11_gram1151_run0 := by decide +kernel

private theorem box27686_11_gram1151_run : box27686_11_gram1150_left.bind (run row27686Orientation.signs 14 0x21303210703221303210a27321303210213082a775a1437132718731) = box27686_11_gram1151_run0 :=
  box27686_11_gram1151_run0_eq

private def box27686_11_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1151_run0 0 0 3 7 (133957653013271) false).map Grid.toRows)
private def box27686_11_gram1151_left : Option (Grid 12) := box27686_11_gram1151_leftRows.map Grid.ofRows
private theorem box27686_11_gram1151_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1151_run0 0 0 3 7 (133957653013271) false = box27686_11_gram1151_left := by decide +kernel

private def box27686_11_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1151_run0 0 0 3 7 (133957653013271) true).map Grid.toRows)
private def box27686_11_gram1151_right : Option (Grid 12) := box27686_11_gram1151_rightRows.map Grid.ofRows
private theorem box27686_11_gram1151_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1151_run0 0 0 3 7 (133957653013271) true = box27686_11_gram1151_right := by decide +kernel

private def box27686_11_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1151_left.bind (run row27686Orientation.signs 5 0x84939830827380737031))).map Grid.toRows)
private def box27686_11_gram1152_run0 : Option (Grid 12) := box27686_11_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1152_run0_eq : (box27686_11_gram1151_left.bind (run row27686Orientation.signs 5 0x84939830827380737031)) = box27686_11_gram1152_run0 := by decide +kernel

private theorem box27686_11_gram1152_run : box27686_11_gram1151_left.bind (run row27686Orientation.signs 5 0x84939830827380737031) = box27686_11_gram1152_run0 :=
  box27686_11_gram1152_run0_eq

private def box27686_11_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1152_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram1152_left : Option (Grid 12) := box27686_11_gram1152_leftRows.map Grid.ofRows
private theorem box27686_11_gram1152_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1152_run0 0 0 1 10 (89453929917238) false = box27686_11_gram1152_left := by decide +kernel

private def box27686_11_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1152_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram1152_right : Option (Grid 12) := box27686_11_gram1152_rightRows.map Grid.ofRows
private theorem box27686_11_gram1152_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1152_run0 0 0 1 10 (89453929917238) true = box27686_11_gram1152_right := by decide +kernel

private def box27686_11_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1152_left.bind (run row27686Orientation.signs 10 0x8174817387a1849084a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_11_gram1153_run0 : Option (Grid 12) := box27686_11_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1153_run0_eq : (box27686_11_gram1152_left.bind (run row27686Orientation.signs 10 0x8174817387a1849084a7807387a282a1a471a271)) = box27686_11_gram1153_run0 := by decide +kernel

private theorem box27686_11_gram1153_run : box27686_11_gram1152_left.bind (run row27686Orientation.signs 10 0x8174817387a1849084a7807387a282a1a471a271) = box27686_11_gram1153_run0 :=
  box27686_11_gram1153_run0_eq

def box27686_11_gram1153 : Tree 12 := .close 10 0x8174817387a1849084a7807387a282a1a471a271
private theorem box27686_11_gram1153_checked : box27686_11_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1152_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1153_run (by decide +kernel)

private def box27686_11_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1152_right.bind (run row27686Orientation.signs 32 0x8174817387a18490984084a7a4877184819391738173807387a1a481408184718490984084a7917497838173807387a18490984084a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_11_gram1154_run0 : Option (Grid 12) := box27686_11_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1154_run0_eq : (box27686_11_gram1152_right.bind (run row27686Orientation.signs 32 0x8174817387a18490984084a7a4877184819391738173807387a1a481408184718490984084a7917497838173807387a18490984084a7807387a282a1a471a271)) = box27686_11_gram1154_run0 := by decide +kernel

private theorem box27686_11_gram1154_run : box27686_11_gram1152_right.bind (run row27686Orientation.signs 32 0x8174817387a18490984084a7a4877184819391738173807387a1a481408184718490984084a7917497838173807387a18490984084a7807387a282a1a471a271) = box27686_11_gram1154_run0 :=
  box27686_11_gram1154_run0_eq

def box27686_11_gram1154 : Tree 12 := .close 32 0x8174817387a18490984084a7a4877184819391738173807387a1a481408184718490984084a7917497838173807387a18490984084a7807387a282a1a471a271
private theorem box27686_11_gram1154_checked : box27686_11_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1152_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1154_run (by decide +kernel)

def box27686_11_gram1152 : Tree 12 := .split 5 0x84939830827380737031 1 10 (89453929917238) box27686_11_gram1153 box27686_11_gram1154
private theorem box27686_11_gram1152_checked : box27686_11_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1151_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1152_run box27686_11_gram1152_left_eq box27686_11_gram1152_right_eq box27686_11_gram1153_checked box27686_11_gram1154_checked

private def box27686_11_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1151_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531))).map Grid.toRows)
private def box27686_11_gram1155_run0 : Option (Grid 12) := box27686_11_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1155_run0_eq : (box27686_11_gram1151_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531)) = box27686_11_gram1155_run0 := by decide +kernel

private theorem box27686_11_gram1155_run : box27686_11_gram1151_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531) = box27686_11_gram1155_run0 :=
  box27686_11_gram1155_run0_eq

def box27686_11_gram1155 : Tree 12 := .close 10 0xa18787a571a5a1758573713287a1327187317531
private theorem box27686_11_gram1155_checked : box27686_11_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1151_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1155_run (by decide +kernel)

def box27686_11_gram1151 : Tree 12 := .split 14 0x21303210703221303210a27321303210213082a775a1437132718731 3 7 (133957653013271) box27686_11_gram1152 box27686_11_gram1155
theorem box27686_11_gram1151_checked : box27686_11_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1150_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1151_run box27686_11_gram1151_left_eq box27686_11_gram1151_right_eq box27686_11_gram1152_checked box27686_11_gram1155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
