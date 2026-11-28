module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram2_right.bind (run row30328Orientation.signs 11 0x65b775a6b2a6ba75876565b775a6a6b765b765a7ba75))).map Grid.toRows)
private def box30328_29_gram152_run0 : Option (Grid 12) := box30328_29_gram152_run0Rows.map Grid.ofRows
private theorem box30328_29_gram152_run0_eq : (box30328_29_gram2_right.bind (run row30328Orientation.signs 11 0x65b775a6b2a6ba75876565b775a6a6b765b765a7ba75)) = box30328_29_gram152_run0 := by decide +kernel

private theorem box30328_29_gram152_run : box30328_29_gram2_right.bind (run row30328Orientation.signs 11 0x65b775a6b2a6ba75876565b775a6a6b765b765a7ba75) = box30328_29_gram152_run0 :=
  box30328_29_gram152_run0_eq

private def box30328_29_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram152_run0 0 0 0 5 (74327698933506) false).map Grid.toRows)
private def box30328_29_gram152_left : Option (Grid 12) := box30328_29_gram152_leftRows.map Grid.ofRows
private theorem box30328_29_gram152_left_eq : splitChild? row30328Orientation.signs box30328_29_gram152_run0 0 0 0 5 (74327698933506) false = box30328_29_gram152_left := by decide +kernel

private def box30328_29_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram152_run0 0 0 0 5 (74327698933506) true).map Grid.toRows)
private def box30328_29_gram152_right : Option (Grid 12) := box30328_29_gram152_rightRows.map Grid.ofRows
private theorem box30328_29_gram152_right_eq : splitChild? row30328Orientation.signs box30328_29_gram152_run0 0 0 0 5 (74327698933506) true = box30328_29_gram152_right := by decide +kernel

private def box30328_29_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram152_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150))).map Grid.toRows)
private def box30328_29_gram153_run0 : Option (Grid 12) := box30328_29_gram153_run0Rows.map Grid.ofRows
private theorem box30328_29_gram153_run0_eq : (box30328_29_gram152_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150)) = box30328_29_gram153_run0 := by decide +kernel

private theorem box30328_29_gram153_run : box30328_29_gram152_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150) = box30328_29_gram153_run0 :=
  box30328_29_gram153_run0_eq

def box30328_29_gram153 : Tree 12 := .close 6 0x205121505021215050212150
private theorem box30328_29_gram153_checked : box30328_29_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram153_run (by decide +kernel)

private def box30328_29_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram152_right.bind (run row30328Orientation.signs 2 0x60756052))).map Grid.toRows)
private def box30328_29_gram154_run0 : Option (Grid 12) := box30328_29_gram154_run0Rows.map Grid.ofRows
private theorem box30328_29_gram154_run0_eq : (box30328_29_gram152_right.bind (run row30328Orientation.signs 2 0x60756052)) = box30328_29_gram154_run0 := by decide +kernel

private theorem box30328_29_gram154_run : box30328_29_gram152_right.bind (run row30328Orientation.signs 2 0x60756052) = box30328_29_gram154_run0 :=
  box30328_29_gram154_run0_eq

private def box30328_29_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram154_run0 0 0 0 7 (74327698933506) false).map Grid.toRows)
private def box30328_29_gram154_left : Option (Grid 12) := box30328_29_gram154_leftRows.map Grid.ofRows
private theorem box30328_29_gram154_left_eq : splitChild? row30328Orientation.signs box30328_29_gram154_run0 0 0 0 7 (74327698933506) false = box30328_29_gram154_left := by decide +kernel

private def box30328_29_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram154_run0 0 0 0 7 (74327698933506) true).map Grid.toRows)
private def box30328_29_gram154_right : Option (Grid 12) := box30328_29_gram154_rightRows.map Grid.ofRows
private theorem box30328_29_gram154_right_eq : splitChild? row30328Orientation.signs box30328_29_gram154_run0 0 0 0 7 (74327698933506) true = box30328_29_gram154_right := by decide +kernel

private def box30328_29_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram154_left.bind (run row30328Orientation.signs 2 0x60526570))).map Grid.toRows)
private def box30328_29_gram155_run0 : Option (Grid 12) := box30328_29_gram155_run0Rows.map Grid.ofRows
private theorem box30328_29_gram155_run0_eq : (box30328_29_gram154_left.bind (run row30328Orientation.signs 2 0x60526570)) = box30328_29_gram155_run0 := by decide +kernel

private theorem box30328_29_gram155_run : box30328_29_gram154_left.bind (run row30328Orientation.signs 2 0x60526570) = box30328_29_gram155_run0 :=
  box30328_29_gram155_run0_eq

def box30328_29_gram155 : Tree 12 := .close 2 0x60526570
private theorem box30328_29_gram155_checked : box30328_29_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram155_run (by decide +kernel)

private def box30328_29_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram154_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_29_gram156_run0 : Option (Grid 12) := box30328_29_gram156_run0Rows.map Grid.ofRows
private theorem box30328_29_gram156_run0_eq : (box30328_29_gram154_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_29_gram156_run0 := by decide +kernel

private theorem box30328_29_gram156_run : box30328_29_gram154_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_29_gram156_run0 :=
  box30328_29_gram156_run0_eq

private def box30328_29_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram156_run0 0 0 5 7 (-92350290901830) false).map Grid.toRows)
private def box30328_29_gram156_left : Option (Grid 12) := box30328_29_gram156_leftRows.map Grid.ofRows
private theorem box30328_29_gram156_left_eq : splitChild? row30328Orientation.signs box30328_29_gram156_run0 0 0 5 7 (-92350290901830) false = box30328_29_gram156_left := by decide +kernel

private def box30328_29_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram156_run0 0 0 5 7 (-92350290901830) true).map Grid.toRows)
private def box30328_29_gram156_right : Option (Grid 12) := box30328_29_gram156_rightRows.map Grid.ofRows
private theorem box30328_29_gram156_right_eq : splitChild? row30328Orientation.signs box30328_29_gram156_run0 0 0 5 7 (-92350290901830) true = box30328_29_gram156_right := by decide +kernel

private def box30328_29_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram156_left.bind (run row30328Orientation.signs 17 0x65707650652060756072652072a672b560756072a6b765b7b2a672a6a6b572b5ba75))).map Grid.toRows)
private def box30328_29_gram157_run0 : Option (Grid 12) := box30328_29_gram157_run0Rows.map Grid.ofRows
private theorem box30328_29_gram157_run0_eq : (box30328_29_gram156_left.bind (run row30328Orientation.signs 17 0x65707650652060756072652072a672b560756072a6b765b7b2a672a6a6b572b5ba75)) = box30328_29_gram157_run0 := by decide +kernel

private theorem box30328_29_gram157_run : box30328_29_gram156_left.bind (run row30328Orientation.signs 17 0x65707650652060756072652072a672b560756072a6b765b7b2a672a6a6b572b5ba75) = box30328_29_gram157_run0 :=
  box30328_29_gram157_run0_eq

def box30328_29_gram157 : Tree 12 := .close 17 0x65707650652060756072652072a672b560756072a6b765b7b2a672a6a6b572b5ba75
private theorem box30328_29_gram157_checked : box30328_29_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram157_run (by decide +kernel)

private def box30328_29_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram156_right.bind (run row30328Orientation.signs 3 0x807580738750))).map Grid.toRows)
private def box30328_29_gram158_run0 : Option (Grid 12) := box30328_29_gram158_run0Rows.map Grid.ofRows
private theorem box30328_29_gram158_run0_eq : (box30328_29_gram156_right.bind (run row30328Orientation.signs 3 0x807580738750)) = box30328_29_gram158_run0 := by decide +kernel

private theorem box30328_29_gram158_run : box30328_29_gram156_right.bind (run row30328Orientation.signs 3 0x807580738750) = box30328_29_gram158_run0 :=
  box30328_29_gram158_run0_eq

def box30328_29_gram158 : Tree 12 := .close 3 0x807580738750
private theorem box30328_29_gram158_checked : box30328_29_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram156_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram158_run (by decide +kernel)

def box30328_29_gram156 : Tree 12 := .split 1 0x8073 5 7 (-92350290901830) box30328_29_gram157 box30328_29_gram158
private theorem box30328_29_gram156_checked : box30328_29_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram154_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram156_run box30328_29_gram156_left_eq box30328_29_gram156_right_eq box30328_29_gram157_checked box30328_29_gram158_checked

def box30328_29_gram154 : Tree 12 := .split 2 0x60756052 0 7 (74327698933506) box30328_29_gram155 box30328_29_gram156
private theorem box30328_29_gram154_checked : box30328_29_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram154_run box30328_29_gram154_left_eq box30328_29_gram154_right_eq box30328_29_gram155_checked box30328_29_gram156_checked

def box30328_29_gram152 : Tree 12 := .split 11 0x65b775a6b2a6ba75876565b775a6a6b765b765a7ba75 0 5 (74327698933506) box30328_29_gram153 box30328_29_gram154
theorem box30328_29_gram152_checked : box30328_29_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram152_run box30328_29_gram152_left_eq box30328_29_gram152_right_eq box30328_29_gram153_checked box30328_29_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
