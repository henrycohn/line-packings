module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram700_run : box17503_14_gram699_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram699_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram699_left

private def box17503_14_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram699_left 0 0 1 10 (77382656350752) false).map Grid.toRows)
private def box17503_14_gram700_left : Option (Grid 11) := box17503_14_gram700_leftRows.map Grid.ofRows
private theorem box17503_14_gram700_left_eq : splitChild? row17503Orientation.signs box17503_14_gram699_left 0 0 1 10 (77382656350752) false = box17503_14_gram700_left := by decide +kernel

private def box17503_14_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram699_left 0 0 1 10 (77382656350752) true).map Grid.toRows)
private def box17503_14_gram700_right : Option (Grid 11) := box17503_14_gram700_rightRows.map Grid.ofRows
private theorem box17503_14_gram700_right_eq : splitChild? row17503Orientation.signs box17503_14_gram699_left 0 0 1 10 (77382656350752) true = box17503_14_gram700_right := by decide +kernel

private def box17503_14_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram700_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram701_run0 : Option (Grid 11) := box17503_14_gram701_run0Rows.map Grid.ofRows
private theorem box17503_14_gram701_run0_eq : (box17503_14_gram700_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram701_run0 := by decide +kernel

private theorem box17503_14_gram701_run : box17503_14_gram700_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram701_run0 :=
  box17503_14_gram701_run0_eq

def box17503_14_gram701 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram701_checked : box17503_14_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram700_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram701_run (by decide +kernel)

private theorem box17503_14_gram702_run : box17503_14_gram700_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram700_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram700_right

private def box17503_14_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram700_right 0 0 8 10 (-28069434922940) false).map Grid.toRows)
private def box17503_14_gram702_left : Option (Grid 11) := box17503_14_gram702_leftRows.map Grid.ofRows
private theorem box17503_14_gram702_left_eq : splitChild? row17503Orientation.signs box17503_14_gram700_right 0 0 8 10 (-28069434922940) false = box17503_14_gram702_left := by decide +kernel

private def box17503_14_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram700_right 0 0 8 10 (-28069434922940) true).map Grid.toRows)
private def box17503_14_gram702_right : Option (Grid 11) := box17503_14_gram702_rightRows.map Grid.ofRows
private theorem box17503_14_gram702_right_eq : splitChild? row17503Orientation.signs box17503_14_gram700_right 0 0 8 10 (-28069434922940) true = box17503_14_gram702_right := by decide +kernel

private theorem box17503_14_gram703_run : box17503_14_gram702_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram702_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram702_left

private def box17503_14_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram702_left 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram703_left : Option (Grid 11) := box17503_14_gram703_leftRows.map Grid.ofRows
private theorem box17503_14_gram703_left_eq : splitChild? row17503Orientation.signs box17503_14_gram702_left 0 0 1 8 (128795131357800) false = box17503_14_gram703_left := by decide +kernel

private def box17503_14_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram702_left 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram703_right : Option (Grid 11) := box17503_14_gram703_rightRows.map Grid.ofRows
private theorem box17503_14_gram703_right_eq : splitChild? row17503Orientation.signs box17503_14_gram702_left 0 0 1 8 (128795131357800) true = box17503_14_gram703_right := by decide +kernel

private def box17503_14_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram703_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram704_run0 : Option (Grid 11) := box17503_14_gram704_run0Rows.map Grid.ofRows
private theorem box17503_14_gram704_run0_eq : (box17503_14_gram703_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram704_run0 := by decide +kernel

private theorem box17503_14_gram704_run : box17503_14_gram703_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram704_run0 :=
  box17503_14_gram704_run0_eq

def box17503_14_gram704 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram704_checked : box17503_14_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram703_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram704_run (by decide +kernel)

private def box17503_14_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram703_right.bind (run row17503Orientation.signs 5 0x817387a171a887a3a381))).map Grid.toRows)
private def box17503_14_gram705_run0 : Option (Grid 11) := box17503_14_gram705_run0Rows.map Grid.ofRows
private theorem box17503_14_gram705_run0_eq : (box17503_14_gram703_right.bind (run row17503Orientation.signs 5 0x817387a171a887a3a381)) = box17503_14_gram705_run0 := by decide +kernel

private theorem box17503_14_gram705_run : box17503_14_gram703_right.bind (run row17503Orientation.signs 5 0x817387a171a887a3a381) = box17503_14_gram705_run0 :=
  box17503_14_gram705_run0_eq

def box17503_14_gram705 : Tree 11 := .close 5 0x817387a171a887a3a381
private theorem box17503_14_gram705_checked : box17503_14_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram703_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram705_run (by decide +kernel)

def box17503_14_gram703 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram704 box17503_14_gram705
private theorem box17503_14_gram703_checked : box17503_14_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram702_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram703_run box17503_14_gram703_left_eq box17503_14_gram703_right_eq box17503_14_gram704_checked box17503_14_gram705_checked

private def box17503_14_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram702_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram706_run0 : Option (Grid 11) := box17503_14_gram706_run0Rows.map Grid.ofRows
private theorem box17503_14_gram706_run0_eq : (box17503_14_gram702_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram706_run0 := by decide +kernel

private theorem box17503_14_gram706_run : box17503_14_gram702_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram706_run0 :=
  box17503_14_gram706_run0_eq

def box17503_14_gram706 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram706_checked : box17503_14_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram702_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram706_run (by decide +kernel)

def box17503_14_gram702 : Tree 11 := .split 0 0x0 8 10 (-28069434922940) box17503_14_gram703 box17503_14_gram706
private theorem box17503_14_gram702_checked : box17503_14_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram700_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram702_run box17503_14_gram702_left_eq box17503_14_gram702_right_eq box17503_14_gram703_checked box17503_14_gram706_checked

def box17503_14_gram700 : Tree 11 := .split 0 0x0 1 10 (77382656350752) box17503_14_gram701 box17503_14_gram702
theorem box17503_14_gram700_checked : box17503_14_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram699_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram700_run box17503_14_gram700_left_eq box17503_14_gram700_right_eq box17503_14_gram701_checked box17503_14_gram702_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
