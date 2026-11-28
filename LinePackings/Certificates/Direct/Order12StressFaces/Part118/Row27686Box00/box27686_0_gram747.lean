module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram746_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731))).map Grid.toRows)
private def box27686_0_gram747_run0 : Option (Grid 12) := box27686_0_gram747_run0Rows.map Grid.ofRows
private theorem box27686_0_gram747_run0_eq : (box27686_0_gram746_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731)) = box27686_0_gram747_run0 := by decide +kernel

private theorem box27686_0_gram747_run : box27686_0_gram746_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731) = box27686_0_gram747_run0 :=
  box27686_0_gram747_run0_eq

private def box27686_0_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram747_run0 0 0 3 7 (131032225113194) false).map Grid.toRows)
private def box27686_0_gram747_left : Option (Grid 12) := box27686_0_gram747_leftRows.map Grid.ofRows
private theorem box27686_0_gram747_left_eq : splitChild? row27686Orientation.signs box27686_0_gram747_run0 0 0 3 7 (131032225113194) false = box27686_0_gram747_left := by decide +kernel

private def box27686_0_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram747_run0 0 0 3 7 (131032225113194) true).map Grid.toRows)
private def box27686_0_gram747_right : Option (Grid 12) := box27686_0_gram747_rightRows.map Grid.ofRows
private theorem box27686_0_gram747_right_eq : splitChild? row27686Orientation.signs box27686_0_gram747_run0 0 0 3 7 (131032225113194) true = box27686_0_gram747_right := by decide +kernel

private def box27686_0_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram747_left.bind (run row27686Orientation.signs 3 0xa27382737031))).map Grid.toRows)
private def box27686_0_gram748_run0 : Option (Grid 12) := box27686_0_gram748_run0Rows.map Grid.ofRows
private theorem box27686_0_gram748_run0_eq : (box27686_0_gram747_left.bind (run row27686Orientation.signs 3 0xa27382737031)) = box27686_0_gram748_run0 := by decide +kernel

private theorem box27686_0_gram748_run : box27686_0_gram747_left.bind (run row27686Orientation.signs 3 0xa27382737031) = box27686_0_gram748_run0 :=
  box27686_0_gram748_run0_eq

private def box27686_0_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram748_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram748_left : Option (Grid 12) := box27686_0_gram748_leftRows.map Grid.ofRows
private theorem box27686_0_gram748_left_eq : splitChild? row27686Orientation.signs box27686_0_gram748_run0 0 0 1 10 (84995899205686) false = box27686_0_gram748_left := by decide +kernel

private def box27686_0_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram748_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram748_right : Option (Grid 12) := box27686_0_gram748_rightRows.map Grid.ofRows
private theorem box27686_0_gram748_right_eq : splitChild? row27686Orientation.signs box27686_0_gram748_run0 0 0 1 10 (84995899205686) true = box27686_0_gram748_right := by decide +kernel

private def box27686_0_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram748_left.bind (run row27686Orientation.signs 3 0x81a7718387a1))).map Grid.toRows)
private def box27686_0_gram749_run0 : Option (Grid 12) := box27686_0_gram749_run0Rows.map Grid.ofRows
private theorem box27686_0_gram749_run0_eq : (box27686_0_gram748_left.bind (run row27686Orientation.signs 3 0x81a7718387a1)) = box27686_0_gram749_run0 := by decide +kernel

private theorem box27686_0_gram749_run : box27686_0_gram748_left.bind (run row27686Orientation.signs 3 0x81a7718387a1) = box27686_0_gram749_run0 :=
  box27686_0_gram749_run0_eq

def box27686_0_gram749 : Tree 12 := .close 3 0x81a7718387a1
private theorem box27686_0_gram749_checked : box27686_0_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram748_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram749_run (by decide +kernel)

private def box27686_0_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram748_right.bind (run row27686Orientation.signs 16 0x87a187418490983084a771838173807387a17051507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_0_gram750_run0 : Option (Grid 12) := box27686_0_gram750_run0Rows.map Grid.ofRows
private theorem box27686_0_gram750_run0_eq : (box27686_0_gram748_right.bind (run row27686Orientation.signs 16 0x87a187418490983084a771838173807387a17051507387a275a182a1a471a271)) = box27686_0_gram750_run0 := by decide +kernel

private theorem box27686_0_gram750_run : box27686_0_gram748_right.bind (run row27686Orientation.signs 16 0x87a187418490983084a771838173807387a17051507387a275a182a1a471a271) = box27686_0_gram750_run0 :=
  box27686_0_gram750_run0_eq

def box27686_0_gram750 : Tree 12 := .close 16 0x87a187418490983084a771838173807387a17051507387a275a182a1a471a271
private theorem box27686_0_gram750_checked : box27686_0_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram748_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram750_run (by decide +kernel)

def box27686_0_gram748 : Tree 12 := .split 3 0xa27382737031 1 10 (84995899205686) box27686_0_gram749 box27686_0_gram750
private theorem box27686_0_gram748_checked : box27686_0_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram747_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram748_run box27686_0_gram748_left_eq box27686_0_gram748_right_eq box27686_0_gram749_checked box27686_0_gram750_checked

private def box27686_0_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram747_right.bind (run row27686Orientation.signs 5 0x87a5857387a187317531))).map Grid.toRows)
private def box27686_0_gram751_run0 : Option (Grid 12) := box27686_0_gram751_run0Rows.map Grid.ofRows
private theorem box27686_0_gram751_run0_eq : (box27686_0_gram747_right.bind (run row27686Orientation.signs 5 0x87a5857387a187317531)) = box27686_0_gram751_run0 := by decide +kernel

private theorem box27686_0_gram751_run : box27686_0_gram747_right.bind (run row27686Orientation.signs 5 0x87a5857387a187317531) = box27686_0_gram751_run0 :=
  box27686_0_gram751_run0_eq

def box27686_0_gram751 : Tree 12 := .close 5 0x87a5857387a187317531
private theorem box27686_0_gram751_checked : box27686_0_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram747_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram751_run (by decide +kernel)

def box27686_0_gram747 : Tree 12 := .split 7 0x21303210213082a775a132718731 3 7 (131032225113194) box27686_0_gram748 box27686_0_gram751
theorem box27686_0_gram747_checked : box27686_0_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram746_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram747_run box27686_0_gram747_left_eq box27686_0_gram747_right_eq box27686_0_gram748_checked box27686_0_gram751_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
