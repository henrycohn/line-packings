module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram746_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_12_gram747_run0 : Option (Grid 12) := box27686_12_gram747_run0Rows.map Grid.ofRows
private theorem box27686_12_gram747_run0_eq : (box27686_12_gram746_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_12_gram747_run0 := by decide +kernel

private theorem box27686_12_gram747_run : box27686_12_gram746_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_12_gram747_run0 :=
  box27686_12_gram747_run0_eq

private def box27686_12_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram747_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram747_left : Option (Grid 12) := box27686_12_gram747_leftRows.map Grid.ofRows
private theorem box27686_12_gram747_left_eq : splitChild? row27686Orientation.signs box27686_12_gram747_run0 0 0 1 10 (89861023753827) false = box27686_12_gram747_left := by decide +kernel

private def box27686_12_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram747_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram747_right : Option (Grid 12) := box27686_12_gram747_rightRows.map Grid.ofRows
private theorem box27686_12_gram747_right_eq : splitChild? row27686Orientation.signs box27686_12_gram747_run0 0 0 1 10 (89861023753827) true = box27686_12_gram747_right := by decide +kernel

private def box27686_12_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram747_left.bind (run row27686Orientation.signs 29 0xa871874184909840718481748173807387a140818471874184a0849081939173408184a0849091749783a08198308173a073807387a1a471a371))).map Grid.toRows)
private def box27686_12_gram748_run0 : Option (Grid 12) := box27686_12_gram748_run0Rows.map Grid.ofRows
private theorem box27686_12_gram748_run0_eq : (box27686_12_gram747_left.bind (run row27686Orientation.signs 29 0xa871874184909840718481748173807387a140818471874184a0849081939173408184a0849091749783a08198308173a073807387a1a471a371)) = box27686_12_gram748_run0 := by decide +kernel

private theorem box27686_12_gram748_run : box27686_12_gram747_left.bind (run row27686Orientation.signs 29 0xa871874184909840718481748173807387a140818471874184a0849081939173408184a0849091749783a08198308173a073807387a1a471a371) = box27686_12_gram748_run0 :=
  box27686_12_gram748_run0_eq

def box27686_12_gram748 : Tree 12 := .close 29 0xa871874184909840718481748173807387a140818471874184a0849081939173408184a0849091749783a08198308173a073807387a1a471a371
private theorem box27686_12_gram748_checked : box27686_12_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram747_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram748_run (by decide +kernel)

private def box27686_12_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram747_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_12_gram749_run0 : Option (Grid 12) := box27686_12_gram749_run0Rows.map Grid.ofRows
private theorem box27686_12_gram749_run0_eq : (box27686_12_gram747_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_12_gram749_run0 := by decide +kernel

private theorem box27686_12_gram749_run : box27686_12_gram747_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_12_gram749_run0 :=
  box27686_12_gram749_run0_eq

private def box27686_12_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram749_run0 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram749_left : Option (Grid 12) := box27686_12_gram749_leftRows.map Grid.ofRows
private theorem box27686_12_gram749_left_eq : splitChild? row27686Orientation.signs box27686_12_gram749_run0 0 0 3 7 (98244370150290) false = box27686_12_gram749_left := by decide +kernel

private def box27686_12_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram749_run0 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram749_right : Option (Grid 12) := box27686_12_gram749_rightRows.map Grid.ofRows
private theorem box27686_12_gram749_right_eq : splitChild? row27686Orientation.signs box27686_12_gram749_run0 0 0 3 7 (98244370150290) true = box27686_12_gram749_right := by decide +kernel

private def box27686_12_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram749_left.bind (run row27686Orientation.signs 28 0x87a1873171948193917398109174978387a1873181939173984091749783403184a0849098308473807387a1437143a787a3a073a3717031))).map Grid.toRows)
private def box27686_12_gram750_run0 : Option (Grid 12) := box27686_12_gram750_run0Rows.map Grid.ofRows
private theorem box27686_12_gram750_run0_eq : (box27686_12_gram749_left.bind (run row27686Orientation.signs 28 0x87a1873171948193917398109174978387a1873181939173984091749783403184a0849098308473807387a1437143a787a3a073a3717031)) = box27686_12_gram750_run0 := by decide +kernel

private theorem box27686_12_gram750_run : box27686_12_gram749_left.bind (run row27686Orientation.signs 28 0x87a1873171948193917398109174978387a1873181939173984091749783403184a0849098308473807387a1437143a787a3a073a3717031) = box27686_12_gram750_run0 :=
  box27686_12_gram750_run0_eq

def box27686_12_gram750 : Tree 12 := .close 28 0x87a1873171948193917398109174978387a1873181939173984091749783403184a0849098308473807387a1437143a787a3a073a3717031
private theorem box27686_12_gram750_checked : box27686_12_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram749_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram750_run (by decide +kernel)

private def box27686_12_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram749_right.bind (run row27686Orientation.signs 2 0xa0515073))).map Grid.toRows)
private def box27686_12_gram751_run0 : Option (Grid 12) := box27686_12_gram751_run0Rows.map Grid.ofRows
private theorem box27686_12_gram751_run0_eq : (box27686_12_gram749_right.bind (run row27686Orientation.signs 2 0xa0515073)) = box27686_12_gram751_run0 := by decide +kernel

private theorem box27686_12_gram751_run : box27686_12_gram749_right.bind (run row27686Orientation.signs 2 0xa0515073) = box27686_12_gram751_run0 :=
  box27686_12_gram751_run0_eq

private def box27686_12_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram751_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram751_left : Option (Grid 12) := box27686_12_gram751_leftRows.map Grid.ofRows
private theorem box27686_12_gram751_left_eq : splitChild? row27686Orientation.signs box27686_12_gram751_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram751_left := by decide +kernel

private def box27686_12_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram751_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram751_right : Option (Grid 12) := box27686_12_gram751_rightRows.map Grid.ofRows
private theorem box27686_12_gram751_right_eq : splitChild? row27686Orientation.signs box27686_12_gram751_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram751_right := by decide +kernel

private def box27686_12_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram751_left.bind (run row27686Orientation.signs 20 0xa084807387a1408184a08490984084a78173807387a1403187a38493a073a471a371437187317031))).map Grid.toRows)
private def box27686_12_gram752_run0 : Option (Grid 12) := box27686_12_gram752_run0Rows.map Grid.ofRows
private theorem box27686_12_gram752_run0_eq : (box27686_12_gram751_left.bind (run row27686Orientation.signs 20 0xa084807387a1408184a08490984084a78173807387a1403187a38493a073a471a371437187317031)) = box27686_12_gram752_run0 := by decide +kernel

private theorem box27686_12_gram752_run : box27686_12_gram751_left.bind (run row27686Orientation.signs 20 0xa084807387a1408184a08490984084a78173807387a1403187a38493a073a471a371437187317031) = box27686_12_gram752_run0 :=
  box27686_12_gram752_run0_eq

def box27686_12_gram752 : Tree 12 := .close 20 0xa084807387a1408184a08490984084a78173807387a1403187a38493a073a471a371437187317031
private theorem box27686_12_gram752_checked : box27686_12_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram751_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram752_run (by decide +kernel)

private def box27686_12_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram751_right.bind (run row27686Orientation.signs 17 0x87a1873181939174978387a1873181939173917497839830807387a187a3a3718731))).map Grid.toRows)
private def box27686_12_gram753_run0 : Option (Grid 12) := box27686_12_gram753_run0Rows.map Grid.ofRows
private theorem box27686_12_gram753_run0_eq : (box27686_12_gram751_right.bind (run row27686Orientation.signs 17 0x87a1873181939174978387a1873181939173917497839830807387a187a3a3718731)) = box27686_12_gram753_run0 := by decide +kernel

private theorem box27686_12_gram753_run : box27686_12_gram751_right.bind (run row27686Orientation.signs 17 0x87a1873181939174978387a1873181939173917497839830807387a187a3a3718731) = box27686_12_gram753_run0 :=
  box27686_12_gram753_run0_eq

def box27686_12_gram753 : Tree 12 := .close 17 0x87a1873181939174978387a1873181939173917497839830807387a187a3a3718731
private theorem box27686_12_gram753_checked : box27686_12_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram751_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram753_run (by decide +kernel)

def box27686_12_gram751 : Tree 12 := .split 2 0xa0515073 1 7 (-54962565919903) box27686_12_gram752 box27686_12_gram753
private theorem box27686_12_gram751_checked : box27686_12_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram749_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram751_run box27686_12_gram751_left_eq box27686_12_gram751_right_eq box27686_12_gram752_checked box27686_12_gram753_checked

def box27686_12_gram749 : Tree 12 := .split 2 0x75a1a471 3 7 (98244370150290) box27686_12_gram750 box27686_12_gram751
private theorem box27686_12_gram749_checked : box27686_12_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram747_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram749_run box27686_12_gram749_left_eq box27686_12_gram749_right_eq box27686_12_gram750_checked box27686_12_gram751_checked

def box27686_12_gram747 : Tree 12 := .split 2 0x84717031 1 10 (89861023753827) box27686_12_gram748 box27686_12_gram749
theorem box27686_12_gram747_checked : box27686_12_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram746_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram747_run box27686_12_gram747_left_eq box27686_12_gram747_right_eq box27686_12_gram748_checked box27686_12_gram749_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
