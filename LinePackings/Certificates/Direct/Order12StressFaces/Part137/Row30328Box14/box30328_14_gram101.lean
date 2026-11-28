module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram59_right.bind (run row30328Orientation.signs 7 0x72a6a8b7a6b787b5ba7575a665b7))).map Grid.toRows)
private def box30328_14_gram101_run0 : Option (Grid 12) := box30328_14_gram101_run0Rows.map Grid.ofRows
private theorem box30328_14_gram101_run0_eq : (box30328_14_gram59_right.bind (run row30328Orientation.signs 7 0x72a6a8b7a6b787b5ba7575a665b7)) = box30328_14_gram101_run0 := by decide +kernel

private theorem box30328_14_gram101_run : box30328_14_gram59_right.bind (run row30328Orientation.signs 7 0x72a6a8b7a6b787b5ba7575a665b7) = box30328_14_gram101_run0 :=
  box30328_14_gram101_run0_eq

private def box30328_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram101_run0 0 0 0 7 (160205639698576) false).map Grid.toRows)
private def box30328_14_gram101_left : Option (Grid 12) := box30328_14_gram101_leftRows.map Grid.ofRows
private theorem box30328_14_gram101_left_eq : splitChild? row30328Orientation.signs box30328_14_gram101_run0 0 0 0 7 (160205639698576) false = box30328_14_gram101_left := by decide +kernel

private def box30328_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram101_run0 0 0 0 7 (160205639698576) true).map Grid.toRows)
private def box30328_14_gram101_right : Option (Grid 12) := box30328_14_gram101_rightRows.map Grid.ofRows
private theorem box30328_14_gram101_right_eq : splitChild? row30328Orientation.signs box30328_14_gram101_run0 0 0 0 7 (160205639698576) true = box30328_14_gram101_right := by decide +kernel

private def box30328_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram101_left.bind (run row30328Orientation.signs 2 0x8073a072))).map Grid.toRows)
private def box30328_14_gram102_run0 : Option (Grid 12) := box30328_14_gram102_run0Rows.map Grid.ofRows
private theorem box30328_14_gram102_run0_eq : (box30328_14_gram101_left.bind (run row30328Orientation.signs 2 0x8073a072)) = box30328_14_gram102_run0 := by decide +kernel

private theorem box30328_14_gram102_run : box30328_14_gram101_left.bind (run row30328Orientation.signs 2 0x8073a072) = box30328_14_gram102_run0 :=
  box30328_14_gram102_run0_eq

private def box30328_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram102_run0 0 0 0 5 (67499614214712) false).map Grid.toRows)
private def box30328_14_gram102_left : Option (Grid 12) := box30328_14_gram102_leftRows.map Grid.ofRows
private theorem box30328_14_gram102_left_eq : splitChild? row30328Orientation.signs box30328_14_gram102_run0 0 0 0 5 (67499614214712) false = box30328_14_gram102_left := by decide +kernel

private def box30328_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram102_run0 0 0 0 5 (67499614214712) true).map Grid.toRows)
private def box30328_14_gram102_right : Option (Grid 12) := box30328_14_gram102_rightRows.map Grid.ofRows
private theorem box30328_14_gram102_right_eq : splitChild? row30328Orientation.signs box30328_14_gram102_run0 0 0 0 5 (67499614214712) true = box30328_14_gram102_right := by decide +kernel

private def box30328_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram102_left.bind (run row30328Orientation.signs 12 0x8750873080b7b0a7a0857085a87570838073b05185708750))).map Grid.toRows)
private def box30328_14_gram103_run0 : Option (Grid 12) := box30328_14_gram103_run0Rows.map Grid.ofRows
private theorem box30328_14_gram103_run0_eq : (box30328_14_gram102_left.bind (run row30328Orientation.signs 12 0x8750873080b7b0a7a0857085a87570838073b05185708750)) = box30328_14_gram103_run0 := by decide +kernel

private theorem box30328_14_gram103_run : box30328_14_gram102_left.bind (run row30328Orientation.signs 12 0x8750873080b7b0a7a0857085a87570838073b05185708750) = box30328_14_gram103_run0 :=
  box30328_14_gram103_run0_eq

def box30328_14_gram103 : Tree 12 := .close 12 0x8750873080b7b0a7a0857085a87570838073b05185708750
private theorem box30328_14_gram103_checked : box30328_14_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram103_run (by decide +kernel)

private def box30328_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram102_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_14_gram104_run0 : Option (Grid 12) := box30328_14_gram104_run0Rows.map Grid.ofRows
private theorem box30328_14_gram104_run0_eq : (box30328_14_gram102_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_14_gram104_run0 := by decide +kernel

private theorem box30328_14_gram104_run : box30328_14_gram102_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_14_gram104_run0 :=
  box30328_14_gram104_run0_eq

private def box30328_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram104_run0 0 0 5 7 (-79312008655667) false).map Grid.toRows)
private def box30328_14_gram104_left : Option (Grid 12) := box30328_14_gram104_leftRows.map Grid.ofRows
private theorem box30328_14_gram104_left_eq : splitChild? row30328Orientation.signs box30328_14_gram104_run0 0 0 5 7 (-79312008655667) false = box30328_14_gram104_left := by decide +kernel

private def box30328_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram104_run0 0 0 5 7 (-79312008655667) true).map Grid.toRows)
private def box30328_14_gram104_right : Option (Grid 12) := box30328_14_gram104_rightRows.map Grid.ofRows
private theorem box30328_14_gram104_right_eq : splitChild? row30328Orientation.signs box30328_14_gram104_run0 0 0 5 7 (-79312008655667) true = box30328_14_gram104_right := by decide +kernel

private def box30328_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram104_left.bind (run row30328Orientation.signs 10 0x85735380875053203210318080738750807387b5))).map Grid.toRows)
private def box30328_14_gram105_run0 : Option (Grid 12) := box30328_14_gram105_run0Rows.map Grid.ofRows
private theorem box30328_14_gram105_run0_eq : (box30328_14_gram104_left.bind (run row30328Orientation.signs 10 0x85735380875053203210318080738750807387b5)) = box30328_14_gram105_run0 := by decide +kernel

private theorem box30328_14_gram105_run : box30328_14_gram104_left.bind (run row30328Orientation.signs 10 0x85735380875053203210318080738750807387b5) = box30328_14_gram105_run0 :=
  box30328_14_gram105_run0_eq

def box30328_14_gram105 : Tree 12 := .close 10 0x85735380875053203210318080738750807387b5
private theorem box30328_14_gram105_checked : box30328_14_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram104_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram105_run (by decide +kernel)

private def box30328_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram104_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_14_gram106_run0 : Option (Grid 12) := box30328_14_gram106_run0Rows.map Grid.ofRows
private theorem box30328_14_gram106_run0_eq : (box30328_14_gram104_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_14_gram106_run0 := by decide +kernel

private theorem box30328_14_gram106_run : box30328_14_gram104_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_14_gram106_run0 :=
  box30328_14_gram106_run0_eq

def box30328_14_gram106 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_14_gram106_checked : box30328_14_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram106_run (by decide +kernel)

def box30328_14_gram104 : Tree 12 := .split 1 0x2150 5 7 (-79312008655667) box30328_14_gram105 box30328_14_gram106
private theorem box30328_14_gram104_checked : box30328_14_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram104_run box30328_14_gram104_left_eq box30328_14_gram104_right_eq box30328_14_gram105_checked box30328_14_gram106_checked

def box30328_14_gram102 : Tree 12 := .split 2 0x8073a072 0 5 (67499614214712) box30328_14_gram103 box30328_14_gram104
private theorem box30328_14_gram102_checked : box30328_14_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram102_run box30328_14_gram102_left_eq box30328_14_gram102_right_eq box30328_14_gram103_checked box30328_14_gram104_checked

private def box30328_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram101_right.bind (run row30328Orientation.signs 16 0xa32032a7a273a073a372a07232707230a32032a772a6a073a672a37232707230))).map Grid.toRows)
private def box30328_14_gram107_run0 : Option (Grid 12) := box30328_14_gram107_run0Rows.map Grid.ofRows
private theorem box30328_14_gram107_run0_eq : (box30328_14_gram101_right.bind (run row30328Orientation.signs 16 0xa32032a7a273a073a372a07232707230a32032a772a6a073a672a37232707230)) = box30328_14_gram107_run0 := by decide +kernel

private theorem box30328_14_gram107_run : box30328_14_gram101_right.bind (run row30328Orientation.signs 16 0xa32032a7a273a073a372a07232707230a32032a772a6a073a672a37232707230) = box30328_14_gram107_run0 :=
  box30328_14_gram107_run0_eq

def box30328_14_gram107 : Tree 12 := .close 16 0xa32032a7a273a073a372a07232707230a32032a772a6a073a672a37232707230
private theorem box30328_14_gram107_checked : box30328_14_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram107_run (by decide +kernel)

def box30328_14_gram101 : Tree 12 := .split 7 0x72a6a8b7a6b787b5ba7575a665b7 0 7 (160205639698576) box30328_14_gram102 box30328_14_gram107
theorem box30328_14_gram101_checked : box30328_14_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram101_run box30328_14_gram101_left_eq box30328_14_gram101_right_eq box30328_14_gram102_checked box30328_14_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
