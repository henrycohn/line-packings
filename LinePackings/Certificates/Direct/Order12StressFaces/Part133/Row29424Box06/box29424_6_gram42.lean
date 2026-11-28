module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.Bounds

/-! # Gram checks for row 29424 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram10_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_6_gram42_run0 : Option (Grid 12) := box29424_6_gram42_run0Rows.map Grid.ofRows
private theorem box29424_6_gram42_run0_eq : (box29424_6_gram10_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_6_gram42_run0 := by decide +kernel

private theorem box29424_6_gram42_run : box29424_6_gram10_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_6_gram42_run0 :=
  box29424_6_gram42_run0_eq

private def box29424_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram42_run0 0 0 0 8 (162907204050116) false).map Grid.toRows)
private def box29424_6_gram42_left : Option (Grid 12) := box29424_6_gram42_leftRows.map Grid.ofRows
private theorem box29424_6_gram42_left_eq : splitChild? row29424Orientation.signs box29424_6_gram42_run0 0 0 0 8 (162907204050116) false = box29424_6_gram42_left := by decide +kernel

private def box29424_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram42_run0 0 0 0 8 (162907204050116) true).map Grid.toRows)
private def box29424_6_gram42_right : Option (Grid 12) := box29424_6_gram42_rightRows.map Grid.ofRows
private theorem box29424_6_gram42_right_eq : splitChild? row29424Orientation.signs box29424_6_gram42_run0 0 0 0 8 (162907204050116) true = box29424_6_gram42_right := by decide +kernel

private def box29424_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram42_left.bind (run row29424Orientation.signs 11 0x71403210706221706074706260747062607460316174))).map Grid.toRows)
private def box29424_6_gram43_run0 : Option (Grid 12) := box29424_6_gram43_run0Rows.map Grid.ofRows
private theorem box29424_6_gram43_run0_eq : (box29424_6_gram42_left.bind (run row29424Orientation.signs 11 0x71403210706221706074706260747062607460316174)) = box29424_6_gram43_run0 := by decide +kernel

private theorem box29424_6_gram43_run : box29424_6_gram42_left.bind (run row29424Orientation.signs 11 0x71403210706221706074706260747062607460316174) = box29424_6_gram43_run0 :=
  box29424_6_gram43_run0_eq

private def box29424_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram43_run0 0 0 2 4 (-61075023783178) false).map Grid.toRows)
private def box29424_6_gram43_left : Option (Grid 12) := box29424_6_gram43_leftRows.map Grid.ofRows
private theorem box29424_6_gram43_left_eq : splitChild? row29424Orientation.signs box29424_6_gram43_run0 0 0 2 4 (-61075023783178) false = box29424_6_gram43_left := by decide +kernel

private def box29424_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram43_run0 0 0 2 4 (-61075023783178) true).map Grid.toRows)
private def box29424_6_gram43_right : Option (Grid 12) := box29424_6_gram43_rightRows.map Grid.ofRows
private theorem box29424_6_gram43_right_eq : splitChild? row29424Orientation.signs box29424_6_gram43_run0 0 0 2 4 (-61075023783178) true = box29424_6_gram43_right := by decide +kernel

private def box29424_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram43_left.bind (run row29424Orientation.signs 5 0x31203240324121402174))).map Grid.toRows)
private def box29424_6_gram44_run0 : Option (Grid 12) := box29424_6_gram44_run0Rows.map Grid.ofRows
private theorem box29424_6_gram44_run0_eq : (box29424_6_gram43_left.bind (run row29424Orientation.signs 5 0x31203240324121402174)) = box29424_6_gram44_run0 := by decide +kernel

private theorem box29424_6_gram44_run : box29424_6_gram43_left.bind (run row29424Orientation.signs 5 0x31203240324121402174) = box29424_6_gram44_run0 :=
  box29424_6_gram44_run0_eq

def box29424_6_gram44 : Tree 12 := .close 5 0x31203240324121402174
private theorem box29424_6_gram44_checked : box29424_6_gram44.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram44_run (by decide +kernel)

private def box29424_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram43_right.bind (run row29424Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29424_6_gram45_run0 : Option (Grid 12) := box29424_6_gram45_run0Rows.map Grid.ofRows
private theorem box29424_6_gram45_run0_eq : (box29424_6_gram43_right.bind (run row29424Orientation.signs 3 0x432132402140)) = box29424_6_gram45_run0 := by decide +kernel

private theorem box29424_6_gram45_run : box29424_6_gram43_right.bind (run row29424Orientation.signs 3 0x432132402140) = box29424_6_gram45_run0 :=
  box29424_6_gram45_run0_eq

def box29424_6_gram45 : Tree 12 := .close 3 0x432132402140
private theorem box29424_6_gram45_checked : box29424_6_gram45.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram45_run (by decide +kernel)

def box29424_6_gram43 : Tree 12 := .split 11 0x71403210706221706074706260747062607460316174 2 4 (-61075023783178) box29424_6_gram44 box29424_6_gram45
private theorem box29424_6_gram43_checked : box29424_6_gram43.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram43_run box29424_6_gram43_left_eq box29424_6_gram43_right_eq box29424_6_gram44_checked box29424_6_gram45_checked

private def box29424_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram42_right.bind (run row29424Orientation.signs 11 0x71403210706221706074706260747062607460316174))).map Grid.toRows)
private def box29424_6_gram46_run0 : Option (Grid 12) := box29424_6_gram46_run0Rows.map Grid.ofRows
private theorem box29424_6_gram46_run0_eq : (box29424_6_gram42_right.bind (run row29424Orientation.signs 11 0x71403210706221706074706260747062607460316174)) = box29424_6_gram46_run0 := by decide +kernel

private theorem box29424_6_gram46_run : box29424_6_gram42_right.bind (run row29424Orientation.signs 11 0x71403210706221706074706260747062607460316174) = box29424_6_gram46_run0 :=
  box29424_6_gram46_run0_eq

private def box29424_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram46_run0 0 0 2 4 (-61075023783178) false).map Grid.toRows)
private def box29424_6_gram46_left : Option (Grid 12) := box29424_6_gram46_leftRows.map Grid.ofRows
private theorem box29424_6_gram46_left_eq : splitChild? row29424Orientation.signs box29424_6_gram46_run0 0 0 2 4 (-61075023783178) false = box29424_6_gram46_left := by decide +kernel

private def box29424_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram46_run0 0 0 2 4 (-61075023783178) true).map Grid.toRows)
private def box29424_6_gram46_right : Option (Grid 12) := box29424_6_gram46_rightRows.map Grid.ofRows
private theorem box29424_6_gram46_right_eq : splitChild? row29424Orientation.signs box29424_6_gram46_run0 0 0 2 4 (-61075023783178) true = box29424_6_gram46_right := by decide +kernel

private def box29424_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram46_left.bind (run row29424Orientation.signs 5 0x31203240324121402174))).map Grid.toRows)
private def box29424_6_gram47_run0 : Option (Grid 12) := box29424_6_gram47_run0Rows.map Grid.ofRows
private theorem box29424_6_gram47_run0_eq : (box29424_6_gram46_left.bind (run row29424Orientation.signs 5 0x31203240324121402174)) = box29424_6_gram47_run0 := by decide +kernel

private theorem box29424_6_gram47_run : box29424_6_gram46_left.bind (run row29424Orientation.signs 5 0x31203240324121402174) = box29424_6_gram47_run0 :=
  box29424_6_gram47_run0_eq

def box29424_6_gram47 : Tree 12 := .close 5 0x31203240324121402174
private theorem box29424_6_gram47_checked : box29424_6_gram47.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram47_run (by decide +kernel)

private def box29424_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram46_right.bind (run row29424Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29424_6_gram48_run0 : Option (Grid 12) := box29424_6_gram48_run0Rows.map Grid.ofRows
private theorem box29424_6_gram48_run0_eq : (box29424_6_gram46_right.bind (run row29424Orientation.signs 3 0x432132402140)) = box29424_6_gram48_run0 := by decide +kernel

private theorem box29424_6_gram48_run : box29424_6_gram46_right.bind (run row29424Orientation.signs 3 0x432132402140) = box29424_6_gram48_run0 :=
  box29424_6_gram48_run0_eq

def box29424_6_gram48 : Tree 12 := .close 3 0x432132402140
private theorem box29424_6_gram48_checked : box29424_6_gram48.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram48_run (by decide +kernel)

def box29424_6_gram46 : Tree 12 := .split 11 0x71403210706221706074706260747062607460316174 2 4 (-61075023783178) box29424_6_gram47 box29424_6_gram48
private theorem box29424_6_gram46_checked : box29424_6_gram46.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram46_run box29424_6_gram46_left_eq box29424_6_gram46_right_eq box29424_6_gram47_checked box29424_6_gram48_checked

def box29424_6_gram42 : Tree 12 := .split 1 0x7642 0 8 (162907204050116) box29424_6_gram43 box29424_6_gram46
theorem box29424_6_gram42_checked : box29424_6_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram42_run box29424_6_gram42_left_eq box29424_6_gram42_right_eq box29424_6_gram43_checked box29424_6_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
