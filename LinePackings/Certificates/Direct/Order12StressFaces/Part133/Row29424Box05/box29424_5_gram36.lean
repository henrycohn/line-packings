module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.Bounds

/-! # Gram checks for row 29424 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram8_right.bind (run row29424Orientation.signs 2 0x60317642))).map Grid.toRows)
private def box29424_5_gram36_run0 : Option (Grid 12) := box29424_5_gram36_run0Rows.map Grid.ofRows
private theorem box29424_5_gram36_run0_eq : (box29424_5_gram8_right.bind (run row29424Orientation.signs 2 0x60317642)) = box29424_5_gram36_run0 := by decide +kernel

private theorem box29424_5_gram36_run : box29424_5_gram8_right.bind (run row29424Orientation.signs 2 0x60317642) = box29424_5_gram36_run0 :=
  box29424_5_gram36_run0_eq

private def box29424_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram36_run0 0 0 0 8 (161815283517271) false).map Grid.toRows)
private def box29424_5_gram36_left : Option (Grid 12) := box29424_5_gram36_leftRows.map Grid.ofRows
private theorem box29424_5_gram36_left_eq : splitChild? row29424Orientation.signs box29424_5_gram36_run0 0 0 0 8 (161815283517271) false = box29424_5_gram36_left := by decide +kernel

private def box29424_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram36_run0 0 0 0 8 (161815283517271) true).map Grid.toRows)
private def box29424_5_gram36_right : Option (Grid 12) := box29424_5_gram36_rightRows.map Grid.ofRows
private theorem box29424_5_gram36_right_eq : splitChild? row29424Orientation.signs box29424_5_gram36_run0 0 0 0 8 (161815283517271) true = box29424_5_gram36_right := by decide +kernel

private def box29424_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram36_left.bind (run row29424Orientation.signs 7 0x7062607470622170607470626074))).map Grid.toRows)
private def box29424_5_gram37_run0 : Option (Grid 12) := box29424_5_gram37_run0Rows.map Grid.ofRows
private theorem box29424_5_gram37_run0_eq : (box29424_5_gram36_left.bind (run row29424Orientation.signs 7 0x7062607470622170607470626074)) = box29424_5_gram37_run0 := by decide +kernel

private theorem box29424_5_gram37_run : box29424_5_gram36_left.bind (run row29424Orientation.signs 7 0x7062607470622170607470626074) = box29424_5_gram37_run0 :=
  box29424_5_gram37_run0_eq

private def box29424_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram37_run0 0 0 2 4 (-60466899453941) false).map Grid.toRows)
private def box29424_5_gram37_left : Option (Grid 12) := box29424_5_gram37_leftRows.map Grid.ofRows
private theorem box29424_5_gram37_left_eq : splitChild? row29424Orientation.signs box29424_5_gram37_run0 0 0 2 4 (-60466899453941) false = box29424_5_gram37_left := by decide +kernel

private def box29424_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram37_run0 0 0 2 4 (-60466899453941) true).map Grid.toRows)
private def box29424_5_gram37_right : Option (Grid 12) := box29424_5_gram37_rightRows.map Grid.ofRows
private theorem box29424_5_gram37_right_eq : splitChild? row29424Orientation.signs box29424_5_gram37_run0 0 0 2 4 (-60466899453941) true = box29424_5_gram37_right := by decide +kernel

private def box29424_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram37_left.bind (run row29424Orientation.signs 6 0x312032403241214021747140))).map Grid.toRows)
private def box29424_5_gram38_run0 : Option (Grid 12) := box29424_5_gram38_run0Rows.map Grid.ofRows
private theorem box29424_5_gram38_run0_eq : (box29424_5_gram37_left.bind (run row29424Orientation.signs 6 0x312032403241214021747140)) = box29424_5_gram38_run0 := by decide +kernel

private theorem box29424_5_gram38_run : box29424_5_gram37_left.bind (run row29424Orientation.signs 6 0x312032403241214021747140) = box29424_5_gram38_run0 :=
  box29424_5_gram38_run0_eq

def box29424_5_gram38 : Tree 12 := .close 6 0x312032403241214021747140
private theorem box29424_5_gram38_checked : box29424_5_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram38_run (by decide +kernel)

private def box29424_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram37_right.bind (run row29424Orientation.signs 4 0x4321324021403210))).map Grid.toRows)
private def box29424_5_gram39_run0 : Option (Grid 12) := box29424_5_gram39_run0Rows.map Grid.ofRows
private theorem box29424_5_gram39_run0_eq : (box29424_5_gram37_right.bind (run row29424Orientation.signs 4 0x4321324021403210)) = box29424_5_gram39_run0 := by decide +kernel

private theorem box29424_5_gram39_run : box29424_5_gram37_right.bind (run row29424Orientation.signs 4 0x4321324021403210) = box29424_5_gram39_run0 :=
  box29424_5_gram39_run0_eq

def box29424_5_gram39 : Tree 12 := .close 4 0x4321324021403210
private theorem box29424_5_gram39_checked : box29424_5_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram39_run (by decide +kernel)

def box29424_5_gram37 : Tree 12 := .split 7 0x7062607470622170607470626074 2 4 (-60466899453941) box29424_5_gram38 box29424_5_gram39
private theorem box29424_5_gram37_checked : box29424_5_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram37_run box29424_5_gram37_left_eq box29424_5_gram37_right_eq box29424_5_gram38_checked box29424_5_gram39_checked

private def box29424_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram36_right.bind (run row29424Orientation.signs 7 0x7062607470622170607470626074))).map Grid.toRows)
private def box29424_5_gram40_run0 : Option (Grid 12) := box29424_5_gram40_run0Rows.map Grid.ofRows
private theorem box29424_5_gram40_run0_eq : (box29424_5_gram36_right.bind (run row29424Orientation.signs 7 0x7062607470622170607470626074)) = box29424_5_gram40_run0 := by decide +kernel

private theorem box29424_5_gram40_run : box29424_5_gram36_right.bind (run row29424Orientation.signs 7 0x7062607470622170607470626074) = box29424_5_gram40_run0 :=
  box29424_5_gram40_run0_eq

private def box29424_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram40_run0 0 0 2 4 (-60466899453941) false).map Grid.toRows)
private def box29424_5_gram40_left : Option (Grid 12) := box29424_5_gram40_leftRows.map Grid.ofRows
private theorem box29424_5_gram40_left_eq : splitChild? row29424Orientation.signs box29424_5_gram40_run0 0 0 2 4 (-60466899453941) false = box29424_5_gram40_left := by decide +kernel

private def box29424_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram40_run0 0 0 2 4 (-60466899453941) true).map Grid.toRows)
private def box29424_5_gram40_right : Option (Grid 12) := box29424_5_gram40_rightRows.map Grid.ofRows
private theorem box29424_5_gram40_right_eq : splitChild? row29424Orientation.signs box29424_5_gram40_run0 0 0 2 4 (-60466899453941) true = box29424_5_gram40_right := by decide +kernel

private def box29424_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram40_left.bind (run row29424Orientation.signs 6 0x312032403241214021747140))).map Grid.toRows)
private def box29424_5_gram41_run0 : Option (Grid 12) := box29424_5_gram41_run0Rows.map Grid.ofRows
private theorem box29424_5_gram41_run0_eq : (box29424_5_gram40_left.bind (run row29424Orientation.signs 6 0x312032403241214021747140)) = box29424_5_gram41_run0 := by decide +kernel

private theorem box29424_5_gram41_run : box29424_5_gram40_left.bind (run row29424Orientation.signs 6 0x312032403241214021747140) = box29424_5_gram41_run0 :=
  box29424_5_gram41_run0_eq

def box29424_5_gram41 : Tree 12 := .close 6 0x312032403241214021747140
private theorem box29424_5_gram41_checked : box29424_5_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram41_run (by decide +kernel)

private def box29424_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram40_right.bind (run row29424Orientation.signs 4 0x4321324021403210))).map Grid.toRows)
private def box29424_5_gram42_run0 : Option (Grid 12) := box29424_5_gram42_run0Rows.map Grid.ofRows
private theorem box29424_5_gram42_run0_eq : (box29424_5_gram40_right.bind (run row29424Orientation.signs 4 0x4321324021403210)) = box29424_5_gram42_run0 := by decide +kernel

private theorem box29424_5_gram42_run : box29424_5_gram40_right.bind (run row29424Orientation.signs 4 0x4321324021403210) = box29424_5_gram42_run0 :=
  box29424_5_gram42_run0_eq

def box29424_5_gram42 : Tree 12 := .close 4 0x4321324021403210
private theorem box29424_5_gram42_checked : box29424_5_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram42_run (by decide +kernel)

def box29424_5_gram40 : Tree 12 := .split 7 0x7062607470622170607470626074 2 4 (-60466899453941) box29424_5_gram41 box29424_5_gram42
private theorem box29424_5_gram40_checked : box29424_5_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram40_run box29424_5_gram40_left_eq box29424_5_gram40_right_eq box29424_5_gram41_checked box29424_5_gram42_checked

def box29424_5_gram36 : Tree 12 := .split 2 0x60317642 0 8 (161815283517271) box29424_5_gram37 box29424_5_gram40
theorem box29424_5_gram36_checked : box29424_5_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram36_run box29424_5_gram36_left_eq box29424_5_gram36_right_eq box29424_5_gram37_checked box29424_5_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
