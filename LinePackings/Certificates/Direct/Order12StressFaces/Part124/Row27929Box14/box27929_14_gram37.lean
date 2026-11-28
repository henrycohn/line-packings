module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

/-! # Gram checks for row 27929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27929_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram36_left.bind (run row27929Orientation.signs 1 0x7681))).map Grid.toRows)
private def box27929_14_gram37_run0 : Option (Grid 12) := box27929_14_gram37_run0Rows.map Grid.ofRows
private theorem box27929_14_gram37_run0_eq : (box27929_14_gram36_left.bind (run row27929Orientation.signs 1 0x7681)) = box27929_14_gram37_run0 := by decide +kernel

private theorem box27929_14_gram37_run : box27929_14_gram36_left.bind (run row27929Orientation.signs 1 0x7681) = box27929_14_gram37_run0 :=
  box27929_14_gram37_run0_eq

private def box27929_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram37_run0 0 0 3 7 (55747005335960) false).map Grid.toRows)
private def box27929_14_gram37_left : Option (Grid 12) := box27929_14_gram37_leftRows.map Grid.ofRows
private theorem box27929_14_gram37_left_eq : splitChild? row27929Orientation.signs box27929_14_gram37_run0 0 0 3 7 (55747005335960) false = box27929_14_gram37_left := by decide +kernel

private def box27929_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram37_run0 0 0 3 7 (55747005335960) true).map Grid.toRows)
private def box27929_14_gram37_right : Option (Grid 12) := box27929_14_gram37_rightRows.map Grid.ofRows
private theorem box27929_14_gram37_right_eq : splitChild? row27929Orientation.signs box27929_14_gram37_run0 0 0 3 7 (55747005335960) true = box27929_14_gram37_right := by decide +kernel

private theorem box27929_14_gram38_run : box27929_14_gram37_left.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram37_left :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram37_left

private def box27929_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram37_left 0 0 0 7 (120947741550420) false).map Grid.toRows)
private def box27929_14_gram38_left : Option (Grid 12) := box27929_14_gram38_leftRows.map Grid.ofRows
private theorem box27929_14_gram38_left_eq : splitChild? row27929Orientation.signs box27929_14_gram37_left 0 0 0 7 (120947741550420) false = box27929_14_gram38_left := by decide +kernel

private def box27929_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram37_left 0 0 0 7 (120947741550420) true).map Grid.toRows)
private def box27929_14_gram38_right : Option (Grid 12) := box27929_14_gram38_rightRows.map Grid.ofRows
private theorem box27929_14_gram38_right_eq : splitChild? row27929Orientation.signs box27929_14_gram37_left 0 0 0 7 (120947741550420) true = box27929_14_gram38_right := by decide +kernel

private theorem box27929_14_gram39_run : box27929_14_gram38_left.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram38_left :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram38_left

private def box27929_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram38_left 0 0 3 7 (44750444456426) false).map Grid.toRows)
private def box27929_14_gram39_left : Option (Grid 12) := box27929_14_gram39_leftRows.map Grid.ofRows
private theorem box27929_14_gram39_left_eq : splitChild? row27929Orientation.signs box27929_14_gram38_left 0 0 3 7 (44750444456426) false = box27929_14_gram39_left := by decide +kernel

private def box27929_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram38_left 0 0 3 7 (44750444456426) true).map Grid.toRows)
private def box27929_14_gram39_right : Option (Grid 12) := box27929_14_gram39_rightRows.map Grid.ofRows
private theorem box27929_14_gram39_right_eq : splitChild? row27929Orientation.signs box27929_14_gram38_left 0 0 3 7 (44750444456426) true = box27929_14_gram39_right := by decide +kernel

private def box27929_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram39_left.bind (run row27929Orientation.signs 8 0x43b7b470b387b0878093978390738073))).map Grid.toRows)
private def box27929_14_gram40_run0 : Option (Grid 12) := box27929_14_gram40_run0Rows.map Grid.ofRows
private theorem box27929_14_gram40_run0_eq : (box27929_14_gram39_left.bind (run row27929Orientation.signs 8 0x43b7b470b387b0878093978390738073)) = box27929_14_gram40_run0 := by decide +kernel

private theorem box27929_14_gram40_run : box27929_14_gram39_left.bind (run row27929Orientation.signs 8 0x43b7b470b387b0878093978390738073) = box27929_14_gram40_run0 :=
  box27929_14_gram40_run0_eq

private def box27929_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram40_run0 0 0 0 7 (113069226675950) false).map Grid.toRows)
private def box27929_14_gram40_left : Option (Grid 12) := box27929_14_gram40_leftRows.map Grid.ofRows
private theorem box27929_14_gram40_left_eq : splitChild? row27929Orientation.signs box27929_14_gram40_run0 0 0 0 7 (113069226675950) false = box27929_14_gram40_left := by decide +kernel

private def box27929_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram40_run0 0 0 0 7 (113069226675950) true).map Grid.toRows)
private def box27929_14_gram40_right : Option (Grid 12) := box27929_14_gram40_rightRows.map Grid.ofRows
private theorem box27929_14_gram40_right_eq : splitChild? row27929Orientation.signs box27929_14_gram40_run0 0 0 0 7 (113069226675950) true = box27929_14_gram40_right := by decide +kernel

private def box27929_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram40_left.bind (run row27929Orientation.signs 18 0x61a9a174a793a341a19661a9a174a793a341a19661b5b673b17391737632437132707130))).map Grid.toRows)
private def box27929_14_gram41_run0 : Option (Grid 12) := box27929_14_gram41_run0Rows.map Grid.ofRows
private theorem box27929_14_gram41_run0_eq : (box27929_14_gram40_left.bind (run row27929Orientation.signs 18 0x61a9a174a793a341a19661a9a174a793a341a19661b5b673b17391737632437132707130)) = box27929_14_gram41_run0 := by decide +kernel

private theorem box27929_14_gram41_run : box27929_14_gram40_left.bind (run row27929Orientation.signs 18 0x61a9a174a793a341a19661a9a174a793a341a19661b5b673b17391737632437132707130) = box27929_14_gram41_run0 :=
  box27929_14_gram41_run0_eq

private def box27929_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram41_run0 0 0 3 7 (39252164016659) false).map Grid.toRows)
private def box27929_14_gram41_left : Option (Grid 12) := box27929_14_gram41_leftRows.map Grid.ofRows
private theorem box27929_14_gram41_left_eq : splitChild? row27929Orientation.signs box27929_14_gram41_run0 0 0 3 7 (39252164016659) false = box27929_14_gram41_left := by decide +kernel

private def box27929_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram41_run0 0 0 3 7 (39252164016659) true).map Grid.toRows)
private def box27929_14_gram41_right : Option (Grid 12) := box27929_14_gram41_rightRows.map Grid.ofRows
private theorem box27929_14_gram41_right_eq : splitChild? row27929Orientation.signs box27929_14_gram41_run0 0 0 3 7 (39252164016659) true = box27929_14_gram41_right := by decide +kernel

private def box27929_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram41_left.bind (run row27929Orientation.signs 11 0x91a6a19661b5a174a793b673b1739173763232707130))).map Grid.toRows)
private def box27929_14_gram42_run0 : Option (Grid 12) := box27929_14_gram42_run0Rows.map Grid.ofRows
private theorem box27929_14_gram42_run0_eq : (box27929_14_gram41_left.bind (run row27929Orientation.signs 11 0x91a6a19661b5a174a793b673b1739173763232707130)) = box27929_14_gram42_run0 := by decide +kernel

private theorem box27929_14_gram42_run : box27929_14_gram41_left.bind (run row27929Orientation.signs 11 0x91a6a19661b5a174a793b673b1739173763232707130) = box27929_14_gram42_run0 :=
  box27929_14_gram42_run0_eq

def box27929_14_gram42 : Tree 12 := .close 11 0x91a6a19661b5a174a793b673b1739173763232707130
private theorem box27929_14_gram42_checked : box27929_14_gram42.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram42_run (by decide +kernel)

private def box27929_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram41_right.bind (run row27929Orientation.signs 9 0x71a661b5a174a7939783b673b173a7417130))).map Grid.toRows)
private def box27929_14_gram43_run0 : Option (Grid 12) := box27929_14_gram43_run0Rows.map Grid.ofRows
private theorem box27929_14_gram43_run0_eq : (box27929_14_gram41_right.bind (run row27929Orientation.signs 9 0x71a661b5a174a7939783b673b173a7417130)) = box27929_14_gram43_run0 := by decide +kernel

private theorem box27929_14_gram43_run : box27929_14_gram41_right.bind (run row27929Orientation.signs 9 0x71a661b5a174a7939783b673b173a7417130) = box27929_14_gram43_run0 :=
  box27929_14_gram43_run0_eq

def box27929_14_gram43 : Tree 12 := .close 9 0x71a661b5a174a7939783b673b173a7417130
private theorem box27929_14_gram43_checked : box27929_14_gram43.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram43_run (by decide +kernel)

def box27929_14_gram41 : Tree 12 := .split 18 0x61a9a174a793a341a19661a9a174a793a341a19661b5b673b17391737632437132707130 3 7 (39252164016659) box27929_14_gram42 box27929_14_gram43
private theorem box27929_14_gram41_checked : box27929_14_gram41.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram41_run box27929_14_gram41_left_eq box27929_14_gram41_right_eq box27929_14_gram42_checked box27929_14_gram43_checked

private def box27929_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram40_right.bind (run row27929Orientation.signs 23 0xa341a19661b5b67363a961a9a174a793a341a19661a9a174a793a341a19661b5b673b17391737632437132707130))).map Grid.toRows)
private def box27929_14_gram44_run0 : Option (Grid 12) := box27929_14_gram44_run0Rows.map Grid.ofRows
private theorem box27929_14_gram44_run0_eq : (box27929_14_gram40_right.bind (run row27929Orientation.signs 23 0xa341a19661b5b67363a961a9a174a793a341a19661a9a174a793a341a19661b5b673b17391737632437132707130)) = box27929_14_gram44_run0 := by decide +kernel

private theorem box27929_14_gram44_run : box27929_14_gram40_right.bind (run row27929Orientation.signs 23 0xa341a19661b5b67363a961a9a174a793a341a19661a9a174a793a341a19661b5b673b17391737632437132707130) = box27929_14_gram44_run0 :=
  box27929_14_gram44_run0_eq

private def box27929_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram44_run0 0 0 3 7 (39252164016659) false).map Grid.toRows)
private def box27929_14_gram44_left : Option (Grid 12) := box27929_14_gram44_leftRows.map Grid.ofRows
private theorem box27929_14_gram44_left_eq : splitChild? row27929Orientation.signs box27929_14_gram44_run0 0 0 3 7 (39252164016659) false = box27929_14_gram44_left := by decide +kernel

private def box27929_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram44_run0 0 0 3 7 (39252164016659) true).map Grid.toRows)
private def box27929_14_gram44_right : Option (Grid 12) := box27929_14_gram44_rightRows.map Grid.ofRows
private theorem box27929_14_gram44_right_eq : splitChild? row27929Orientation.signs box27929_14_gram44_run0 0 0 3 7 (39252164016659) true = box27929_14_gram44_right := by decide +kernel

private def box27929_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram44_left.bind (run row27929Orientation.signs 12 0x61a991a6a19661b5a174a793b673b1739173763232707130))).map Grid.toRows)
private def box27929_14_gram45_run0 : Option (Grid 12) := box27929_14_gram45_run0Rows.map Grid.ofRows
private theorem box27929_14_gram45_run0_eq : (box27929_14_gram44_left.bind (run row27929Orientation.signs 12 0x61a991a6a19661b5a174a793b673b1739173763232707130)) = box27929_14_gram45_run0 := by decide +kernel

private theorem box27929_14_gram45_run : box27929_14_gram44_left.bind (run row27929Orientation.signs 12 0x61a991a6a19661b5a174a793b673b1739173763232707130) = box27929_14_gram45_run0 :=
  box27929_14_gram45_run0_eq

def box27929_14_gram45 : Tree 12 := .close 12 0x61a991a6a19661b5a174a793b673b1739173763232707130
private theorem box27929_14_gram45_checked : box27929_14_gram45.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram45_run (by decide +kernel)

private def box27929_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram44_right.bind (run row27929Orientation.signs 10 0x91a6a19661b5a174a7939783b673b17391737130))).map Grid.toRows)
private def box27929_14_gram46_run0 : Option (Grid 12) := box27929_14_gram46_run0Rows.map Grid.ofRows
private theorem box27929_14_gram46_run0_eq : (box27929_14_gram44_right.bind (run row27929Orientation.signs 10 0x91a6a19661b5a174a7939783b673b17391737130)) = box27929_14_gram46_run0 := by decide +kernel

private theorem box27929_14_gram46_run : box27929_14_gram44_right.bind (run row27929Orientation.signs 10 0x91a6a19661b5a174a7939783b673b17391737130) = box27929_14_gram46_run0 :=
  box27929_14_gram46_run0_eq

def box27929_14_gram46 : Tree 12 := .close 10 0x91a6a19661b5a174a7939783b673b17391737130
private theorem box27929_14_gram46_checked : box27929_14_gram46.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram46_run (by decide +kernel)

def box27929_14_gram44 : Tree 12 := .split 23 0xa341a19661b5b67363a961a9a174a793a341a19661a9a174a793a341a19661b5b673b17391737632437132707130 3 7 (39252164016659) box27929_14_gram45 box27929_14_gram46
private theorem box27929_14_gram44_checked : box27929_14_gram44.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram44_run box27929_14_gram44_left_eq box27929_14_gram44_right_eq box27929_14_gram45_checked box27929_14_gram46_checked

def box27929_14_gram40 : Tree 12 := .split 8 0x43b7b470b387b0878093978390738073 0 7 (113069226675950) box27929_14_gram41 box27929_14_gram44
private theorem box27929_14_gram40_checked : box27929_14_gram40.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram40_run box27929_14_gram40_left_eq box27929_14_gram40_right_eq box27929_14_gram41_checked box27929_14_gram44_checked

private def box27929_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram39_right.bind (run row27929Orientation.signs 13 0x54a8a596a7939573857375b3b387a796a3869783867376323270))).map Grid.toRows)
private def box27929_14_gram47_run0 : Option (Grid 12) := box27929_14_gram47_run0Rows.map Grid.ofRows
private theorem box27929_14_gram47_run0_eq : (box27929_14_gram39_right.bind (run row27929Orientation.signs 13 0x54a8a596a7939573857375b3b387a796a3869783867376323270)) = box27929_14_gram47_run0 := by decide +kernel

private theorem box27929_14_gram47_run : box27929_14_gram39_right.bind (run row27929Orientation.signs 13 0x54a8a596a7939573857375b3b387a796a3869783867376323270) = box27929_14_gram47_run0 :=
  box27929_14_gram47_run0_eq

private def box27929_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram47_run0 0 0 0 7 (113069226675950) false).map Grid.toRows)
private def box27929_14_gram47_left : Option (Grid 12) := box27929_14_gram47_leftRows.map Grid.ofRows
private theorem box27929_14_gram47_left_eq : splitChild? row27929Orientation.signs box27929_14_gram47_run0 0 0 0 7 (113069226675950) false = box27929_14_gram47_left := by decide +kernel

private def box27929_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram47_run0 0 0 0 7 (113069226675950) true).map Grid.toRows)
private def box27929_14_gram47_right : Option (Grid 12) := box27929_14_gram47_rightRows.map Grid.ofRows
private theorem box27929_14_gram47_right_eq : splitChild? row27929Orientation.signs box27929_14_gram47_run0 0 0 0 7 (113069226675950) true = box27929_14_gram47_right := by decide +kernel

private def box27929_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram47_left.bind (run row27929Orientation.signs 12 0xa75475a1a751a5969576a175a174a7547632547132707130))).map Grid.toRows)
private def box27929_14_gram48_run0 : Option (Grid 12) := box27929_14_gram48_run0Rows.map Grid.ofRows
private theorem box27929_14_gram48_run0_eq : (box27929_14_gram47_left.bind (run row27929Orientation.signs 12 0xa75475a1a751a5969576a175a174a7547632547132707130)) = box27929_14_gram48_run0 := by decide +kernel

private theorem box27929_14_gram48_run : box27929_14_gram47_left.bind (run row27929Orientation.signs 12 0xa75475a1a751a5969576a175a174a7547632547132707130) = box27929_14_gram48_run0 :=
  box27929_14_gram48_run0_eq

def box27929_14_gram48 : Tree 12 := .close 12 0xa75475a1a751a5969576a175a174a7547632547132707130
private theorem box27929_14_gram48_checked : box27929_14_gram48.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram48_run (by decide +kernel)

private def box27929_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram47_right.bind (run row27929Orientation.signs 10 0x71a5a174a754a796a59695767632547132707130))).map Grid.toRows)
private def box27929_14_gram49_run0 : Option (Grid 12) := box27929_14_gram49_run0Rows.map Grid.ofRows
private theorem box27929_14_gram49_run0_eq : (box27929_14_gram47_right.bind (run row27929Orientation.signs 10 0x71a5a174a754a796a59695767632547132707130)) = box27929_14_gram49_run0 := by decide +kernel

private theorem box27929_14_gram49_run : box27929_14_gram47_right.bind (run row27929Orientation.signs 10 0x71a5a174a754a796a59695767632547132707130) = box27929_14_gram49_run0 :=
  box27929_14_gram49_run0_eq

def box27929_14_gram49 : Tree 12 := .close 10 0x71a5a174a754a796a59695767632547132707130
private theorem box27929_14_gram49_checked : box27929_14_gram49.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram49_run (by decide +kernel)

def box27929_14_gram47 : Tree 12 := .split 13 0x54a8a596a7939573857375b3b387a796a3869783867376323270 0 7 (113069226675950) box27929_14_gram48 box27929_14_gram49
private theorem box27929_14_gram47_checked : box27929_14_gram47.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram47_run box27929_14_gram47_left_eq box27929_14_gram47_right_eq box27929_14_gram48_checked box27929_14_gram49_checked

def box27929_14_gram39 : Tree 12 := .split 0 0x0 3 7 (44750444456426) box27929_14_gram40 box27929_14_gram47
private theorem box27929_14_gram39_checked : box27929_14_gram39.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram39_run box27929_14_gram39_left_eq box27929_14_gram39_right_eq box27929_14_gram40_checked box27929_14_gram47_checked

private theorem box27929_14_gram50_run : box27929_14_gram38_right.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram38_right :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram38_right

private def box27929_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram38_right 0 0 3 7 (44750444456426) false).map Grid.toRows)
private def box27929_14_gram50_left : Option (Grid 12) := box27929_14_gram50_leftRows.map Grid.ofRows
private theorem box27929_14_gram50_left_eq : splitChild? row27929Orientation.signs box27929_14_gram38_right 0 0 3 7 (44750444456426) false = box27929_14_gram50_left := by decide +kernel

private def box27929_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram38_right 0 0 3 7 (44750444456426) true).map Grid.toRows)
private def box27929_14_gram50_right : Option (Grid 12) := box27929_14_gram50_rightRows.map Grid.ofRows
private theorem box27929_14_gram50_right_eq : splitChild? row27929Orientation.signs box27929_14_gram38_right 0 0 3 7 (44750444456426) true = box27929_14_gram50_right := by decide +kernel

private def box27929_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram50_left.bind (run row27929Orientation.signs 5 0x43b7b470b387b0879783))).map Grid.toRows)
private def box27929_14_gram51_run0 : Option (Grid 12) := box27929_14_gram51_run0Rows.map Grid.ofRows
private theorem box27929_14_gram51_run0_eq : (box27929_14_gram50_left.bind (run row27929Orientation.signs 5 0x43b7b470b387b0879783)) = box27929_14_gram51_run0 := by decide +kernel

private theorem box27929_14_gram51_run : box27929_14_gram50_left.bind (run row27929Orientation.signs 5 0x43b7b470b387b0879783) = box27929_14_gram51_run0 :=
  box27929_14_gram51_run0_eq

private def box27929_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram51_run0 0 0 0 7 (128826256424889) false).map Grid.toRows)
private def box27929_14_gram51_left : Option (Grid 12) := box27929_14_gram51_leftRows.map Grid.ofRows
private theorem box27929_14_gram51_left_eq : splitChild? row27929Orientation.signs box27929_14_gram51_run0 0 0 0 7 (128826256424889) false = box27929_14_gram51_left := by decide +kernel

private def box27929_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram51_run0 0 0 0 7 (128826256424889) true).map Grid.toRows)
private def box27929_14_gram51_right : Option (Grid 12) := box27929_14_gram51_rightRows.map Grid.ofRows
private theorem box27929_14_gram51_right_eq : splitChild? row27929Orientation.signs box27929_14_gram51_run0 0 0 0 7 (128826256424889) true = box27929_14_gram51_right := by decide +kernel

private def box27929_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram51_left.bind (run row27929Orientation.signs 14 0xa341a19661b5b673637161b5b673b173917361737632437132707130))).map Grid.toRows)
private def box27929_14_gram52_run0 : Option (Grid 12) := box27929_14_gram52_run0Rows.map Grid.ofRows
private theorem box27929_14_gram52_run0_eq : (box27929_14_gram51_left.bind (run row27929Orientation.signs 14 0xa341a19661b5b673637161b5b673b173917361737632437132707130)) = box27929_14_gram52_run0 := by decide +kernel

private theorem box27929_14_gram52_run : box27929_14_gram51_left.bind (run row27929Orientation.signs 14 0xa341a19661b5b673637161b5b673b173917361737632437132707130) = box27929_14_gram52_run0 :=
  box27929_14_gram52_run0_eq

private def box27929_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram52_run0 0 0 3 7 (39252164016659) false).map Grid.toRows)
private def box27929_14_gram52_left : Option (Grid 12) := box27929_14_gram52_leftRows.map Grid.ofRows
private theorem box27929_14_gram52_left_eq : splitChild? row27929Orientation.signs box27929_14_gram52_run0 0 0 3 7 (39252164016659) false = box27929_14_gram52_left := by decide +kernel

private def box27929_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram52_run0 0 0 3 7 (39252164016659) true).map Grid.toRows)
private def box27929_14_gram52_right : Option (Grid 12) := box27929_14_gram52_rightRows.map Grid.ofRows
private theorem box27929_14_gram52_right_eq : splitChild? row27929Orientation.signs box27929_14_gram52_run0 0 0 3 7 (39252164016659) true = box27929_14_gram52_right := by decide +kernel

private def box27929_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram52_left.bind (run row27929Orientation.signs 24 0xa196917661b576a471a4a174a793b67391736371a3416431a19661b59783b673b1739173617376326371437132707130))).map Grid.toRows)
private def box27929_14_gram53_run0 : Option (Grid 12) := box27929_14_gram53_run0Rows.map Grid.ofRows
private theorem box27929_14_gram53_run0_eq : (box27929_14_gram52_left.bind (run row27929Orientation.signs 24 0xa196917661b576a471a4a174a793b67391736371a3416431a19661b59783b673b1739173617376326371437132707130)) = box27929_14_gram53_run0 := by decide +kernel

private theorem box27929_14_gram53_run : box27929_14_gram52_left.bind (run row27929Orientation.signs 24 0xa196917661b576a471a4a174a793b67391736371a3416431a19661b59783b673b1739173617376326371437132707130) = box27929_14_gram53_run0 :=
  box27929_14_gram53_run0_eq

def box27929_14_gram53 : Tree 12 := .close 24 0xa196917661b576a471a4a174a793b67391736371a3416431a19661b59783b673b1739173617376326371437132707130
private theorem box27929_14_gram53_checked : box27929_14_gram53.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram53_run (by decide +kernel)

private def box27929_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram52_right.bind (run row27929Orientation.signs 15 0x61a991a6a19661b5a174a7939783b673b173917361737632637132707130))).map Grid.toRows)
private def box27929_14_gram54_run0 : Option (Grid 12) := box27929_14_gram54_run0Rows.map Grid.ofRows
private theorem box27929_14_gram54_run0_eq : (box27929_14_gram52_right.bind (run row27929Orientation.signs 15 0x61a991a6a19661b5a174a7939783b673b173917361737632637132707130)) = box27929_14_gram54_run0 := by decide +kernel

private theorem box27929_14_gram54_run : box27929_14_gram52_right.bind (run row27929Orientation.signs 15 0x61a991a6a19661b5a174a7939783b673b173917361737632637132707130) = box27929_14_gram54_run0 :=
  box27929_14_gram54_run0_eq

def box27929_14_gram54 : Tree 12 := .close 15 0x61a991a6a19661b5a174a7939783b673b173917361737632637132707130
private theorem box27929_14_gram54_checked : box27929_14_gram54.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram54_run (by decide +kernel)

def box27929_14_gram52 : Tree 12 := .split 14 0xa341a19661b5b673637161b5b673b173917361737632437132707130 3 7 (39252164016659) box27929_14_gram53 box27929_14_gram54
private theorem box27929_14_gram52_checked : box27929_14_gram52.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram52_run box27929_14_gram52_left_eq box27929_14_gram52_right_eq box27929_14_gram53_checked box27929_14_gram54_checked

private def box27929_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram51_right.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b673527391735263216376537532b1328691b471637153719761537661b5b16575b3b67352737563526321637653b13263715371537661b575b3b673756321637653b13263715371537661b575b3b67375632163b1326371537161b575b3b6737563216363715371b08761b575b39083b673b273b1739173617321738073756376325371437132707130))).map Grid.toRows)
private def box27929_14_gram55_run0 : Option (Grid 12) := box27929_14_gram55_run0Rows.map Grid.ofRows
private theorem box27929_14_gram55_run0_eq : (box27929_14_gram51_right.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b673527391735263216376537532b1328691b471637153719761537661b5b16575b3b67352737563526321637653b13263715371537661b575b3b673756321637653b13263715371537661b575b3b67375632163b1326371537161b575b3b6737563216363715371b08761b575b39083b673b273b1739173617321738073756376325371437132707130)) = box27929_14_gram55_run0 := by decide +kernel

private def box27929_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram55_run0.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b673527391735263216376537532b1328691b471637153719761537661b5b16575b3b67352737563526321637653b13263715371537661b575b3b673756321637653b132637153715376))).map Grid.toRows)
private def box27929_14_gram55_run32 : Option (Grid 12) := box27929_14_gram55_run32Rows.map Grid.ofRows
private theorem box27929_14_gram55_run32_eq : (box27929_14_gram55_run0.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b673527391735263216376537532b1328691b471637153719761537661b5b16575b3b67352737563526321637653b13263715371537661b575b3b673756321637653b132637153715376)) = box27929_14_gram55_run32 := by decide +kernel

private def box27929_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram55_run32.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b6735273917352632163))).map Grid.toRows)
private def box27929_14_gram55_run64 : Option (Grid 12) := box27929_14_gram55_run64Rows.map Grid.ofRows
private theorem box27929_14_gram55_run64_eq : (box27929_14_gram55_run32.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b6735273917352632163)) = box27929_14_gram55_run64 := by decide +kernel

private def box27929_14_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram55_run64.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b6739573917321637653))).map Grid.toRows)
private def box27929_14_gram55_run96 : Option (Grid 12) := box27929_14_gram55_run96Rows.map Grid.ofRows
private theorem box27929_14_gram55_run96_eq : (box27929_14_gram55_run64.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b6739573917321637653)) = box27929_14_gram55_run96 := by decide +kernel

private def box27929_14_gram55_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram55_run96.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a4))).map Grid.toRows)
private def box27929_14_gram55_run128 : Option (Grid 12) := box27929_14_gram55_run128Rows.map Grid.ofRows
private theorem box27929_14_gram55_run128_eq : (box27929_14_gram55_run96.bind (run row27929Orientation.signs 32 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a4)) = box27929_14_gram55_run128 := by decide +kernel

private def box27929_14_gram55_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram55_run128.bind (run row27929Orientation.signs 31 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a8))).map Grid.toRows)
private def box27929_14_gram55_run160 : Option (Grid 12) := box27929_14_gram55_run160Rows.map Grid.ofRows
private theorem box27929_14_gram55_run160_eq : (box27929_14_gram55_run128.bind (run row27929Orientation.signs 31 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a8)) = box27929_14_gram55_run160 := by decide +kernel

private theorem box27929_14_gram55_run : box27929_14_gram51_right.bind (run row27929Orientation.signs 191 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b673527391735263216376537532b1328691b471637153719761537661b5b16575b3b67352737563526321637653b13263715371537661b575b3b673756321637653b13263715371537661b575b3b67375632163b1326371537161b575b3b6737563216363715371b08761b575b39083b673b273b1739173617321738073756376325371437132707130) = box27929_14_gram55_run160 :=
  run_from_eq row27929Orientation.signs 32 159 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b673527391735263216376537532b1328691b471637153719761537661b5b16575b3b67352737563526321637653b13263715371537661b575b3b673756321637653b13263715371537661b575b3b67375632163b1326371537161b575b3b6737563216363715371b08761b575b39083b673b273b1739173617321738073756376325371437132707130 box27929_14_gram55_run0_eq (run_from_eq row27929Orientation.signs 32 127 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b673527391735263216376537532b1328691b471637153719761537661b5b16575b3b67352737563526321637653b13263715371537661b575b3b673756321637653b132637153715376 box27929_14_gram55_run32_eq (run_from_eq row27929Orientation.signs 32 95 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b6735273917352632163 box27929_14_gram55_run64_eq (run_from_eq row27929Orientation.signs 32 63 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b6739573917321637653 box27929_14_gram55_run96_eq (run_from_eq row27929Orientation.signs 32 31 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a4 box27929_14_gram55_run128_eq (box27929_14_gram55_run160_eq)))))

def box27929_14_gram55 : Tree 12 := .close 191 0xa7547563a75354a163715371a3515431a596a19695765376437663759175617571a4a17475b39573917361737563716376535471637153719761643164a884b7a796a1969576537661b5b36571a475b38693b67391736173756371637653b132b4716371537143719761b4a0b398ba96a796a196537661b5b965b16571a475b3b6739573b27391736173217375632163b6537653b132a091637153719761a0314031b398a796a196537661b5b96571a4a17475b3b67395739173216376537532b132637153719761436164a884b7a796a196537661b575b3b673527391735263216376537532b132637153719761537661b575b3b673527391735263216376537532b1328691b471637153719761537661b5b16575b3b67352737563526321637653b13263715371537661b575b3b673756321637653b13263715371537661b575b3b67375632163b1326371537161b575b3b6737563216363715371b08761b575b39083b673b273b1739173617321738073756376325371437132707130
private theorem box27929_14_gram55_checked : box27929_14_gram55.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram55_run (by decide +kernel)

def box27929_14_gram51 : Tree 12 := .split 5 0x43b7b470b387b0879783 0 7 (128826256424889) box27929_14_gram52 box27929_14_gram55
private theorem box27929_14_gram51_checked : box27929_14_gram51.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram51_run box27929_14_gram51_left_eq box27929_14_gram51_right_eq box27929_14_gram52_checked box27929_14_gram55_checked

private def box27929_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram50_right.bind (run row27929Orientation.signs 15 0x61b5b1322190b673b273b387a796a2769783908391738073763232707130))).map Grid.toRows)
private def box27929_14_gram56_run0 : Option (Grid 12) := box27929_14_gram56_run0Rows.map Grid.ofRows
private theorem box27929_14_gram56_run0_eq : (box27929_14_gram50_right.bind (run row27929Orientation.signs 15 0x61b5b1322190b673b273b387a796a2769783908391738073763232707130)) = box27929_14_gram56_run0 := by decide +kernel

private theorem box27929_14_gram56_run : box27929_14_gram50_right.bind (run row27929Orientation.signs 15 0x61b5b1322190b673b273b387a796a2769783908391738073763232707130) = box27929_14_gram56_run0 :=
  box27929_14_gram56_run0_eq

private def box27929_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram56_run0 0 0 0 7 (128826256424889) false).map Grid.toRows)
private def box27929_14_gram56_left : Option (Grid 12) := box27929_14_gram56_leftRows.map Grid.ofRows
private theorem box27929_14_gram56_left_eq : splitChild? row27929Orientation.signs box27929_14_gram56_run0 0 0 0 7 (128826256424889) false = box27929_14_gram56_left := by decide +kernel

private def box27929_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram56_run0 0 0 0 7 (128826256424889) true).map Grid.toRows)
private def box27929_14_gram56_right : Option (Grid 12) := box27929_14_gram56_rightRows.map Grid.ofRows
private theorem box27929_14_gram56_right_eq : splitChild? row27929Orientation.signs box27929_14_gram56_run0 0 0 0 7 (128826256424889) true = box27929_14_gram56_right := by decide +kernel

private def box27929_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram56_left.bind (run row27929Orientation.signs 25 0x91a6a196917661b5a174b6737632b1326321219061a96397a796917661b5a1749083b673b273b17391738073763232707130))).map Grid.toRows)
private def box27929_14_gram57_run0 : Option (Grid 12) := box27929_14_gram57_run0Rows.map Grid.ofRows
private theorem box27929_14_gram57_run0_eq : (box27929_14_gram56_left.bind (run row27929Orientation.signs 25 0x91a6a196917661b5a174b6737632b1326321219061a96397a796917661b5a1749083b673b273b17391738073763232707130)) = box27929_14_gram57_run0 := by decide +kernel

private theorem box27929_14_gram57_run : box27929_14_gram56_left.bind (run row27929Orientation.signs 25 0x91a6a196917661b5a174b6737632b1326321219061a96397a796917661b5a1749083b673b273b17391738073763232707130) = box27929_14_gram57_run0 :=
  box27929_14_gram57_run0_eq

def box27929_14_gram57 : Tree 12 := .close 25 0x91a6a196917661b5a174b6737632b1326321219061a96397a796917661b5a1749083b673b273b17391738073763232707130
private theorem box27929_14_gram57_checked : box27929_14_gram57.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram57_run (by decide +kernel)

private def box27929_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram56_right.bind (run row27929Orientation.signs 32 0x317661b571a4b673a7627632b1327691637132b0b3986397b087a296a1962196917661b5b973b673b273927391736173807397327632b1326371927032707130))).map Grid.toRows)
private def box27929_14_gram58_run0 : Option (Grid 12) := box27929_14_gram58_run0Rows.map Grid.ofRows
private theorem box27929_14_gram58_run0_eq : (box27929_14_gram56_right.bind (run row27929Orientation.signs 32 0x317661b571a4b673a7627632b1327691637132b0b3986397b087a296a1962196917661b5b973b673b273927391736173807397327632b1326371927032707130)) = box27929_14_gram58_run0 := by decide +kernel

private theorem box27929_14_gram58_run : box27929_14_gram56_right.bind (run row27929Orientation.signs 32 0x317661b571a4b673a7627632b1327691637132b0b3986397b087a296a1962196917661b5b973b673b273927391736173807397327632b1326371927032707130) = box27929_14_gram58_run0 :=
  box27929_14_gram58_run0_eq

def box27929_14_gram58 : Tree 12 := .close 32 0x317661b571a4b673a7627632b1327691637132b0b3986397b087a296a1962196917661b5b973b673b273927391736173807397327632b1326371927032707130
private theorem box27929_14_gram58_checked : box27929_14_gram58.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram58_run (by decide +kernel)

def box27929_14_gram56 : Tree 12 := .split 15 0x61b5b1322190b673b273b387a796a2769783908391738073763232707130 0 7 (128826256424889) box27929_14_gram57 box27929_14_gram58
private theorem box27929_14_gram56_checked : box27929_14_gram56.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram56_run box27929_14_gram56_left_eq box27929_14_gram56_right_eq box27929_14_gram57_checked box27929_14_gram58_checked

def box27929_14_gram50 : Tree 12 := .split 0 0x0 3 7 (44750444456426) box27929_14_gram51 box27929_14_gram56
private theorem box27929_14_gram50_checked : box27929_14_gram50.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram50_run box27929_14_gram50_left_eq box27929_14_gram50_right_eq box27929_14_gram51_checked box27929_14_gram56_checked

def box27929_14_gram38 : Tree 12 := .split 0 0x0 0 7 (120947741550420) box27929_14_gram39 box27929_14_gram50
private theorem box27929_14_gram38_checked : box27929_14_gram38.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram38_run box27929_14_gram38_left_eq box27929_14_gram38_right_eq box27929_14_gram39_checked box27929_14_gram50_checked

private def box27929_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram37_right.bind (run row27929Orientation.signs 7 0x21303297b387a796978376323270))).map Grid.toRows)
private def box27929_14_gram59_run0 : Option (Grid 12) := box27929_14_gram59_run0Rows.map Grid.ofRows
private theorem box27929_14_gram59_run0_eq : (box27929_14_gram37_right.bind (run row27929Orientation.signs 7 0x21303297b387a796978376323270)) = box27929_14_gram59_run0 := by decide +kernel

private theorem box27929_14_gram59_run : box27929_14_gram37_right.bind (run row27929Orientation.signs 7 0x21303297b387a796978376323270) = box27929_14_gram59_run0 :=
  box27929_14_gram59_run0_eq

private def box27929_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram59_run0 0 0 0 7 (120947741550420) false).map Grid.toRows)
private def box27929_14_gram59_left : Option (Grid 12) := box27929_14_gram59_leftRows.map Grid.ofRows
private theorem box27929_14_gram59_left_eq : splitChild? row27929Orientation.signs box27929_14_gram59_run0 0 0 0 7 (120947741550420) false = box27929_14_gram59_left := by decide +kernel

private def box27929_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram59_run0 0 0 0 7 (120947741550420) true).map Grid.toRows)
private def box27929_14_gram59_right : Option (Grid 12) := box27929_14_gram59_rightRows.map Grid.ofRows
private theorem box27929_14_gram59_right_eq : splitChild? row27929Orientation.signs box27929_14_gram59_run0 0 0 0 7 (120947741550420) true = box27929_14_gram59_right := by decide +kernel

private def box27929_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram59_left.bind (run row27929Orientation.signs 11 0xa2812190a17475b39132b470b0878273907332707130))).map Grid.toRows)
private def box27929_14_gram60_run0 : Option (Grid 12) := box27929_14_gram60_run0Rows.map Grid.ofRows
private theorem box27929_14_gram60_run0_eq : (box27929_14_gram59_left.bind (run row27929Orientation.signs 11 0xa2812190a17475b39132b470b0878273907332707130)) = box27929_14_gram60_run0 := by decide +kernel

private theorem box27929_14_gram60_run : box27929_14_gram59_left.bind (run row27929Orientation.signs 11 0xa2812190a17475b39132b470b0878273907332707130) = box27929_14_gram60_run0 :=
  box27929_14_gram60_run0_eq

private def box27929_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram60_run0 0 0 3 7 (66743566215494) false).map Grid.toRows)
private def box27929_14_gram60_left : Option (Grid 12) := box27929_14_gram60_leftRows.map Grid.ofRows
private theorem box27929_14_gram60_left_eq : splitChild? row27929Orientation.signs box27929_14_gram60_run0 0 0 3 7 (66743566215494) false = box27929_14_gram60_left := by decide +kernel

private def box27929_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram60_run0 0 0 3 7 (66743566215494) true).map Grid.toRows)
private def box27929_14_gram60_right : Option (Grid 12) := box27929_14_gram60_rightRows.map Grid.ofRows
private theorem box27929_14_gram60_right_eq : splitChild? row27929Orientation.signs box27929_14_gram60_run0 0 0 3 7 (66743566215494) true = box27929_14_gram60_right := by decide +kernel

private def box27929_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram60_left.bind (run row27929Orientation.signs 32 0xa265a57452b375325471a751a7415397a596a2965296a196957661b5a17475b3b6739573b2739273527391737632b1325341213043b763973297b387a79675b39783b2737632547132707130))).map Grid.toRows)
private def box27929_14_gram61_run0 : Option (Grid 12) := box27929_14_gram61_run0Rows.map Grid.ofRows
private theorem box27929_14_gram61_run0_eq : (box27929_14_gram60_left.bind (run row27929Orientation.signs 32 0xa265a57452b375325471a751a7415397a596a2965296a196957661b5a17475b3b6739573b2739273527391737632b1325341213043b763973297b387a79675b39783b2737632547132707130)) = box27929_14_gram61_run0 := by decide +kernel

private def box27929_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram61_run0.bind (run row27929Orientation.signs 6 0xa265a57452b375325471a751))).map Grid.toRows)
private def box27929_14_gram61_run32 : Option (Grid 12) := box27929_14_gram61_run32Rows.map Grid.ofRows
private theorem box27929_14_gram61_run32_eq : (box27929_14_gram61_run0.bind (run row27929Orientation.signs 6 0xa265a57452b375325471a751)) = box27929_14_gram61_run32 := by decide +kernel

private theorem box27929_14_gram61_run : box27929_14_gram60_left.bind (run row27929Orientation.signs 38 0xa265a57452b375325471a751a7415397a596a2965296a196957661b5a17475b3b6739573b2739273527391737632b1325341213043b763973297b387a79675b39783b2737632547132707130) = box27929_14_gram61_run32 :=
  run_from_eq row27929Orientation.signs 32 6 0xa265a57452b375325471a751a7415397a596a2965296a196957661b5a17475b3b6739573b2739273527391737632b1325341213043b763973297b387a79675b39783b2737632547132707130 box27929_14_gram61_run0_eq (box27929_14_gram61_run32_eq)

def box27929_14_gram61 : Tree 12 := .close 38 0xa265a57452b375325471a751a7415397a596a2965296a196957661b5a17475b3b6739573b2739273527391737632b1325341213043b763973297b387a79675b39783b2737632547132707130
private theorem box27929_14_gram61_checked : box27929_14_gram61.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram61_run (by decide +kernel)

private def box27929_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram60_right.bind (run row27929Orientation.signs 30 0xa751a7417130a596a196957661b5a17475b3b673957370927632b132913253219270213063973297b387a79652b397839083b2738073763232707130))).map Grid.toRows)
private def box27929_14_gram62_run0 : Option (Grid 12) := box27929_14_gram62_run0Rows.map Grid.ofRows
private theorem box27929_14_gram62_run0_eq : (box27929_14_gram60_right.bind (run row27929Orientation.signs 30 0xa751a7417130a596a196957661b5a17475b3b673957370927632b132913253219270213063973297b387a79652b397839083b2738073763232707130)) = box27929_14_gram62_run0 := by decide +kernel

private theorem box27929_14_gram62_run : box27929_14_gram60_right.bind (run row27929Orientation.signs 30 0xa751a7417130a596a196957661b5a17475b3b673957370927632b132913253219270213063973297b387a79652b397839083b2738073763232707130) = box27929_14_gram62_run0 :=
  box27929_14_gram62_run0_eq

def box27929_14_gram62 : Tree 12 := .close 30 0xa751a7417130a596a196957661b5a17475b3b673957370927632b132913253219270213063973297b387a79652b397839083b2738073763232707130
private theorem box27929_14_gram62_checked : box27929_14_gram62.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram62_run (by decide +kernel)

def box27929_14_gram60 : Tree 12 := .split 11 0xa2812190a17475b39132b470b0878273907332707130 3 7 (66743566215494) box27929_14_gram61 box27929_14_gram62
private theorem box27929_14_gram60_checked : box27929_14_gram60.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram60_run box27929_14_gram60_left_eq box27929_14_gram60_right_eq box27929_14_gram61_checked box27929_14_gram62_checked

private def box27929_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram59_right.bind (run row27929Orientation.signs 32 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b9738073709290727632927032709720739863973297978390838073709290727632927032709720739863973297978390838073709290729270972073989783908380737092907292709720739897839083807370927632927032709720739890838073709292709720908380737092908380737092927090838073709292709083a276809380739072763291323270))).map Grid.toRows)
private def box27929_14_gram63_run0 : Option (Grid 12) := box27929_14_gram63_run0Rows.map Grid.ofRows
private theorem box27929_14_gram63_run0_eq : (box27929_14_gram59_right.bind (run row27929Orientation.signs 32 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b9738073709290727632927032709720739863973297978390838073709290727632927032709720739863973297978390838073709290729270972073989783908380737092907292709720739897839083807370927632927032709720739890838073709292709720908380737092908380737092927090838073709292709083a276809380739072763291323270)) = box27929_14_gram63_run0 := by decide +kernel

private def box27929_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram63_run0.bind (run row27929Orientation.signs 32 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b973807370929072763292703270972073986397329797839083807370929072763292703270972073986397329797839083807370929072927097207398978390838073709290729270972073989783))).map Grid.toRows)
private def box27929_14_gram63_run32 : Option (Grid 12) := box27929_14_gram63_run32Rows.map Grid.ofRows
private theorem box27929_14_gram63_run32_eq : (box27929_14_gram63_run0.bind (run row27929Orientation.signs 32 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b973807370929072763292703270972073986397329797839083807370929072763292703270972073986397329797839083807370929072927097207398978390838073709290729270972073989783)) = box27929_14_gram63_run32 := by decide +kernel

private def box27929_14_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram63_run32.bind (run row27929Orientation.signs 32 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b9738073709290727632927032709720))).map Grid.toRows)
private def box27929_14_gram63_run64 : Option (Grid 12) := box27929_14_gram63_run64Rows.map Grid.ofRows
private theorem box27929_14_gram63_run64_eq : (box27929_14_gram63_run32.bind (run row27929Orientation.signs 32 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b9738073709290727632927032709720)) = box27929_14_gram63_run64 := by decide +kernel

private def box27929_14_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram63_run64.bind (run row27929Orientation.signs 4 0xb398739863973297))).map Grid.toRows)
private def box27929_14_gram63_run96 : Option (Grid 12) := box27929_14_gram63_run96Rows.map Grid.ofRows
private theorem box27929_14_gram63_run96_eq : (box27929_14_gram63_run64.bind (run row27929Orientation.signs 4 0xb398739863973297)) = box27929_14_gram63_run96 := by decide +kernel

private theorem box27929_14_gram63_run : box27929_14_gram59_right.bind (run row27929Orientation.signs 100 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b9738073709290727632927032709720739863973297978390838073709290727632927032709720739863973297978390838073709290729270972073989783908380737092907292709720739897839083807370927632927032709720739890838073709292709720908380737092908380737092927090838073709292709083a276809380739072763291323270) = box27929_14_gram63_run96 :=
  run_from_eq row27929Orientation.signs 32 68 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b9738073709290727632927032709720739863973297978390838073709290727632927032709720739863973297978390838073709290729270972073989783908380737092907292709720739897839083807370927632927032709720739890838073709292709720908380737092908380737092927090838073709292709083a276809380739072763291323270 box27929_14_gram63_run0_eq (run_from_eq row27929Orientation.signs 32 36 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b973807370929072763292703270972073986397329797839083807370929072763292703270972073986397329797839083807370929072927097207398978390838073709290729270972073989783 box27929_14_gram63_run32_eq (run_from_eq row27929Orientation.signs 32 4 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b9738073709290727632927032709720 box27929_14_gram63_run64_eq (box27929_14_gram63_run96_eq)))

private def box27929_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram63_run96 0 0 3 7 (64565969172947) false).map Grid.toRows)
private def box27929_14_gram63_left : Option (Grid 12) := box27929_14_gram63_leftRows.map Grid.ofRows
private theorem box27929_14_gram63_left_eq : splitChild? row27929Orientation.signs box27929_14_gram63_run96 0 0 3 7 (64565969172947) false = box27929_14_gram63_left := by decide +kernel

private def box27929_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram63_run96 0 0 3 7 (64565969172947) true).map Grid.toRows)
private def box27929_14_gram63_right : Option (Grid 12) := box27929_14_gram63_rightRows.map Grid.ofRows
private theorem box27929_14_gram63_right_eq : splitChild? row27929Orientation.signs box27929_14_gram63_run96 0 0 3 7 (64565969172947) true = box27929_14_gram63_right := by decide +kernel

private def box27929_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram63_left.bind (run row27929Orientation.signs 30 0xa351a34153b743b7b387a5967596a1969576917661b5a17475b3a7939783b67395739173a392a372a3627632b1322190b47092703270913071309720))).map Grid.toRows)
private def box27929_14_gram64_run0 : Option (Grid 12) := box27929_14_gram64_run0Rows.map Grid.ofRows
private theorem box27929_14_gram64_run0_eq : (box27929_14_gram63_left.bind (run row27929Orientation.signs 30 0xa351a34153b743b7b387a5967596a1969576917661b5a17475b3a7939783b67395739173a392a372a3627632b1322190b47092703270913071309720)) = box27929_14_gram64_run0 := by decide +kernel

private theorem box27929_14_gram64_run : box27929_14_gram63_left.bind (run row27929Orientation.signs 30 0xa351a34153b743b7b387a5967596a1969576917661b5a17475b3a7939783b67395739173a392a372a3627632b1322190b47092703270913071309720) = box27929_14_gram64_run0 :=
  box27929_14_gram64_run0_eq

def box27929_14_gram64 : Tree 12 := .close 30 0xa351a34153b743b7b387a5967596a1969576917661b5a17475b3a7939783b67395739173a392a372a3627632b1322190b47092703270913071309720
private theorem box27929_14_gram64_checked : box27929_14_gram64.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram64_run (by decide +kernel)

private def box27929_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram63_right.bind (run row27929Orientation.signs 3 0x938797839720))).map Grid.toRows)
private def box27929_14_gram65_run0 : Option (Grid 12) := box27929_14_gram65_run0Rows.map Grid.ofRows
private theorem box27929_14_gram65_run0_eq : (box27929_14_gram63_right.bind (run row27929Orientation.signs 3 0x938797839720)) = box27929_14_gram65_run0 := by decide +kernel

private theorem box27929_14_gram65_run : box27929_14_gram63_right.bind (run row27929Orientation.signs 3 0x938797839720) = box27929_14_gram65_run0 :=
  box27929_14_gram65_run0_eq

def box27929_14_gram65 : Tree 12 := .close 3 0x938797839720
private theorem box27929_14_gram65_checked : box27929_14_gram65.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram65_run (by decide +kernel)

def box27929_14_gram63 : Tree 12 := .split 100 0xb398739863973297b987b387a796a29675b397839083b2738073709290727632927032709720b398739863973297b987b387b08797839083b9738073709290727632927032709720739863973297978390838073709290727632927032709720739863973297978390838073709290729270972073989783908380737092907292709720739897839083807370927632927032709720739890838073709292709720908380737092908380737092927090838073709292709083a276809380739072763291323270 3 7 (64565969172947) box27929_14_gram64 box27929_14_gram65
private theorem box27929_14_gram63_checked : box27929_14_gram63.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram63_run box27929_14_gram63_left_eq box27929_14_gram63_right_eq box27929_14_gram64_checked box27929_14_gram65_checked

def box27929_14_gram59 : Tree 12 := .split 7 0x21303297b387a796978376323270 0 7 (120947741550420) box27929_14_gram60 box27929_14_gram63
private theorem box27929_14_gram59_checked : box27929_14_gram59.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram59_run box27929_14_gram59_left_eq box27929_14_gram59_right_eq box27929_14_gram60_checked box27929_14_gram63_checked

def box27929_14_gram37 : Tree 12 := .split 1 0x7681 3 7 (55747005335960) box27929_14_gram38 box27929_14_gram59
theorem box27929_14_gram37_checked : box27929_14_gram37.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram37_run box27929_14_gram37_left_eq box27929_14_gram37_right_eq box27929_14_gram38_checked box27929_14_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
