module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_3_gram39_run : box36653_3_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram1_right

private def box36653_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram1_right 0 0 5 8 (-93026894887999) false).map Grid.toRows)
private def box36653_3_gram39_left : Option (Grid 11) := box36653_3_gram39_leftRows.map Grid.ofRows
private theorem box36653_3_gram39_left_eq : splitChild? row36653Orientation.signs box36653_3_gram1_right 0 0 5 8 (-93026894887999) false = box36653_3_gram39_left := by decide +kernel

private def box36653_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram1_right 0 0 5 8 (-93026894887999) true).map Grid.toRows)
private def box36653_3_gram39_right : Option (Grid 11) := box36653_3_gram39_rightRows.map Grid.ofRows
private theorem box36653_3_gram39_right_eq : splitChild? row36653Orientation.signs box36653_3_gram1_right 0 0 5 8 (-93026894887999) true = box36653_3_gram39_right := by decide +kernel

private theorem box36653_3_gram40_run : box36653_3_gram39_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram39_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram39_left

private def box36653_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram39_left 0 0 0 8 (144482044541165) false).map Grid.toRows)
private def box36653_3_gram40_left : Option (Grid 11) := box36653_3_gram40_leftRows.map Grid.ofRows
private theorem box36653_3_gram40_left_eq : splitChild? row36653Orientation.signs box36653_3_gram39_left 0 0 0 8 (144482044541165) false = box36653_3_gram40_left := by decide +kernel

private def box36653_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram39_left 0 0 0 8 (144482044541165) true).map Grid.toRows)
private def box36653_3_gram40_right : Option (Grid 11) := box36653_3_gram40_rightRows.map Grid.ofRows
private theorem box36653_3_gram40_right_eq : splitChild? row36653Orientation.signs box36653_3_gram39_left 0 0 0 8 (144482044541165) true = box36653_3_gram40_right := by decide +kernel

private def box36653_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram40_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram41_run0 : Option (Grid 11) := box36653_3_gram41_run0Rows.map Grid.ofRows
private theorem box36653_3_gram41_run0_eq : (box36653_3_gram40_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram41_run0 := by decide +kernel

private theorem box36653_3_gram41_run : box36653_3_gram40_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram41_run0 :=
  box36653_3_gram41_run0_eq

private def box36653_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram41_run0 0 0 0 5 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram41_left : Option (Grid 11) := box36653_3_gram41_leftRows.map Grid.ofRows
private theorem box36653_3_gram41_left_eq : splitChild? row36653Orientation.signs box36653_3_gram41_run0 0 0 0 5 (41571745234831) false = box36653_3_gram41_left := by decide +kernel

private def box36653_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram41_run0 0 0 0 5 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram41_right : Option (Grid 11) := box36653_3_gram41_rightRows.map Grid.ofRows
private theorem box36653_3_gram41_right_eq : splitChild? row36653Orientation.signs box36653_3_gram41_run0 0 0 0 5 (41571745234831) true = box36653_3_gram41_right := by decide +kernel

private def box36653_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram41_left.bind (run row36653Orientation.signs 6 0x531082103180815050212150))).map Grid.toRows)
private def box36653_3_gram42_run0 : Option (Grid 11) := box36653_3_gram42_run0Rows.map Grid.ofRows
private theorem box36653_3_gram42_run0_eq : (box36653_3_gram41_left.bind (run row36653Orientation.signs 6 0x531082103180815050212150)) = box36653_3_gram42_run0 := by decide +kernel

private theorem box36653_3_gram42_run : box36653_3_gram41_left.bind (run row36653Orientation.signs 6 0x531082103180815050212150) = box36653_3_gram42_run0 :=
  box36653_3_gram42_run0_eq

private def box36653_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram42_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram42_left : Option (Grid 11) := box36653_3_gram42_leftRows.map Grid.ofRows
private theorem box36653_3_gram42_left_eq : splitChild? row36653Orientation.signs box36653_3_gram42_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram42_left := by decide +kernel

private def box36653_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram42_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram42_right : Option (Grid 11) := box36653_3_gram42_rightRows.map Grid.ofRows
private theorem box36653_3_gram42_right_eq : splitChild? row36653Orientation.signs box36653_3_gram42_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram42_right := by decide +kernel

private def box36653_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram42_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243805410421040a5a285a052321054a882a5a285))).map Grid.toRows)
private def box36653_3_gram43_run0 : Option (Grid 11) := box36653_3_gram43_run0Rows.map Grid.ofRows
private theorem box36653_3_gram43_run0_eq : (box36653_3_gram42_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243805410421040a5a285a052321054a882a5a285)) = box36653_3_gram43_run0 := by decide +kernel

private def box36653_3_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram43_run0.bind (run row36653Orientation.signs 6 0xa054a083a052a34243805410))).map Grid.toRows)
private def box36653_3_gram43_run8 : Option (Grid 11) := box36653_3_gram43_run8Rows.map Grid.ofRows
private theorem box36653_3_gram43_run8_eq : (box36653_3_gram43_run0.bind (run row36653Orientation.signs 6 0xa054a083a052a34243805410)) = box36653_3_gram43_run8 := by decide +kernel

private theorem box36653_3_gram43_run : box36653_3_gram42_left.bind (run row36653Orientation.signs 14 0xa054a083a052a34243805410421040a5a285a052321054a882a5a285) = box36653_3_gram43_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a083a052a34243805410421040a5a285a052321054a882a5a285 box36653_3_gram43_run0_eq (box36653_3_gram43_run8_eq)

def box36653_3_gram43 : Tree 11 := .close 14 0xa054a083a052a34243805410421040a5a285a052321054a882a5a285
private theorem box36653_3_gram43_checked : box36653_3_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram43_run (by decide +kernel)

private def box36653_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram42_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_3_gram44_run0 : Option (Grid 11) := box36653_3_gram44_run0Rows.map Grid.ofRows
private theorem box36653_3_gram44_run0_eq : (box36653_3_gram42_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_3_gram44_run0 := by decide +kernel

private theorem box36653_3_gram44_run : box36653_3_gram42_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_3_gram44_run0 :=
  box36653_3_gram44_run0_eq

def box36653_3_gram44 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_3_gram44_checked : box36653_3_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram44_run (by decide +kernel)

def box36653_3_gram42 : Tree 11 := .split 6 0x531082103180815050212150 5 8 (-144482044541166) box36653_3_gram43 box36653_3_gram44
private theorem box36653_3_gram42_checked : box36653_3_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram42_run box36653_3_gram42_left_eq box36653_3_gram42_right_eq box36653_3_gram43_checked box36653_3_gram44_checked

private theorem box36653_3_gram45_run : box36653_3_gram41_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram41_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram41_right

private def box36653_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram41_right 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram45_left : Option (Grid 11) := box36653_3_gram45_leftRows.map Grid.ofRows
private theorem box36653_3_gram45_left_eq : splitChild? row36653Orientation.signs box36653_3_gram41_right 0 0 5 8 (-144482044541166) false = box36653_3_gram45_left := by decide +kernel

private def box36653_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram41_right 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram45_right : Option (Grid 11) := box36653_3_gram45_rightRows.map Grid.ofRows
private theorem box36653_3_gram45_right_eq : splitChild? row36653Orientation.signs box36653_3_gram41_right 0 0 5 8 (-144482044541166) true = box36653_3_gram45_right := by decide +kernel

private def box36653_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram45_left.bind (run row36653Orientation.signs 6 0x6052318065a854a853a881a5))).map Grid.toRows)
private def box36653_3_gram46_run0 : Option (Grid 11) := box36653_3_gram46_run0Rows.map Grid.ofRows
private theorem box36653_3_gram46_run0_eq : (box36653_3_gram45_left.bind (run row36653Orientation.signs 6 0x6052318065a854a853a881a5)) = box36653_3_gram46_run0 := by decide +kernel

private theorem box36653_3_gram46_run : box36653_3_gram45_left.bind (run row36653Orientation.signs 6 0x6052318065a854a853a881a5) = box36653_3_gram46_run0 :=
  box36653_3_gram46_run0_eq

private def box36653_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram46_run0 0 0 0 5 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram46_left : Option (Grid 11) := box36653_3_gram46_leftRows.map Grid.ofRows
private theorem box36653_3_gram46_left_eq : splitChild? row36653Orientation.signs box36653_3_gram46_run0 0 0 0 5 (67299320061414) false = box36653_3_gram46_left := by decide +kernel

private def box36653_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram46_run0 0 0 0 5 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram46_right : Option (Grid 11) := box36653_3_gram46_rightRows.map Grid.ofRows
private theorem box36653_3_gram46_right_eq : splitChild? row36653Orientation.signs box36653_3_gram46_run0 0 0 0 5 (67299320061414) true = box36653_3_gram46_right := by decide +kernel

private def box36653_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram46_left.bind (run row36653Orientation.signs 8 0xa052a285821040515360815021505310))).map Grid.toRows)
private def box36653_3_gram47_run0 : Option (Grid 11) := box36653_3_gram47_run0Rows.map Grid.ofRows
private theorem box36653_3_gram47_run0_eq : (box36653_3_gram46_left.bind (run row36653Orientation.signs 8 0xa052a285821040515360815021505310)) = box36653_3_gram47_run0 := by decide +kernel

private theorem box36653_3_gram47_run : box36653_3_gram46_left.bind (run row36653Orientation.signs 8 0xa052a285821040515360815021505310) = box36653_3_gram47_run0 :=
  box36653_3_gram47_run0_eq

private def box36653_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram47_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram47_left : Option (Grid 11) := box36653_3_gram47_leftRows.map Grid.ofRows
private theorem box36653_3_gram47_left_eq : splitChild? row36653Orientation.signs box36653_3_gram47_run0 0 0 0 8 (118754469714581) false = box36653_3_gram47_left := by decide +kernel

private def box36653_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram47_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram47_right : Option (Grid 11) := box36653_3_gram47_rightRows.map Grid.ofRows
private theorem box36653_3_gram47_right_eq : splitChild? row36653Orientation.signs box36653_3_gram47_run0 0 0 0 8 (118754469714581) true = box36653_3_gram47_right := by decide +kernel

private def box36653_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram47_left.bind (run row36653Orientation.signs 8 0xa054a083a342438054104210321040a5a0833180))).map Grid.toRows)
private def box36653_3_gram48_run0 : Option (Grid 11) := box36653_3_gram48_run0Rows.map Grid.ofRows
private theorem box36653_3_gram48_run0_eq : (box36653_3_gram47_left.bind (run row36653Orientation.signs 8 0xa054a083a342438054104210321040a5a0833180)) = box36653_3_gram48_run0 := by decide +kernel

private def box36653_3_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram48_run0.bind (run row36653Orientation.signs 2 0xa054a083))).map Grid.toRows)
private def box36653_3_gram48_run8 : Option (Grid 11) := box36653_3_gram48_run8Rows.map Grid.ofRows
private theorem box36653_3_gram48_run8_eq : (box36653_3_gram48_run0.bind (run row36653Orientation.signs 2 0xa054a083)) = box36653_3_gram48_run8 := by decide +kernel

private theorem box36653_3_gram48_run : box36653_3_gram47_left.bind (run row36653Orientation.signs 10 0xa054a083a342438054104210321040a5a0833180) = box36653_3_gram48_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa054a083a342438054104210321040a5a0833180 box36653_3_gram48_run0_eq (box36653_3_gram48_run8_eq)

def box36653_3_gram48 : Tree 11 := .close 10 0xa054a083a342438054104210321040a5a0833180
private theorem box36653_3_gram48_checked : box36653_3_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram48_run (by decide +kernel)

private def box36653_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram47_right.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210))).map Grid.toRows)
private def box36653_3_gram49_run0 : Option (Grid 11) := box36653_3_gram49_run0Rows.map Grid.ofRows
private theorem box36653_3_gram49_run0_eq : (box36653_3_gram47_right.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210)) = box36653_3_gram49_run0 := by decide +kernel

private theorem box36653_3_gram49_run : box36653_3_gram47_right.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210) = box36653_3_gram49_run0 :=
  box36653_3_gram49_run0_eq

private def box36653_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram49_run0 0 0 5 8 (-170209619367750) false).map Grid.toRows)
private def box36653_3_gram49_left : Option (Grid 11) := box36653_3_gram49_leftRows.map Grid.ofRows
private theorem box36653_3_gram49_left_eq : splitChild? row36653Orientation.signs box36653_3_gram49_run0 0 0 5 8 (-170209619367750) false = box36653_3_gram49_left := by decide +kernel

private def box36653_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram49_run0 0 0 5 8 (-170209619367750) true).map Grid.toRows)
private def box36653_3_gram49_right : Option (Grid 11) := box36653_3_gram49_rightRows.map Grid.ofRows
private theorem box36653_3_gram49_right_eq : splitChild? row36653Orientation.signs box36653_3_gram49_run0 0 0 5 8 (-170209619367750) true = box36653_3_gram49_right := by decide +kernel

private def box36653_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram49_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a540818150))).map Grid.toRows)
private def box36653_3_gram50_run0 : Option (Grid 11) := box36653_3_gram50_run0Rows.map Grid.ofRows
private theorem box36653_3_gram50_run0_eq : (box36653_3_gram49_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a540818150)) = box36653_3_gram50_run0 := by decide +kernel

private theorem box36653_3_gram50_run : box36653_3_gram49_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a540818150) = box36653_3_gram50_run0 :=
  box36653_3_gram50_run0_eq

def box36653_3_gram50 : Tree 11 := .close 8 0xa083a34243804210321040a540818150
private theorem box36653_3_gram50_checked : box36653_3_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram50_run (by decide +kernel)

private def box36653_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram49_right.bind (run row36653Orientation.signs 5 0x50a880a5a08550835380))).map Grid.toRows)
private def box36653_3_gram51_run0 : Option (Grid 11) := box36653_3_gram51_run0Rows.map Grid.ofRows
private theorem box36653_3_gram51_run0_eq : (box36653_3_gram49_right.bind (run row36653Orientation.signs 5 0x50a880a5a08550835380)) = box36653_3_gram51_run0 := by decide +kernel

private theorem box36653_3_gram51_run : box36653_3_gram49_right.bind (run row36653Orientation.signs 5 0x50a880a5a08550835380) = box36653_3_gram51_run0 :=
  box36653_3_gram51_run0_eq

def box36653_3_gram51 : Tree 11 := .close 5 0x50a880a5a08550835380
private theorem box36653_3_gram51_checked : box36653_3_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram51_run (by decide +kernel)

def box36653_3_gram49 : Tree 11 := .split 5 0xa054a052a285a0838210 5 8 (-170209619367750) box36653_3_gram50 box36653_3_gram51
private theorem box36653_3_gram49_checked : box36653_3_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram47_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram49_run box36653_3_gram49_left_eq box36653_3_gram49_right_eq box36653_3_gram50_checked box36653_3_gram51_checked

def box36653_3_gram47 : Tree 11 := .split 8 0xa052a285821040515360815021505310 0 8 (118754469714581) box36653_3_gram48 box36653_3_gram49
private theorem box36653_3_gram47_checked : box36653_3_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram47_run box36653_3_gram47_left_eq box36653_3_gram47_right_eq box36653_3_gram48_checked box36653_3_gram49_checked

private def box36653_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram46_right.bind (run row36653Orientation.signs 8 0xa054a052a285536053108210605281502150))).map Grid.toRows)
private def box36653_3_gram52_run0 : Option (Grid 11) := box36653_3_gram52_run0Rows.map Grid.ofRows
private theorem box36653_3_gram52_run0_eq : (box36653_3_gram46_right.bind (run row36653Orientation.signs 8 0xa054a052a285536053108210605281502150)) = box36653_3_gram52_run0 := by decide +kernel

private def box36653_3_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram52_run0.bind (run row36653Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36653_3_gram52_run8 : Option (Grid 11) := box36653_3_gram52_run8Rows.map Grid.ofRows
private theorem box36653_3_gram52_run8_eq : (box36653_3_gram52_run0.bind (run row36653Orientation.signs 1 0xa054)) = box36653_3_gram52_run8 := by decide +kernel

private theorem box36653_3_gram52_run : box36653_3_gram46_right.bind (run row36653Orientation.signs 9 0xa054a052a285536053108210605281502150) = box36653_3_gram52_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa054a052a285536053108210605281502150 box36653_3_gram52_run0_eq (box36653_3_gram52_run8_eq)

private def box36653_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram52_run8 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram52_left : Option (Grid 11) := box36653_3_gram52_leftRows.map Grid.ofRows
private theorem box36653_3_gram52_left_eq : splitChild? row36653Orientation.signs box36653_3_gram52_run8 0 0 0 8 (118754469714581) false = box36653_3_gram52_left := by decide +kernel

private def box36653_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram52_run8 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram52_right : Option (Grid 11) := box36653_3_gram52_rightRows.map Grid.ofRows
private theorem box36653_3_gram52_right_eq : splitChild? row36653Orientation.signs box36653_3_gram52_run8 0 0 0 8 (118754469714581) true = box36653_3_gram52_right := by decide +kernel

private def box36653_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram52_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram53_run0 : Option (Grid 11) := box36653_3_gram53_run0Rows.map Grid.ofRows
private theorem box36653_3_gram53_run0_eq : (box36653_3_gram52_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram53_run0 := by decide +kernel

private theorem box36653_3_gram53_run : box36653_3_gram52_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram53_run0 :=
  box36653_3_gram53_run0_eq

private def box36653_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram53_run0 0 0 5 8 (-170209619367750) false).map Grid.toRows)
private def box36653_3_gram53_left : Option (Grid 11) := box36653_3_gram53_leftRows.map Grid.ofRows
private theorem box36653_3_gram53_left_eq : splitChild? row36653Orientation.signs box36653_3_gram53_run0 0 0 5 8 (-170209619367750) false = box36653_3_gram53_left := by decide +kernel

private def box36653_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram53_run0 0 0 5 8 (-170209619367750) true).map Grid.toRows)
private def box36653_3_gram53_right : Option (Grid 11) := box36653_3_gram53_rightRows.map Grid.ofRows
private theorem box36653_3_gram53_right_eq : splitChild? row36653Orientation.signs box36653_3_gram53_run0 0 0 5 8 (-170209619367750) true = box36653_3_gram53_right := by decide +kernel

private def box36653_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram53_left.bind (run row36653Orientation.signs 6 0xa054a083a36054a8a386a685))).map Grid.toRows)
private def box36653_3_gram54_run0 : Option (Grid 11) := box36653_3_gram54_run0Rows.map Grid.ofRows
private theorem box36653_3_gram54_run0_eq : (box36653_3_gram53_left.bind (run row36653Orientation.signs 6 0xa054a083a36054a8a386a685)) = box36653_3_gram54_run0 := by decide +kernel

private theorem box36653_3_gram54_run : box36653_3_gram53_left.bind (run row36653Orientation.signs 6 0xa054a083a36054a8a386a685) = box36653_3_gram54_run0 :=
  box36653_3_gram54_run0_eq

def box36653_3_gram54 : Tree 11 := .close 6 0xa054a083a36054a8a386a685
private theorem box36653_3_gram54_checked : box36653_3_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram53_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram54_run (by decide +kernel)

private def box36653_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram53_right.bind (run row36653Orientation.signs 8 0x835053a850a8a38680a5a685a0855380))).map Grid.toRows)
private def box36653_3_gram55_run0 : Option (Grid 11) := box36653_3_gram55_run0Rows.map Grid.ofRows
private theorem box36653_3_gram55_run0_eq : (box36653_3_gram53_right.bind (run row36653Orientation.signs 8 0x835053a850a8a38680a5a685a0855380)) = box36653_3_gram55_run0 := by decide +kernel

private theorem box36653_3_gram55_run : box36653_3_gram53_right.bind (run row36653Orientation.signs 8 0x835053a850a8a38680a5a685a0855380) = box36653_3_gram55_run0 :=
  box36653_3_gram55_run0_eq

def box36653_3_gram55 : Tree 11 := .close 8 0x835053a850a8a38680a5a685a0855380
private theorem box36653_3_gram55_checked : box36653_3_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram53_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram55_run (by decide +kernel)

def box36653_3_gram53 : Tree 11 := .split 1 0xa083 5 8 (-170209619367750) box36653_3_gram54 box36653_3_gram55
private theorem box36653_3_gram53_checked : box36653_3_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram52_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram53_run box36653_3_gram53_left_eq box36653_3_gram53_right_eq box36653_3_gram54_checked box36653_3_gram55_checked

private def box36653_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram52_right.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_3_gram56_run0 : Option (Grid 11) := box36653_3_gram56_run0Rows.map Grid.ofRows
private theorem box36653_3_gram56_run0_eq : (box36653_3_gram52_right.bind (run row36653Orientation.signs 1 0x3180)) = box36653_3_gram56_run0 := by decide +kernel

private theorem box36653_3_gram56_run : box36653_3_gram52_right.bind (run row36653Orientation.signs 1 0x3180) = box36653_3_gram56_run0 :=
  box36653_3_gram56_run0_eq

private def box36653_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram56_run0 0 0 5 8 (-170209619367750) false).map Grid.toRows)
private def box36653_3_gram56_left : Option (Grid 11) := box36653_3_gram56_leftRows.map Grid.ofRows
private theorem box36653_3_gram56_left_eq : splitChild? row36653Orientation.signs box36653_3_gram56_run0 0 0 5 8 (-170209619367750) false = box36653_3_gram56_left := by decide +kernel

private def box36653_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram56_run0 0 0 5 8 (-170209619367750) true).map Grid.toRows)
private def box36653_3_gram56_right : Option (Grid 11) := box36653_3_gram56_rightRows.map Grid.ofRows
private theorem box36653_3_gram56_right_eq : splitChild? row36653Orientation.signs box36653_3_gram56_run0 0 0 5 8 (-170209619367750) true = box36653_3_gram56_right := by decide +kernel

private def box36653_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram56_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580))).map Grid.toRows)
private def box36653_3_gram57_run0 : Option (Grid 11) := box36653_3_gram57_run0Rows.map Grid.ofRows
private theorem box36653_3_gram57_run0_eq : (box36653_3_gram56_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580)) = box36653_3_gram57_run0 := by decide +kernel

private theorem box36653_3_gram57_run : box36653_3_gram56_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580) = box36653_3_gram57_run0 :=
  box36653_3_gram57_run0_eq

def box36653_3_gram57 : Tree 11 := .close 8 0xa054a083a36054a8a386a68560526580
private theorem box36653_3_gram57_checked : box36653_3_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram56_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram57_run (by decide +kernel)

private def box36653_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram56_right.bind (run row36653Orientation.signs 8 0xa054a08354314380a360315053a843a640a6a386a6856052653053a8a386a685))).map Grid.toRows)
private def box36653_3_gram58_run0 : Option (Grid 11) := box36653_3_gram58_run0Rows.map Grid.ofRows
private theorem box36653_3_gram58_run0_eq : (box36653_3_gram56_right.bind (run row36653Orientation.signs 8 0xa054a08354314380a360315053a843a640a6a386a6856052653053a8a386a685)) = box36653_3_gram58_run0 := by decide +kernel

private def box36653_3_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram58_run0.bind (run row36653Orientation.signs 8 0xa054a08354314380a360315053a843a6))).map Grid.toRows)
private def box36653_3_gram58_run8 : Option (Grid 11) := box36653_3_gram58_run8Rows.map Grid.ofRows
private theorem box36653_3_gram58_run8_eq : (box36653_3_gram58_run0.bind (run row36653Orientation.signs 8 0xa054a08354314380a360315053a843a6)) = box36653_3_gram58_run8 := by decide +kernel

private theorem box36653_3_gram58_run : box36653_3_gram56_right.bind (run row36653Orientation.signs 16 0xa054a08354314380a360315053a843a640a6a386a6856052653053a8a386a685) = box36653_3_gram58_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa054a08354314380a360315053a843a640a6a386a6856052653053a8a386a685 box36653_3_gram58_run0_eq (box36653_3_gram58_run8_eq)

def box36653_3_gram58 : Tree 11 := .close 16 0xa054a08354314380a360315053a843a640a6a386a6856052653053a8a386a685
private theorem box36653_3_gram58_checked : box36653_3_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram56_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram58_run (by decide +kernel)

def box36653_3_gram56 : Tree 11 := .split 1 0x3180 5 8 (-170209619367750) box36653_3_gram57 box36653_3_gram58
private theorem box36653_3_gram56_checked : box36653_3_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram52_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram56_run box36653_3_gram56_left_eq box36653_3_gram56_right_eq box36653_3_gram57_checked box36653_3_gram58_checked

def box36653_3_gram52 : Tree 11 := .split 9 0xa054a052a285536053108210605281502150 0 8 (118754469714581) box36653_3_gram53 box36653_3_gram56
private theorem box36653_3_gram52_checked : box36653_3_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram46_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram52_run box36653_3_gram52_left_eq box36653_3_gram52_right_eq box36653_3_gram53_checked box36653_3_gram56_checked

def box36653_3_gram46 : Tree 11 := .split 6 0x6052318065a854a853a881a5 0 5 (67299320061414) box36653_3_gram47 box36653_3_gram52
private theorem box36653_3_gram46_checked : box36653_3_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram45_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram46_run box36653_3_gram46_left_eq box36653_3_gram46_right_eq box36653_3_gram47_checked box36653_3_gram52_checked

private def box36653_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram45_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_3_gram59_run0 : Option (Grid 11) := box36653_3_gram59_run0Rows.map Grid.ofRows
private theorem box36653_3_gram59_run0_eq : (box36653_3_gram45_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_3_gram59_run0 := by decide +kernel

private theorem box36653_3_gram59_run : box36653_3_gram45_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_3_gram59_run0 :=
  box36653_3_gram59_run0_eq

private def box36653_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram59_run0 0 0 0 5 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram59_left : Option (Grid 11) := box36653_3_gram59_leftRows.map Grid.ofRows
private theorem box36653_3_gram59_left_eq : splitChild? row36653Orientation.signs box36653_3_gram59_run0 0 0 0 5 (67299320061414) false = box36653_3_gram59_left := by decide +kernel

private def box36653_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram59_run0 0 0 0 5 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram59_right : Option (Grid 11) := box36653_3_gram59_rightRows.map Grid.ofRows
private theorem box36653_3_gram59_right_eq : splitChild? row36653Orientation.signs box36653_3_gram59_run0 0 0 0 5 (67299320061414) true = box36653_3_gram59_right := by decide +kernel

private theorem box36653_3_gram60_run : box36653_3_gram59_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram59_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram59_left

private def box36653_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram59_left 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram60_left : Option (Grid 11) := box36653_3_gram60_leftRows.map Grid.ofRows
private theorem box36653_3_gram60_left_eq : splitChild? row36653Orientation.signs box36653_3_gram59_left 0 0 0 8 (118754469714581) false = box36653_3_gram60_left := by decide +kernel

private def box36653_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram59_left 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram60_right : Option (Grid 11) := box36653_3_gram60_rightRows.map Grid.ofRows
private theorem box36653_3_gram60_right_eq : splitChild? row36653Orientation.signs box36653_3_gram59_left 0 0 0 8 (118754469714581) true = box36653_3_gram60_right := by decide +kernel

private def box36653_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram60_left.bind (run row36653Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box36653_3_gram61_run0 : Option (Grid 11) := box36653_3_gram61_run0Rows.map Grid.ofRows
private theorem box36653_3_gram61_run0_eq : (box36653_3_gram60_left.bind (run row36653Orientation.signs 5 0x80535380531031808150)) = box36653_3_gram61_run0 := by decide +kernel

private theorem box36653_3_gram61_run : box36653_3_gram60_left.bind (run row36653Orientation.signs 5 0x80535380531031808150) = box36653_3_gram61_run0 :=
  box36653_3_gram61_run0_eq

def box36653_3_gram61 : Tree 11 := .close 5 0x80535380531031808150
private theorem box36653_3_gram61_checked : box36653_3_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram61_run (by decide +kernel)

private def box36653_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram60_right.bind (run row36653Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box36653_3_gram62_run0 : Option (Grid 11) := box36653_3_gram62_run0Rows.map Grid.ofRows
private theorem box36653_3_gram62_run0_eq : (box36653_3_gram60_right.bind (run row36653Orientation.signs 5 0x80535380531031808150)) = box36653_3_gram62_run0 := by decide +kernel

private theorem box36653_3_gram62_run : box36653_3_gram60_right.bind (run row36653Orientation.signs 5 0x80535380531031808150) = box36653_3_gram62_run0 :=
  box36653_3_gram62_run0_eq

def box36653_3_gram62 : Tree 11 := .close 5 0x80535380531031808150
private theorem box36653_3_gram62_checked : box36653_3_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram62_run (by decide +kernel)

def box36653_3_gram60 : Tree 11 := .split 0 0x0 0 8 (118754469714581) box36653_3_gram61 box36653_3_gram62
private theorem box36653_3_gram60_checked : box36653_3_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram59_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram60_run box36653_3_gram60_left_eq box36653_3_gram60_right_eq box36653_3_gram61_checked box36653_3_gram62_checked

private def box36653_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram59_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram63_run0 : Option (Grid 11) := box36653_3_gram63_run0Rows.map Grid.ofRows
private theorem box36653_3_gram63_run0_eq : (box36653_3_gram59_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram63_run0 := by decide +kernel

private theorem box36653_3_gram63_run : box36653_3_gram59_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram63_run0 :=
  box36653_3_gram63_run0_eq

private def box36653_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram63_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram63_left : Option (Grid 11) := box36653_3_gram63_leftRows.map Grid.ofRows
private theorem box36653_3_gram63_left_eq : splitChild? row36653Orientation.signs box36653_3_gram63_run0 0 0 0 8 (118754469714581) false = box36653_3_gram63_left := by decide +kernel

private def box36653_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram63_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram63_right : Option (Grid 11) := box36653_3_gram63_rightRows.map Grid.ofRows
private theorem box36653_3_gram63_right_eq : splitChild? row36653Orientation.signs box36653_3_gram63_run0 0 0 0 8 (118754469714581) true = box36653_3_gram63_right := by decide +kernel

private def box36653_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram63_left.bind (run row36653Orientation.signs 7 0xa0525310a285a083318081508210))).map Grid.toRows)
private def box36653_3_gram64_run0 : Option (Grid 11) := box36653_3_gram64_run0Rows.map Grid.ofRows
private theorem box36653_3_gram64_run0_eq : (box36653_3_gram63_left.bind (run row36653Orientation.signs 7 0xa0525310a285a083318081508210)) = box36653_3_gram64_run0 := by decide +kernel

private theorem box36653_3_gram64_run : box36653_3_gram63_left.bind (run row36653Orientation.signs 7 0xa0525310a285a083318081508210) = box36653_3_gram64_run0 :=
  box36653_3_gram64_run0_eq

private def box36653_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram64_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram64_left : Option (Grid 11) := box36653_3_gram64_leftRows.map Grid.ofRows
private theorem box36653_3_gram64_left_eq : splitChild? row36653Orientation.signs box36653_3_gram64_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram64_left := by decide +kernel

private def box36653_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram64_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram64_right : Option (Grid 11) := box36653_3_gram64_rightRows.map Grid.ofRows
private theorem box36653_3_gram64_right_eq : splitChild? row36653Orientation.signs box36653_3_gram64_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram64_right := by decide +kernel

private def box36653_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram64_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_3_gram65_run0 : Option (Grid 11) := box36653_3_gram65_run0Rows.map Grid.ofRows
private theorem box36653_3_gram65_run0_eq : (box36653_3_gram64_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_3_gram65_run0 := by decide +kernel

private theorem box36653_3_gram65_run : box36653_3_gram64_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_3_gram65_run0 :=
  box36653_3_gram65_run0_eq

def box36653_3_gram65 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_3_gram65_checked : box36653_3_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram64_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram65_run (by decide +kernel)

private def box36653_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram64_right.bind (run row36653Orientation.signs 4 0xa085a08380535380))).map Grid.toRows)
private def box36653_3_gram66_run0 : Option (Grid 11) := box36653_3_gram66_run0Rows.map Grid.ofRows
private theorem box36653_3_gram66_run0_eq : (box36653_3_gram64_right.bind (run row36653Orientation.signs 4 0xa085a08380535380)) = box36653_3_gram66_run0 := by decide +kernel

private theorem box36653_3_gram66_run : box36653_3_gram64_right.bind (run row36653Orientation.signs 4 0xa085a08380535380) = box36653_3_gram66_run0 :=
  box36653_3_gram66_run0_eq

def box36653_3_gram66 : Tree 11 := .close 4 0xa085a08380535380
private theorem box36653_3_gram66_checked : box36653_3_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram64_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram66_run (by decide +kernel)

def box36653_3_gram64 : Tree 11 := .split 7 0xa0525310a285a083318081508210 5 8 (-118754469714583) box36653_3_gram65 box36653_3_gram66
private theorem box36653_3_gram64_checked : box36653_3_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram63_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram64_run box36653_3_gram64_left_eq box36653_3_gram64_right_eq box36653_3_gram65_checked box36653_3_gram66_checked

private def box36653_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram63_right.bind (run row36653Orientation.signs 5 0xa052a285531082103180))).map Grid.toRows)
private def box36653_3_gram67_run0 : Option (Grid 11) := box36653_3_gram67_run0Rows.map Grid.ofRows
private theorem box36653_3_gram67_run0_eq : (box36653_3_gram63_right.bind (run row36653Orientation.signs 5 0xa052a285531082103180)) = box36653_3_gram67_run0 := by decide +kernel

private theorem box36653_3_gram67_run : box36653_3_gram63_right.bind (run row36653Orientation.signs 5 0xa052a285531082103180) = box36653_3_gram67_run0 :=
  box36653_3_gram67_run0_eq

private def box36653_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram67_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram67_left : Option (Grid 11) := box36653_3_gram67_leftRows.map Grid.ofRows
private theorem box36653_3_gram67_left_eq : splitChild? row36653Orientation.signs box36653_3_gram67_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram67_left := by decide +kernel

private def box36653_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram67_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram67_right : Option (Grid 11) := box36653_3_gram67_rightRows.map Grid.ofRows
private theorem box36653_3_gram67_right_eq : splitChild? row36653Orientation.signs box36653_3_gram67_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram67_right := by decide +kernel

private def box36653_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram67_left.bind (run row36653Orientation.signs 8 0x30a5a385a0855083a0525380531053a8a28531808150))).map Grid.toRows)
private def box36653_3_gram68_run0 : Option (Grid 11) := box36653_3_gram68_run0Rows.map Grid.ofRows
private theorem box36653_3_gram68_run0_eq : (box36653_3_gram67_left.bind (run row36653Orientation.signs 8 0x30a5a385a0855083a0525380531053a8a28531808150)) = box36653_3_gram68_run0 := by decide +kernel

private def box36653_3_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram68_run0.bind (run row36653Orientation.signs 3 0x30a5a385a085))).map Grid.toRows)
private def box36653_3_gram68_run8 : Option (Grid 11) := box36653_3_gram68_run8Rows.map Grid.ofRows
private theorem box36653_3_gram68_run8_eq : (box36653_3_gram68_run0.bind (run row36653Orientation.signs 3 0x30a5a385a085)) = box36653_3_gram68_run8 := by decide +kernel

private theorem box36653_3_gram68_run : box36653_3_gram67_left.bind (run row36653Orientation.signs 11 0x30a5a385a0855083a0525380531053a8a28531808150) = box36653_3_gram68_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x30a5a385a0855083a0525380531053a8a28531808150 box36653_3_gram68_run0_eq (box36653_3_gram68_run8_eq)

def box36653_3_gram68 : Tree 11 := .close 11 0x30a5a385a0855083a0525380531053a8a28531808150
private theorem box36653_3_gram68_checked : box36653_3_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram67_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram68_run (by decide +kernel)

private def box36653_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram67_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380))).map Grid.toRows)
private def box36653_3_gram69_run0 : Option (Grid 11) := box36653_3_gram69_run0Rows.map Grid.ofRows
private theorem box36653_3_gram69_run0_eq : (box36653_3_gram67_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380)) = box36653_3_gram69_run0 := by decide +kernel

private theorem box36653_3_gram69_run : box36653_3_gram67_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380) = box36653_3_gram69_run0 :=
  box36653_3_gram69_run0_eq

def box36653_3_gram69 : Tree 11 := .close 5 0x30a5a385a08550835380
private theorem box36653_3_gram69_checked : box36653_3_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram67_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram69_run (by decide +kernel)

def box36653_3_gram67 : Tree 11 := .split 5 0xa052a285531082103180 5 8 (-118754469714583) box36653_3_gram68 box36653_3_gram69
private theorem box36653_3_gram67_checked : box36653_3_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram63_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram67_run box36653_3_gram67_left_eq box36653_3_gram67_right_eq box36653_3_gram68_checked box36653_3_gram69_checked

def box36653_3_gram63 : Tree 11 := .split 1 0x2150 0 8 (118754469714581) box36653_3_gram64 box36653_3_gram67
private theorem box36653_3_gram63_checked : box36653_3_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram59_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram63_run box36653_3_gram63_left_eq box36653_3_gram63_right_eq box36653_3_gram64_checked box36653_3_gram67_checked

def box36653_3_gram59 : Tree 11 := .split 1 0x53a8 0 5 (67299320061414) box36653_3_gram60 box36653_3_gram63
private theorem box36653_3_gram59_checked : box36653_3_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram45_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram59_run box36653_3_gram59_left_eq box36653_3_gram59_right_eq box36653_3_gram60_checked box36653_3_gram63_checked

def box36653_3_gram45 : Tree 11 := .split 0 0x0 5 8 (-144482044541166) box36653_3_gram46 box36653_3_gram59
private theorem box36653_3_gram45_checked : box36653_3_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram41_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram45_run box36653_3_gram45_left_eq box36653_3_gram45_right_eq box36653_3_gram46_checked box36653_3_gram59_checked

def box36653_3_gram41 : Tree 11 := .split 1 0xa083 0 5 (41571745234831) box36653_3_gram42 box36653_3_gram45
private theorem box36653_3_gram41_checked : box36653_3_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram41_run box36653_3_gram41_left_eq box36653_3_gram41_right_eq box36653_3_gram42_checked box36653_3_gram45_checked

private def box36653_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram40_right.bind (run row36653Orientation.signs 3 0x608340838130))).map Grid.toRows)
private def box36653_3_gram70_run0 : Option (Grid 11) := box36653_3_gram70_run0Rows.map Grid.ofRows
private theorem box36653_3_gram70_run0_eq : (box36653_3_gram40_right.bind (run row36653Orientation.signs 3 0x608340838130)) = box36653_3_gram70_run0 := by decide +kernel

private theorem box36653_3_gram70_run : box36653_3_gram40_right.bind (run row36653Orientation.signs 3 0x608340838130) = box36653_3_gram70_run0 :=
  box36653_3_gram70_run0_eq

private def box36653_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram70_run0 0 0 0 5 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram70_left : Option (Grid 11) := box36653_3_gram70_leftRows.map Grid.ofRows
private theorem box36653_3_gram70_left_eq : splitChild? row36653Orientation.signs box36653_3_gram70_run0 0 0 0 5 (41571745234831) false = box36653_3_gram70_left := by decide +kernel

private def box36653_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram70_run0 0 0 0 5 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram70_right : Option (Grid 11) := box36653_3_gram70_rightRows.map Grid.ofRows
private theorem box36653_3_gram70_right_eq : splitChild? row36653Orientation.signs box36653_3_gram70_run0 0 0 0 5 (41571745234831) true = box36653_3_gram70_right := by decide +kernel

private def box36653_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram70_left.bind (run row36653Orientation.signs 8 0x536021505310502131606152318021506520))).map Grid.toRows)
private def box36653_3_gram71_run0 : Option (Grid 11) := box36653_3_gram71_run0Rows.map Grid.ofRows
private theorem box36653_3_gram71_run0_eq : (box36653_3_gram70_left.bind (run row36653Orientation.signs 8 0x536021505310502131606152318021506520)) = box36653_3_gram71_run0 := by decide +kernel

private def box36653_3_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram71_run0.bind (run row36653Orientation.signs 1 0x5360))).map Grid.toRows)
private def box36653_3_gram71_run8 : Option (Grid 11) := box36653_3_gram71_run8Rows.map Grid.ofRows
private theorem box36653_3_gram71_run8_eq : (box36653_3_gram71_run0.bind (run row36653Orientation.signs 1 0x5360)) = box36653_3_gram71_run8 := by decide +kernel

private theorem box36653_3_gram71_run : box36653_3_gram70_left.bind (run row36653Orientation.signs 9 0x536021505310502131606152318021506520) = box36653_3_gram71_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x536021505310502131606152318021506520 box36653_3_gram71_run0_eq (box36653_3_gram71_run8_eq)

private def box36653_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram71_run8 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram71_left : Option (Grid 11) := box36653_3_gram71_leftRows.map Grid.ofRows
private theorem box36653_3_gram71_left_eq : splitChild? row36653Orientation.signs box36653_3_gram71_run8 0 0 5 8 (-144482044541166) false = box36653_3_gram71_left := by decide +kernel

private def box36653_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram71_run8 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram71_right : Option (Grid 11) := box36653_3_gram71_rightRows.map Grid.ofRows
private theorem box36653_3_gram71_right_eq : splitChild? row36653Orientation.signs box36653_3_gram71_run8 0 0 5 8 (-144482044541166) true = box36653_3_gram71_right := by decide +kernel

private def box36653_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram71_left.bind (run row36653Orientation.signs 8 0x53a8a36153603160a685a15461526052653065a854a853a8))).map Grid.toRows)
private def box36653_3_gram72_run0 : Option (Grid 11) := box36653_3_gram72_run0Rows.map Grid.ofRows
private theorem box36653_3_gram72_run0_eq : (box36653_3_gram71_left.bind (run row36653Orientation.signs 8 0x53a8a36153603160a685a15461526052653065a854a853a8)) = box36653_3_gram72_run0 := by decide +kernel

private def box36653_3_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram72_run0.bind (run row36653Orientation.signs 4 0x53a8a36153603160))).map Grid.toRows)
private def box36653_3_gram72_run8 : Option (Grid 11) := box36653_3_gram72_run8Rows.map Grid.ofRows
private theorem box36653_3_gram72_run8_eq : (box36653_3_gram72_run0.bind (run row36653Orientation.signs 4 0x53a8a36153603160)) = box36653_3_gram72_run8 := by decide +kernel

private theorem box36653_3_gram72_run : box36653_3_gram71_left.bind (run row36653Orientation.signs 12 0x53a8a36153603160a685a15461526052653065a854a853a8) = box36653_3_gram72_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a36153603160a685a15461526052653065a854a853a8 box36653_3_gram72_run0_eq (box36653_3_gram72_run8_eq)

def box36653_3_gram72 : Tree 11 := .close 12 0x53a8a36153603160a685a15461526052653065a854a853a8
private theorem box36653_3_gram72_checked : box36653_3_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram71_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram72_run (by decide +kernel)

private def box36653_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram71_right.bind (run row36653Orientation.signs 8 0x31a6a685a385a15261525380316061508530653053a8a2858250))).map Grid.toRows)
private def box36653_3_gram73_run0 : Option (Grid 11) := box36653_3_gram73_run0Rows.map Grid.ofRows
private theorem box36653_3_gram73_run0_eq : (box36653_3_gram71_right.bind (run row36653Orientation.signs 8 0x31a6a685a385a15261525380316061508530653053a8a2858250)) = box36653_3_gram73_run0 := by decide +kernel

private def box36653_3_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram73_run0.bind (run row36653Orientation.signs 5 0x31a6a685a385a1526152))).map Grid.toRows)
private def box36653_3_gram73_run8 : Option (Grid 11) := box36653_3_gram73_run8Rows.map Grid.ofRows
private theorem box36653_3_gram73_run8_eq : (box36653_3_gram73_run0.bind (run row36653Orientation.signs 5 0x31a6a685a385a1526152)) = box36653_3_gram73_run8 := by decide +kernel

private theorem box36653_3_gram73_run : box36653_3_gram71_right.bind (run row36653Orientation.signs 13 0x31a6a685a385a15261525380316061508530653053a8a2858250) = box36653_3_gram73_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x31a6a685a385a15261525380316061508530653053a8a2858250 box36653_3_gram73_run0_eq (box36653_3_gram73_run8_eq)

def box36653_3_gram73 : Tree 11 := .close 13 0x31a6a685a385a15261525380316061508530653053a8a2858250
private theorem box36653_3_gram73_checked : box36653_3_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram71_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram73_run (by decide +kernel)

def box36653_3_gram71 : Tree 11 := .split 9 0x536021505310502131606152318021506520 5 8 (-144482044541166) box36653_3_gram72 box36653_3_gram73
private theorem box36653_3_gram71_checked : box36653_3_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram70_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram71_run box36653_3_gram71_left_eq box36653_3_gram71_right_eq box36653_3_gram72_checked box36653_3_gram73_checked

private def box36653_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram70_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram74_run0 : Option (Grid 11) := box36653_3_gram74_run0Rows.map Grid.ofRows
private theorem box36653_3_gram74_run0_eq : (box36653_3_gram70_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram74_run0 := by decide +kernel

private theorem box36653_3_gram74_run : box36653_3_gram70_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram74_run0 :=
  box36653_3_gram74_run0_eq

private def box36653_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram74_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram74_left : Option (Grid 11) := box36653_3_gram74_leftRows.map Grid.ofRows
private theorem box36653_3_gram74_left_eq : splitChild? row36653Orientation.signs box36653_3_gram74_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram74_left := by decide +kernel

private def box36653_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram74_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram74_right : Option (Grid 11) := box36653_3_gram74_rightRows.map Grid.ofRows
private theorem box36653_3_gram74_right_eq : splitChild? row36653Orientation.signs box36653_3_gram74_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram74_right := by decide +kernel

private def box36653_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram74_left.bind (run row36653Orientation.signs 4 0x615265a854a882a5))).map Grid.toRows)
private def box36653_3_gram75_run0 : Option (Grid 11) := box36653_3_gram75_run0Rows.map Grid.ofRows
private theorem box36653_3_gram75_run0_eq : (box36653_3_gram74_left.bind (run row36653Orientation.signs 4 0x615265a854a882a5)) = box36653_3_gram75_run0 := by decide +kernel

private theorem box36653_3_gram75_run : box36653_3_gram74_left.bind (run row36653Orientation.signs 4 0x615265a854a882a5) = box36653_3_gram75_run0 :=
  box36653_3_gram75_run0_eq

private def box36653_3_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram75_run0 0 0 0 8 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram75_left : Option (Grid 11) := box36653_3_gram75_leftRows.map Grid.ofRows
private theorem box36653_3_gram75_left_eq : splitChild? row36653Orientation.signs box36653_3_gram75_run0 0 0 0 8 (170209619367749) false = box36653_3_gram75_left := by decide +kernel

private def box36653_3_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram75_run0 0 0 0 8 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram75_right : Option (Grid 11) := box36653_3_gram75_rightRows.map Grid.ofRows
private theorem box36653_3_gram75_right_eq : splitChild? row36653Orientation.signs box36653_3_gram75_run0 0 0 0 8 (170209619367749) true = box36653_3_gram75_right := by decide +kernel

private def box36653_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram75_left.bind (run row36653Orientation.signs 8 0x61846483a052438053104210a28540834380318081508210))).map Grid.toRows)
private def box36653_3_gram76_run0 : Option (Grid 11) := box36653_3_gram76_run0Rows.map Grid.ofRows
private theorem box36653_3_gram76_run0_eq : (box36653_3_gram75_left.bind (run row36653Orientation.signs 8 0x61846483a052438053104210a28540834380318081508210)) = box36653_3_gram76_run0 := by decide +kernel

private def box36653_3_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram76_run0.bind (run row36653Orientation.signs 4 0x61846483a0524380))).map Grid.toRows)
private def box36653_3_gram76_run8 : Option (Grid 11) := box36653_3_gram76_run8Rows.map Grid.ofRows
private theorem box36653_3_gram76_run8_eq : (box36653_3_gram76_run0.bind (run row36653Orientation.signs 4 0x61846483a0524380)) = box36653_3_gram76_run8 := by decide +kernel

private theorem box36653_3_gram76_run : box36653_3_gram75_left.bind (run row36653Orientation.signs 12 0x61846483a052438053104210a28540834380318081508210) = box36653_3_gram76_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x61846483a052438053104210a28540834380318081508210 box36653_3_gram76_run0_eq (box36653_3_gram76_run8_eq)

private def box36653_3_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram76_run8 0 0 0 5 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram76_left : Option (Grid 11) := box36653_3_gram76_leftRows.map Grid.ofRows
private theorem box36653_3_gram76_left_eq : splitChild? row36653Orientation.signs box36653_3_gram76_run8 0 0 0 5 (67299320061414) false = box36653_3_gram76_left := by decide +kernel

private def box36653_3_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram76_run8 0 0 0 5 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram76_right : Option (Grid 11) := box36653_3_gram76_rightRows.map Grid.ofRows
private theorem box36653_3_gram76_right_eq : splitChild? row36653Orientation.signs box36653_3_gram76_run8 0 0 0 5 (67299320061414) true = box36653_3_gram76_right := by decide +kernel

private def box36653_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram76_left.bind (run row36653Orientation.signs 8 0x504343525342425140515041403154a043505410421053a840a5a083a34232104286a054a0526431318081502150))).map Grid.toRows)
private def box36653_3_gram77_run0 : Option (Grid 11) := box36653_3_gram77_run0Rows.map Grid.ofRows
private theorem box36653_3_gram77_run0_eq : (box36653_3_gram76_left.bind (run row36653Orientation.signs 8 0x504343525342425140515041403154a043505410421053a840a5a083a34232104286a054a0526431318081502150)) = box36653_3_gram77_run0 := by decide +kernel

private def box36653_3_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram77_run0.bind (run row36653Orientation.signs 8 0x504343525342425140515041403154a043505410421053a840a5a083a342))).map Grid.toRows)
private def box36653_3_gram77_run8 : Option (Grid 11) := box36653_3_gram77_run8Rows.map Grid.ofRows
private theorem box36653_3_gram77_run8_eq : (box36653_3_gram77_run0.bind (run row36653Orientation.signs 8 0x504343525342425140515041403154a043505410421053a840a5a083a342)) = box36653_3_gram77_run8 := by decide +kernel

private def box36653_3_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram77_run8.bind (run row36653Orientation.signs 7 0x5043435253424251405150414031))).map Grid.toRows)
private def box36653_3_gram77_run16 : Option (Grid 11) := box36653_3_gram77_run16Rows.map Grid.ofRows
private theorem box36653_3_gram77_run16_eq : (box36653_3_gram77_run8.bind (run row36653Orientation.signs 7 0x5043435253424251405150414031)) = box36653_3_gram77_run16 := by decide +kernel

private theorem box36653_3_gram77_run : box36653_3_gram76_left.bind (run row36653Orientation.signs 23 0x504343525342425140515041403154a043505410421053a840a5a083a34232104286a054a0526431318081502150) = box36653_3_gram77_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x504343525342425140515041403154a043505410421053a840a5a083a34232104286a054a0526431318081502150 box36653_3_gram77_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x504343525342425140515041403154a043505410421053a840a5a083a342 box36653_3_gram77_run8_eq (box36653_3_gram77_run16_eq))

def box36653_3_gram77 : Tree 11 := .close 23 0x504343525342425140515041403154a043505410421053a840a5a083a34232104286a054a0526431318081502150
private theorem box36653_3_gram77_checked : box36653_3_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram76_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram77_run (by decide +kernel)

private def box36653_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram76_right.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150))).map Grid.toRows)
private def box36653_3_gram78_run0 : Option (Grid 11) := box36653_3_gram78_run0Rows.map Grid.ofRows
private theorem box36653_3_gram78_run0_eq : (box36653_3_gram76_right.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150)) = box36653_3_gram78_run0 := by decide +kernel

private def box36653_3_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram78_run0.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a840a5a685a083a3424380536032604210))).map Grid.toRows)
private def box36653_3_gram78_run8 : Option (Grid 11) := box36653_3_gram78_run8Rows.map Grid.ofRows
private theorem box36653_3_gram78_run8_eq : (box36653_3_gram78_run0.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a840a5a685a083a3424380536032604210)) = box36653_3_gram78_run8 := by decide +kernel

private def box36653_3_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram78_run8.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a8))).map Grid.toRows)
private def box36653_3_gram78_run16 : Option (Grid 11) := box36653_3_gram78_run16Rows.map Grid.ofRows
private theorem box36653_3_gram78_run16_eq : (box36653_3_gram78_run8.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a8)) = box36653_3_gram78_run16 := by decide +kernel

private def box36653_3_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram78_run16.bind (run row36653Orientation.signs 1 0x5430))).map Grid.toRows)
private def box36653_3_gram78_run24 : Option (Grid 11) := box36653_3_gram78_run24Rows.map Grid.ofRows
private theorem box36653_3_gram78_run24_eq : (box36653_3_gram78_run16.bind (run row36653Orientation.signs 1 0x5430)) = box36653_3_gram78_run24 := by decide +kernel

private theorem box36653_3_gram78_run : box36653_3_gram76_right.bind (run row36653Orientation.signs 25 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150) = box36653_3_gram78_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150 box36653_3_gram78_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x543043a5438553a454314380a360315053a840a5a685a083a3424380536032604210 box36653_3_gram78_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x543043a5438553a454314380a360315053a8 box36653_3_gram78_run16_eq (box36653_3_gram78_run24_eq)))

def box36653_3_gram78 : Tree 11 := .close 25 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150
private theorem box36653_3_gram78_checked : box36653_3_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram76_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram78_run (by decide +kernel)

def box36653_3_gram76 : Tree 11 := .split 12 0x61846483a052438053104210a28540834380318081508210 0 5 (67299320061414) box36653_3_gram77 box36653_3_gram78
private theorem box36653_3_gram76_checked : box36653_3_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram75_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram76_run box36653_3_gram76_left_eq box36653_3_gram76_right_eq box36653_3_gram77_checked box36653_3_gram78_checked

private def box36653_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram75_right.bind (run row36653Orientation.signs 8 0x543043a5438553a4a35454315360316053a860a86184a083a052a342643143803260531042104286a685a2854085615265803180815081308210))).map Grid.toRows)
private def box36653_3_gram79_run0 : Option (Grid 11) := box36653_3_gram79_run0Rows.map Grid.ofRows
private theorem box36653_3_gram79_run0_eq : (box36653_3_gram75_right.bind (run row36653Orientation.signs 8 0x543043a5438553a4a35454315360316053a860a86184a083a052a342643143803260531042104286a685a2854085615265803180815081308210)) = box36653_3_gram79_run0 := by decide +kernel

private def box36653_3_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram79_run0.bind (run row36653Orientation.signs 8 0x543043a5438553a4a35454315360316053a860a86184a083a052a342643143803260531042104286a685))).map Grid.toRows)
private def box36653_3_gram79_run8 : Option (Grid 11) := box36653_3_gram79_run8Rows.map Grid.ofRows
private theorem box36653_3_gram79_run8_eq : (box36653_3_gram79_run0.bind (run row36653Orientation.signs 8 0x543043a5438553a4a35454315360316053a860a86184a083a052a342643143803260531042104286a685)) = box36653_3_gram79_run8 := by decide +kernel

private def box36653_3_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram79_run8.bind (run row36653Orientation.signs 8 0x543043a5438553a4a35454315360316053a860a86184a083a052))).map Grid.toRows)
private def box36653_3_gram79_run16 : Option (Grid 11) := box36653_3_gram79_run16Rows.map Grid.ofRows
private theorem box36653_3_gram79_run16_eq : (box36653_3_gram79_run8.bind (run row36653Orientation.signs 8 0x543043a5438553a4a35454315360316053a860a86184a083a052)) = box36653_3_gram79_run16 := by decide +kernel

private def box36653_3_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram79_run16.bind (run row36653Orientation.signs 5 0x543043a5438553a4a354))).map Grid.toRows)
private def box36653_3_gram79_run24 : Option (Grid 11) := box36653_3_gram79_run24Rows.map Grid.ofRows
private theorem box36653_3_gram79_run24_eq : (box36653_3_gram79_run16.bind (run row36653Orientation.signs 5 0x543043a5438553a4a354)) = box36653_3_gram79_run24 := by decide +kernel

private theorem box36653_3_gram79_run : box36653_3_gram75_right.bind (run row36653Orientation.signs 29 0x543043a5438553a4a35454315360316053a860a86184a083a052a342643143803260531042104286a685a2854085615265803180815081308210) = box36653_3_gram79_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x543043a5438553a4a35454315360316053a860a86184a083a052a342643143803260531042104286a685a2854085615265803180815081308210 box36653_3_gram79_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x543043a5438553a4a35454315360316053a860a86184a083a052a342643143803260531042104286a685 box36653_3_gram79_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x543043a5438553a4a35454315360316053a860a86184a083a052 box36653_3_gram79_run16_eq (box36653_3_gram79_run24_eq)))

def box36653_3_gram79 : Tree 11 := .close 29 0x543043a5438553a4a35454315360316053a860a86184a083a052a342643143803260531042104286a685a2854085615265803180815081308210
private theorem box36653_3_gram79_checked : box36653_3_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram75_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram79_run (by decide +kernel)

def box36653_3_gram75 : Tree 11 := .split 4 0x615265a854a882a5 0 8 (170209619367749) box36653_3_gram76 box36653_3_gram79
private theorem box36653_3_gram75_checked : box36653_3_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram74_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram75_run box36653_3_gram75_left_eq box36653_3_gram75_right_eq box36653_3_gram76_checked box36653_3_gram79_checked

private theorem box36653_3_gram80_run : box36653_3_gram74_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram74_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram74_right

private def box36653_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram74_right 0 0 0 8 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram80_left : Option (Grid 11) := box36653_3_gram80_leftRows.map Grid.ofRows
private theorem box36653_3_gram80_left_eq : splitChild? row36653Orientation.signs box36653_3_gram74_right 0 0 0 8 (170209619367749) false = box36653_3_gram80_left := by decide +kernel

private def box36653_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram74_right 0 0 0 8 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram80_right : Option (Grid 11) := box36653_3_gram80_rightRows.map Grid.ofRows
private theorem box36653_3_gram80_right_eq : splitChild? row36653Orientation.signs box36653_3_gram74_right 0 0 0 8 (170209619367749) true = box36653_3_gram80_right := by decide +kernel

private def box36653_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram80_left.bind (run row36653Orientation.signs 8 0x53a8a384438040834380531040833180))).map Grid.toRows)
private def box36653_3_gram81_run0 : Option (Grid 11) := box36653_3_gram81_run0Rows.map Grid.ofRows
private theorem box36653_3_gram81_run0_eq : (box36653_3_gram80_left.bind (run row36653Orientation.signs 8 0x53a8a384438040834380531040833180)) = box36653_3_gram81_run0 := by decide +kernel

private theorem box36653_3_gram81_run : box36653_3_gram80_left.bind (run row36653Orientation.signs 8 0x53a8a384438040834380531040833180) = box36653_3_gram81_run0 :=
  box36653_3_gram81_run0_eq

private def box36653_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram81_run0 0 0 0 5 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram81_left : Option (Grid 11) := box36653_3_gram81_leftRows.map Grid.ofRows
private theorem box36653_3_gram81_left_eq : splitChild? row36653Orientation.signs box36653_3_gram81_run0 0 0 0 5 (67299320061414) false = box36653_3_gram81_left := by decide +kernel

private def box36653_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram81_run0 0 0 0 5 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram81_right : Option (Grid 11) := box36653_3_gram81_rightRows.map Grid.ofRows
private theorem box36653_3_gram81_right_eq : splitChild? row36653Orientation.signs box36653_3_gram81_run0 0 0 0 5 (67299320061414) true = box36653_3_gram81_right := by decide +kernel

private def box36653_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram81_left.bind (run row36653Orientation.signs 4 0x5083538053605310))).map Grid.toRows)
private def box36653_3_gram82_run0 : Option (Grid 11) := box36653_3_gram82_run0Rows.map Grid.ofRows
private theorem box36653_3_gram82_run0_eq : (box36653_3_gram81_left.bind (run row36653Orientation.signs 4 0x5083538053605310)) = box36653_3_gram82_run0 := by decide +kernel

private theorem box36653_3_gram82_run : box36653_3_gram81_left.bind (run row36653Orientation.signs 4 0x5083538053605310) = box36653_3_gram82_run0 :=
  box36653_3_gram82_run0_eq

def box36653_3_gram82 : Tree 11 := .close 4 0x5083538053605310
private theorem box36653_3_gram82_checked : box36653_3_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram81_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram82_run (by decide +kernel)

private def box36653_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram81_right.bind (run row36653Orientation.signs 4 0x5360821021505410))).map Grid.toRows)
private def box36653_3_gram83_run0 : Option (Grid 11) := box36653_3_gram83_run0Rows.map Grid.ofRows
private theorem box36653_3_gram83_run0_eq : (box36653_3_gram81_right.bind (run row36653Orientation.signs 4 0x5360821021505410)) = box36653_3_gram83_run0 := by decide +kernel

private theorem box36653_3_gram83_run : box36653_3_gram81_right.bind (run row36653Orientation.signs 4 0x5360821021505410) = box36653_3_gram83_run0 :=
  box36653_3_gram83_run0_eq

private def box36653_3_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram83_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram83_left : Option (Grid 11) := box36653_3_gram83_leftRows.map Grid.ofRows
private theorem box36653_3_gram83_left_eq : splitChild? row36653Orientation.signs box36653_3_gram83_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram83_left := by decide +kernel

private def box36653_3_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram83_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram83_right : Option (Grid 11) := box36653_3_gram83_rightRows.map Grid.ofRows
private theorem box36653_3_gram83_right_eq : splitChild? row36653Orientation.signs box36653_3_gram83_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram83_right := by decide +kernel

private def box36653_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram83_left.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543131203251315053805360605253a8658231808150))).map Grid.toRows)
private def box36653_3_gram84_run0 : Option (Grid 11) := box36653_3_gram84_run0Rows.map Grid.ofRows
private theorem box36653_3_gram84_run0_eq : (box36653_3_gram83_left.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543131203251315053805360605253a8658231808150)) = box36653_3_gram84_run0 := by decide +kernel

private def box36653_3_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram84_run0.bind (run row36653Orientation.signs 7 0x83a5a38553a4a354543131203251))).map Grid.toRows)
private def box36653_3_gram84_run8 : Option (Grid 11) := box36653_3_gram84_run8Rows.map Grid.ofRows
private theorem box36653_3_gram84_run8_eq : (box36653_3_gram84_run0.bind (run row36653Orientation.signs 7 0x83a5a38553a4a354543131203251)) = box36653_3_gram84_run8 := by decide +kernel

private theorem box36653_3_gram84_run : box36653_3_gram83_left.bind (run row36653Orientation.signs 15 0x83a5a38553a4a354543131203251315053805360605253a8658231808150) = box36653_3_gram84_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x83a5a38553a4a354543131203251315053805360605253a8658231808150 box36653_3_gram84_run0_eq (box36653_3_gram84_run8_eq)

def box36653_3_gram84 : Tree 11 := .close 15 0x83a5a38553a4a354543131203251315053805360605253a8658231808150
private theorem box36653_3_gram84_checked : box36653_3_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram83_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram84_run (by decide +kernel)

private def box36653_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram83_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_3_gram85_run0 : Option (Grid 11) := box36653_3_gram85_run0Rows.map Grid.ofRows
private theorem box36653_3_gram85_run0_eq : (box36653_3_gram83_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_3_gram85_run0 := by decide +kernel

private theorem box36653_3_gram85_run : box36653_3_gram83_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_3_gram85_run0 :=
  box36653_3_gram85_run0_eq

def box36653_3_gram85 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_3_gram85_checked : box36653_3_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram83_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram85_run (by decide +kernel)

def box36653_3_gram83 : Tree 11 := .split 4 0x5360821021505410 5 8 (-118754469714583) box36653_3_gram84 box36653_3_gram85
private theorem box36653_3_gram83_checked : box36653_3_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram81_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram83_run box36653_3_gram83_left_eq box36653_3_gram83_right_eq box36653_3_gram84_checked box36653_3_gram85_checked

def box36653_3_gram81 : Tree 11 := .split 8 0x53a8a384438040834380531040833180 0 5 (67299320061414) box36653_3_gram82 box36653_3_gram83
private theorem box36653_3_gram81_checked : box36653_3_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram80_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram81_run box36653_3_gram81_left_eq box36653_3_gram81_right_eq box36653_3_gram82_checked box36653_3_gram83_checked

private def box36653_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram80_right.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635053a8605361526052a3426530421053a84286a285a3846582438053603260531082104083438031808130))).map Grid.toRows)
private def box36653_3_gram86_run0 : Option (Grid 11) := box36653_3_gram86_run0Rows.map Grid.ofRows
private theorem box36653_3_gram86_run0_eq : (box36653_3_gram80_right.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635053a8605361526052a3426530421053a84286a285a3846582438053603260531082104083438031808130)) = box36653_3_gram86_run0 := by decide +kernel

private def box36653_3_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram86_run0.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635053a8605361526052a3426530421053a84286a285a38465824380))).map Grid.toRows)
private def box36653_3_gram86_run8 : Option (Grid 11) := box36653_3_gram86_run8Rows.map Grid.ofRows
private theorem box36653_3_gram86_run8_eq : (box36653_3_gram86_run0.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635053a8605361526052a3426530421053a84286a285a38465824380)) = box36653_3_gram86_run8 := by decide +kernel

private def box36653_3_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram86_run8.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635053a8605361526052a342))).map Grid.toRows)
private def box36653_3_gram86_run16 : Option (Grid 11) := box36653_3_gram86_run16Rows.map Grid.ofRows
private theorem box36653_3_gram86_run16_eq : (box36653_3_gram86_run8.bind (run row36653Orientation.signs 8 0x83a553a4a354543153603160635053a8605361526052a342)) = box36653_3_gram86_run16 := by decide +kernel

private def box36653_3_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram86_run16.bind (run row36653Orientation.signs 4 0x83a553a4a3545431))).map Grid.toRows)
private def box36653_3_gram86_run24 : Option (Grid 11) := box36653_3_gram86_run24Rows.map Grid.ofRows
private theorem box36653_3_gram86_run24_eq : (box36653_3_gram86_run16.bind (run row36653Orientation.signs 4 0x83a553a4a3545431)) = box36653_3_gram86_run24 := by decide +kernel

private theorem box36653_3_gram86_run : box36653_3_gram80_right.bind (run row36653Orientation.signs 28 0x83a553a4a354543153603160635053a8605361526052a3426530421053a84286a285a3846582438053603260531082104083438031808130) = box36653_3_gram86_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x83a553a4a354543153603160635053a8605361526052a3426530421053a84286a285a3846582438053603260531082104083438031808130 box36653_3_gram86_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x83a553a4a354543153603160635053a8605361526052a3426530421053a84286a285a38465824380 box36653_3_gram86_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x83a553a4a354543153603160635053a8605361526052a342 box36653_3_gram86_run16_eq (box36653_3_gram86_run24_eq)))

def box36653_3_gram86 : Tree 11 := .close 28 0x83a553a4a354543153603160635053a8605361526052a3426530421053a84286a285a3846582438053603260531082104083438031808130
private theorem box36653_3_gram86_checked : box36653_3_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram80_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram86_run (by decide +kernel)

def box36653_3_gram80 : Tree 11 := .split 0 0x0 0 8 (170209619367749) box36653_3_gram81 box36653_3_gram86
private theorem box36653_3_gram80_checked : box36653_3_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram74_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram80_run box36653_3_gram80_left_eq box36653_3_gram80_right_eq box36653_3_gram81_checked box36653_3_gram86_checked

def box36653_3_gram74 : Tree 11 := .split 1 0x2150 5 8 (-144482044541166) box36653_3_gram75 box36653_3_gram80
private theorem box36653_3_gram74_checked : box36653_3_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram70_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram74_run box36653_3_gram74_left_eq box36653_3_gram74_right_eq box36653_3_gram75_checked box36653_3_gram80_checked

def box36653_3_gram70 : Tree 11 := .split 3 0x608340838130 0 5 (41571745234831) box36653_3_gram71 box36653_3_gram74
private theorem box36653_3_gram70_checked : box36653_3_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram70_run box36653_3_gram70_left_eq box36653_3_gram70_right_eq box36653_3_gram71_checked box36653_3_gram74_checked

def box36653_3_gram40 : Tree 11 := .split 0 0x0 0 8 (144482044541165) box36653_3_gram41 box36653_3_gram70
private theorem box36653_3_gram40_checked : box36653_3_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram40_run box36653_3_gram40_left_eq box36653_3_gram40_right_eq box36653_3_gram41_checked box36653_3_gram70_checked

private theorem box36653_3_gram87_run : box36653_3_gram39_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram39_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram39_right

private def box36653_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram39_right 0 0 0 8 (144482044541165) false).map Grid.toRows)
private def box36653_3_gram87_left : Option (Grid 11) := box36653_3_gram87_leftRows.map Grid.ofRows
private theorem box36653_3_gram87_left_eq : splitChild? row36653Orientation.signs box36653_3_gram39_right 0 0 0 8 (144482044541165) false = box36653_3_gram87_left := by decide +kernel

private def box36653_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram39_right 0 0 0 8 (144482044541165) true).map Grid.toRows)
private def box36653_3_gram87_right : Option (Grid 11) := box36653_3_gram87_rightRows.map Grid.ofRows
private theorem box36653_3_gram87_right_eq : splitChild? row36653Orientation.signs box36653_3_gram39_right 0 0 0 8 (144482044541165) true = box36653_3_gram87_right := by decide +kernel

private theorem box36653_3_gram88_run : box36653_3_gram87_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram87_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram87_left

private def box36653_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram87_left 0 0 5 8 (-41571745234832) false).map Grid.toRows)
private def box36653_3_gram88_left : Option (Grid 11) := box36653_3_gram88_leftRows.map Grid.ofRows
private theorem box36653_3_gram88_left_eq : splitChild? row36653Orientation.signs box36653_3_gram87_left 0 0 5 8 (-41571745234832) false = box36653_3_gram88_left := by decide +kernel

private def box36653_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram87_left 0 0 5 8 (-41571745234832) true).map Grid.toRows)
private def box36653_3_gram88_right : Option (Grid 11) := box36653_3_gram88_rightRows.map Grid.ofRows
private theorem box36653_3_gram88_right_eq : splitChild? row36653Orientation.signs box36653_3_gram87_left 0 0 5 8 (-41571745234832) true = box36653_3_gram88_right := by decide +kernel

private def box36653_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram88_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_3_gram89_run0 : Option (Grid 11) := box36653_3_gram89_run0Rows.map Grid.ofRows
private theorem box36653_3_gram89_run0_eq : (box36653_3_gram88_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_3_gram89_run0 := by decide +kernel

private theorem box36653_3_gram89_run : box36653_3_gram88_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_3_gram89_run0 :=
  box36653_3_gram89_run0_eq

private def box36653_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram89_run0 0 0 0 5 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram89_left : Option (Grid 11) := box36653_3_gram89_leftRows.map Grid.ofRows
private theorem box36653_3_gram89_left_eq : splitChild? row36653Orientation.signs box36653_3_gram89_run0 0 0 0 5 (41571745234831) false = box36653_3_gram89_left := by decide +kernel

private def box36653_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram89_run0 0 0 0 5 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram89_right : Option (Grid 11) := box36653_3_gram89_rightRows.map Grid.ofRows
private theorem box36653_3_gram89_right_eq : splitChild? row36653Orientation.signs box36653_3_gram89_run0 0 0 0 5 (41571745234831) true = box36653_3_gram89_right := by decide +kernel

private def box36653_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram89_left.bind (run row36653Orientation.signs 2 0x80535320))).map Grid.toRows)
private def box36653_3_gram90_run0 : Option (Grid 11) := box36653_3_gram90_run0Rows.map Grid.ofRows
private theorem box36653_3_gram90_run0_eq : (box36653_3_gram89_left.bind (run row36653Orientation.signs 2 0x80535320)) = box36653_3_gram90_run0 := by decide +kernel

private theorem box36653_3_gram90_run : box36653_3_gram89_left.bind (run row36653Orientation.signs 2 0x80535320) = box36653_3_gram90_run0 :=
  box36653_3_gram90_run0_eq

def box36653_3_gram90 : Tree 11 := .close 2 0x80535320
private theorem box36653_3_gram90_checked : box36653_3_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram89_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram90_run (by decide +kernel)

private theorem box36653_3_gram91_run : box36653_3_gram89_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram89_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram89_right

private def box36653_3_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram89_right 0 0 0 5 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram91_left : Option (Grid 11) := box36653_3_gram91_leftRows.map Grid.ofRows
private theorem box36653_3_gram91_left_eq : splitChild? row36653Orientation.signs box36653_3_gram89_right 0 0 0 5 (67299320061414) false = box36653_3_gram91_left := by decide +kernel

private def box36653_3_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram89_right 0 0 0 5 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram91_right : Option (Grid 11) := box36653_3_gram91_rightRows.map Grid.ofRows
private theorem box36653_3_gram91_right_eq : splitChild? row36653Orientation.signs box36653_3_gram89_right 0 0 0 5 (67299320061414) true = box36653_3_gram91_right := by decide +kernel

private def box36653_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram91_left.bind (run row36653Orientation.signs 7 0x5380853053a85083805385305320))).map Grid.toRows)
private def box36653_3_gram92_run0 : Option (Grid 11) := box36653_3_gram92_run0Rows.map Grid.ofRows
private theorem box36653_3_gram92_run0_eq : (box36653_3_gram91_left.bind (run row36653Orientation.signs 7 0x5380853053a85083805385305320)) = box36653_3_gram92_run0 := by decide +kernel

private theorem box36653_3_gram92_run : box36653_3_gram91_left.bind (run row36653Orientation.signs 7 0x5380853053a85083805385305320) = box36653_3_gram92_run0 :=
  box36653_3_gram92_run0_eq

def box36653_3_gram92 : Tree 11 := .close 7 0x5380853053a85083805385305320
private theorem box36653_3_gram92_checked : box36653_3_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram91_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram92_run (by decide +kernel)

private def box36653_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram91_right.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_3_gram93_run0 : Option (Grid 11) := box36653_3_gram93_run0Rows.map Grid.ofRows
private theorem box36653_3_gram93_run0_eq : (box36653_3_gram91_right.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_3_gram93_run0 := by decide +kernel

private theorem box36653_3_gram93_run : box36653_3_gram91_right.bind (run row36653Orientation.signs 2 0x81502150) = box36653_3_gram93_run0 :=
  box36653_3_gram93_run0_eq

private def box36653_3_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram93_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram93_left : Option (Grid 11) := box36653_3_gram93_leftRows.map Grid.ofRows
private theorem box36653_3_gram93_left_eq : splitChild? row36653Orientation.signs box36653_3_gram93_run0 0 0 0 8 (118754469714581) false = box36653_3_gram93_left := by decide +kernel

private def box36653_3_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram93_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram93_right : Option (Grid 11) := box36653_3_gram93_rightRows.map Grid.ofRows
private theorem box36653_3_gram93_right_eq : splitChild? row36653Orientation.signs box36653_3_gram93_run0 0 0 0 8 (118754469714581) true = box36653_3_gram93_right := by decide +kernel

private def box36653_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram93_left.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a3424251548053804380531032104286a28540813180825081508210))).map Grid.toRows)
private def box36653_3_gram94_run0 : Option (Grid 11) := box36653_3_gram94_run0Rows.map Grid.ofRows
private theorem box36653_3_gram94_run0_eq : (box36653_3_gram93_left.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a3424251548053804380531032104286a28540813180825081508210)) = box36653_3_gram94_run0 := by decide +kernel

private def box36653_3_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram94_run0.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a34242515480538043805310))).map Grid.toRows)
private def box36653_3_gram94_run8 : Option (Grid 11) := box36653_3_gram94_run8Rows.map Grid.ofRows
private theorem box36653_3_gram94_run8_eq : (box36653_3_gram94_run0.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a34242515480538043805310)) = box36653_3_gram94_run8 := by decide +kernel

private def box36653_3_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram94_run8.bind (run row36653Orientation.signs 3 0xa085a0835083))).map Grid.toRows)
private def box36653_3_gram94_run16 : Option (Grid 11) := box36653_3_gram94_run16Rows.map Grid.ofRows
private theorem box36653_3_gram94_run16_eq : (box36653_3_gram94_run8.bind (run row36653Orientation.signs 3 0xa085a0835083)) = box36653_3_gram94_run16 := by decide +kernel

private theorem box36653_3_gram94_run : box36653_3_gram93_left.bind (run row36653Orientation.signs 19 0xa085a08350838053a052a3424251548053804380531032104286a28540813180825081508210) = box36653_3_gram94_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa085a08350838053a052a3424251548053804380531032104286a28540813180825081508210 box36653_3_gram94_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa085a08350838053a052a34242515480538043805310 box36653_3_gram94_run8_eq (box36653_3_gram94_run16_eq))

def box36653_3_gram94 : Tree 11 := .close 19 0xa085a08350838053a052a3424251548053804380531032104286a28540813180825081508210
private theorem box36653_3_gram94_checked : box36653_3_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram93_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram94_run (by decide +kernel)

private def box36653_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram93_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_3_gram95_run0 : Option (Grid 11) := box36653_3_gram95_run0Rows.map Grid.ofRows
private theorem box36653_3_gram95_run0_eq : (box36653_3_gram93_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_3_gram95_run0 := by decide +kernel

private theorem box36653_3_gram95_run : box36653_3_gram93_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_3_gram95_run0 :=
  box36653_3_gram95_run0_eq

def box36653_3_gram95 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_3_gram95_checked : box36653_3_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram93_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram95_run (by decide +kernel)

def box36653_3_gram93 : Tree 11 := .split 2 0x81502150 0 8 (118754469714581) box36653_3_gram94 box36653_3_gram95
private theorem box36653_3_gram93_checked : box36653_3_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram91_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram93_run box36653_3_gram93_left_eq box36653_3_gram93_right_eq box36653_3_gram94_checked box36653_3_gram95_checked

def box36653_3_gram91 : Tree 11 := .split 0 0x0 0 5 (67299320061414) box36653_3_gram92 box36653_3_gram93
private theorem box36653_3_gram91_checked : box36653_3_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram89_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram91_run box36653_3_gram91_left_eq box36653_3_gram91_right_eq box36653_3_gram92_checked box36653_3_gram93_checked

def box36653_3_gram89 : Tree 11 := .split 1 0x53a8 0 5 (41571745234831) box36653_3_gram90 box36653_3_gram91
private theorem box36653_3_gram89_checked : box36653_3_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram88_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram89_run box36653_3_gram89_left_eq box36653_3_gram89_right_eq box36653_3_gram90_checked box36653_3_gram91_checked

private def box36653_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram88_right.bind (run row36653Orientation.signs 8 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083405154a0a340a083a340a083a384438040515480a05240515480508353a8a285))).map Grid.toRows)
private def box36653_3_gram96_run0 : Option (Grid 11) := box36653_3_gram96_run0Rows.map Grid.ofRows
private theorem box36653_3_gram96_run0_eq : (box36653_3_gram88_right.bind (run row36653Orientation.signs 8 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083405154a0a340a083a340a083a384438040515480a05240515480508353a8a285)) = box36653_3_gram96_run0 := by decide +kernel

private def box36653_3_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram96_run0.bind (run row36653Orientation.signs 8 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083405154a0a340a083a340a083a3844380))).map Grid.toRows)
private def box36653_3_gram96_run8 : Option (Grid 11) := box36653_3_gram96_run8Rows.map Grid.ofRows
private theorem box36653_3_gram96_run8_eq : (box36653_3_gram96_run0.bind (run row36653Orientation.signs 8 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083405154a0a340a083a340a083a3844380)) = box36653_3_gram96_run8 := by decide +kernel

private def box36653_3_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram96_run8.bind (run row36653Orientation.signs 8 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083))).map Grid.toRows)
private def box36653_3_gram96_run16 : Option (Grid 11) := box36653_3_gram96_run16Rows.map Grid.ofRows
private theorem box36653_3_gram96_run16_eq : (box36653_3_gram96_run8.bind (run row36653Orientation.signs 8 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083)) = box36653_3_gram96_run16 := by decide +kernel

private def box36653_3_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram96_run16.bind (run row36653Orientation.signs 6 0x43a04380a45040a5a054a083))).map Grid.toRows)
private def box36653_3_gram96_run24 : Option (Grid 11) := box36653_3_gram96_run24Rows.map Grid.ofRows
private theorem box36653_3_gram96_run24_eq : (box36653_3_gram96_run16.bind (run row36653Orientation.signs 6 0x43a04380a45040a5a054a083)) = box36653_3_gram96_run24 := by decide +kernel

private theorem box36653_3_gram96_run : box36653_3_gram88_right.bind (run row36653Orientation.signs 30 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083405154a0a340a083a340a083a384438040515480a05240515480508353a8a285) = box36653_3_gram96_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083405154a0a340a083a340a083a384438040515480a05240515480508353a8a285 box36653_3_gram96_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083405154a0a340a083a340a083a3844380 box36653_3_gram96_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083 box36653_3_gram96_run16_eq (box36653_3_gram96_run24_eq)))

def box36653_3_gram96 : Tree 11 := .close 30 0x43a04380a45040a5a054a08354a1a45154a0a450a340a154a054a083405154a0a340a083a340a083a384438040515480a05240515480508353a8a285
private theorem box36653_3_gram96_checked : box36653_3_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram88_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram96_run (by decide +kernel)

def box36653_3_gram88 : Tree 11 := .split 0 0x0 5 8 (-41571745234832) box36653_3_gram89 box36653_3_gram96
private theorem box36653_3_gram88_checked : box36653_3_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram87_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram88_run box36653_3_gram88_left_eq box36653_3_gram88_right_eq box36653_3_gram89_checked box36653_3_gram96_checked

private def box36653_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram87_right.bind (run row36653Orientation.signs 1 0x4083))).map Grid.toRows)
private def box36653_3_gram97_run0 : Option (Grid 11) := box36653_3_gram97_run0Rows.map Grid.ofRows
private theorem box36653_3_gram97_run0_eq : (box36653_3_gram87_right.bind (run row36653Orientation.signs 1 0x4083)) = box36653_3_gram97_run0 := by decide +kernel

private theorem box36653_3_gram97_run : box36653_3_gram87_right.bind (run row36653Orientation.signs 1 0x4083) = box36653_3_gram97_run0 :=
  box36653_3_gram97_run0_eq

private def box36653_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram97_run0 0 0 5 8 (-41571745234832) false).map Grid.toRows)
private def box36653_3_gram97_left : Option (Grid 11) := box36653_3_gram97_leftRows.map Grid.ofRows
private theorem box36653_3_gram97_left_eq : splitChild? row36653Orientation.signs box36653_3_gram97_run0 0 0 5 8 (-41571745234832) false = box36653_3_gram97_left := by decide +kernel

private def box36653_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram97_run0 0 0 5 8 (-41571745234832) true).map Grid.toRows)
private def box36653_3_gram97_right : Option (Grid 11) := box36653_3_gram97_rightRows.map Grid.ofRows
private theorem box36653_3_gram97_right_eq : splitChild? row36653Orientation.signs box36653_3_gram97_run0 0 0 5 8 (-41571745234832) true = box36653_3_gram97_right := by decide +kernel

private def box36653_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram97_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_3_gram98_run0 : Option (Grid 11) := box36653_3_gram98_run0Rows.map Grid.ofRows
private theorem box36653_3_gram98_run0_eq : (box36653_3_gram97_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_3_gram98_run0 := by decide +kernel

private theorem box36653_3_gram98_run : box36653_3_gram97_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_3_gram98_run0 :=
  box36653_3_gram98_run0_eq

private def box36653_3_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram98_run0 0 0 0 5 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram98_left : Option (Grid 11) := box36653_3_gram98_leftRows.map Grid.ofRows
private theorem box36653_3_gram98_left_eq : splitChild? row36653Orientation.signs box36653_3_gram98_run0 0 0 0 5 (41571745234831) false = box36653_3_gram98_left := by decide +kernel

private def box36653_3_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram98_run0 0 0 0 5 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram98_right : Option (Grid 11) := box36653_3_gram98_rightRows.map Grid.ofRows
private theorem box36653_3_gram98_right_eq : splitChild? row36653Orientation.signs box36653_3_gram98_run0 0 0 0 5 (41571745234831) true = box36653_3_gram98_right := by decide +kernel

private def box36653_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram98_left.bind (run row36653Orientation.signs 7 0x8530532053a85021215085305320))).map Grid.toRows)
private def box36653_3_gram99_run0 : Option (Grid 11) := box36653_3_gram99_run0Rows.map Grid.ofRows
private theorem box36653_3_gram99_run0_eq : (box36653_3_gram98_left.bind (run row36653Orientation.signs 7 0x8530532053a85021215085305320)) = box36653_3_gram99_run0 := by decide +kernel

private theorem box36653_3_gram99_run : box36653_3_gram98_left.bind (run row36653Orientation.signs 7 0x8530532053a85021215085305320) = box36653_3_gram99_run0 :=
  box36653_3_gram99_run0_eq

def box36653_3_gram99 : Tree 11 := .close 7 0x8530532053a85021215085305320
private theorem box36653_3_gram99_checked : box36653_3_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram98_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram99_run (by decide +kernel)

private theorem box36653_3_gram100_run : box36653_3_gram98_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram98_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram98_right

private def box36653_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram98_right 0 0 0 8 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram100_left : Option (Grid 11) := box36653_3_gram100_leftRows.map Grid.ofRows
private theorem box36653_3_gram100_left_eq : splitChild? row36653Orientation.signs box36653_3_gram98_right 0 0 0 8 (170209619367749) false = box36653_3_gram100_left := by decide +kernel

private def box36653_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram98_right 0 0 0 8 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram100_right : Option (Grid 11) := box36653_3_gram100_rightRows.map Grid.ofRows
private theorem box36653_3_gram100_right_eq : splitChild? row36653Orientation.signs box36653_3_gram98_right 0 0 0 8 (170209619367749) true = box36653_3_gram100_right := by decide +kernel

private def box36653_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram100_left.bind (run row36653Orientation.signs 7 0x80535380531053a8a38443803180))).map Grid.toRows)
private def box36653_3_gram101_run0 : Option (Grid 11) := box36653_3_gram101_run0Rows.map Grid.ofRows
private theorem box36653_3_gram101_run0_eq : (box36653_3_gram100_left.bind (run row36653Orientation.signs 7 0x80535380531053a8a38443803180)) = box36653_3_gram101_run0 := by decide +kernel

private theorem box36653_3_gram101_run : box36653_3_gram100_left.bind (run row36653Orientation.signs 7 0x80535380531053a8a38443803180) = box36653_3_gram101_run0 :=
  box36653_3_gram101_run0_eq

def box36653_3_gram101 : Tree 11 := .close 7 0x80535380531053a8a38443803180
private theorem box36653_3_gram101_checked : box36653_3_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram100_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram101_run (by decide +kernel)

private def box36653_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram100_right.bind (run row36653Orientation.signs 8 0x8350853053a8a38450835380438053104083438031808130))).map Grid.toRows)
private def box36653_3_gram102_run0 : Option (Grid 11) := box36653_3_gram102_run0Rows.map Grid.ofRows
private theorem box36653_3_gram102_run0_eq : (box36653_3_gram100_right.bind (run row36653Orientation.signs 8 0x8350853053a8a38450835380438053104083438031808130)) = box36653_3_gram102_run0 := by decide +kernel

private def box36653_3_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram102_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a384))).map Grid.toRows)
private def box36653_3_gram102_run8 : Option (Grid 11) := box36653_3_gram102_run8Rows.map Grid.ofRows
private theorem box36653_3_gram102_run8_eq : (box36653_3_gram102_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a384)) = box36653_3_gram102_run8 := by decide +kernel

private theorem box36653_3_gram102_run : box36653_3_gram100_right.bind (run row36653Orientation.signs 12 0x8350853053a8a38450835380438053104083438031808130) = box36653_3_gram102_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x8350853053a8a38450835380438053104083438031808130 box36653_3_gram102_run0_eq (box36653_3_gram102_run8_eq)

def box36653_3_gram102 : Tree 11 := .close 12 0x8350853053a8a38450835380438053104083438031808130
private theorem box36653_3_gram102_checked : box36653_3_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram100_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram102_run (by decide +kernel)

def box36653_3_gram100 : Tree 11 := .split 0 0x0 0 8 (170209619367749) box36653_3_gram101 box36653_3_gram102
private theorem box36653_3_gram100_checked : box36653_3_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram98_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram100_run box36653_3_gram100_left_eq box36653_3_gram100_right_eq box36653_3_gram101_checked box36653_3_gram102_checked

def box36653_3_gram98 : Tree 11 := .split 1 0x53a8 0 5 (41571745234831) box36653_3_gram99 box36653_3_gram100
private theorem box36653_3_gram98_checked : box36653_3_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram97_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram98_run box36653_3_gram98_left_eq box36653_3_gram98_right_eq box36653_3_gram99_checked box36653_3_gram100_checked

private def box36653_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram97_right.bind (run row36653Orientation.signs 8 0x318050838152825021505320508353a8))).map Grid.toRows)
private def box36653_3_gram103_run0 : Option (Grid 11) := box36653_3_gram103_run0Rows.map Grid.ofRows
private theorem box36653_3_gram103_run0_eq : (box36653_3_gram97_right.bind (run row36653Orientation.signs 8 0x318050838152825021505320508353a8)) = box36653_3_gram103_run0 := by decide +kernel

private theorem box36653_3_gram103_run : box36653_3_gram97_right.bind (run row36653Orientation.signs 8 0x318050838152825021505320508353a8) = box36653_3_gram103_run0 :=
  box36653_3_gram103_run0_eq

private def box36653_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram103_run0 0 0 0 5 (63102304956509) false).map Grid.toRows)
private def box36653_3_gram103_left : Option (Grid 11) := box36653_3_gram103_leftRows.map Grid.ofRows
private theorem box36653_3_gram103_left_eq : splitChild? row36653Orientation.signs box36653_3_gram103_run0 0 0 0 5 (63102304956509) false = box36653_3_gram103_left := by decide +kernel

private def box36653_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram103_run0 0 0 0 5 (63102304956509) true).map Grid.toRows)
private def box36653_3_gram103_right : Option (Grid 11) := box36653_3_gram103_rightRows.map Grid.ofRows
private theorem box36653_3_gram103_right_eq : splitChild? row36653Orientation.signs box36653_3_gram103_run0 0 0 0 5 (63102304956509) true = box36653_3_gram103_right := by decide +kernel

private def box36653_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram103_left.bind (run row36653Orientation.signs 2 0x85305310))).map Grid.toRows)
private def box36653_3_gram104_run0 : Option (Grid 11) := box36653_3_gram104_run0Rows.map Grid.ofRows
private theorem box36653_3_gram104_run0_eq : (box36653_3_gram103_left.bind (run row36653Orientation.signs 2 0x85305310)) = box36653_3_gram104_run0 := by decide +kernel

private theorem box36653_3_gram104_run : box36653_3_gram103_left.bind (run row36653Orientation.signs 2 0x85305310) = box36653_3_gram104_run0 :=
  box36653_3_gram104_run0_eq

def box36653_3_gram104 : Tree 11 := .close 2 0x85305310
private theorem box36653_3_gram104_checked : box36653_3_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram103_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram104_run (by decide +kernel)

private def box36653_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram103_right.bind (run row36653Orientation.signs 8 0xa08340834380a38581525380825021505310))).map Grid.toRows)
private def box36653_3_gram105_run0 : Option (Grid 11) := box36653_3_gram105_run0Rows.map Grid.ofRows
private theorem box36653_3_gram105_run0_eq : (box36653_3_gram103_right.bind (run row36653Orientation.signs 8 0xa08340834380a38581525380825021505310)) = box36653_3_gram105_run0 := by decide +kernel

private def box36653_3_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram105_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram105_run8 : Option (Grid 11) := box36653_3_gram105_run8Rows.map Grid.ofRows
private theorem box36653_3_gram105_run8_eq : (box36653_3_gram105_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram105_run8 := by decide +kernel

private theorem box36653_3_gram105_run : box36653_3_gram103_right.bind (run row36653Orientation.signs 9 0xa08340834380a38581525380825021505310) = box36653_3_gram105_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa08340834380a38581525380825021505310 box36653_3_gram105_run0_eq (box36653_3_gram105_run8_eq)

private def box36653_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram105_run8 0 0 0 8 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram105_left : Option (Grid 11) := box36653_3_gram105_leftRows.map Grid.ofRows
private theorem box36653_3_gram105_left_eq : splitChild? row36653Orientation.signs box36653_3_gram105_run8 0 0 0 8 (170209619367749) false = box36653_3_gram105_left := by decide +kernel

private def box36653_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram105_run8 0 0 0 8 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram105_right : Option (Grid 11) := box36653_3_gram105_rightRows.map Grid.ofRows
private theorem box36653_3_gram105_right_eq : splitChild? row36653Orientation.signs box36653_3_gram105_run8 0 0 0 8 (170209619367749) true = box36653_3_gram105_right := by decide +kernel

private def box36653_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram105_left.bind (run row36653Orientation.signs 4 0x8053504154808530))).map Grid.toRows)
private def box36653_3_gram106_run0 : Option (Grid 11) := box36653_3_gram106_run0Rows.map Grid.ofRows
private theorem box36653_3_gram106_run0_eq : (box36653_3_gram105_left.bind (run row36653Orientation.signs 4 0x8053504154808530)) = box36653_3_gram106_run0 := by decide +kernel

private theorem box36653_3_gram106_run : box36653_3_gram105_left.bind (run row36653Orientation.signs 4 0x8053504154808530) = box36653_3_gram106_run0 :=
  box36653_3_gram106_run0_eq

def box36653_3_gram106 : Tree 11 := .close 4 0x8053504154808530
private theorem box36653_3_gram106_checked : box36653_3_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram105_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram106_run (by decide +kernel)

private def box36653_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram105_right.bind (run row36653Orientation.signs 8 0xa054a0434051548043805410a3855083408380534081538043808150))).map Grid.toRows)
private def box36653_3_gram107_run0 : Option (Grid 11) := box36653_3_gram107_run0Rows.map Grid.ofRows
private theorem box36653_3_gram107_run0_eq : (box36653_3_gram105_right.bind (run row36653Orientation.signs 8 0xa054a0434051548043805410a3855083408380534081538043808150)) = box36653_3_gram107_run0 := by decide +kernel

private def box36653_3_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram107_run0.bind (run row36653Orientation.signs 6 0xa054a0434051548043805410))).map Grid.toRows)
private def box36653_3_gram107_run8 : Option (Grid 11) := box36653_3_gram107_run8Rows.map Grid.ofRows
private theorem box36653_3_gram107_run8_eq : (box36653_3_gram107_run0.bind (run row36653Orientation.signs 6 0xa054a0434051548043805410)) = box36653_3_gram107_run8 := by decide +kernel

private theorem box36653_3_gram107_run : box36653_3_gram105_right.bind (run row36653Orientation.signs 14 0xa054a0434051548043805410a3855083408380534081538043808150) = box36653_3_gram107_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a0434051548043805410a3855083408380534081538043808150 box36653_3_gram107_run0_eq (box36653_3_gram107_run8_eq)

def box36653_3_gram107 : Tree 11 := .close 14 0xa054a0434051548043805410a3855083408380534081538043808150
private theorem box36653_3_gram107_checked : box36653_3_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram105_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram107_run (by decide +kernel)

def box36653_3_gram105 : Tree 11 := .split 9 0xa08340834380a38581525380825021505310 0 8 (170209619367749) box36653_3_gram106 box36653_3_gram107
private theorem box36653_3_gram105_checked : box36653_3_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram103_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram105_run box36653_3_gram105_left_eq box36653_3_gram105_right_eq box36653_3_gram106_checked box36653_3_gram107_checked

def box36653_3_gram103 : Tree 11 := .split 8 0x318050838152825021505320508353a8 0 5 (63102304956509) box36653_3_gram104 box36653_3_gram105
private theorem box36653_3_gram103_checked : box36653_3_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram97_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram103_run box36653_3_gram103_left_eq box36653_3_gram103_right_eq box36653_3_gram104_checked box36653_3_gram105_checked

def box36653_3_gram97 : Tree 11 := .split 1 0x4083 5 8 (-41571745234832) box36653_3_gram98 box36653_3_gram103
private theorem box36653_3_gram97_checked : box36653_3_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram97_run box36653_3_gram97_left_eq box36653_3_gram97_right_eq box36653_3_gram98_checked box36653_3_gram103_checked

def box36653_3_gram87 : Tree 11 := .split 0 0x0 0 8 (144482044541165) box36653_3_gram88 box36653_3_gram97
private theorem box36653_3_gram87_checked : box36653_3_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram87_run box36653_3_gram87_left_eq box36653_3_gram87_right_eq box36653_3_gram88_checked box36653_3_gram97_checked

def box36653_3_gram39 : Tree 11 := .split 0 0x0 5 8 (-93026894887999) box36653_3_gram40 box36653_3_gram87
theorem box36653_3_gram39_checked : box36653_3_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram39_run box36653_3_gram39_left_eq box36653_3_gram39_right_eq box36653_3_gram40_checked box36653_3_gram87_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
