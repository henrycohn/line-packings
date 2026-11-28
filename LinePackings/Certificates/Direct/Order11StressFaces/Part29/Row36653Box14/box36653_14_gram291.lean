module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram290_left.bind (run row36653Orientation.signs 7 0x605265206052405165a854a84085))).map Grid.toRows)
private def box36653_14_gram291_run0 : Option (Grid 11) := box36653_14_gram291_run0Rows.map Grid.ofRows
private theorem box36653_14_gram291_run0_eq : (box36653_14_gram290_left.bind (run row36653Orientation.signs 7 0x605265206052405165a854a84085)) = box36653_14_gram291_run0 := by decide +kernel

private theorem box36653_14_gram291_run : box36653_14_gram290_left.bind (run row36653Orientation.signs 7 0x605265206052405165a854a84085) = box36653_14_gram291_run0 :=
  box36653_14_gram291_run0_eq

private def box36653_14_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram291_run0 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram291_left : Option (Grid 11) := box36653_14_gram291_leftRows.map Grid.ofRows
private theorem box36653_14_gram291_left_eq : splitChild? row36653Orientation.signs box36653_14_gram291_run0 0 0 0 5 (176009099206376) false = box36653_14_gram291_left := by decide +kernel

private def box36653_14_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram291_run0 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram291_right : Option (Grid 11) := box36653_14_gram291_rightRows.map Grid.ofRows
private theorem box36653_14_gram291_right_eq : splitChild? row36653Orientation.signs box36653_14_gram291_run0 0 0 0 5 (176009099206376) true = box36653_14_gram291_right := by decide +kernel

private def box36653_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram291_left.bind (run row36653Orientation.signs 8 0x6450652060526520612061846052815021506520))).map Grid.toRows)
private def box36653_14_gram292_run0 : Option (Grid 11) := box36653_14_gram292_run0Rows.map Grid.ofRows
private theorem box36653_14_gram292_run0_eq : (box36653_14_gram291_left.bind (run row36653Orientation.signs 8 0x6450652060526520612061846052815021506520)) = box36653_14_gram292_run0 := by decide +kernel

private def box36653_14_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram292_run0.bind (run row36653Orientation.signs 2 0x64506520))).map Grid.toRows)
private def box36653_14_gram292_run8 : Option (Grid 11) := box36653_14_gram292_run8Rows.map Grid.ofRows
private theorem box36653_14_gram292_run8_eq : (box36653_14_gram292_run0.bind (run row36653Orientation.signs 2 0x64506520)) = box36653_14_gram292_run8 := by decide +kernel

private theorem box36653_14_gram292_run : box36653_14_gram291_left.bind (run row36653Orientation.signs 10 0x6450652060526520612061846052815021506520) = box36653_14_gram292_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6450652060526520612061846052815021506520 box36653_14_gram292_run0_eq (box36653_14_gram292_run8_eq)

private def box36653_14_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram292_run8 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram292_left : Option (Grid 11) := box36653_14_gram292_leftRows.map Grid.ofRows
private theorem box36653_14_gram292_left_eq : splitChild? row36653Orientation.signs box36653_14_gram292_run8 0 0 0 8 (77382656350752) false = box36653_14_gram292_left := by decide +kernel

private def box36653_14_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram292_run8 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram292_right : Option (Grid 11) := box36653_14_gram292_rightRows.map Grid.ofRows
private theorem box36653_14_gram292_right_eq : splitChild? row36653Orientation.signs box36653_14_gram292_run8 0 0 0 8 (77382656350752) true = box36653_14_gram292_right := by decide +kernel

private def box36653_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram292_left.bind (run row36653Orientation.signs 8 0x608480644051648064305410408640515480))).map Grid.toRows)
private def box36653_14_gram293_run0 : Option (Grid 11) := box36653_14_gram293_run0Rows.map Grid.ofRows
private theorem box36653_14_gram293_run0_eq : (box36653_14_gram292_left.bind (run row36653Orientation.signs 8 0x608480644051648064305410408640515480)) = box36653_14_gram293_run0 := by decide +kernel

private def box36653_14_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram293_run0.bind (run row36653Orientation.signs 1 0x6084))).map Grid.toRows)
private def box36653_14_gram293_run8 : Option (Grid 11) := box36653_14_gram293_run8Rows.map Grid.ofRows
private theorem box36653_14_gram293_run8_eq : (box36653_14_gram293_run0.bind (run row36653Orientation.signs 1 0x6084)) = box36653_14_gram293_run8 := by decide +kernel

private theorem box36653_14_gram293_run : box36653_14_gram292_left.bind (run row36653Orientation.signs 9 0x608480644051648064305410408640515480) = box36653_14_gram293_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x608480644051648064305410408640515480 box36653_14_gram293_run0_eq (box36653_14_gram293_run8_eq)

def box36653_14_gram293 : Tree 11 := .close 9 0x608480644051648064305410408640515480
private theorem box36653_14_gram293_checked : box36653_14_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram292_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram293_run (by decide +kernel)

private def box36653_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram292_right.bind (run row36653Orientation.signs 8 0x408660524051643165805480438031808150))).map Grid.toRows)
private def box36653_14_gram294_run0 : Option (Grid 11) := box36653_14_gram294_run0Rows.map Grid.ofRows
private theorem box36653_14_gram294_run0_eq : (box36653_14_gram292_right.bind (run row36653Orientation.signs 8 0x408660524051643165805480438031808150)) = box36653_14_gram294_run0 := by decide +kernel

private def box36653_14_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram294_run0.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_14_gram294_run8 : Option (Grid 11) := box36653_14_gram294_run8Rows.map Grid.ofRows
private theorem box36653_14_gram294_run8_eq : (box36653_14_gram294_run0.bind (run row36653Orientation.signs 1 0x4086)) = box36653_14_gram294_run8 := by decide +kernel

private theorem box36653_14_gram294_run : box36653_14_gram292_right.bind (run row36653Orientation.signs 9 0x408660524051643165805480438031808150) = box36653_14_gram294_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x408660524051643165805480438031808150 box36653_14_gram294_run0_eq (box36653_14_gram294_run8_eq)

def box36653_14_gram294 : Tree 11 := .close 9 0x408660524051643165805480438031808150
private theorem box36653_14_gram294_checked : box36653_14_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram292_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram294_run (by decide +kernel)

def box36653_14_gram292 : Tree 11 := .split 10 0x6450652060526520612061846052815021506520 0 8 (77382656350752) box36653_14_gram293 box36653_14_gram294
private theorem box36653_14_gram292_checked : box36653_14_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram291_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram292_run box36653_14_gram292_left_eq box36653_14_gram292_right_eq box36653_14_gram293_checked box36653_14_gram294_checked

private def box36653_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram291_right.bind (run row36653Orientation.signs 8 0x60848054605240516480645065205410408560524051658054806520))).map Grid.toRows)
private def box36653_14_gram295_run0 : Option (Grid 11) := box36653_14_gram295_run0Rows.map Grid.ofRows
private theorem box36653_14_gram295_run0_eq : (box36653_14_gram291_right.bind (run row36653Orientation.signs 8 0x60848054605240516480645065205410408560524051658054806520)) = box36653_14_gram295_run0 := by decide +kernel

private def box36653_14_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram295_run0.bind (run row36653Orientation.signs 6 0x608480546052405164806450))).map Grid.toRows)
private def box36653_14_gram295_run8 : Option (Grid 11) := box36653_14_gram295_run8Rows.map Grid.ofRows
private theorem box36653_14_gram295_run8_eq : (box36653_14_gram295_run0.bind (run row36653Orientation.signs 6 0x608480546052405164806450)) = box36653_14_gram295_run8 := by decide +kernel

private theorem box36653_14_gram295_run : box36653_14_gram291_right.bind (run row36653Orientation.signs 14 0x60848054605240516480645065205410408560524051658054806520) = box36653_14_gram295_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x60848054605240516480645065205410408560524051658054806520 box36653_14_gram295_run0_eq (box36653_14_gram295_run8_eq)

def box36653_14_gram295 : Tree 11 := .close 14 0x60848054605240516480645065205410408560524051658054806520
private theorem box36653_14_gram295_checked : box36653_14_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram291_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram295_run (by decide +kernel)

def box36653_14_gram291 : Tree 11 := .split 7 0x605265206052405165a854a84085 0 5 (176009099206376) box36653_14_gram292 box36653_14_gram295
theorem box36653_14_gram291_checked : box36653_14_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram290_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram291_run box36653_14_gram291_left_eq box36653_14_gram291_right_eq box36653_14_gram292_checked box36653_14_gram295_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
