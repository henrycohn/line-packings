module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_18_gram289_run : box19941_18_gram288_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram288_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram288_left

private def box19941_18_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram288_left 0 0 3 11 (-80588626523383) false).map Grid.toRows)
private def box19941_18_gram289_left : Option (Grid 12) := box19941_18_gram289_leftRows.map Grid.ofRows
private theorem box19941_18_gram289_left_eq : splitChild? row19941Orientation.signs box19941_18_gram288_left 0 0 3 11 (-80588626523383) false = box19941_18_gram289_left := by decide +kernel

private def box19941_18_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram288_left 0 0 3 11 (-80588626523383) true).map Grid.toRows)
private def box19941_18_gram289_right : Option (Grid 12) := box19941_18_gram289_rightRows.map Grid.ofRows
private theorem box19941_18_gram289_right_eq : splitChild? row19941Orientation.signs box19941_18_gram288_left 0 0 3 11 (-80588626523383) true = box19941_18_gram289_right := by decide +kernel

private theorem box19941_18_gram290_run : box19941_18_gram289_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram289_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram289_left

private def box19941_18_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram289_left 0 0 4 11 (69312436210029) false).map Grid.toRows)
private def box19941_18_gram290_left : Option (Grid 12) := box19941_18_gram290_leftRows.map Grid.ofRows
private theorem box19941_18_gram290_left_eq : splitChild? row19941Orientation.signs box19941_18_gram289_left 0 0 4 11 (69312436210029) false = box19941_18_gram290_left := by decide +kernel

private def box19941_18_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram289_left 0 0 4 11 (69312436210029) true).map Grid.toRows)
private def box19941_18_gram290_right : Option (Grid 12) := box19941_18_gram290_rightRows.map Grid.ofRows
private theorem box19941_18_gram290_right_eq : splitChild? row19941Orientation.signs box19941_18_gram289_left 0 0 4 11 (69312436210029) true = box19941_18_gram290_right := by decide +kernel

private theorem box19941_18_gram291_run : box19941_18_gram290_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram290_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram290_left

private def box19941_18_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram290_left 0 0 1 11 (148428797397452) false).map Grid.toRows)
private def box19941_18_gram291_left : Option (Grid 12) := box19941_18_gram291_leftRows.map Grid.ofRows
private theorem box19941_18_gram291_left_eq : splitChild? row19941Orientation.signs box19941_18_gram290_left 0 0 1 11 (148428797397452) false = box19941_18_gram291_left := by decide +kernel

private def box19941_18_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram290_left 0 0 1 11 (148428797397452) true).map Grid.toRows)
private def box19941_18_gram291_right : Option (Grid 12) := box19941_18_gram291_rightRows.map Grid.ofRows
private theorem box19941_18_gram291_right_eq : splitChild? row19941Orientation.signs box19941_18_gram290_left 0 0 1 11 (148428797397452) true = box19941_18_gram291_right := by decide +kernel

private theorem box19941_18_gram292_run : box19941_18_gram291_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram291_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram291_left

private def box19941_18_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram291_left 0 0 4 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram292_left : Option (Grid 12) := box19941_18_gram292_leftRows.map Grid.ofRows
private theorem box19941_18_gram292_left_eq : splitChild? row19941Orientation.signs box19941_18_gram291_left 0 0 4 11 (46314921535971) false = box19941_18_gram292_left := by decide +kernel

private def box19941_18_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram291_left 0 0 4 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram292_right : Option (Grid 12) := box19941_18_gram292_rightRows.map Grid.ofRows
private theorem box19941_18_gram292_right_eq : splitChild? row19941Orientation.signs box19941_18_gram291_left 0 0 4 11 (46314921535971) true = box19941_18_gram292_right := by decide +kernel

private def box19941_18_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram292_left.bind (run row19941Orientation.signs 8 0xa5b3b341a341a53143baa1b443b1b341))).map Grid.toRows)
private def box19941_18_gram293_run0 : Option (Grid 12) := box19941_18_gram293_run0Rows.map Grid.ofRows
private theorem box19941_18_gram293_run0_eq : (box19941_18_gram292_left.bind (run row19941Orientation.signs 8 0xa5b3b341a341a53143baa1b443b1b341)) = box19941_18_gram293_run0 := by decide +kernel

private theorem box19941_18_gram293_run : box19941_18_gram292_left.bind (run row19941Orientation.signs 8 0xa5b3b341a341a53143baa1b443b1b341) = box19941_18_gram293_run0 :=
  box19941_18_gram293_run0_eq

def box19941_18_gram293 : Tree 12 := .close 8 0xa5b3b341a341a53143baa1b443b1b341
private theorem box19941_18_gram293_checked : box19941_18_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram292_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram293_run (by decide +kernel)

private def box19941_18_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram292_right.bind (run row19941Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
private def box19941_18_gram294_run0 : Option (Grid 12) := box19941_18_gram294_run0Rows.map Grid.ofRows
private theorem box19941_18_gram294_run0_eq : (box19941_18_gram292_right.bind (run row19941Orientation.signs 2 0xa5b454b1)) = box19941_18_gram294_run0 := by decide +kernel

private theorem box19941_18_gram294_run : box19941_18_gram292_right.bind (run row19941Orientation.signs 2 0xa5b454b1) = box19941_18_gram294_run0 :=
  box19941_18_gram294_run0_eq

private def box19941_18_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram294_run0 0 0 1 11 (131868131477798) false).map Grid.toRows)
private def box19941_18_gram294_left : Option (Grid 12) := box19941_18_gram294_leftRows.map Grid.ofRows
private theorem box19941_18_gram294_left_eq : splitChild? row19941Orientation.signs box19941_18_gram294_run0 0 0 1 11 (131868131477798) false = box19941_18_gram294_left := by decide +kernel

private def box19941_18_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram294_run0 0 0 1 11 (131868131477798) true).map Grid.toRows)
private def box19941_18_gram294_right : Option (Grid 12) := box19941_18_gram294_rightRows.map Grid.ofRows
private theorem box19941_18_gram294_right_eq : splitChild? row19941Orientation.signs box19941_18_gram294_run0 0 0 1 11 (131868131477798) true = box19941_18_gram294_right := by decide +kernel

private def box19941_18_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram294_left.bind (run row19941Orientation.signs 21 0xa5b3745360526532b341632075b474536052a3415041403143ba75b474534351a1b454b1b051b341b731))).map Grid.toRows)
private def box19941_18_gram295_run0 : Option (Grid 12) := box19941_18_gram295_run0Rows.map Grid.ofRows
private theorem box19941_18_gram295_run0_eq : (box19941_18_gram294_left.bind (run row19941Orientation.signs 21 0xa5b3745360526532b341632075b474536052a3415041403143ba75b474534351a1b454b1b051b341b731)) = box19941_18_gram295_run0 := by decide +kernel

private theorem box19941_18_gram295_run : box19941_18_gram294_left.bind (run row19941Orientation.signs 21 0xa5b3745360526532b341632075b474536052a3415041403143ba75b474534351a1b454b1b051b341b731) = box19941_18_gram295_run0 :=
  box19941_18_gram295_run0_eq

private def box19941_18_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram295_run0 0 0 3 11 (-93301490424032) false).map Grid.toRows)
private def box19941_18_gram295_left : Option (Grid 12) := box19941_18_gram295_leftRows.map Grid.ofRows
private theorem box19941_18_gram295_left_eq : splitChild? row19941Orientation.signs box19941_18_gram295_run0 0 0 3 11 (-93301490424032) false = box19941_18_gram295_left := by decide +kernel

private def box19941_18_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram295_run0 0 0 3 11 (-93301490424032) true).map Grid.toRows)
private def box19941_18_gram295_right : Option (Grid 12) := box19941_18_gram295_rightRows.map Grid.ofRows
private theorem box19941_18_gram295_right_eq : splitChild? row19941Orientation.signs box19941_18_gram295_run0 0 0 3 11 (-93301490424032) true = box19941_18_gram295_right := by decide +kernel

private def box19941_18_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram295_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram296_run0 : Option (Grid 12) := box19941_18_gram296_run0Rows.map Grid.ofRows
private theorem box19941_18_gram296_run0_eq : (box19941_18_gram295_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram296_run0 := by decide +kernel

private theorem box19941_18_gram296_run : box19941_18_gram295_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram296_run0 :=
  box19941_18_gram296_run0_eq

def box19941_18_gram296 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram296_checked : box19941_18_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram295_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram296_run (by decide +kernel)

private def box19941_18_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram295_right.bind (run row19941Orientation.signs 25 0x536263b0b6206320321065a775b460b4a5b3b253215353626052b0415041403143bab6a765a774a575b4a5b3a65365326320))).map Grid.toRows)
private def box19941_18_gram297_run0 : Option (Grid 12) := box19941_18_gram297_run0Rows.map Grid.ofRows
private theorem box19941_18_gram297_run0_eq : (box19941_18_gram295_right.bind (run row19941Orientation.signs 25 0x536263b0b6206320321065a775b460b4a5b3b253215353626052b0415041403143bab6a765a774a575b4a5b3a65365326320)) = box19941_18_gram297_run0 := by decide +kernel

private theorem box19941_18_gram297_run : box19941_18_gram295_right.bind (run row19941Orientation.signs 25 0x536263b0b6206320321065a775b460b4a5b3b253215353626052b0415041403143bab6a765a774a575b4a5b3a65365326320) = box19941_18_gram297_run0 :=
  box19941_18_gram297_run0_eq

def box19941_18_gram297 : Tree 12 := .close 25 0x536263b0b6206320321065a775b460b4a5b3b253215353626052b0415041403143bab6a765a774a575b4a5b3a65365326320
private theorem box19941_18_gram297_checked : box19941_18_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram295_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram297_run (by decide +kernel)

def box19941_18_gram295 : Tree 12 := .split 21 0xa5b3745360526532b341632075b474536052a3415041403143ba75b474534351a1b454b1b051b341b731 3 11 (-93301490424032) box19941_18_gram296 box19941_18_gram297
private theorem box19941_18_gram295_checked : box19941_18_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram294_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram295_run box19941_18_gram295_left_eq box19941_18_gram295_right_eq box19941_18_gram296_checked box19941_18_gram297_checked

private def box19941_18_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram294_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram298_run0 : Option (Grid 12) := box19941_18_gram298_run0Rows.map Grid.ofRows
private theorem box19941_18_gram298_run0_eq : (box19941_18_gram294_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram298_run0 := by decide +kernel

private theorem box19941_18_gram298_run : box19941_18_gram294_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram298_run0 :=
  box19941_18_gram298_run0_eq

def box19941_18_gram298 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram298_checked : box19941_18_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram294_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram298_run (by decide +kernel)

def box19941_18_gram294 : Tree 12 := .split 2 0xa5b454b1 1 11 (131868131477798) box19941_18_gram295 box19941_18_gram298
private theorem box19941_18_gram294_checked : box19941_18_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram292_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram294_run box19941_18_gram294_left_eq box19941_18_gram294_right_eq box19941_18_gram295_checked box19941_18_gram298_checked

def box19941_18_gram292 : Tree 12 := .split 0 0x0 4 11 (46314921535971) box19941_18_gram293 box19941_18_gram294
private theorem box19941_18_gram292_checked : box19941_18_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram291_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram292_run box19941_18_gram292_left_eq box19941_18_gram292_right_eq box19941_18_gram293_checked box19941_18_gram294_checked

private def box19941_18_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram291_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram299_run0 : Option (Grid 12) := box19941_18_gram299_run0Rows.map Grid.ofRows
private theorem box19941_18_gram299_run0_eq : (box19941_18_gram291_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram299_run0 := by decide +kernel

private theorem box19941_18_gram299_run : box19941_18_gram291_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram299_run0 :=
  box19941_18_gram299_run0_eq

def box19941_18_gram299 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram299_checked : box19941_18_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram291_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram299_run (by decide +kernel)

def box19941_18_gram291 : Tree 12 := .split 0 0x0 1 11 (148428797397452) box19941_18_gram292 box19941_18_gram299
private theorem box19941_18_gram291_checked : box19941_18_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram290_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram291_run box19941_18_gram291_left_eq box19941_18_gram291_right_eq box19941_18_gram292_checked box19941_18_gram299_checked

private def box19941_18_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram290_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_18_gram300_run0 : Option (Grid 12) := box19941_18_gram300_run0Rows.map Grid.ofRows
private theorem box19941_18_gram300_run0_eq : (box19941_18_gram290_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_18_gram300_run0 := by decide +kernel

private theorem box19941_18_gram300_run : box19941_18_gram290_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_18_gram300_run0 :=
  box19941_18_gram300_run0_eq

private def box19941_18_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram300_run0 0 0 1 11 (146688636542645) false).map Grid.toRows)
private def box19941_18_gram300_left : Option (Grid 12) := box19941_18_gram300_leftRows.map Grid.ofRows
private theorem box19941_18_gram300_left_eq : splitChild? row19941Orientation.signs box19941_18_gram300_run0 0 0 1 11 (146688636542645) false = box19941_18_gram300_left := by decide +kernel

private def box19941_18_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram300_run0 0 0 1 11 (146688636542645) true).map Grid.toRows)
private def box19941_18_gram300_right : Option (Grid 12) := box19941_18_gram300_rightRows.map Grid.ofRows
private theorem box19941_18_gram300_right_eq : splitChild? row19941Orientation.signs box19941_18_gram300_run0 0 0 1 11 (146688636542645) true = box19941_18_gram300_right := by decide +kernel

private def box19941_18_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram300_left.bind (run row19941Orientation.signs 4 0x435154b1b051b731))).map Grid.toRows)
private def box19941_18_gram301_run0 : Option (Grid 12) := box19941_18_gram301_run0Rows.map Grid.ofRows
private theorem box19941_18_gram301_run0_eq : (box19941_18_gram300_left.bind (run row19941Orientation.signs 4 0x435154b1b051b731)) = box19941_18_gram301_run0 := by decide +kernel

private theorem box19941_18_gram301_run : box19941_18_gram300_left.bind (run row19941Orientation.signs 4 0x435154b1b051b731) = box19941_18_gram301_run0 :=
  box19941_18_gram301_run0_eq

private def box19941_18_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram301_run0 0 0 4 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram301_left : Option (Grid 12) := box19941_18_gram301_leftRows.map Grid.ofRows
private theorem box19941_18_gram301_left_eq : splitChild? row19941Orientation.signs box19941_18_gram301_run0 0 0 4 11 (92309950884086) false = box19941_18_gram301_left := by decide +kernel

private def box19941_18_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram301_run0 0 0 4 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram301_right : Option (Grid 12) := box19941_18_gram301_rightRows.map Grid.ofRows
private theorem box19941_18_gram301_right_eq : splitChild? row19941Orientation.signs box19941_18_gram301_run0 0 0 4 11 (92309950884086) true = box19941_18_gram301_right := by decide +kernel

private theorem box19941_18_gram302_run : box19941_18_gram301_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram301_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram301_left

private def box19941_18_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram301_left 0 0 1 11 (130998051050394) false).map Grid.toRows)
private def box19941_18_gram302_left : Option (Grid 12) := box19941_18_gram302_leftRows.map Grid.ofRows
private theorem box19941_18_gram302_left_eq : splitChild? row19941Orientation.signs box19941_18_gram301_left 0 0 1 11 (130998051050394) false = box19941_18_gram302_left := by decide +kernel

private def box19941_18_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram301_left 0 0 1 11 (130998051050394) true).map Grid.toRows)
private def box19941_18_gram302_right : Option (Grid 12) := box19941_18_gram302_rightRows.map Grid.ofRows
private theorem box19941_18_gram302_right_eq : splitChild? row19941Orientation.signs box19941_18_gram301_left 0 0 1 11 (130998051050394) true = box19941_18_gram302_right := by decide +kernel

private def box19941_18_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram302_left.bind (run row19941Orientation.signs 21 0xa6536532632060525041403143baa5b3b341a34143ba75b44351b34174ba43baa5b4a1b454b1b341b731))).map Grid.toRows)
private def box19941_18_gram303_run0 : Option (Grid 12) := box19941_18_gram303_run0Rows.map Grid.ofRows
private theorem box19941_18_gram303_run0_eq : (box19941_18_gram302_left.bind (run row19941Orientation.signs 21 0xa6536532632060525041403143baa5b3b341a34143ba75b44351b34174ba43baa5b4a1b454b1b341b731)) = box19941_18_gram303_run0 := by decide +kernel

private theorem box19941_18_gram303_run : box19941_18_gram302_left.bind (run row19941Orientation.signs 21 0xa6536532632060525041403143baa5b3b341a34143ba75b44351b34174ba43baa5b4a1b454b1b341b731) = box19941_18_gram303_run0 :=
  box19941_18_gram303_run0_eq

private def box19941_18_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram303_run0 0 0 4 11 (80811193547057) false).map Grid.toRows)
private def box19941_18_gram303_left : Option (Grid 12) := box19941_18_gram303_leftRows.map Grid.ofRows
private theorem box19941_18_gram303_left_eq : splitChild? row19941Orientation.signs box19941_18_gram303_run0 0 0 4 11 (80811193547057) false = box19941_18_gram303_left := by decide +kernel

private def box19941_18_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram303_run0 0 0 4 11 (80811193547057) true).map Grid.toRows)
private def box19941_18_gram303_right : Option (Grid 12) := box19941_18_gram303_rightRows.map Grid.ofRows
private theorem box19941_18_gram303_right_eq : splitChild? row19941Orientation.signs box19941_18_gram303_run0 0 0 4 11 (80811193547057) true = box19941_18_gram303_right := by decide +kernel

private def box19941_18_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram303_left.bind (run row19941Orientation.signs 10 0x5362635265a76375a65365326375a5b475b454b1))).map Grid.toRows)
private def box19941_18_gram304_run0 : Option (Grid 12) := box19941_18_gram304_run0Rows.map Grid.ofRows
private theorem box19941_18_gram304_run0_eq : (box19941_18_gram303_left.bind (run row19941Orientation.signs 10 0x5362635265a76375a65365326375a5b475b454b1)) = box19941_18_gram304_run0 := by decide +kernel

private theorem box19941_18_gram304_run : box19941_18_gram303_left.bind (run row19941Orientation.signs 10 0x5362635265a76375a65365326375a5b475b454b1) = box19941_18_gram304_run0 :=
  box19941_18_gram304_run0_eq

def box19941_18_gram304 : Tree 12 := .close 10 0x5362635265a76375a65365326375a5b475b454b1
private theorem box19941_18_gram304_checked : box19941_18_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram303_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram304_run (by decide +kernel)

private def box19941_18_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram303_right.bind (run row19941Orientation.signs 23 0x653161306320321065a775b4a5b3a653215353626052b3415041403174ba43ba65a76375a5b475b4b75454b1b341))).map Grid.toRows)
private def box19941_18_gram305_run0 : Option (Grid 12) := box19941_18_gram305_run0Rows.map Grid.ofRows
private theorem box19941_18_gram305_run0_eq : (box19941_18_gram303_right.bind (run row19941Orientation.signs 23 0x653161306320321065a775b4a5b3a653215353626052b3415041403174ba43ba65a76375a5b475b4b75454b1b341)) = box19941_18_gram305_run0 := by decide +kernel

private theorem box19941_18_gram305_run : box19941_18_gram303_right.bind (run row19941Orientation.signs 23 0x653161306320321065a775b4a5b3a653215353626052b3415041403174ba43ba65a76375a5b475b4b75454b1b341) = box19941_18_gram305_run0 :=
  box19941_18_gram305_run0_eq

def box19941_18_gram305 : Tree 12 := .close 23 0x653161306320321065a775b4a5b3a653215353626052b3415041403174ba43ba65a76375a5b475b4b75454b1b341
private theorem box19941_18_gram305_checked : box19941_18_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram303_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram305_run (by decide +kernel)

def box19941_18_gram303 : Tree 12 := .split 21 0xa6536532632060525041403143baa5b3b341a34143ba75b44351b34174ba43baa5b4a1b454b1b341b731 4 11 (80811193547057) box19941_18_gram304 box19941_18_gram305
private theorem box19941_18_gram303_checked : box19941_18_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram302_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram303_run box19941_18_gram303_left_eq box19941_18_gram303_right_eq box19941_18_gram304_checked box19941_18_gram305_checked

private def box19941_18_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram302_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram306_run0 : Option (Grid 12) := box19941_18_gram306_run0Rows.map Grid.ofRows
private theorem box19941_18_gram306_run0_eq : (box19941_18_gram302_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram306_run0 := by decide +kernel

private theorem box19941_18_gram306_run : box19941_18_gram302_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram306_run0 :=
  box19941_18_gram306_run0_eq

def box19941_18_gram306 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram306_checked : box19941_18_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram302_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram306_run (by decide +kernel)

def box19941_18_gram302 : Tree 12 := .split 0 0x0 1 11 (130998051050394) box19941_18_gram303 box19941_18_gram306
private theorem box19941_18_gram302_checked : box19941_18_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram301_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram302_run box19941_18_gram302_left_eq box19941_18_gram302_right_eq box19941_18_gram303_checked box19941_18_gram306_checked

private def box19941_18_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram301_right.bind (run row19941Orientation.signs 28 0x74bab74174bab74174bab741904174ba9174b073b2539781b741b34174bab6a770b491a4a974a67487b34351b74174baa1b481b354b1b341))).map Grid.toRows)
private def box19941_18_gram307_run0 : Option (Grid 12) := box19941_18_gram307_run0Rows.map Grid.ofRows
private theorem box19941_18_gram307_run0_eq : (box19941_18_gram301_right.bind (run row19941Orientation.signs 28 0x74bab74174bab74174bab741904174ba9174b073b2539781b741b34174bab6a770b491a4a974a67487b34351b74174baa1b481b354b1b341)) = box19941_18_gram307_run0 := by decide +kernel

private theorem box19941_18_gram307_run : box19941_18_gram301_right.bind (run row19941Orientation.signs 28 0x74bab74174bab74174bab741904174ba9174b073b2539781b741b34174bab6a770b491a4a974a67487b34351b74174baa1b481b354b1b341) = box19941_18_gram307_run0 :=
  box19941_18_gram307_run0_eq

private def box19941_18_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram307_run0 0 0 1 11 (130998051050394) false).map Grid.toRows)
private def box19941_18_gram307_left : Option (Grid 12) := box19941_18_gram307_leftRows.map Grid.ofRows
private theorem box19941_18_gram307_left_eq : splitChild? row19941Orientation.signs box19941_18_gram307_run0 0 0 1 11 (130998051050394) false = box19941_18_gram307_left := by decide +kernel

private def box19941_18_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram307_run0 0 0 1 11 (130998051050394) true).map Grid.toRows)
private def box19941_18_gram307_right : Option (Grid 12) := box19941_18_gram307_rightRows.map Grid.ofRows
private theorem box19941_18_gram307_right_eq : splitChild? row19941Orientation.signs box19941_18_gram307_run0 0 0 1 11 (130998051050394) true = box19941_18_gram307_right := by decide +kernel

private def box19941_18_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram307_left.bind (run row19941Orientation.signs 32 0x321032b6637575b4b653b253215353626532b691b341612074ba60b963b8b6a765a775b4b974a674917490749062a5b164b192b197819081b6714351b741612074ba71bab6a7a1b4b974a674917487b3605264b154b150b1b671b051b741))).map Grid.toRows)
private def box19941_18_gram308_run0 : Option (Grid 12) := box19941_18_gram308_run0Rows.map Grid.ofRows
private theorem box19941_18_gram308_run0_eq : (box19941_18_gram307_left.bind (run row19941Orientation.signs 32 0x321032b6637575b4b653b253215353626532b691b341612074ba60b963b8b6a765a775b4b974a674917490749062a5b164b192b197819081b6714351b741612074ba71bab6a7a1b4b974a674917487b3605264b154b150b1b671b051b741)) = box19941_18_gram308_run0 := by decide +kernel

private def box19941_18_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram308_run0.bind (run row19941Orientation.signs 15 0x321032b6637575b4b653b253215353626532b691b341612074ba60b963b8))).map Grid.toRows)
private def box19941_18_gram308_run32 : Option (Grid 12) := box19941_18_gram308_run32Rows.map Grid.ofRows
private theorem box19941_18_gram308_run32_eq : (box19941_18_gram308_run0.bind (run row19941Orientation.signs 15 0x321032b6637575b4b653b253215353626532b691b341612074ba60b963b8)) = box19941_18_gram308_run32 := by decide +kernel

private theorem box19941_18_gram308_run : box19941_18_gram307_left.bind (run row19941Orientation.signs 47 0x321032b6637575b4b653b253215353626532b691b341612074ba60b963b8b6a765a775b4b974a674917490749062a5b164b192b197819081b6714351b741612074ba71bab6a7a1b4b974a674917487b3605264b154b150b1b671b051b741) = box19941_18_gram308_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x321032b6637575b4b653b253215353626532b691b341612074ba60b963b8b6a765a775b4b974a674917490749062a5b164b192b197819081b6714351b741612074ba71bab6a7a1b4b974a674917487b3605264b154b150b1b671b051b741 box19941_18_gram308_run0_eq (box19941_18_gram308_run32_eq)

def box19941_18_gram308 : Tree 12 := .close 47 0x321032b6637575b4b653b253215353626532b691b341612074ba60b963b8b6a765a775b4b974a674917490749062a5b164b192b197819081b6714351b741612074ba71bab6a7a1b4b974a674917487b3605264b154b150b1b671b051b741
private theorem box19941_18_gram308_checked : box19941_18_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram307_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram308_run (by decide +kernel)

private def box19941_18_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram307_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram309_run0 : Option (Grid 12) := box19941_18_gram309_run0Rows.map Grid.ofRows
private theorem box19941_18_gram309_run0_eq : (box19941_18_gram307_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram309_run0 := by decide +kernel

private theorem box19941_18_gram309_run : box19941_18_gram307_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram309_run0 :=
  box19941_18_gram309_run0_eq

def box19941_18_gram309 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram309_checked : box19941_18_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram307_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram309_run (by decide +kernel)

def box19941_18_gram307 : Tree 12 := .split 28 0x74bab74174bab74174bab741904174ba9174b073b2539781b741b34174bab6a770b491a4a974a67487b34351b74174baa1b481b354b1b341 1 11 (130998051050394) box19941_18_gram308 box19941_18_gram309
private theorem box19941_18_gram307_checked : box19941_18_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram301_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram307_run box19941_18_gram307_left_eq box19941_18_gram307_right_eq box19941_18_gram308_checked box19941_18_gram309_checked

def box19941_18_gram301 : Tree 12 := .split 4 0x435154b1b051b731 4 11 (92309950884086) box19941_18_gram302 box19941_18_gram307
private theorem box19941_18_gram301_checked : box19941_18_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram300_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram301_run box19941_18_gram301_left_eq box19941_18_gram301_right_eq box19941_18_gram302_checked box19941_18_gram307_checked

private def box19941_18_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram300_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram310_run0 : Option (Grid 12) := box19941_18_gram310_run0Rows.map Grid.ofRows
private theorem box19941_18_gram310_run0_eq : (box19941_18_gram300_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram310_run0 := by decide +kernel

private theorem box19941_18_gram310_run : box19941_18_gram300_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram310_run0 :=
  box19941_18_gram310_run0_eq

def box19941_18_gram310 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram310_checked : box19941_18_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram300_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram310_run (by decide +kernel)

def box19941_18_gram300 : Tree 12 := .split 1 0xb251 1 11 (146688636542645) box19941_18_gram301 box19941_18_gram310
private theorem box19941_18_gram300_checked : box19941_18_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram290_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram300_run box19941_18_gram300_left_eq box19941_18_gram300_right_eq box19941_18_gram301_checked box19941_18_gram310_checked

def box19941_18_gram290 : Tree 12 := .split 0 0x0 4 11 (69312436210029) box19941_18_gram291 box19941_18_gram300
private theorem box19941_18_gram290_checked : box19941_18_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram289_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram290_run box19941_18_gram290_left_eq box19941_18_gram290_right_eq box19941_18_gram291_checked box19941_18_gram300_checked

private def box19941_18_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram289_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_18_gram311_run0 : Option (Grid 12) := box19941_18_gram311_run0Rows.map Grid.ofRows
private theorem box19941_18_gram311_run0_eq : (box19941_18_gram289_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_18_gram311_run0 := by decide +kernel

private theorem box19941_18_gram311_run : box19941_18_gram289_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_18_gram311_run0 :=
  box19941_18_gram311_run0_eq

private def box19941_18_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram311_run0 0 0 1 11 (161302494906259) false).map Grid.toRows)
private def box19941_18_gram311_left : Option (Grid 12) := box19941_18_gram311_leftRows.map Grid.ofRows
private theorem box19941_18_gram311_left_eq : splitChild? row19941Orientation.signs box19941_18_gram311_run0 0 0 1 11 (161302494906259) false = box19941_18_gram311_left := by decide +kernel

private def box19941_18_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram311_run0 0 0 1 11 (161302494906259) true).map Grid.toRows)
private def box19941_18_gram311_right : Option (Grid 12) := box19941_18_gram311_rightRows.map Grid.ofRows
private theorem box19941_18_gram311_right_eq : splitChild? row19941Orientation.signs box19941_18_gram311_run0 0 0 1 11 (161302494906259) true = box19941_18_gram311_right := by decide +kernel

private def box19941_18_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram311_left.bind (run row19941Orientation.signs 3 0x708181b0b051))).map Grid.toRows)
private def box19941_18_gram312_run0 : Option (Grid 12) := box19941_18_gram312_run0Rows.map Grid.ofRows
private theorem box19941_18_gram312_run0_eq : (box19941_18_gram311_left.bind (run row19941Orientation.signs 3 0x708181b0b051)) = box19941_18_gram312_run0 := by decide +kernel

private theorem box19941_18_gram312_run : box19941_18_gram311_left.bind (run row19941Orientation.signs 3 0x708181b0b051) = box19941_18_gram312_run0 :=
  box19941_18_gram312_run0_eq

private def box19941_18_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram312_run0 0 0 4 11 (69312436210029) false).map Grid.toRows)
private def box19941_18_gram312_left : Option (Grid 12) := box19941_18_gram312_leftRows.map Grid.ofRows
private theorem box19941_18_gram312_left_eq : splitChild? row19941Orientation.signs box19941_18_gram312_run0 0 0 4 11 (69312436210029) false = box19941_18_gram312_left := by decide +kernel

private def box19941_18_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram312_run0 0 0 4 11 (69312436210029) true).map Grid.toRows)
private def box19941_18_gram312_right : Option (Grid 12) := box19941_18_gram312_rightRows.map Grid.ofRows
private theorem box19941_18_gram312_right_eq : splitChild? row19941Orientation.signs box19941_18_gram312_run0 0 0 4 11 (69312436210029) true = box19941_18_gram312_right := by decide +kernel

private def box19941_18_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram312_left.bind (run row19941Orientation.signs 32 0x3062635260526532534150414031632054ba43ba65a7b4a575b4b754a5b3b7a3a65360526532a3515041632075ba54bab4a574a575b4b754b354a5b36052a532754150b454b3a2b3a341b041a5317431403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_18_gram313_run0 : Option (Grid 12) := box19941_18_gram313_run0Rows.map Grid.ofRows
private theorem box19941_18_gram313_run0_eq : (box19941_18_gram312_left.bind (run row19941Orientation.signs 32 0x3062635260526532534150414031632054ba43ba65a7b4a575b4b754a5b3b7a3a65360526532a3515041632075ba54bab4a574a575b4b754b354a5b36052a532754150b454b3a2b3a341b041a5317431403143ba43b5a1b454b1)) = box19941_18_gram313_run0 := by decide +kernel

private def box19941_18_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram313_run0.bind (run row19941Orientation.signs 13 0x3062635260526532534150414031632054ba43ba65a7b4a575b4))).map Grid.toRows)
private def box19941_18_gram313_run32 : Option (Grid 12) := box19941_18_gram313_run32Rows.map Grid.ofRows
private theorem box19941_18_gram313_run32_eq : (box19941_18_gram313_run0.bind (run row19941Orientation.signs 13 0x3062635260526532534150414031632054ba43ba65a7b4a575b4)) = box19941_18_gram313_run32 := by decide +kernel

private theorem box19941_18_gram313_run : box19941_18_gram312_left.bind (run row19941Orientation.signs 45 0x3062635260526532534150414031632054ba43ba65a7b4a575b4b754a5b3b7a3a65360526532a3515041632075ba54bab4a574a575b4b754b354a5b36052a532754150b454b3a2b3a341b041a5317431403143ba43b5a1b454b1) = box19941_18_gram313_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x3062635260526532534150414031632054ba43ba65a7b4a575b4b754a5b3b7a3a65360526532a3515041632075ba54bab4a574a575b4b754b354a5b36052a532754150b454b3a2b3a341b041a5317431403143ba43b5a1b454b1 box19941_18_gram313_run0_eq (box19941_18_gram313_run32_eq)

def box19941_18_gram313 : Tree 12 := .close 45 0x3062635260526532534150414031632054ba43ba65a7b4a575b4b754a5b3b7a3a65360526532a3515041632075ba54bab4a574a575b4b754b354a5b36052a532754150b454b3a2b3a341b041a5317431403143ba43b5a1b454b1
private theorem box19941_18_gram313_checked : box19941_18_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram312_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram313_run (by decide +kernel)

private def box19941_18_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram312_right.bind (run row19941Orientation.signs 3 0x4351a5b454b1))).map Grid.toRows)
private def box19941_18_gram314_run0 : Option (Grid 12) := box19941_18_gram314_run0Rows.map Grid.ofRows
private theorem box19941_18_gram314_run0_eq : (box19941_18_gram312_right.bind (run row19941Orientation.signs 3 0x4351a5b454b1)) = box19941_18_gram314_run0 := by decide +kernel

private theorem box19941_18_gram314_run : box19941_18_gram312_right.bind (run row19941Orientation.signs 3 0x4351a5b454b1) = box19941_18_gram314_run0 :=
  box19941_18_gram314_run0_eq

private def box19941_18_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram314_run0 0 0 3 11 (-51953016692649) false).map Grid.toRows)
private def box19941_18_gram314_left : Option (Grid 12) := box19941_18_gram314_leftRows.map Grid.ofRows
private theorem box19941_18_gram314_left_eq : splitChild? row19941Orientation.signs box19941_18_gram314_run0 0 0 3 11 (-51953016692649) false = box19941_18_gram314_left := by decide +kernel

private def box19941_18_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram314_run0 0 0 3 11 (-51953016692649) true).map Grid.toRows)
private def box19941_18_gram314_right : Option (Grid 12) := box19941_18_gram314_rightRows.map Grid.ofRows
private theorem box19941_18_gram314_right_eq : splitChild? row19941Orientation.signs box19941_18_gram314_run0 0 0 3 11 (-51953016692649) true = box19941_18_gram314_right := by decide +kernel

private theorem box19941_18_gram315_run : box19941_18_gram314_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram314_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram314_left

private def box19941_18_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram314_left 0 0 1 11 (138304980232201) false).map Grid.toRows)
private def box19941_18_gram315_left : Option (Grid 12) := box19941_18_gram315_leftRows.map Grid.ofRows
private theorem box19941_18_gram315_left_eq : splitChild? row19941Orientation.signs box19941_18_gram314_left 0 0 1 11 (138304980232201) false = box19941_18_gram315_left := by decide +kernel

private def box19941_18_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram314_left 0 0 1 11 (138304980232201) true).map Grid.toRows)
private def box19941_18_gram315_right : Option (Grid 12) := box19941_18_gram315_rightRows.map Grid.ofRows
private theorem box19941_18_gram315_right_eq : splitChild? row19941Orientation.signs box19941_18_gram314_left 0 0 1 11 (138304980232201) true = box19941_18_gram315_right := by decide +kernel

private def box19941_18_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram315_left.bind (run row19941Orientation.signs 15 0x70b474bab730b75474a5a5b37081754181b074baa5b4a35454b1b051b721))).map Grid.toRows)
private def box19941_18_gram316_run0 : Option (Grid 12) := box19941_18_gram316_run0Rows.map Grid.ofRows
private theorem box19941_18_gram316_run0_eq : (box19941_18_gram315_left.bind (run row19941Orientation.signs 15 0x70b474bab730b75474a5a5b37081754181b074baa5b4a35454b1b051b721)) = box19941_18_gram316_run0 := by decide +kernel

private theorem box19941_18_gram316_run : box19941_18_gram315_left.bind (run row19941Orientation.signs 15 0x70b474bab730b75474a5a5b37081754181b074baa5b4a35454b1b051b721) = box19941_18_gram316_run0 :=
  box19941_18_gram316_run0_eq

private def box19941_18_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram316_run0 0 0 4 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram316_left : Option (Grid 12) := box19941_18_gram316_leftRows.map Grid.ofRows
private theorem box19941_18_gram316_left_eq : splitChild? row19941Orientation.signs box19941_18_gram316_run0 0 0 4 11 (92309950884086) false = box19941_18_gram316_left := by decide +kernel

private def box19941_18_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram316_run0 0 0 4 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram316_right : Option (Grid 12) := box19941_18_gram316_rightRows.map Grid.ofRows
private theorem box19941_18_gram316_right_eq : splitChild? row19941Orientation.signs box19941_18_gram316_run0 0 0 4 11 (92309950884086) true = box19941_18_gram316_right := by decide +kernel

private def box19941_18_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram316_left.bind (run row19941Orientation.signs 32 0x53626352632065a775b4b754a5b3a653605265326571a351504140316320612074ba75b4b754a5b36052a35143515041403174ba43ba75b4a1b454b143b0b730))).map Grid.toRows)
private def box19941_18_gram317_run0 : Option (Grid 12) := box19941_18_gram317_run0Rows.map Grid.ofRows
private theorem box19941_18_gram317_run0_eq : (box19941_18_gram316_left.bind (run row19941Orientation.signs 32 0x53626352632065a775b4b754a5b3a653605265326571a351504140316320612074ba75b4b754a5b36052a35143515041403174ba43ba75b4a1b454b143b0b730)) = box19941_18_gram317_run0 := by decide +kernel

private theorem box19941_18_gram317_run : box19941_18_gram316_left.bind (run row19941Orientation.signs 32 0x53626352632065a775b4b754a5b3a653605265326571a351504140316320612074ba75b4b754a5b36052a35143515041403174ba43ba75b4a1b454b143b0b730) = box19941_18_gram317_run0 :=
  box19941_18_gram317_run0_eq

def box19941_18_gram317 : Tree 12 := .close 32 0x53626352632065a775b4b754a5b3a653605265326571a351504140316320612074ba75b4b754a5b36052a35143515041403174ba43ba75b4a1b454b143b0b730
private theorem box19941_18_gram317_checked : box19941_18_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram316_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram317_run (by decide +kernel)

private def box19941_18_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram316_right.bind (run row19941Orientation.signs 32 0x5362635265a7a5b3a6536532639193b8a37575b4b9749174a5b3978374ba93b8a37575b4b97487b3a5b3b74174baa37575b491a4a974b74174baa1b4a35454b1b7306120))).map Grid.toRows)
private def box19941_18_gram318_run0 : Option (Grid 12) := box19941_18_gram318_run0Rows.map Grid.ofRows
private theorem box19941_18_gram318_run0_eq : (box19941_18_gram316_right.bind (run row19941Orientation.signs 32 0x5362635265a7a5b3a6536532639193b8a37575b4b9749174a5b3978374ba93b8a37575b4b97487b3a5b3b74174baa37575b491a4a974b74174baa1b4a35454b1b7306120)) = box19941_18_gram318_run0 := by decide +kernel

private def box19941_18_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram318_run0.bind (run row19941Orientation.signs 2 0x53626352))).map Grid.toRows)
private def box19941_18_gram318_run32 : Option (Grid 12) := box19941_18_gram318_run32Rows.map Grid.ofRows
private theorem box19941_18_gram318_run32_eq : (box19941_18_gram318_run0.bind (run row19941Orientation.signs 2 0x53626352)) = box19941_18_gram318_run32 := by decide +kernel

private theorem box19941_18_gram318_run : box19941_18_gram316_right.bind (run row19941Orientation.signs 34 0x5362635265a7a5b3a6536532639193b8a37575b4b9749174a5b3978374ba93b8a37575b4b97487b3a5b3b74174baa37575b491a4a974b74174baa1b4a35454b1b7306120) = box19941_18_gram318_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x5362635265a7a5b3a6536532639193b8a37575b4b9749174a5b3978374ba93b8a37575b4b97487b3a5b3b74174baa37575b491a4a974b74174baa1b4a35454b1b7306120 box19941_18_gram318_run0_eq (box19941_18_gram318_run32_eq)

def box19941_18_gram318 : Tree 12 := .close 34 0x5362635265a7a5b3a6536532639193b8a37575b4b9749174a5b3978374ba93b8a37575b4b97487b3a5b3b74174baa37575b491a4a974b74174baa1b4a35454b1b7306120
private theorem box19941_18_gram318_checked : box19941_18_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram316_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram318_run (by decide +kernel)

def box19941_18_gram316 : Tree 12 := .split 15 0x70b474bab730b75474a5a5b37081754181b074baa5b4a35454b1b051b721 4 11 (92309950884086) box19941_18_gram317 box19941_18_gram318
private theorem box19941_18_gram316_checked : box19941_18_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram315_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram316_run box19941_18_gram316_left_eq box19941_18_gram316_right_eq box19941_18_gram317_checked box19941_18_gram318_checked

private def box19941_18_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram315_right.bind (run row19941Orientation.signs 4 0x435154b1b051b731))).map Grid.toRows)
private def box19941_18_gram319_run0 : Option (Grid 12) := box19941_18_gram319_run0Rows.map Grid.ofRows
private theorem box19941_18_gram319_run0_eq : (box19941_18_gram315_right.bind (run row19941Orientation.signs 4 0x435154b1b051b731)) = box19941_18_gram319_run0 := by decide +kernel

private theorem box19941_18_gram319_run : box19941_18_gram315_right.bind (run row19941Orientation.signs 4 0x435154b1b051b731) = box19941_18_gram319_run0 :=
  box19941_18_gram319_run0_eq

private def box19941_18_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram319_run0 0 0 4 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram319_left : Option (Grid 12) := box19941_18_gram319_leftRows.map Grid.ofRows
private theorem box19941_18_gram319_left_eq : splitChild? row19941Orientation.signs box19941_18_gram319_run0 0 0 4 11 (92309950884086) false = box19941_18_gram319_left := by decide +kernel

private def box19941_18_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram319_run0 0 0 4 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram319_right : Option (Grid 12) := box19941_18_gram319_rightRows.map Grid.ofRows
private theorem box19941_18_gram319_right_eq : splitChild? row19941Orientation.signs box19941_18_gram319_run0 0 0 4 11 (92309950884086) true = box19941_18_gram319_right := by decide +kernel

private def box19941_18_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram319_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b25360526532a351b341b0414031632043ba74a575b450b4a5b36052b341a341b0415041403174ba43baa1b4))).map Grid.toRows)
private def box19941_18_gram320_run0 : Option (Grid 12) := box19941_18_gram320_run0Rows.map Grid.ofRows
private theorem box19941_18_gram320_run0_eq : (box19941_18_gram319_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b25360526532a351b341b0414031632043ba74a575b450b4a5b36052b341a341b0415041403174ba43baa1b4)) = box19941_18_gram320_run0 := by decide +kernel

private def box19941_18_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram320_run0.bind (run row19941Orientation.signs 1 0x6532))).map Grid.toRows)
private def box19941_18_gram320_run32 : Option (Grid 12) := box19941_18_gram320_run32Rows.map Grid.ofRows
private theorem box19941_18_gram320_run32_eq : (box19941_18_gram320_run0.bind (run row19941Orientation.signs 1 0x6532)) = box19941_18_gram320_run32 := by decide +kernel

private theorem box19941_18_gram320_run : box19941_18_gram319_left.bind (run row19941Orientation.signs 33 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b25360526532a351b341b0414031632043ba74a575b450b4a5b36052b341a341b0415041403174ba43baa1b4) = box19941_18_gram320_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b25360526532a351b341b0414031632043ba74a575b450b4a5b36052b341a341b0415041403174ba43baa1b4 box19941_18_gram320_run0_eq (box19941_18_gram320_run32_eq)

def box19941_18_gram320 : Tree 12 := .close 33 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b25360526532a351b341b0414031632043ba74a575b450b4a5b36052b341a341b0415041403174ba43baa1b4
private theorem box19941_18_gram320_checked : box19941_18_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram319_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram320_run (by decide +kernel)

private def box19941_18_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram319_right.bind (run row19941Orientation.signs 20 0x5362635265a775b4a5b3a65365326571a3516320612074baa5b36052b3415041403143baa1b4a354))).map Grid.toRows)
private def box19941_18_gram321_run0 : Option (Grid 12) := box19941_18_gram321_run0Rows.map Grid.ofRows
private theorem box19941_18_gram321_run0_eq : (box19941_18_gram319_right.bind (run row19941Orientation.signs 20 0x5362635265a775b4a5b3a65365326571a3516320612074baa5b36052b3415041403143baa1b4a354)) = box19941_18_gram321_run0 := by decide +kernel

private theorem box19941_18_gram321_run : box19941_18_gram319_right.bind (run row19941Orientation.signs 20 0x5362635265a775b4a5b3a65365326571a3516320612074baa5b36052b3415041403143baa1b4a354) = box19941_18_gram321_run0 :=
  box19941_18_gram321_run0_eq

def box19941_18_gram321 : Tree 12 := .close 20 0x5362635265a775b4a5b3a65365326571a3516320612074baa5b36052b3415041403143baa1b4a354
private theorem box19941_18_gram321_checked : box19941_18_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram319_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram321_run (by decide +kernel)

def box19941_18_gram319 : Tree 12 := .split 4 0x435154b1b051b731 4 11 (92309950884086) box19941_18_gram320 box19941_18_gram321
private theorem box19941_18_gram319_checked : box19941_18_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram315_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram319_run box19941_18_gram319_left_eq box19941_18_gram319_right_eq box19941_18_gram320_checked box19941_18_gram321_checked

def box19941_18_gram315 : Tree 12 := .split 0 0x0 1 11 (138304980232201) box19941_18_gram316 box19941_18_gram319
private theorem box19941_18_gram315_checked : box19941_18_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram314_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram315_run box19941_18_gram315_left_eq box19941_18_gram315_right_eq box19941_18_gram316_checked box19941_18_gram319_checked

private def box19941_18_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram314_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253))).map Grid.toRows)
private def box19941_18_gram322_run0 : Option (Grid 12) := box19941_18_gram322_run0Rows.map Grid.ofRows
private theorem box19941_18_gram322_run0_eq : (box19941_18_gram314_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253)) = box19941_18_gram322_run0 := by decide +kernel

private theorem box19941_18_gram322_run : box19941_18_gram314_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253) = box19941_18_gram322_run0 :=
  box19941_18_gram322_run0_eq

def box19941_18_gram322 : Tree 12 := .close 9 0x632063b260b2b67132b0b730b683b083b253
private theorem box19941_18_gram322_checked : box19941_18_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram314_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram322_run (by decide +kernel)

def box19941_18_gram314 : Tree 12 := .split 3 0x4351a5b454b1 3 11 (-51953016692649) box19941_18_gram315 box19941_18_gram322
private theorem box19941_18_gram314_checked : box19941_18_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram312_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram314_run box19941_18_gram314_left_eq box19941_18_gram314_right_eq box19941_18_gram315_checked box19941_18_gram322_checked

def box19941_18_gram312 : Tree 12 := .split 3 0x708181b0b051 4 11 (69312436210029) box19941_18_gram313 box19941_18_gram314
private theorem box19941_18_gram312_checked : box19941_18_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram311_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram312_run box19941_18_gram312_left_eq box19941_18_gram312_right_eq box19941_18_gram313_checked box19941_18_gram314_checked

private def box19941_18_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram311_right.bind (run row19941Orientation.signs 26 0x61536152a53265326320a2b3605265326381a3416520612050b4b081435143baa2b5a5b4a1b481b3b25354b1b451b351b051b731))).map Grid.toRows)
private def box19941_18_gram323_run0 : Option (Grid 12) := box19941_18_gram323_run0Rows.map Grid.ofRows
private theorem box19941_18_gram323_run0_eq : (box19941_18_gram311_right.bind (run row19941Orientation.signs 26 0x61536152a53265326320a2b3605265326381a3416520612050b4b081435143baa2b5a5b4a1b481b3b25354b1b451b351b051b731)) = box19941_18_gram323_run0 := by decide +kernel

private theorem box19941_18_gram323_run : box19941_18_gram311_right.bind (run row19941Orientation.signs 26 0x61536152a53265326320a2b3605265326381a3416520612050b4b081435143baa2b5a5b4a1b481b3b25354b1b451b351b051b731) = box19941_18_gram323_run0 :=
  box19941_18_gram323_run0_eq

private def box19941_18_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram323_run0 0 0 4 11 (87859378236000) false).map Grid.toRows)
private def box19941_18_gram323_left : Option (Grid 12) := box19941_18_gram323_leftRows.map Grid.ofRows
private theorem box19941_18_gram323_left_eq : splitChild? row19941Orientation.signs box19941_18_gram323_run0 0 0 4 11 (87859378236000) false = box19941_18_gram323_left := by decide +kernel

private def box19941_18_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram323_run0 0 0 4 11 (87859378236000) true).map Grid.toRows)
private def box19941_18_gram323_right : Option (Grid 12) := box19941_18_gram323_rightRows.map Grid.ofRows
private theorem box19941_18_gram323_right_eq : splitChild? row19941Orientation.signs box19941_18_gram323_run0 0 0 4 11 (87859378236000) true = box19941_18_gram323_right := by decide +kernel

private def box19941_18_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram323_left.bind (run row19941Orientation.signs 6 0xa5b3b341a341a53143baa1b4))).map Grid.toRows)
private def box19941_18_gram324_run0 : Option (Grid 12) := box19941_18_gram324_run0Rows.map Grid.ofRows
private theorem box19941_18_gram324_run0_eq : (box19941_18_gram323_left.bind (run row19941Orientation.signs 6 0xa5b3b341a341a53143baa1b4)) = box19941_18_gram324_run0 := by decide +kernel

private theorem box19941_18_gram324_run : box19941_18_gram323_left.bind (run row19941Orientation.signs 6 0xa5b3b341a341a53143baa1b4) = box19941_18_gram324_run0 :=
  box19941_18_gram324_run0_eq

def box19941_18_gram324 : Tree 12 := .close 6 0xa5b3b341a341a53143baa1b4
private theorem box19941_18_gram324_checked : box19941_18_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram323_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram324_run (by decide +kernel)

private def box19941_18_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram323_right.bind (run row19941Orientation.signs 19 0x6052603265a763a575b475a4a5b3b7a3a65365326381a351b34174ba43baa1b4a5b381b3b341))).map Grid.toRows)
private def box19941_18_gram325_run0 : Option (Grid 12) := box19941_18_gram325_run0Rows.map Grid.ofRows
private theorem box19941_18_gram325_run0_eq : (box19941_18_gram323_right.bind (run row19941Orientation.signs 19 0x6052603265a763a575b475a4a5b3b7a3a65365326381a351b34174ba43baa1b4a5b381b3b341)) = box19941_18_gram325_run0 := by decide +kernel

private theorem box19941_18_gram325_run : box19941_18_gram323_right.bind (run row19941Orientation.signs 19 0x6052603265a763a575b475a4a5b3b7a3a65365326381a351b34174ba43baa1b4a5b381b3b341) = box19941_18_gram325_run0 :=
  box19941_18_gram325_run0_eq

def box19941_18_gram325 : Tree 12 := .close 19 0x6052603265a763a575b475a4a5b3b7a3a65365326381a351b34174ba43baa1b4a5b381b3b341
private theorem box19941_18_gram325_checked : box19941_18_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram323_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram325_run (by decide +kernel)

def box19941_18_gram323 : Tree 12 := .split 26 0x61536152a53265326320a2b3605265326381a3416520612050b4b081435143baa2b5a5b4a1b481b3b25354b1b451b351b051b731 4 11 (87859378236000) box19941_18_gram324 box19941_18_gram325
private theorem box19941_18_gram323_checked : box19941_18_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram311_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram323_run box19941_18_gram323_left_eq box19941_18_gram323_right_eq box19941_18_gram324_checked box19941_18_gram325_checked

def box19941_18_gram311 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (161302494906259) box19941_18_gram312 box19941_18_gram323
private theorem box19941_18_gram311_checked : box19941_18_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram289_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram311_run box19941_18_gram311_left_eq box19941_18_gram311_right_eq box19941_18_gram312_checked box19941_18_gram323_checked

def box19941_18_gram289 : Tree 12 := .split 0 0x0 3 11 (-80588626523383) box19941_18_gram290 box19941_18_gram311
theorem box19941_18_gram289_checked : box19941_18_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram288_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram289_run box19941_18_gram289_left_eq box19941_18_gram289_right_eq box19941_18_gram290_checked box19941_18_gram311_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
