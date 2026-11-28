module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_19_gram279_run : box19941_19_gram278_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram278_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram278_left

private def box19941_19_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram278_left 0 0 3 11 (-80524835573146) false).map Grid.toRows)
private def box19941_19_gram279_left : Option (Grid 12) := box19941_19_gram279_leftRows.map Grid.ofRows
private theorem box19941_19_gram279_left_eq : splitChild? row19941Orientation.signs box19941_19_gram278_left 0 0 3 11 (-80524835573146) false = box19941_19_gram279_left := by decide +kernel

private def box19941_19_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram278_left 0 0 3 11 (-80524835573146) true).map Grid.toRows)
private def box19941_19_gram279_right : Option (Grid 12) := box19941_19_gram279_rightRows.map Grid.ofRows
private theorem box19941_19_gram279_right_eq : splitChild? row19941Orientation.signs box19941_19_gram278_left 0 0 3 11 (-80524835573146) true = box19941_19_gram279_right := by decide +kernel

private theorem box19941_19_gram280_run : box19941_19_gram279_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram279_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram279_left

private def box19941_19_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram279_left 0 0 4 11 (69766550867536) false).map Grid.toRows)
private def box19941_19_gram280_left : Option (Grid 12) := box19941_19_gram280_leftRows.map Grid.ofRows
private theorem box19941_19_gram280_left_eq : splitChild? row19941Orientation.signs box19941_19_gram279_left 0 0 4 11 (69766550867536) false = box19941_19_gram280_left := by decide +kernel

private def box19941_19_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram279_left 0 0 4 11 (69766550867536) true).map Grid.toRows)
private def box19941_19_gram280_right : Option (Grid 12) := box19941_19_gram280_rightRows.map Grid.ofRows
private theorem box19941_19_gram280_right_eq : splitChild? row19941Orientation.signs box19941_19_gram279_left 0 0 4 11 (69766550867536) true = box19941_19_gram280_right := by decide +kernel

private theorem box19941_19_gram281_run : box19941_19_gram280_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram280_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram280_left

private def box19941_19_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram280_left 0 0 1 11 (148516821517840) false).map Grid.toRows)
private def box19941_19_gram281_left : Option (Grid 12) := box19941_19_gram281_leftRows.map Grid.ofRows
private theorem box19941_19_gram281_left_eq : splitChild? row19941Orientation.signs box19941_19_gram280_left 0 0 1 11 (148516821517840) false = box19941_19_gram281_left := by decide +kernel

private def box19941_19_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram280_left 0 0 1 11 (148516821517840) true).map Grid.toRows)
private def box19941_19_gram281_right : Option (Grid 12) := box19941_19_gram281_rightRows.map Grid.ofRows
private theorem box19941_19_gram281_right_eq : splitChild? row19941Orientation.signs box19941_19_gram280_left 0 0 1 11 (148516821517840) true = box19941_19_gram281_right := by decide +kernel

private theorem box19941_19_gram282_run : box19941_19_gram281_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram281_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram281_left

private def box19941_19_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram281_left 0 0 4 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram282_left : Option (Grid 12) := box19941_19_gram282_leftRows.map Grid.ofRows
private theorem box19941_19_gram282_left_eq : splitChild? row19941Orientation.signs box19941_19_gram281_left 0 0 4 11 (46813935644152) false = box19941_19_gram282_left := by decide +kernel

private def box19941_19_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram281_left 0 0 4 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram282_right : Option (Grid 12) := box19941_19_gram282_rightRows.map Grid.ofRows
private theorem box19941_19_gram282_right_eq : splitChild? row19941Orientation.signs box19941_19_gram281_left 0 0 4 11 (46813935644152) true = box19941_19_gram282_right := by decide +kernel

private def box19941_19_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram282_left.bind (run row19941Orientation.signs 2 0xba31a1b4))).map Grid.toRows)
private def box19941_19_gram283_run0 : Option (Grid 12) := box19941_19_gram283_run0Rows.map Grid.ofRows
private theorem box19941_19_gram283_run0_eq : (box19941_19_gram282_left.bind (run row19941Orientation.signs 2 0xba31a1b4)) = box19941_19_gram283_run0 := by decide +kernel

private theorem box19941_19_gram283_run : box19941_19_gram282_left.bind (run row19941Orientation.signs 2 0xba31a1b4) = box19941_19_gram283_run0 :=
  box19941_19_gram283_run0_eq

def box19941_19_gram283 : Tree 12 := .close 2 0xba31a1b4
private theorem box19941_19_gram283_checked : box19941_19_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram282_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram283_run (by decide +kernel)

private def box19941_19_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram282_right.bind (run row19941Orientation.signs 3 0xa2b5a5b454b1))).map Grid.toRows)
private def box19941_19_gram284_run0 : Option (Grid 12) := box19941_19_gram284_run0Rows.map Grid.ofRows
private theorem box19941_19_gram284_run0_eq : (box19941_19_gram282_right.bind (run row19941Orientation.signs 3 0xa2b5a5b454b1)) = box19941_19_gram284_run0 := by decide +kernel

private theorem box19941_19_gram284_run : box19941_19_gram282_right.bind (run row19941Orientation.signs 3 0xa2b5a5b454b1) = box19941_19_gram284_run0 :=
  box19941_19_gram284_run0_eq

private def box19941_19_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram284_run0 0 0 1 11 (132094301416072) false).map Grid.toRows)
private def box19941_19_gram284_left : Option (Grid 12) := box19941_19_gram284_leftRows.map Grid.ofRows
private theorem box19941_19_gram284_left_eq : splitChild? row19941Orientation.signs box19941_19_gram284_run0 0 0 1 11 (132094301416072) false = box19941_19_gram284_left := by decide +kernel

private def box19941_19_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram284_run0 0 0 1 11 (132094301416072) true).map Grid.toRows)
private def box19941_19_gram284_right : Option (Grid 12) := box19941_19_gram284_rightRows.map Grid.ofRows
private theorem box19941_19_gram284_right_eq : splitChild? row19941Orientation.signs box19941_19_gram284_run0 0 0 1 11 (132094301416072) true = box19941_19_gram284_right := by decide +kernel

private def box19941_19_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram284_left.bind (run row19941Orientation.signs 32 0x50b4b0414031b671612043ba60b46052b671b341612043ba60b450b46052b671b341b0414031612043ba60b450b4b671b341b0414031612043bab6a7a65360526532b341a34150414031632043baa5b360524351b341a3415041403143baa1b454b143b1b051b341b731))).map Grid.toRows)
private def box19941_19_gram285_run0 : Option (Grid 12) := box19941_19_gram285_run0Rows.map Grid.ofRows
private theorem box19941_19_gram285_run0_eq : (box19941_19_gram284_left.bind (run row19941Orientation.signs 32 0x50b4b0414031b671612043ba60b46052b671b341612043ba60b450b46052b671b341b0414031612043ba60b450b4b671b341b0414031612043bab6a7a65360526532b341a34150414031632043baa5b360524351b341a3415041403143baa1b454b143b1b051b341b731)) = box19941_19_gram285_run0 := by decide +kernel

private def box19941_19_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram285_run0.bind (run row19941Orientation.signs 21 0x50b4b0414031b671612043ba60b46052b671b341612043ba60b450b46052b671b341b0414031612043ba))).map Grid.toRows)
private def box19941_19_gram285_run32 : Option (Grid 12) := box19941_19_gram285_run32Rows.map Grid.ofRows
private theorem box19941_19_gram285_run32_eq : (box19941_19_gram285_run0.bind (run row19941Orientation.signs 21 0x50b4b0414031b671612043ba60b46052b671b341612043ba60b450b46052b671b341b0414031612043ba)) = box19941_19_gram285_run32 := by decide +kernel

private theorem box19941_19_gram285_run : box19941_19_gram284_left.bind (run row19941Orientation.signs 53 0x50b4b0414031b671612043ba60b46052b671b341612043ba60b450b46052b671b341b0414031612043ba60b450b4b671b341b0414031612043bab6a7a65360526532b341a34150414031632043baa5b360524351b341a3415041403143baa1b454b143b1b051b341b731) = box19941_19_gram285_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x50b4b0414031b671612043ba60b46052b671b341612043ba60b450b46052b671b341b0414031612043ba60b450b4b671b341b0414031612043bab6a7a65360526532b341a34150414031632043baa5b360524351b341a3415041403143baa1b454b143b1b051b341b731 box19941_19_gram285_run0_eq (box19941_19_gram285_run32_eq)

private def box19941_19_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram285_run32 0 0 3 11 (-92430358985861) false).map Grid.toRows)
private def box19941_19_gram285_left : Option (Grid 12) := box19941_19_gram285_leftRows.map Grid.ofRows
private theorem box19941_19_gram285_left_eq : splitChild? row19941Orientation.signs box19941_19_gram285_run32 0 0 3 11 (-92430358985861) false = box19941_19_gram285_left := by decide +kernel

private def box19941_19_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram285_run32 0 0 3 11 (-92430358985861) true).map Grid.toRows)
private def box19941_19_gram285_right : Option (Grid 12) := box19941_19_gram285_rightRows.map Grid.ofRows
private theorem box19941_19_gram285_right_eq : splitChild? row19941Orientation.signs box19941_19_gram285_run32 0 0 3 11 (-92430358985861) true = box19941_19_gram285_right := by decide +kernel

private def box19941_19_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram285_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram286_run0 : Option (Grid 12) := box19941_19_gram286_run0Rows.map Grid.ofRows
private theorem box19941_19_gram286_run0_eq : (box19941_19_gram285_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram286_run0 := by decide +kernel

private theorem box19941_19_gram286_run : box19941_19_gram285_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram286_run0 :=
  box19941_19_gram286_run0_eq

def box19941_19_gram286 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram286_checked : box19941_19_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram285_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram286_run (by decide +kernel)

private def box19941_19_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram285_right.bind (run row19941Orientation.signs 11 0xa362a63263b0b630b6206320a2b360b3b25360526320))).map Grid.toRows)
private def box19941_19_gram287_run0 : Option (Grid 12) := box19941_19_gram287_run0Rows.map Grid.ofRows
private theorem box19941_19_gram287_run0_eq : (box19941_19_gram285_right.bind (run row19941Orientation.signs 11 0xa362a63263b0b630b6206320a2b360b3b25360526320)) = box19941_19_gram287_run0 := by decide +kernel

private theorem box19941_19_gram287_run : box19941_19_gram285_right.bind (run row19941Orientation.signs 11 0xa362a63263b0b630b6206320a2b360b3b25360526320) = box19941_19_gram287_run0 :=
  box19941_19_gram287_run0_eq

def box19941_19_gram287 : Tree 12 := .close 11 0xa362a63263b0b630b6206320a2b360b3b25360526320
private theorem box19941_19_gram287_checked : box19941_19_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram285_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram287_run (by decide +kernel)

def box19941_19_gram285 : Tree 12 := .split 53 0x50b4b0414031b671612043ba60b46052b671b341612043ba60b450b46052b671b341b0414031612043ba60b450b4b671b341b0414031612043bab6a7a65360526532b341a34150414031632043baa5b360524351b341a3415041403143baa1b454b143b1b051b341b731 3 11 (-92430358985861) box19941_19_gram286 box19941_19_gram287
private theorem box19941_19_gram285_checked : box19941_19_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram285_run box19941_19_gram285_left_eq box19941_19_gram285_right_eq box19941_19_gram286_checked box19941_19_gram287_checked

private def box19941_19_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram284_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram288_run0 : Option (Grid 12) := box19941_19_gram288_run0Rows.map Grid.ofRows
private theorem box19941_19_gram288_run0_eq : (box19941_19_gram284_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram288_run0 := by decide +kernel

private theorem box19941_19_gram288_run : box19941_19_gram284_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram288_run0 :=
  box19941_19_gram288_run0_eq

def box19941_19_gram288 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram288_checked : box19941_19_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram284_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram288_run (by decide +kernel)

def box19941_19_gram284 : Tree 12 := .split 3 0xa2b5a5b454b1 1 11 (132094301416072) box19941_19_gram285 box19941_19_gram288
private theorem box19941_19_gram284_checked : box19941_19_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram282_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram284_run box19941_19_gram284_left_eq box19941_19_gram284_right_eq box19941_19_gram285_checked box19941_19_gram288_checked

def box19941_19_gram282 : Tree 12 := .split 0 0x0 4 11 (46813935644152) box19941_19_gram283 box19941_19_gram284
private theorem box19941_19_gram282_checked : box19941_19_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram281_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram282_run box19941_19_gram282_left_eq box19941_19_gram282_right_eq box19941_19_gram283_checked box19941_19_gram284_checked

private def box19941_19_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram281_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram289_run0 : Option (Grid 12) := box19941_19_gram289_run0Rows.map Grid.ofRows
private theorem box19941_19_gram289_run0_eq : (box19941_19_gram281_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram289_run0 := by decide +kernel

private theorem box19941_19_gram289_run : box19941_19_gram281_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram289_run0 :=
  box19941_19_gram289_run0_eq

def box19941_19_gram289 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram289_checked : box19941_19_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram281_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram289_run (by decide +kernel)

def box19941_19_gram281 : Tree 12 := .split 0 0x0 1 11 (148516821517840) box19941_19_gram282 box19941_19_gram289
private theorem box19941_19_gram281_checked : box19941_19_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram280_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram281_run box19941_19_gram281_left_eq box19941_19_gram281_right_eq box19941_19_gram282_checked box19941_19_gram289_checked

private theorem box19941_19_gram290_run : box19941_19_gram280_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram280_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram280_right

private def box19941_19_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram280_right 0 0 1 11 (146788883924567) false).map Grid.toRows)
private def box19941_19_gram290_left : Option (Grid 12) := box19941_19_gram290_leftRows.map Grid.ofRows
private theorem box19941_19_gram290_left_eq : splitChild? row19941Orientation.signs box19941_19_gram280_right 0 0 1 11 (146788883924567) false = box19941_19_gram290_left := by decide +kernel

private def box19941_19_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram280_right 0 0 1 11 (146788883924567) true).map Grid.toRows)
private def box19941_19_gram290_right : Option (Grid 12) := box19941_19_gram290_rightRows.map Grid.ofRows
private theorem box19941_19_gram290_right_eq : splitChild? row19941Orientation.signs box19941_19_gram280_right 0 0 1 11 (146788883924567) true = box19941_19_gram290_right := by decide +kernel

private def box19941_19_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram290_left.bind (run row19941Orientation.signs 4 0xa2b5a5b454b1b731))).map Grid.toRows)
private def box19941_19_gram291_run0 : Option (Grid 12) := box19941_19_gram291_run0Rows.map Grid.ofRows
private theorem box19941_19_gram291_run0_eq : (box19941_19_gram290_left.bind (run row19941Orientation.signs 4 0xa2b5a5b454b1b731)) = box19941_19_gram291_run0 := by decide +kernel

private theorem box19941_19_gram291_run : box19941_19_gram290_left.bind (run row19941Orientation.signs 4 0xa2b5a5b454b1b731) = box19941_19_gram291_run0 :=
  box19941_19_gram291_run0_eq

private def box19941_19_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram291_run0 0 0 4 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram291_left : Option (Grid 12) := box19941_19_gram291_leftRows.map Grid.ofRows
private theorem box19941_19_gram291_left_eq : splitChild? row19941Orientation.signs box19941_19_gram291_run0 0 0 4 11 (92719166090920) false = box19941_19_gram291_left := by decide +kernel

private def box19941_19_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram291_run0 0 0 4 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram291_right : Option (Grid 12) := box19941_19_gram291_rightRows.map Grid.ofRows
private theorem box19941_19_gram291_right_eq : splitChild? row19941Orientation.signs box19941_19_gram291_run0 0 0 4 11 (92719166090920) true = box19941_19_gram291_right := by decide +kernel

private theorem box19941_19_gram292_run : box19941_19_gram291_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram291_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram291_left

private def box19941_19_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram291_left 0 0 1 11 (131230332619435) false).map Grid.toRows)
private def box19941_19_gram292_left : Option (Grid 12) := box19941_19_gram292_leftRows.map Grid.ofRows
private theorem box19941_19_gram292_left_eq : splitChild? row19941Orientation.signs box19941_19_gram291_left 0 0 1 11 (131230332619435) false = box19941_19_gram292_left := by decide +kernel

private def box19941_19_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram291_left 0 0 1 11 (131230332619435) true).map Grid.toRows)
private def box19941_19_gram292_right : Option (Grid 12) := box19941_19_gram292_rightRows.map Grid.ofRows
private theorem box19941_19_gram292_right_eq : splitChild? row19941Orientation.signs box19941_19_gram291_left 0 0 1 11 (131230332619435) true = box19941_19_gram292_right := by decide +kernel

private def box19941_19_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram292_left.bind (run row19941Orientation.signs 20 0xa6536532632060525041403143baa5b3b341a34143ba75b44351b34174ba43baa1b454b1b341b731))).map Grid.toRows)
private def box19941_19_gram293_run0 : Option (Grid 12) := box19941_19_gram293_run0Rows.map Grid.ofRows
private theorem box19941_19_gram293_run0_eq : (box19941_19_gram292_left.bind (run row19941Orientation.signs 20 0xa6536532632060525041403143baa5b3b341a34143ba75b44351b34174ba43baa1b454b1b341b731)) = box19941_19_gram293_run0 := by decide +kernel

private theorem box19941_19_gram293_run : box19941_19_gram292_left.bind (run row19941Orientation.signs 20 0xa6536532632060525041403143baa5b3b341a34143ba75b44351b34174ba43baa1b454b1b341b731) = box19941_19_gram293_run0 :=
  box19941_19_gram293_run0_eq

private def box19941_19_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram293_run0 0 0 4 11 (81242858479228) false).map Grid.toRows)
private def box19941_19_gram293_left : Option (Grid 12) := box19941_19_gram293_leftRows.map Grid.ofRows
private theorem box19941_19_gram293_left_eq : splitChild? row19941Orientation.signs box19941_19_gram293_run0 0 0 4 11 (81242858479228) false = box19941_19_gram293_left := by decide +kernel

private def box19941_19_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram293_run0 0 0 4 11 (81242858479228) true).map Grid.toRows)
private def box19941_19_gram293_right : Option (Grid 12) := box19941_19_gram293_rightRows.map Grid.ofRows
private theorem box19941_19_gram293_right_eq : splitChild? row19941Orientation.signs box19941_19_gram293_run0 0 0 4 11 (81242858479228) true = box19941_19_gram293_right := by decide +kernel

private def box19941_19_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram293_left.bind (run row19941Orientation.signs 16 0x1053536263525041403143ba65a7637575b4b754a65365326375a5b475b454b1))).map Grid.toRows)
private def box19941_19_gram294_run0 : Option (Grid 12) := box19941_19_gram294_run0Rows.map Grid.ofRows
private theorem box19941_19_gram294_run0_eq : (box19941_19_gram293_left.bind (run row19941Orientation.signs 16 0x1053536263525041403143ba65a7637575b4b754a65365326375a5b475b454b1)) = box19941_19_gram294_run0 := by decide +kernel

private theorem box19941_19_gram294_run : box19941_19_gram293_left.bind (run row19941Orientation.signs 16 0x1053536263525041403143ba65a7637575b4b754a65365326375a5b475b454b1) = box19941_19_gram294_run0 :=
  box19941_19_gram294_run0_eq

def box19941_19_gram294 : Tree 12 := .close 16 0x1053536263525041403143ba65a7637575b4b754a65365326375a5b475b454b1
private theorem box19941_19_gram294_checked : box19941_19_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram293_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram294_run (by decide +kernel)

private def box19941_19_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram293_right.bind (run row19941Orientation.signs 22 0x312032baa276a2b372b3a653b2537253215353626532b341a34143ba65a76375a5b475b4a1b4b75454b1b341))).map Grid.toRows)
private def box19941_19_gram295_run0 : Option (Grid 12) := box19941_19_gram295_run0Rows.map Grid.ofRows
private theorem box19941_19_gram295_run0_eq : (box19941_19_gram293_right.bind (run row19941Orientation.signs 22 0x312032baa276a2b372b3a653b2537253215353626532b341a34143ba65a76375a5b475b4a1b4b75454b1b341)) = box19941_19_gram295_run0 := by decide +kernel

private theorem box19941_19_gram295_run : box19941_19_gram293_right.bind (run row19941Orientation.signs 22 0x312032baa276a2b372b3a653b2537253215353626532b341a34143ba65a76375a5b475b4a1b4b75454b1b341) = box19941_19_gram295_run0 :=
  box19941_19_gram295_run0_eq

def box19941_19_gram295 : Tree 12 := .close 22 0x312032baa276a2b372b3a653b2537253215353626532b341a34143ba65a76375a5b475b4a1b4b75454b1b341
private theorem box19941_19_gram295_checked : box19941_19_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram293_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram295_run (by decide +kernel)

def box19941_19_gram293 : Tree 12 := .split 20 0xa6536532632060525041403143baa5b3b341a34143ba75b44351b34174ba43baa1b454b1b341b731 4 11 (81242858479228) box19941_19_gram294 box19941_19_gram295
private theorem box19941_19_gram293_checked : box19941_19_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram292_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram293_run box19941_19_gram293_left_eq box19941_19_gram293_right_eq box19941_19_gram294_checked box19941_19_gram295_checked

private def box19941_19_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram292_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram296_run0 : Option (Grid 12) := box19941_19_gram296_run0Rows.map Grid.ofRows
private theorem box19941_19_gram296_run0_eq : (box19941_19_gram292_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram296_run0 := by decide +kernel

private theorem box19941_19_gram296_run : box19941_19_gram292_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram296_run0 :=
  box19941_19_gram296_run0_eq

def box19941_19_gram296 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram296_checked : box19941_19_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram292_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram296_run (by decide +kernel)

def box19941_19_gram292 : Tree 12 := .split 0 0x0 1 11 (131230332619435) box19941_19_gram293 box19941_19_gram296
private theorem box19941_19_gram292_checked : box19941_19_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram291_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram292_run box19941_19_gram292_left_eq box19941_19_gram292_right_eq box19941_19_gram293_checked box19941_19_gram296_checked

private def box19941_19_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram291_right.bind (run row19941Orientation.signs 13 0x74bab74174bab6a7a674b74174bab741b34174ba4351b74174ba))).map Grid.toRows)
private def box19941_19_gram297_run0 : Option (Grid 12) := box19941_19_gram297_run0Rows.map Grid.ofRows
private theorem box19941_19_gram297_run0_eq : (box19941_19_gram291_right.bind (run row19941Orientation.signs 13 0x74bab74174bab6a7a674b74174bab741b34174ba4351b74174ba)) = box19941_19_gram297_run0 := by decide +kernel

private theorem box19941_19_gram297_run : box19941_19_gram291_right.bind (run row19941Orientation.signs 13 0x74bab74174bab6a7a674b74174bab741b34174ba4351b74174ba) = box19941_19_gram297_run0 :=
  box19941_19_gram297_run0_eq

private def box19941_19_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram297_run0 0 0 1 11 (131230332619435) false).map Grid.toRows)
private def box19941_19_gram297_left : Option (Grid 12) := box19941_19_gram297_leftRows.map Grid.ofRows
private theorem box19941_19_gram297_left_eq : splitChild? row19941Orientation.signs box19941_19_gram297_run0 0 0 1 11 (131230332619435) false = box19941_19_gram297_left := by decide +kernel

private def box19941_19_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram297_run0 0 0 1 11 (131230332619435) true).map Grid.toRows)
private def box19941_19_gram297_right : Option (Grid 12) := box19941_19_gram297_rightRows.map Grid.ofRows
private theorem box19941_19_gram297_right_eq : splitChild? row19941Orientation.signs box19941_19_gram297_run0 0 0 1 11 (131230332619435) true = box19941_19_gram297_right := by decide +kernel

private def box19941_19_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram297_left.bind (run row19941Orientation.signs 28 0x53626320321065a775b4a674215353626052653274ba63b865a775b4a674a5b164b1b671b74174ba71bab6a7a1b4a67464b154b1b671b741))).map Grid.toRows)
private def box19941_19_gram298_run0 : Option (Grid 12) := box19941_19_gram298_run0Rows.map Grid.ofRows
private theorem box19941_19_gram298_run0_eq : (box19941_19_gram297_left.bind (run row19941Orientation.signs 28 0x53626320321065a775b4a674215353626052653274ba63b865a775b4a674a5b164b1b671b74174ba71bab6a7a1b4a67464b154b1b671b741)) = box19941_19_gram298_run0 := by decide +kernel

private theorem box19941_19_gram298_run : box19941_19_gram297_left.bind (run row19941Orientation.signs 28 0x53626320321065a775b4a674215353626052653274ba63b865a775b4a674a5b164b1b671b74174ba71bab6a7a1b4a67464b154b1b671b741) = box19941_19_gram298_run0 :=
  box19941_19_gram298_run0_eq

def box19941_19_gram298 : Tree 12 := .close 28 0x53626320321065a775b4a674215353626052653274ba63b865a775b4a674a5b164b1b671b74174ba71bab6a7a1b4a67464b154b1b671b741
private theorem box19941_19_gram298_checked : box19941_19_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram297_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram298_run (by decide +kernel)

private def box19941_19_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram297_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram299_run0 : Option (Grid 12) := box19941_19_gram299_run0Rows.map Grid.ofRows
private theorem box19941_19_gram299_run0_eq : (box19941_19_gram297_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram299_run0 := by decide +kernel

private theorem box19941_19_gram299_run : box19941_19_gram297_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram299_run0 :=
  box19941_19_gram299_run0_eq

def box19941_19_gram299 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram299_checked : box19941_19_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram297_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram299_run (by decide +kernel)

def box19941_19_gram297 : Tree 12 := .split 13 0x74bab74174bab6a7a674b74174bab741b34174ba4351b74174ba 1 11 (131230332619435) box19941_19_gram298 box19941_19_gram299
private theorem box19941_19_gram297_checked : box19941_19_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram291_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram297_run box19941_19_gram297_left_eq box19941_19_gram297_right_eq box19941_19_gram298_checked box19941_19_gram299_checked

def box19941_19_gram291 : Tree 12 := .split 4 0xa2b5a5b454b1b731 4 11 (92719166090920) box19941_19_gram292 box19941_19_gram297
private theorem box19941_19_gram291_checked : box19941_19_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram290_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram291_run box19941_19_gram291_left_eq box19941_19_gram291_right_eq box19941_19_gram292_checked box19941_19_gram297_checked

private def box19941_19_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram290_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram300_run0 : Option (Grid 12) := box19941_19_gram300_run0Rows.map Grid.ofRows
private theorem box19941_19_gram300_run0_eq : (box19941_19_gram290_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram300_run0 := by decide +kernel

private theorem box19941_19_gram300_run : box19941_19_gram290_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram300_run0 :=
  box19941_19_gram300_run0_eq

def box19941_19_gram300 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram300_checked : box19941_19_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram290_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram300_run (by decide +kernel)

def box19941_19_gram290 : Tree 12 := .split 0 0x0 1 11 (146788883924567) box19941_19_gram291 box19941_19_gram300
private theorem box19941_19_gram290_checked : box19941_19_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram280_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram290_run box19941_19_gram290_left_eq box19941_19_gram290_right_eq box19941_19_gram291_checked box19941_19_gram300_checked

def box19941_19_gram280 : Tree 12 := .split 0 0x0 4 11 (69766550867536) box19941_19_gram281 box19941_19_gram290
private theorem box19941_19_gram280_checked : box19941_19_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram279_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram280_run box19941_19_gram280_left_eq box19941_19_gram280_right_eq box19941_19_gram281_checked box19941_19_gram290_checked

private def box19941_19_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram279_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_19_gram301_run0 : Option (Grid 12) := box19941_19_gram301_run0Rows.map Grid.ofRows
private theorem box19941_19_gram301_run0_eq : (box19941_19_gram279_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_19_gram301_run0 := by decide +kernel

private theorem box19941_19_gram301_run : box19941_19_gram279_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_19_gram301_run0 :=
  box19941_19_gram301_run0_eq

private def box19941_19_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram301_run0 0 0 1 11 (161577011761072) false).map Grid.toRows)
private def box19941_19_gram301_left : Option (Grid 12) := box19941_19_gram301_leftRows.map Grid.ofRows
private theorem box19941_19_gram301_left_eq : splitChild? row19941Orientation.signs box19941_19_gram301_run0 0 0 1 11 (161577011761072) false = box19941_19_gram301_left := by decide +kernel

private def box19941_19_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram301_run0 0 0 1 11 (161577011761072) true).map Grid.toRows)
private def box19941_19_gram301_right : Option (Grid 12) := box19941_19_gram301_rightRows.map Grid.ofRows
private theorem box19941_19_gram301_right_eq : splitChild? row19941Orientation.signs box19941_19_gram301_run0 0 0 1 11 (161577011761072) true = box19941_19_gram301_right := by decide +kernel

private def box19941_19_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram301_left.bind (run row19941Orientation.signs 3 0x708181b0b051))).map Grid.toRows)
private def box19941_19_gram302_run0 : Option (Grid 12) := box19941_19_gram302_run0Rows.map Grid.ofRows
private theorem box19941_19_gram302_run0_eq : (box19941_19_gram301_left.bind (run row19941Orientation.signs 3 0x708181b0b051)) = box19941_19_gram302_run0 := by decide +kernel

private theorem box19941_19_gram302_run : box19941_19_gram301_left.bind (run row19941Orientation.signs 3 0x708181b0b051) = box19941_19_gram302_run0 :=
  box19941_19_gram302_run0_eq

private def box19941_19_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram302_run0 0 0 4 11 (69766550867536) false).map Grid.toRows)
private def box19941_19_gram302_left : Option (Grid 12) := box19941_19_gram302_leftRows.map Grid.ofRows
private theorem box19941_19_gram302_left_eq : splitChild? row19941Orientation.signs box19941_19_gram302_run0 0 0 4 11 (69766550867536) false = box19941_19_gram302_left := by decide +kernel

private def box19941_19_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram302_run0 0 0 4 11 (69766550867536) true).map Grid.toRows)
private def box19941_19_gram302_right : Option (Grid 12) := box19941_19_gram302_rightRows.map Grid.ofRows
private theorem box19941_19_gram302_right_eq : splitChild? row19941Orientation.signs box19941_19_gram302_run0 0 0 4 11 (69766550867536) true = box19941_19_gram302_right := by decide +kernel

private def box19941_19_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram302_left.bind (run row19941Orientation.signs 27 0x53626352632065a7a65360526532632075baa5b36052a53250b4b754b35454b3a2b37541a341b041a5317431403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_19_gram303_run0 : Option (Grid 12) := box19941_19_gram303_run0Rows.map Grid.ofRows
private theorem box19941_19_gram303_run0_eq : (box19941_19_gram302_left.bind (run row19941Orientation.signs 27 0x53626352632065a7a65360526532632075baa5b36052a53250b4b754b35454b3a2b37541a341b041a5317431403143ba43b5a1b454b1)) = box19941_19_gram303_run0 := by decide +kernel

private theorem box19941_19_gram303_run : box19941_19_gram302_left.bind (run row19941Orientation.signs 27 0x53626352632065a7a65360526532632075baa5b36052a53250b4b754b35454b3a2b37541a341b041a5317431403143ba43b5a1b454b1) = box19941_19_gram303_run0 :=
  box19941_19_gram303_run0_eq

def box19941_19_gram303 : Tree 12 := .close 27 0x53626352632065a7a65360526532632075baa5b36052a53250b4b754b35454b3a2b37541a341b041a5317431403143ba43b5a1b454b1
private theorem box19941_19_gram303_checked : box19941_19_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram302_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram303_run (by decide +kernel)

private def box19941_19_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram302_right.bind (run row19941Orientation.signs 3 0x4351a5b454b1))).map Grid.toRows)
private def box19941_19_gram304_run0 : Option (Grid 12) := box19941_19_gram304_run0Rows.map Grid.ofRows
private theorem box19941_19_gram304_run0_eq : (box19941_19_gram302_right.bind (run row19941Orientation.signs 3 0x4351a5b454b1)) = box19941_19_gram304_run0 := by decide +kernel

private theorem box19941_19_gram304_run : box19941_19_gram302_right.bind (run row19941Orientation.signs 3 0x4351a5b454b1) = box19941_19_gram304_run0 :=
  box19941_19_gram304_run0_eq

private def box19941_19_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram304_run0 0 0 3 11 (-52193077996957) false).map Grid.toRows)
private def box19941_19_gram304_left : Option (Grid 12) := box19941_19_gram304_leftRows.map Grid.ofRows
private theorem box19941_19_gram304_left_eq : splitChild? row19941Orientation.signs box19941_19_gram304_run0 0 0 3 11 (-52193077996957) false = box19941_19_gram304_left := by decide +kernel

private def box19941_19_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram304_run0 0 0 3 11 (-52193077996957) true).map Grid.toRows)
private def box19941_19_gram304_right : Option (Grid 12) := box19941_19_gram304_rightRows.map Grid.ofRows
private theorem box19941_19_gram304_right_eq : splitChild? row19941Orientation.signs box19941_19_gram304_run0 0 0 3 11 (-52193077996957) true = box19941_19_gram304_right := by decide +kernel

private def box19941_19_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram304_left.bind (run row19941Orientation.signs 2 0x743043ba))).map Grid.toRows)
private def box19941_19_gram305_run0 : Option (Grid 12) := box19941_19_gram305_run0Rows.map Grid.ofRows
private theorem box19941_19_gram305_run0_eq : (box19941_19_gram304_left.bind (run row19941Orientation.signs 2 0x743043ba)) = box19941_19_gram305_run0 := by decide +kernel

private theorem box19941_19_gram305_run : box19941_19_gram304_left.bind (run row19941Orientation.signs 2 0x743043ba) = box19941_19_gram305_run0 :=
  box19941_19_gram305_run0_eq

private def box19941_19_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram305_run0 0 0 1 11 (138624396537688) false).map Grid.toRows)
private def box19941_19_gram305_left : Option (Grid 12) := box19941_19_gram305_leftRows.map Grid.ofRows
private theorem box19941_19_gram305_left_eq : splitChild? row19941Orientation.signs box19941_19_gram305_run0 0 0 1 11 (138624396537688) false = box19941_19_gram305_left := by decide +kernel

private def box19941_19_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram305_run0 0 0 1 11 (138624396537688) true).map Grid.toRows)
private def box19941_19_gram305_right : Option (Grid 12) := box19941_19_gram305_rightRows.map Grid.ofRows
private theorem box19941_19_gram305_right_eq : splitChild? row19941Orientation.signs box19941_19_gram305_run0 0 0 1 11 (138624396537688) true = box19941_19_gram305_right := by decide +kernel

private def box19941_19_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram305_left.bind (run row19941Orientation.signs 32 0x70b4b730612074ba70b4605260325021b7302130321074ba21b570b4b253b7302130321074ba70b4b73070b4a5b374bab7302130b754a3544031321021b574a5a5b3b25370814351754181b0a5b4a35487b354b1b051b731))).map Grid.toRows)
private def box19941_19_gram306_run0 : Option (Grid 12) := box19941_19_gram306_run0Rows.map Grid.ofRows
private theorem box19941_19_gram306_run0_eq : (box19941_19_gram305_left.bind (run row19941Orientation.signs 32 0x70b4b730612074ba70b4605260325021b7302130321074ba21b570b4b253b7302130321074ba70b4b73070b4a5b374bab7302130b754a3544031321021b574a5a5b3b25370814351754181b0a5b4a35487b354b1b051b731)) = box19941_19_gram306_run0 := by decide +kernel

private def box19941_19_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram306_run0.bind (run row19941Orientation.signs 12 0x70b4b730612074ba70b4605260325021b7302130321074ba))).map Grid.toRows)
private def box19941_19_gram306_run32 : Option (Grid 12) := box19941_19_gram306_run32Rows.map Grid.ofRows
private theorem box19941_19_gram306_run32_eq : (box19941_19_gram306_run0.bind (run row19941Orientation.signs 12 0x70b4b730612074ba70b4605260325021b7302130321074ba)) = box19941_19_gram306_run32 := by decide +kernel

private theorem box19941_19_gram306_run : box19941_19_gram305_left.bind (run row19941Orientation.signs 44 0x70b4b730612074ba70b4605260325021b7302130321074ba21b570b4b253b7302130321074ba70b4b73070b4a5b374bab7302130b754a3544031321021b574a5a5b3b25370814351754181b0a5b4a35487b354b1b051b731) = box19941_19_gram306_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x70b4b730612074ba70b4605260325021b7302130321074ba21b570b4b253b7302130321074ba70b4b73070b4a5b374bab7302130b754a3544031321021b574a5a5b3b25370814351754181b0a5b4a35487b354b1b051b731 box19941_19_gram306_run0_eq (box19941_19_gram306_run32_eq)

private def box19941_19_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram306_run32 0 0 4 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram306_left : Option (Grid 12) := box19941_19_gram306_leftRows.map Grid.ofRows
private theorem box19941_19_gram306_left_eq : splitChild? row19941Orientation.signs box19941_19_gram306_run32 0 0 4 11 (92719166090920) false = box19941_19_gram306_left := by decide +kernel

private def box19941_19_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram306_run32 0 0 4 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram306_right : Option (Grid 12) := box19941_19_gram306_rightRows.map Grid.ofRows
private theorem box19941_19_gram306_right_eq : splitChild? row19941Orientation.signs box19941_19_gram306_run32 0 0 4 11 (92719166090920) true = box19941_19_gram306_right := by decide +kernel

private def box19941_19_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram306_left.bind (run row19941Orientation.signs 22 0x5362635265a775b4b754a5b3a6536532a351632074bab754a5b36052a3515041403143ba75b4a1b454b143b0))).map Grid.toRows)
private def box19941_19_gram307_run0 : Option (Grid 12) := box19941_19_gram307_run0Rows.map Grid.ofRows
private theorem box19941_19_gram307_run0_eq : (box19941_19_gram306_left.bind (run row19941Orientation.signs 22 0x5362635265a775b4b754a5b3a6536532a351632074bab754a5b36052a3515041403143ba75b4a1b454b143b0)) = box19941_19_gram307_run0 := by decide +kernel

private theorem box19941_19_gram307_run : box19941_19_gram306_left.bind (run row19941Orientation.signs 22 0x5362635265a775b4b754a5b3a6536532a351632074bab754a5b36052a3515041403143ba75b4a1b454b143b0) = box19941_19_gram307_run0 :=
  box19941_19_gram307_run0_eq

def box19941_19_gram307 : Tree 12 := .close 22 0x5362635265a775b4b754a5b3a6536532a351632074bab754a5b36052a3515041403143ba75b4a1b454b143b0
private theorem box19941_19_gram307_checked : box19941_19_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram306_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram307_run (by decide +kernel)

private def box19941_19_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram306_right.bind (run row19941Orientation.signs 32 0x105353626352639193b865a775b4b9749174a5b39783a6536153615265326391b74174ba93b8a37575b4b974917487b3a5b397836153b74174ba93b863b8a37575b4b97487b3a5b3b671b74174baa37575b491a4a974a5b3b74174baa37575b4a1b454b1b730))).map Grid.toRows)
private def box19941_19_gram308_run0 : Option (Grid 12) := box19941_19_gram308_run0Rows.map Grid.ofRows
private theorem box19941_19_gram308_run0_eq : (box19941_19_gram306_right.bind (run row19941Orientation.signs 32 0x105353626352639193b865a775b4b9749174a5b39783a6536153615265326391b74174ba93b8a37575b4b974917487b3a5b397836153b74174ba93b863b8a37575b4b97487b3a5b3b671b74174baa37575b491a4a974a5b3b74174baa37575b4a1b454b1b730)) = box19941_19_gram308_run0 := by decide +kernel

private def box19941_19_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram308_run0.bind (run row19941Orientation.signs 19 0x105353626352639193b865a775b4b9749174a5b39783a6536153615265326391b74174ba93b8))).map Grid.toRows)
private def box19941_19_gram308_run32 : Option (Grid 12) := box19941_19_gram308_run32Rows.map Grid.ofRows
private theorem box19941_19_gram308_run32_eq : (box19941_19_gram308_run0.bind (run row19941Orientation.signs 19 0x105353626352639193b865a775b4b9749174a5b39783a6536153615265326391b74174ba93b8)) = box19941_19_gram308_run32 := by decide +kernel

private theorem box19941_19_gram308_run : box19941_19_gram306_right.bind (run row19941Orientation.signs 51 0x105353626352639193b865a775b4b9749174a5b39783a6536153615265326391b74174ba93b8a37575b4b974917487b3a5b397836153b74174ba93b863b8a37575b4b97487b3a5b3b671b74174baa37575b491a4a974a5b3b74174baa37575b4a1b454b1b730) = box19941_19_gram308_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x105353626352639193b865a775b4b9749174a5b39783a6536153615265326391b74174ba93b8a37575b4b974917487b3a5b397836153b74174ba93b863b8a37575b4b97487b3a5b3b671b74174baa37575b491a4a974a5b3b74174baa37575b4a1b454b1b730 box19941_19_gram308_run0_eq (box19941_19_gram308_run32_eq)

def box19941_19_gram308 : Tree 12 := .close 51 0x105353626352639193b865a775b4b9749174a5b39783a6536153615265326391b74174ba93b8a37575b4b974917487b3a5b397836153b74174ba93b863b8a37575b4b97487b3a5b3b671b74174baa37575b491a4a974a5b3b74174baa37575b4a1b454b1b730
private theorem box19941_19_gram308_checked : box19941_19_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram306_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram308_run (by decide +kernel)

def box19941_19_gram306 : Tree 12 := .split 44 0x70b4b730612074ba70b4605260325021b7302130321074ba21b570b4b253b7302130321074ba70b4b73070b4a5b374bab7302130b754a3544031321021b574a5a5b3b25370814351754181b0a5b4a35487b354b1b051b731 4 11 (92719166090920) box19941_19_gram307 box19941_19_gram308
private theorem box19941_19_gram306_checked : box19941_19_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram305_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram306_run box19941_19_gram306_left_eq box19941_19_gram306_right_eq box19941_19_gram307_checked box19941_19_gram308_checked

private def box19941_19_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram305_right.bind (run row19941Orientation.signs 4 0x435154b1b051b731))).map Grid.toRows)
private def box19941_19_gram309_run0 : Option (Grid 12) := box19941_19_gram309_run0Rows.map Grid.ofRows
private theorem box19941_19_gram309_run0_eq : (box19941_19_gram305_right.bind (run row19941Orientation.signs 4 0x435154b1b051b731)) = box19941_19_gram309_run0 := by decide +kernel

private theorem box19941_19_gram309_run : box19941_19_gram305_right.bind (run row19941Orientation.signs 4 0x435154b1b051b731) = box19941_19_gram309_run0 :=
  box19941_19_gram309_run0_eq

private def box19941_19_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram309_run0 0 0 4 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram309_left : Option (Grid 12) := box19941_19_gram309_leftRows.map Grid.ofRows
private theorem box19941_19_gram309_left_eq : splitChild? row19941Orientation.signs box19941_19_gram309_run0 0 0 4 11 (92719166090920) false = box19941_19_gram309_left := by decide +kernel

private def box19941_19_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram309_run0 0 0 4 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram309_right : Option (Grid 12) := box19941_19_gram309_rightRows.map Grid.ofRows
private theorem box19941_19_gram309_right_eq : splitChild? row19941Orientation.signs box19941_19_gram309_run0 0 0 4 11 (92719166090920) true = box19941_19_gram309_right := by decide +kernel

private def box19941_19_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram309_left.bind (run row19941Orientation.signs 29 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b25360526532a351632074a575b450b4a5b36052b341a341b0415041403174ba43baa1b4))).map Grid.toRows)
private def box19941_19_gram310_run0 : Option (Grid 12) := box19941_19_gram310_run0Rows.map Grid.ofRows
private theorem box19941_19_gram310_run0_eq : (box19941_19_gram309_left.bind (run row19941Orientation.signs 29 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b25360526532a351632074a575b450b4a5b36052b341a341b0415041403174ba43baa1b4)) = box19941_19_gram310_run0 := by decide +kernel

private theorem box19941_19_gram310_run : box19941_19_gram309_left.bind (run row19941Orientation.signs 29 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b25360526532a351632074a575b450b4a5b36052b341a341b0415041403174ba43baa1b4) = box19941_19_gram310_run0 :=
  box19941_19_gram310_run0_eq

def box19941_19_gram310 : Tree 12 := .close 29 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b25360526532a351632074a575b450b4a5b36052b341a341b0415041403174ba43baa1b4
private theorem box19941_19_gram310_checked : box19941_19_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram309_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram310_run (by decide +kernel)

private def box19941_19_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram309_right.bind (run row19941Orientation.signs 15 0x5362635265a7a65365326381a35175b4a5b381b3b34174ba43baa1b4a354))).map Grid.toRows)
private def box19941_19_gram311_run0 : Option (Grid 12) := box19941_19_gram311_run0Rows.map Grid.ofRows
private theorem box19941_19_gram311_run0_eq : (box19941_19_gram309_right.bind (run row19941Orientation.signs 15 0x5362635265a7a65365326381a35175b4a5b381b3b34174ba43baa1b4a354)) = box19941_19_gram311_run0 := by decide +kernel

private theorem box19941_19_gram311_run : box19941_19_gram309_right.bind (run row19941Orientation.signs 15 0x5362635265a7a65365326381a35175b4a5b381b3b34174ba43baa1b4a354) = box19941_19_gram311_run0 :=
  box19941_19_gram311_run0_eq

def box19941_19_gram311 : Tree 12 := .close 15 0x5362635265a7a65365326381a35175b4a5b381b3b34174ba43baa1b4a354
private theorem box19941_19_gram311_checked : box19941_19_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram309_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram311_run (by decide +kernel)

def box19941_19_gram309 : Tree 12 := .split 4 0x435154b1b051b731 4 11 (92719166090920) box19941_19_gram310 box19941_19_gram311
private theorem box19941_19_gram309_checked : box19941_19_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram305_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram309_run box19941_19_gram309_left_eq box19941_19_gram309_right_eq box19941_19_gram310_checked box19941_19_gram311_checked

def box19941_19_gram305 : Tree 12 := .split 2 0x743043ba 1 11 (138624396537688) box19941_19_gram306 box19941_19_gram309
private theorem box19941_19_gram305_checked : box19941_19_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram304_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram305_run box19941_19_gram305_left_eq box19941_19_gram305_right_eq box19941_19_gram306_checked box19941_19_gram309_checked

private def box19941_19_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram304_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253))).map Grid.toRows)
private def box19941_19_gram312_run0 : Option (Grid 12) := box19941_19_gram312_run0Rows.map Grid.ofRows
private theorem box19941_19_gram312_run0_eq : (box19941_19_gram304_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253)) = box19941_19_gram312_run0 := by decide +kernel

private theorem box19941_19_gram312_run : box19941_19_gram304_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253) = box19941_19_gram312_run0 :=
  box19941_19_gram312_run0_eq

def box19941_19_gram312 : Tree 12 := .close 9 0x632063b260b2b67132b0b730b683b083b253
private theorem box19941_19_gram312_checked : box19941_19_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram304_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram312_run (by decide +kernel)

def box19941_19_gram304 : Tree 12 := .split 3 0x4351a5b454b1 3 11 (-52193077996957) box19941_19_gram305 box19941_19_gram312
private theorem box19941_19_gram304_checked : box19941_19_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram302_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram304_run box19941_19_gram304_left_eq box19941_19_gram304_right_eq box19941_19_gram305_checked box19941_19_gram312_checked

def box19941_19_gram302 : Tree 12 := .split 3 0x708181b0b051 4 11 (69766550867536) box19941_19_gram303 box19941_19_gram304
private theorem box19941_19_gram302_checked : box19941_19_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram301_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram302_run box19941_19_gram302_left_eq box19941_19_gram302_right_eq box19941_19_gram303_checked box19941_19_gram304_checked

private def box19941_19_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram301_right.bind (run row19941Orientation.signs 28 0x6152653263816152653263816152653263816152a53265326381a2b36183b081a34143ba43b5a2b5a5b4a1b481b3b25354b1b451b351b051))).map Grid.toRows)
private def box19941_19_gram313_run0 : Option (Grid 12) := box19941_19_gram313_run0Rows.map Grid.ofRows
private theorem box19941_19_gram313_run0_eq : (box19941_19_gram301_right.bind (run row19941Orientation.signs 28 0x6152653263816152653263816152653263816152a53265326381a2b36183b081a34143ba43b5a2b5a5b4a1b481b3b25354b1b451b351b051)) = box19941_19_gram313_run0 := by decide +kernel

private theorem box19941_19_gram313_run : box19941_19_gram301_right.bind (run row19941Orientation.signs 28 0x6152653263816152653263816152653263816152a53265326381a2b36183b081a34143ba43b5a2b5a5b4a1b481b3b25354b1b451b351b051) = box19941_19_gram313_run0 :=
  box19941_19_gram313_run0_eq

private def box19941_19_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram313_run0 0 0 4 11 (88169193826394) false).map Grid.toRows)
private def box19941_19_gram313_left : Option (Grid 12) := box19941_19_gram313_leftRows.map Grid.ofRows
private theorem box19941_19_gram313_left_eq : splitChild? row19941Orientation.signs box19941_19_gram313_run0 0 0 4 11 (88169193826394) false = box19941_19_gram313_left := by decide +kernel

private def box19941_19_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram313_run0 0 0 4 11 (88169193826394) true).map Grid.toRows)
private def box19941_19_gram313_right : Option (Grid 12) := box19941_19_gram313_rightRows.map Grid.ofRows
private theorem box19941_19_gram313_right_eq : splitChild? row19941Orientation.signs box19941_19_gram313_run0 0 0 4 11 (88169193826394) true = box19941_19_gram313_right := by decide +kernel

private def box19941_19_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram313_left.bind (run row19941Orientation.signs 4 0xa5b3a341a531a1b4))).map Grid.toRows)
private def box19941_19_gram314_run0 : Option (Grid 12) := box19941_19_gram314_run0Rows.map Grid.ofRows
private theorem box19941_19_gram314_run0_eq : (box19941_19_gram313_left.bind (run row19941Orientation.signs 4 0xa5b3a341a531a1b4)) = box19941_19_gram314_run0 := by decide +kernel

private theorem box19941_19_gram314_run : box19941_19_gram313_left.bind (run row19941Orientation.signs 4 0xa5b3a341a531a1b4) = box19941_19_gram314_run0 :=
  box19941_19_gram314_run0_eq

def box19941_19_gram314 : Tree 12 := .close 4 0xa5b3a341a531a1b4
private theorem box19941_19_gram314_checked : box19941_19_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram313_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram314_run (by decide +kernel)

private def box19941_19_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram313_right.bind (run row19941Orientation.signs 21 0x632032b663a5a5b3b68360b2b652605265326381a351b34143baa1b450b4a5b381b3b683b2536381b341))).map Grid.toRows)
private def box19941_19_gram315_run0 : Option (Grid 12) := box19941_19_gram315_run0Rows.map Grid.ofRows
private theorem box19941_19_gram315_run0_eq : (box19941_19_gram313_right.bind (run row19941Orientation.signs 21 0x632032b663a5a5b3b68360b2b652605265326381a351b34143baa1b450b4a5b381b3b683b2536381b341)) = box19941_19_gram315_run0 := by decide +kernel

private theorem box19941_19_gram315_run : box19941_19_gram313_right.bind (run row19941Orientation.signs 21 0x632032b663a5a5b3b68360b2b652605265326381a351b34143baa1b450b4a5b381b3b683b2536381b341) = box19941_19_gram315_run0 :=
  box19941_19_gram315_run0_eq

def box19941_19_gram315 : Tree 12 := .close 21 0x632032b663a5a5b3b68360b2b652605265326381a351b34143baa1b450b4a5b381b3b683b2536381b341
private theorem box19941_19_gram315_checked : box19941_19_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram313_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram315_run (by decide +kernel)

def box19941_19_gram313 : Tree 12 := .split 28 0x6152653263816152653263816152653263816152a53265326381a2b36183b081a34143ba43b5a2b5a5b4a1b481b3b25354b1b451b351b051 4 11 (88169193826394) box19941_19_gram314 box19941_19_gram315
private theorem box19941_19_gram313_checked : box19941_19_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram301_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram313_run box19941_19_gram313_left_eq box19941_19_gram313_right_eq box19941_19_gram314_checked box19941_19_gram315_checked

def box19941_19_gram301 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (161577011761072) box19941_19_gram302 box19941_19_gram313
private theorem box19941_19_gram301_checked : box19941_19_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram279_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram301_run box19941_19_gram301_left_eq box19941_19_gram301_right_eq box19941_19_gram302_checked box19941_19_gram313_checked

def box19941_19_gram279 : Tree 12 := .split 0 0x0 3 11 (-80524835573146) box19941_19_gram280 box19941_19_gram301
theorem box19941_19_gram279_checked : box19941_19_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram278_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram279_run box19941_19_gram279_left_eq box19941_19_gram279_right_eq box19941_19_gram280_checked box19941_19_gram301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
