module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_20_gram301_run : box19941_20_gram300_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram300_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram300_left

private def box19941_20_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram300_left 0 0 3 11 (-80460429607417) false).map Grid.toRows)
private def box19941_20_gram301_left : Option (Grid 12) := box19941_20_gram301_leftRows.map Grid.ofRows
private theorem box19941_20_gram301_left_eq : splitChild? row19941Orientation.signs box19941_20_gram300_left 0 0 3 11 (-80460429607417) false = box19941_20_gram301_left := by decide +kernel

private def box19941_20_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram300_left 0 0 3 11 (-80460429607417) true).map Grid.toRows)
private def box19941_20_gram301_right : Option (Grid 12) := box19941_20_gram301_rightRows.map Grid.ofRows
private theorem box19941_20_gram301_right_eq : splitChild? row19941Orientation.signs box19941_20_gram300_left 0 0 3 11 (-80460429607417) true = box19941_20_gram301_right := by decide +kernel

private theorem box19941_20_gram302_run : box19941_20_gram301_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram301_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram301_left

private def box19941_20_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram301_left 0 0 4 11 (70221029188514) false).map Grid.toRows)
private def box19941_20_gram302_left : Option (Grid 12) := box19941_20_gram302_leftRows.map Grid.ofRows
private theorem box19941_20_gram302_left_eq : splitChild? row19941Orientation.signs box19941_20_gram301_left 0 0 4 11 (70221029188514) false = box19941_20_gram302_left := by decide +kernel

private def box19941_20_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram301_left 0 0 4 11 (70221029188514) true).map Grid.toRows)
private def box19941_20_gram302_right : Option (Grid 12) := box19941_20_gram302_rightRows.map Grid.ofRows
private theorem box19941_20_gram302_right_eq : splitChild? row19941Orientation.signs box19941_20_gram301_left 0 0 4 11 (70221029188514) true = box19941_20_gram302_right := by decide +kernel

private theorem box19941_20_gram303_run : box19941_20_gram302_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram302_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram302_left

private def box19941_20_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram302_left 0 0 1 11 (148602582457902) false).map Grid.toRows)
private def box19941_20_gram303_left : Option (Grid 12) := box19941_20_gram303_leftRows.map Grid.ofRows
private theorem box19941_20_gram303_left_eq : splitChild? row19941Orientation.signs box19941_20_gram302_left 0 0 1 11 (148602582457902) false = box19941_20_gram303_left := by decide +kernel

private def box19941_20_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram302_left 0 0 1 11 (148602582457902) true).map Grid.toRows)
private def box19941_20_gram303_right : Option (Grid 12) := box19941_20_gram303_rightRows.map Grid.ofRows
private theorem box19941_20_gram303_right_eq : splitChild? row19941Orientation.signs box19941_20_gram302_left 0 0 1 11 (148602582457902) true = box19941_20_gram303_right := by decide +kernel

private def box19941_20_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram303_left.bind (run row19941Orientation.signs 3 0x43b1b251b051))).map Grid.toRows)
private def box19941_20_gram304_run0 : Option (Grid 12) := box19941_20_gram304_run0Rows.map Grid.ofRows
private theorem box19941_20_gram304_run0_eq : (box19941_20_gram303_left.bind (run row19941Orientation.signs 3 0x43b1b251b051)) = box19941_20_gram304_run0 := by decide +kernel

private theorem box19941_20_gram304_run : box19941_20_gram303_left.bind (run row19941Orientation.signs 3 0x43b1b251b051) = box19941_20_gram304_run0 :=
  box19941_20_gram304_run0_eq

private def box19941_20_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram304_run0 0 0 4 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram304_left : Option (Grid 12) := box19941_20_gram304_leftRows.map Grid.ofRows
private theorem box19941_20_gram304_left_eq : splitChild? row19941Orientation.signs box19941_20_gram304_run0 0 0 4 11 (47313374026382) false = box19941_20_gram304_left := by decide +kernel

private def box19941_20_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram304_run0 0 0 4 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram304_right : Option (Grid 12) := box19941_20_gram304_rightRows.map Grid.ofRows
private theorem box19941_20_gram304_right_eq : splitChild? row19941Orientation.signs box19941_20_gram304_run0 0 0 4 11 (47313374026382) true = box19941_20_gram304_right := by decide +kernel

private def box19941_20_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram304_left.bind (run row19941Orientation.signs 2 0xba31a1b4))).map Grid.toRows)
private def box19941_20_gram305_run0 : Option (Grid 12) := box19941_20_gram305_run0Rows.map Grid.ofRows
private theorem box19941_20_gram305_run0_eq : (box19941_20_gram304_left.bind (run row19941Orientation.signs 2 0xba31a1b4)) = box19941_20_gram305_run0 := by decide +kernel

private theorem box19941_20_gram305_run : box19941_20_gram304_left.bind (run row19941Orientation.signs 2 0xba31a1b4) = box19941_20_gram305_run0 :=
  box19941_20_gram305_run0_eq

def box19941_20_gram305 : Tree 12 := .close 2 0xba31a1b4
private theorem box19941_20_gram305_checked : box19941_20_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram304_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram305_run (by decide +kernel)

private def box19941_20_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram304_right.bind (run row19941Orientation.signs 16 0xa6536532632043ba605250b4b341a341b041403143baa2b5a5b4a1b454b1b341))).map Grid.toRows)
private def box19941_20_gram306_run0 : Option (Grid 12) := box19941_20_gram306_run0Rows.map Grid.ofRows
private theorem box19941_20_gram306_run0_eq : (box19941_20_gram304_right.bind (run row19941Orientation.signs 16 0xa6536532632043ba605250b4b341a341b041403143baa2b5a5b4a1b454b1b341)) = box19941_20_gram306_run0 := by decide +kernel

private theorem box19941_20_gram306_run : box19941_20_gram304_right.bind (run row19941Orientation.signs 16 0xa6536532632043ba605250b4b341a341b041403143baa2b5a5b4a1b454b1b341) = box19941_20_gram306_run0 :=
  box19941_20_gram306_run0_eq

private def box19941_20_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram306_run0 0 0 1 11 (132319460985340) false).map Grid.toRows)
private def box19941_20_gram306_left : Option (Grid 12) := box19941_20_gram306_leftRows.map Grid.ofRows
private theorem box19941_20_gram306_left_eq : splitChild? row19941Orientation.signs box19941_20_gram306_run0 0 0 1 11 (132319460985340) false = box19941_20_gram306_left := by decide +kernel

private def box19941_20_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram306_run0 0 0 1 11 (132319460985340) true).map Grid.toRows)
private def box19941_20_gram306_right : Option (Grid 12) := box19941_20_gram306_rightRows.map Grid.ofRows
private theorem box19941_20_gram306_right_eq : splitChild? row19941Orientation.signs box19941_20_gram306_run0 0 0 1 11 (132319460985340) true = box19941_20_gram306_right := by decide +kernel

private def box19941_20_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram306_left.bind (run row19941Orientation.signs 32 0xa36263b0b630a2536052b632b62060b450b4a5b3b620632060b4b253b341b0414031b62043bab6a760b4a653b25360526532b671b341a341b041504140316320612043ba60b4a5b36052b6714351b341b04150414031612043bab6a7605254b150b1b051b341b041b7314031))).map Grid.toRows)
private def box19941_20_gram307_run0 : Option (Grid 12) := box19941_20_gram307_run0Rows.map Grid.ofRows
private theorem box19941_20_gram307_run0_eq : (box19941_20_gram306_left.bind (run row19941Orientation.signs 32 0xa36263b0b630a2536052b632b62060b450b4a5b3b620632060b4b253b341b0414031b62043bab6a760b4a653b25360526532b671b341a341b041504140316320612043ba60b4a5b36052b6714351b341b04150414031612043bab6a7605254b150b1b051b341b041b7314031)) = box19941_20_gram307_run0 := by decide +kernel

private def box19941_20_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram307_run0.bind (run row19941Orientation.signs 22 0xa36263b0b630a2536052b632b62060b450b4a5b3b620632060b4b253b341b0414031b62043bab6a760b4a653))).map Grid.toRows)
private def box19941_20_gram307_run32 : Option (Grid 12) := box19941_20_gram307_run32Rows.map Grid.ofRows
private theorem box19941_20_gram307_run32_eq : (box19941_20_gram307_run0.bind (run row19941Orientation.signs 22 0xa36263b0b630a2536052b632b62060b450b4a5b3b620632060b4b253b341b0414031b62043bab6a760b4a653)) = box19941_20_gram307_run32 := by decide +kernel

private theorem box19941_20_gram307_run : box19941_20_gram306_left.bind (run row19941Orientation.signs 54 0xa36263b0b630a2536052b632b62060b450b4a5b3b620632060b4b253b341b0414031b62043bab6a760b4a653b25360526532b671b341a341b041504140316320612043ba60b4a5b36052b6714351b341b04150414031612043bab6a7605254b150b1b051b341b041b7314031) = box19941_20_gram307_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0xa36263b0b630a2536052b632b62060b450b4a5b3b620632060b4b253b341b0414031b62043bab6a760b4a653b25360526532b671b341a341b041504140316320612043ba60b4a5b36052b6714351b341b04150414031612043bab6a7605254b150b1b051b341b041b7314031 box19941_20_gram307_run0_eq (box19941_20_gram307_run32_eq)

def box19941_20_gram307 : Tree 12 := .close 54 0xa36263b0b630a2536052b632b62060b450b4a5b3b620632060b4b253b341b0414031b62043bab6a760b4a653b25360526532b671b341a341b041504140316320612043ba60b4a5b36052b6714351b341b04150414031612043bab6a7605254b150b1b051b341b041b7314031
private theorem box19941_20_gram307_checked : box19941_20_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram306_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram307_run (by decide +kernel)

private def box19941_20_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram306_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram308_run0 : Option (Grid 12) := box19941_20_gram308_run0Rows.map Grid.ofRows
private theorem box19941_20_gram308_run0_eq : (box19941_20_gram306_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram308_run0 := by decide +kernel

private theorem box19941_20_gram308_run : box19941_20_gram306_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram308_run0 :=
  box19941_20_gram308_run0_eq

def box19941_20_gram308 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram308_checked : box19941_20_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram306_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram308_run (by decide +kernel)

def box19941_20_gram306 : Tree 12 := .split 16 0xa6536532632043ba605250b4b341a341b041403143baa2b5a5b4a1b454b1b341 1 11 (132319460985340) box19941_20_gram307 box19941_20_gram308
private theorem box19941_20_gram306_checked : box19941_20_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram304_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram306_run box19941_20_gram306_left_eq box19941_20_gram306_right_eq box19941_20_gram307_checked box19941_20_gram308_checked

def box19941_20_gram304 : Tree 12 := .split 3 0x43b1b251b051 4 11 (47313374026382) box19941_20_gram305 box19941_20_gram306
private theorem box19941_20_gram304_checked : box19941_20_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram303_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram304_run box19941_20_gram304_left_eq box19941_20_gram304_right_eq box19941_20_gram305_checked box19941_20_gram306_checked

private def box19941_20_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram303_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram309_run0 : Option (Grid 12) := box19941_20_gram309_run0Rows.map Grid.ofRows
private theorem box19941_20_gram309_run0_eq : (box19941_20_gram303_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram309_run0 := by decide +kernel

private theorem box19941_20_gram309_run : box19941_20_gram303_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram309_run0 :=
  box19941_20_gram309_run0_eq

def box19941_20_gram309 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram309_checked : box19941_20_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram303_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram309_run (by decide +kernel)

def box19941_20_gram303 : Tree 12 := .split 0 0x0 1 11 (148602582457902) box19941_20_gram304 box19941_20_gram309
private theorem box19941_20_gram303_checked : box19941_20_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram302_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram303_run box19941_20_gram303_left_eq box19941_20_gram303_right_eq box19941_20_gram304_checked box19941_20_gram309_checked

private theorem box19941_20_gram310_run : box19941_20_gram302_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram302_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram302_right

private def box19941_20_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram302_right 0 0 1 11 (146887339711508) false).map Grid.toRows)
private def box19941_20_gram310_left : Option (Grid 12) := box19941_20_gram310_leftRows.map Grid.ofRows
private theorem box19941_20_gram310_left_eq : splitChild? row19941Orientation.signs box19941_20_gram302_right 0 0 1 11 (146887339711508) false = box19941_20_gram310_left := by decide +kernel

private def box19941_20_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram302_right 0 0 1 11 (146887339711508) true).map Grid.toRows)
private def box19941_20_gram310_right : Option (Grid 12) := box19941_20_gram310_rightRows.map Grid.ofRows
private theorem box19941_20_gram310_right_eq : splitChild? row19941Orientation.signs box19941_20_gram302_right 0 0 1 11 (146887339711508) true = box19941_20_gram310_right := by decide +kernel

private def box19941_20_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram310_left.bind (run row19941Orientation.signs 6 0xa2b5a5b454b143b1b051b731))).map Grid.toRows)
private def box19941_20_gram311_run0 : Option (Grid 12) := box19941_20_gram311_run0Rows.map Grid.ofRows
private theorem box19941_20_gram311_run0_eq : (box19941_20_gram310_left.bind (run row19941Orientation.signs 6 0xa2b5a5b454b143b1b051b731)) = box19941_20_gram311_run0 := by decide +kernel

private theorem box19941_20_gram311_run : box19941_20_gram310_left.bind (run row19941Orientation.signs 6 0xa2b5a5b454b143b1b051b731) = box19941_20_gram311_run0 :=
  box19941_20_gram311_run0_eq

private def box19941_20_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram311_run0 0 0 4 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram311_left : Option (Grid 12) := box19941_20_gram311_leftRows.map Grid.ofRows
private theorem box19941_20_gram311_left_eq : splitChild? row19941Orientation.signs box19941_20_gram311_run0 0 0 4 11 (93128684350646) false = box19941_20_gram311_left := by decide +kernel

private def box19941_20_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram311_run0 0 0 4 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram311_right : Option (Grid 12) := box19941_20_gram311_rightRows.map Grid.ofRows
private theorem box19941_20_gram311_right_eq : splitChild? row19941Orientation.signs box19941_20_gram311_run0 0 0 4 11 (93128684350646) true = box19941_20_gram311_right := by decide +kernel

private theorem box19941_20_gram312_run : box19941_20_gram311_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram311_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram311_left

private def box19941_20_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram311_left 0 0 1 11 (131461839612143) false).map Grid.toRows)
private def box19941_20_gram312_left : Option (Grid 12) := box19941_20_gram312_leftRows.map Grid.ofRows
private theorem box19941_20_gram312_left_eq : splitChild? row19941Orientation.signs box19941_20_gram311_left 0 0 1 11 (131461839612143) false = box19941_20_gram312_left := by decide +kernel

private def box19941_20_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram311_left 0 0 1 11 (131461839612143) true).map Grid.toRows)
private def box19941_20_gram312_right : Option (Grid 12) := box19941_20_gram312_rightRows.map Grid.ofRows
private theorem box19941_20_gram312_right_eq : splitChild? row19941Orientation.signs box19941_20_gram311_left 0 0 1 11 (131461839612143) true = box19941_20_gram312_right := by decide +kernel

private def box19941_20_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram312_left.bind (run row19941Orientation.signs 32 0xa65365329781632060526532904150414031632043ba9174a5b360529781b341a3415041403143ba75b491a4a97487b381b34351b34174ba43baa1b454b1b671b051b341b731))).map Grid.toRows)
private def box19941_20_gram313_run0 : Option (Grid 12) := box19941_20_gram313_run0Rows.map Grid.ofRows
private theorem box19941_20_gram313_run0_eq : (box19941_20_gram312_left.bind (run row19941Orientation.signs 32 0xa65365329781632060526532904150414031632043ba9174a5b360529781b341a3415041403143ba75b491a4a97487b381b34351b34174ba43baa1b454b1b671b051b341b731)) = box19941_20_gram313_run0 := by decide +kernel

private def box19941_20_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram313_run0.bind (run row19941Orientation.signs 3 0xa65365329781))).map Grid.toRows)
private def box19941_20_gram313_run32 : Option (Grid 12) := box19941_20_gram313_run32Rows.map Grid.ofRows
private theorem box19941_20_gram313_run32_eq : (box19941_20_gram313_run0.bind (run row19941Orientation.signs 3 0xa65365329781)) = box19941_20_gram313_run32 := by decide +kernel

private theorem box19941_20_gram313_run : box19941_20_gram312_left.bind (run row19941Orientation.signs 35 0xa65365329781632060526532904150414031632043ba9174a5b360529781b341a3415041403143ba75b491a4a97487b381b34351b34174ba43baa1b454b1b671b051b341b731) = box19941_20_gram313_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa65365329781632060526532904150414031632043ba9174a5b360529781b341a3415041403143ba75b491a4a97487b381b34351b34174ba43baa1b454b1b671b051b341b731 box19941_20_gram313_run0_eq (box19941_20_gram313_run32_eq)

private def box19941_20_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram313_run32 0 0 4 11 (81674856769580) false).map Grid.toRows)
private def box19941_20_gram313_left : Option (Grid 12) := box19941_20_gram313_leftRows.map Grid.ofRows
private theorem box19941_20_gram313_left_eq : splitChild? row19941Orientation.signs box19941_20_gram313_run32 0 0 4 11 (81674856769580) false = box19941_20_gram313_left := by decide +kernel

private def box19941_20_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram313_run32 0 0 4 11 (81674856769580) true).map Grid.toRows)
private def box19941_20_gram313_right : Option (Grid 12) := box19941_20_gram313_rightRows.map Grid.ofRows
private theorem box19941_20_gram313_right_eq : splitChild? row19941Orientation.signs box19941_20_gram313_run32 0 0 4 11 (81674856769580) true = box19941_20_gram313_right := by decide +kernel

private def box19941_20_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram313_left.bind (run row19941Orientation.signs 32 0xb0646052b63265325041403164b0b620632043bab6a765a775b46094b754a653b253906260526532908192714351b341b0415041403164b074ba43bab6a76375a5b475b4b75472b3b25354b1b041))).map Grid.toRows)
private def box19941_20_gram314_run0 : Option (Grid 12) := box19941_20_gram314_run0Rows.map Grid.ofRows
private theorem box19941_20_gram314_run0_eq : (box19941_20_gram313_left.bind (run row19941Orientation.signs 32 0xb0646052b63265325041403164b0b620632043bab6a765a775b46094b754a653b253906260526532908192714351b341b0415041403164b074ba43bab6a76375a5b475b4b75472b3b25354b1b041)) = box19941_20_gram314_run0 := by decide +kernel

private def box19941_20_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram314_run0.bind (run row19941Orientation.signs 7 0xb0646052b63265325041403164b0))).map Grid.toRows)
private def box19941_20_gram314_run32 : Option (Grid 12) := box19941_20_gram314_run32Rows.map Grid.ofRows
private theorem box19941_20_gram314_run32_eq : (box19941_20_gram314_run0.bind (run row19941Orientation.signs 7 0xb0646052b63265325041403164b0)) = box19941_20_gram314_run32 := by decide +kernel

private theorem box19941_20_gram314_run : box19941_20_gram313_left.bind (run row19941Orientation.signs 39 0xb0646052b63265325041403164b0b620632043bab6a765a775b46094b754a653b253906260526532908192714351b341b0415041403164b074ba43bab6a76375a5b475b4b75472b3b25354b1b041) = box19941_20_gram314_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0xb0646052b63265325041403164b0b620632043bab6a765a775b46094b754a653b253906260526532908192714351b341b0415041403164b074ba43bab6a76375a5b475b4b75472b3b25354b1b041 box19941_20_gram314_run0_eq (box19941_20_gram314_run32_eq)

def box19941_20_gram314 : Tree 12 := .close 39 0xb0646052b63265325041403164b0b620632043bab6a765a775b46094b754a653b253906260526532908192714351b341b0415041403164b074ba43bab6a76375a5b475b4b75472b3b25354b1b041
private theorem box19941_20_gram314_checked : box19941_20_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram313_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram314_run (by decide +kernel)

private def box19941_20_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram313_right.bind (run row19941Orientation.signs 21 0x312032baa27672b3a653b253a2537253215353626532b341a34143ba65a76375a5b475b4a1b454b1b341))).map Grid.toRows)
private def box19941_20_gram315_run0 : Option (Grid 12) := box19941_20_gram315_run0Rows.map Grid.ofRows
private theorem box19941_20_gram315_run0_eq : (box19941_20_gram313_right.bind (run row19941Orientation.signs 21 0x312032baa27672b3a653b253a2537253215353626532b341a34143ba65a76375a5b475b4a1b454b1b341)) = box19941_20_gram315_run0 := by decide +kernel

private theorem box19941_20_gram315_run : box19941_20_gram313_right.bind (run row19941Orientation.signs 21 0x312032baa27672b3a653b253a2537253215353626532b341a34143ba65a76375a5b475b4a1b454b1b341) = box19941_20_gram315_run0 :=
  box19941_20_gram315_run0_eq

def box19941_20_gram315 : Tree 12 := .close 21 0x312032baa27672b3a653b253a2537253215353626532b341a34143ba65a76375a5b475b4a1b454b1b341
private theorem box19941_20_gram315_checked : box19941_20_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram313_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram315_run (by decide +kernel)

def box19941_20_gram313 : Tree 12 := .split 35 0xa65365329781632060526532904150414031632043ba9174a5b360529781b341a3415041403143ba75b491a4a97487b381b34351b34174ba43baa1b454b1b671b051b341b731 4 11 (81674856769580) box19941_20_gram314 box19941_20_gram315
private theorem box19941_20_gram313_checked : box19941_20_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram312_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram313_run box19941_20_gram313_left_eq box19941_20_gram313_right_eq box19941_20_gram314_checked box19941_20_gram315_checked

private def box19941_20_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram312_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram316_run0 : Option (Grid 12) := box19941_20_gram316_run0Rows.map Grid.ofRows
private theorem box19941_20_gram316_run0_eq : (box19941_20_gram312_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram316_run0 := by decide +kernel

private theorem box19941_20_gram316_run : box19941_20_gram312_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram316_run0 :=
  box19941_20_gram316_run0_eq

def box19941_20_gram316 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram316_checked : box19941_20_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram312_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram316_run (by decide +kernel)

def box19941_20_gram312 : Tree 12 := .split 0 0x0 1 11 (131461839612143) box19941_20_gram313 box19941_20_gram316
private theorem box19941_20_gram312_checked : box19941_20_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram311_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram312_run box19941_20_gram312_left_eq box19941_20_gram312_right_eq box19941_20_gram313_checked box19941_20_gram316_checked

private def box19941_20_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram311_right.bind (run row19941Orientation.signs 16 0x9041917481b3b2539781b34170b491a4a97487b3435174ba43baa1b481b3b341))).map Grid.toRows)
private def box19941_20_gram317_run0 : Option (Grid 12) := box19941_20_gram317_run0Rows.map Grid.ofRows
private theorem box19941_20_gram317_run0_eq : (box19941_20_gram311_right.bind (run row19941Orientation.signs 16 0x9041917481b3b2539781b34170b491a4a97487b3435174ba43baa1b481b3b341)) = box19941_20_gram317_run0 := by decide +kernel

private theorem box19941_20_gram317_run : box19941_20_gram311_right.bind (run row19941Orientation.signs 16 0x9041917481b3b2539781b34170b491a4a97487b3435174ba43baa1b481b3b341) = box19941_20_gram317_run0 :=
  box19941_20_gram317_run0_eq

private def box19941_20_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram317_run0 0 0 1 11 (131461839612143) false).map Grid.toRows)
private def box19941_20_gram317_left : Option (Grid 12) := box19941_20_gram317_leftRows.map Grid.ofRows
private theorem box19941_20_gram317_left_eq : splitChild? row19941Orientation.signs box19941_20_gram317_run0 0 0 1 11 (131461839612143) false = box19941_20_gram317_left := by decide +kernel

private def box19941_20_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram317_run0 0 0 1 11 (131461839612143) true).map Grid.toRows)
private def box19941_20_gram317_right : Option (Grid 12) := box19941_20_gram317_rightRows.map Grid.ofRows
private theorem box19941_20_gram317_right_eq : splitChild? row19941Orientation.signs box19941_20_gram317_run0 0 0 1 11 (131461839612143) true = box19941_20_gram317_right := by decide +kernel

private def box19941_20_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram317_left.bind (run row19941Orientation.signs 32 0x6152653265b163b0b630213061203210b6a7219661b4609491749074b6535362906261526052b632653264b192b150b1b69163919781b7414031612074ba43ba60b993b8b6a765a764a775b4b974a6749174907487b381b3b0736153906264b192b19781b671b741b341403174ba63b8b6a764a7b974a674917487b36153a5b197819081b6714351b74174ba63b8a1b487b354b1b671b051b741))).map Grid.toRows)
private def box19941_20_gram318_run0 : Option (Grid 12) := box19941_20_gram318_run0Rows.map Grid.ofRows
private theorem box19941_20_gram318_run0_eq : (box19941_20_gram317_left.bind (run row19941Orientation.signs 32 0x6152653265b163b0b630213061203210b6a7219661b4609491749074b6535362906261526052b632653264b192b150b1b69163919781b7414031612074ba43ba60b993b8b6a765a764a775b4b974a6749174907487b381b3b0736153906264b192b19781b671b741b341403174ba63b8b6a764a7b974a674917487b36153a5b197819081b6714351b74174ba63b8a1b487b354b1b671b051b741)) = box19941_20_gram318_run0 := by decide +kernel

private def box19941_20_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram318_run0.bind (run row19941Orientation.signs 32 0x6152653265b163b0b630213061203210b6a7219661b4609491749074b6535362906261526052b632653264b192b150b1b69163919781b7414031612074ba43ba60b993b8b6a765a764a775b4b974a6749174907487b381b3b073))).map Grid.toRows)
private def box19941_20_gram318_run32 : Option (Grid 12) := box19941_20_gram318_run32Rows.map Grid.ofRows
private theorem box19941_20_gram318_run32_eq : (box19941_20_gram318_run0.bind (run row19941Orientation.signs 32 0x6152653265b163b0b630213061203210b6a7219661b4609491749074b6535362906261526052b632653264b192b150b1b69163919781b7414031612074ba43ba60b993b8b6a765a764a775b4b974a6749174907487b381b3b073)) = box19941_20_gram318_run32 := by decide +kernel

private def box19941_20_gram318_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram318_run32.bind (run row19941Orientation.signs 13 0x6152653265b163b0b630213061203210b6a7219661b460949174))).map Grid.toRows)
private def box19941_20_gram318_run64 : Option (Grid 12) := box19941_20_gram318_run64Rows.map Grid.ofRows
private theorem box19941_20_gram318_run64_eq : (box19941_20_gram318_run32.bind (run row19941Orientation.signs 13 0x6152653265b163b0b630213061203210b6a7219661b460949174)) = box19941_20_gram318_run64 := by decide +kernel

private theorem box19941_20_gram318_run : box19941_20_gram317_left.bind (run row19941Orientation.signs 77 0x6152653265b163b0b630213061203210b6a7219661b4609491749074b6535362906261526052b632653264b192b150b1b69163919781b7414031612074ba43ba60b993b8b6a765a764a775b4b974a6749174907487b381b3b0736153906264b192b19781b671b741b341403174ba63b8b6a764a7b974a674917487b36153a5b197819081b6714351b74174ba63b8a1b487b354b1b671b051b741) = box19941_20_gram318_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0x6152653265b163b0b630213061203210b6a7219661b4609491749074b6535362906261526052b632653264b192b150b1b69163919781b7414031612074ba43ba60b993b8b6a765a764a775b4b974a6749174907487b381b3b0736153906264b192b19781b671b741b341403174ba63b8b6a764a7b974a674917487b36153a5b197819081b6714351b74174ba63b8a1b487b354b1b671b051b741 box19941_20_gram318_run0_eq (run_from_eq row19941Orientation.signs 32 13 0x6152653265b163b0b630213061203210b6a7219661b4609491749074b6535362906261526052b632653264b192b150b1b69163919781b7414031612074ba43ba60b993b8b6a765a764a775b4b974a6749174907487b381b3b073 box19941_20_gram318_run32_eq (box19941_20_gram318_run64_eq))

def box19941_20_gram318 : Tree 12 := .close 77 0x6152653265b163b0b630213061203210b6a7219661b4609491749074b6535362906261526052b632653264b192b150b1b69163919781b7414031612074ba43ba60b993b8b6a765a764a775b4b974a6749174907487b381b3b0736153906264b192b19781b671b741b341403174ba63b8b6a764a7b974a674917487b36153a5b197819081b6714351b74174ba63b8a1b487b354b1b671b051b741
private theorem box19941_20_gram318_checked : box19941_20_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram317_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram318_run (by decide +kernel)

private def box19941_20_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram317_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram319_run0 : Option (Grid 12) := box19941_20_gram319_run0Rows.map Grid.ofRows
private theorem box19941_20_gram319_run0_eq : (box19941_20_gram317_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram319_run0 := by decide +kernel

private theorem box19941_20_gram319_run : box19941_20_gram317_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram319_run0 :=
  box19941_20_gram319_run0_eq

def box19941_20_gram319 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram319_checked : box19941_20_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram317_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram319_run (by decide +kernel)

def box19941_20_gram317 : Tree 12 := .split 16 0x9041917481b3b2539781b34170b491a4a97487b3435174ba43baa1b481b3b341 1 11 (131461839612143) box19941_20_gram318 box19941_20_gram319
private theorem box19941_20_gram317_checked : box19941_20_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram311_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram317_run box19941_20_gram317_left_eq box19941_20_gram317_right_eq box19941_20_gram318_checked box19941_20_gram319_checked

def box19941_20_gram311 : Tree 12 := .split 6 0xa2b5a5b454b143b1b051b731 4 11 (93128684350646) box19941_20_gram312 box19941_20_gram317
private theorem box19941_20_gram311_checked : box19941_20_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram310_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram311_run box19941_20_gram311_left_eq box19941_20_gram311_right_eq box19941_20_gram312_checked box19941_20_gram317_checked

private def box19941_20_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram310_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram320_run0 : Option (Grid 12) := box19941_20_gram320_run0Rows.map Grid.ofRows
private theorem box19941_20_gram320_run0_eq : (box19941_20_gram310_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram320_run0 := by decide +kernel

private theorem box19941_20_gram320_run : box19941_20_gram310_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram320_run0 :=
  box19941_20_gram320_run0_eq

def box19941_20_gram320 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram320_checked : box19941_20_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram310_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram320_run (by decide +kernel)

def box19941_20_gram310 : Tree 12 := .split 0 0x0 1 11 (146887339711508) box19941_20_gram311 box19941_20_gram320
private theorem box19941_20_gram310_checked : box19941_20_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram302_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram310_run box19941_20_gram310_left_eq box19941_20_gram310_right_eq box19941_20_gram311_checked box19941_20_gram320_checked

def box19941_20_gram302 : Tree 12 := .split 0 0x0 4 11 (70221029188514) box19941_20_gram303 box19941_20_gram310
private theorem box19941_20_gram302_checked : box19941_20_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram301_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram302_run box19941_20_gram302_left_eq box19941_20_gram302_right_eq box19941_20_gram303_checked box19941_20_gram310_checked

private def box19941_20_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram301_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_20_gram321_run0 : Option (Grid 12) := box19941_20_gram321_run0Rows.map Grid.ofRows
private theorem box19941_20_gram321_run0_eq : (box19941_20_gram301_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_20_gram321_run0 := by decide +kernel

private theorem box19941_20_gram321_run : box19941_20_gram301_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_20_gram321_run0 :=
  box19941_20_gram321_run0_eq

private def box19941_20_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram321_run0 0 0 1 11 (161851649837042) false).map Grid.toRows)
private def box19941_20_gram321_left : Option (Grid 12) := box19941_20_gram321_leftRows.map Grid.ofRows
private theorem box19941_20_gram321_left_eq : splitChild? row19941Orientation.signs box19941_20_gram321_run0 0 0 1 11 (161851649837042) false = box19941_20_gram321_left := by decide +kernel

private def box19941_20_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram321_run0 0 0 1 11 (161851649837042) true).map Grid.toRows)
private def box19941_20_gram321_right : Option (Grid 12) := box19941_20_gram321_rightRows.map Grid.ofRows
private theorem box19941_20_gram321_right_eq : splitChild? row19941Orientation.signs box19941_20_gram321_run0 0 0 1 11 (161851649837042) true = box19941_20_gram321_right := by decide +kernel

private def box19941_20_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram321_left.bind (run row19941Orientation.signs 3 0x708181b0b051))).map Grid.toRows)
private def box19941_20_gram322_run0 : Option (Grid 12) := box19941_20_gram322_run0Rows.map Grid.ofRows
private theorem box19941_20_gram322_run0_eq : (box19941_20_gram321_left.bind (run row19941Orientation.signs 3 0x708181b0b051)) = box19941_20_gram322_run0 := by decide +kernel

private theorem box19941_20_gram322_run : box19941_20_gram321_left.bind (run row19941Orientation.signs 3 0x708181b0b051) = box19941_20_gram322_run0 :=
  box19941_20_gram322_run0_eq

private def box19941_20_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram322_run0 0 0 4 11 (70221029188514) false).map Grid.toRows)
private def box19941_20_gram322_left : Option (Grid 12) := box19941_20_gram322_leftRows.map Grid.ofRows
private theorem box19941_20_gram322_left_eq : splitChild? row19941Orientation.signs box19941_20_gram322_run0 0 0 4 11 (70221029188514) false = box19941_20_gram322_left := by decide +kernel

private def box19941_20_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram322_run0 0 0 4 11 (70221029188514) true).map Grid.toRows)
private def box19941_20_gram322_right : Option (Grid 12) := box19941_20_gram322_rightRows.map Grid.ofRows
private theorem box19941_20_gram322_right_eq : splitChild? row19941Orientation.signs box19941_20_gram322_run0 0 0 4 11 (70221029188514) true = box19941_20_gram322_right := by decide +kernel

private def box19941_20_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram322_left.bind (run row19941Orientation.signs 32 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a3515041632075ba54baa5b36052a53250b4b754b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_20_gram323_run0 : Option (Grid 12) := box19941_20_gram323_run0Rows.map Grid.ofRows
private theorem box19941_20_gram323_run0_eq : (box19941_20_gram322_left.bind (run row19941Orientation.signs 32 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a3515041632075ba54baa5b36052a53250b4b754b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1)) = box19941_20_gram323_run0 := by decide +kernel

private def box19941_20_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram323_run0.bind (run row19941Orientation.signs 4 0x5362635253416320))).map Grid.toRows)
private def box19941_20_gram323_run32 : Option (Grid 12) := box19941_20_gram323_run32Rows.map Grid.ofRows
private theorem box19941_20_gram323_run32_eq : (box19941_20_gram323_run0.bind (run row19941Orientation.signs 4 0x5362635253416320)) = box19941_20_gram323_run32 := by decide +kernel

private theorem box19941_20_gram323_run : box19941_20_gram322_left.bind (run row19941Orientation.signs 36 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a3515041632075ba54baa5b36052a53250b4b754b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1) = box19941_20_gram323_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a3515041632075ba54baa5b36052a53250b4b754b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1 box19941_20_gram323_run0_eq (box19941_20_gram323_run32_eq)

def box19941_20_gram323 : Tree 12 := .close 36 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a3515041632075ba54baa5b36052a53250b4b754b35454b3a2b3a243a341b041a53174314231403143ba43b5a1b454b1
private theorem box19941_20_gram323_checked : box19941_20_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram322_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram323_run (by decide +kernel)

private def box19941_20_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram322_right.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1))).map Grid.toRows)
private def box19941_20_gram324_run0 : Option (Grid 12) := box19941_20_gram324_run0Rows.map Grid.ofRows
private theorem box19941_20_gram324_run0_eq : (box19941_20_gram322_right.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1)) = box19941_20_gram324_run0 := by decide +kernel

private theorem box19941_20_gram324_run : box19941_20_gram322_right.bind (run row19941Orientation.signs 4 0x4351a2b5a5b454b1) = box19941_20_gram324_run0 :=
  box19941_20_gram324_run0_eq

private def box19941_20_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram324_run0 0 0 3 11 (-52433074235834) false).map Grid.toRows)
private def box19941_20_gram324_left : Option (Grid 12) := box19941_20_gram324_leftRows.map Grid.ofRows
private theorem box19941_20_gram324_left_eq : splitChild? row19941Orientation.signs box19941_20_gram324_run0 0 0 3 11 (-52433074235834) false = box19941_20_gram324_left := by decide +kernel

private def box19941_20_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram324_run0 0 0 3 11 (-52433074235834) true).map Grid.toRows)
private def box19941_20_gram324_right : Option (Grid 12) := box19941_20_gram324_rightRows.map Grid.ofRows
private theorem box19941_20_gram324_right_eq : splitChild? row19941Orientation.signs box19941_20_gram324_run0 0 0 3 11 (-52433074235834) true = box19941_20_gram324_right := by decide +kernel

private def box19941_20_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram324_left.bind (run row19941Orientation.signs 2 0x743043ba))).map Grid.toRows)
private def box19941_20_gram325_run0 : Option (Grid 12) := box19941_20_gram325_run0Rows.map Grid.ofRows
private theorem box19941_20_gram325_run0_eq : (box19941_20_gram324_left.bind (run row19941Orientation.signs 2 0x743043ba)) = box19941_20_gram325_run0 := by decide +kernel

private theorem box19941_20_gram325_run : box19941_20_gram324_left.bind (run row19941Orientation.signs 2 0x743043ba) = box19941_20_gram325_run0 :=
  box19941_20_gram325_run0_eq

private def box19941_20_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram325_run0 0 0 1 11 (138943994674910) false).map Grid.toRows)
private def box19941_20_gram325_left : Option (Grid 12) := box19941_20_gram325_leftRows.map Grid.ofRows
private theorem box19941_20_gram325_left_eq : splitChild? row19941Orientation.signs box19941_20_gram325_run0 0 0 1 11 (138943994674910) false = box19941_20_gram325_left := by decide +kernel

private def box19941_20_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram325_run0 0 0 1 11 (138943994674910) true).map Grid.toRows)
private def box19941_20_gram325_right : Option (Grid 12) := box19941_20_gram325_rightRows.map Grid.ofRows
private theorem box19941_20_gram325_right_eq : splitChild? row19941Orientation.signs box19941_20_gram325_run0 0 0 1 11 (138943994674910) true = box19941_20_gram325_right := by decide +kernel

private def box19941_20_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram325_left.bind (run row19941Orientation.signs 32 0x74ba75b470b4b73074ba70b4b73070b474bab73070b4a5b3321074bab7302130321021b5b754a354a5b3b253603240312130321021b574a5a354a5b3b25370814351754181b03210a5b4a35487b354b1b051b731))).map Grid.toRows)
private def box19941_20_gram326_run0 : Option (Grid 12) := box19941_20_gram326_run0Rows.map Grid.ofRows
private theorem box19941_20_gram326_run0_eq : (box19941_20_gram325_left.bind (run row19941Orientation.signs 32 0x74ba75b470b4b73074ba70b4b73070b474bab73070b4a5b3321074bab7302130321021b5b754a354a5b3b253603240312130321021b574a5a354a5b3b25370814351754181b03210a5b4a35487b354b1b051b731)) = box19941_20_gram326_run0 := by decide +kernel

private def box19941_20_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram326_run0.bind (run row19941Orientation.signs 10 0x74ba75b470b4b73074ba70b4b73070b474bab730))).map Grid.toRows)
private def box19941_20_gram326_run32 : Option (Grid 12) := box19941_20_gram326_run32Rows.map Grid.ofRows
private theorem box19941_20_gram326_run32_eq : (box19941_20_gram326_run0.bind (run row19941Orientation.signs 10 0x74ba75b470b4b73074ba70b4b73070b474bab730)) = box19941_20_gram326_run32 := by decide +kernel

private theorem box19941_20_gram326_run : box19941_20_gram325_left.bind (run row19941Orientation.signs 42 0x74ba75b470b4b73074ba70b4b73070b474bab73070b4a5b3321074bab7302130321021b5b754a354a5b3b253603240312130321021b574a5a354a5b3b25370814351754181b03210a5b4a35487b354b1b051b731) = box19941_20_gram326_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x74ba75b470b4b73074ba70b4b73070b474bab73070b4a5b3321074bab7302130321021b5b754a354a5b3b253603240312130321021b574a5a354a5b3b25370814351754181b03210a5b4a35487b354b1b051b731 box19941_20_gram326_run0_eq (box19941_20_gram326_run32_eq)

private def box19941_20_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram326_run32 0 0 4 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram326_left : Option (Grid 12) := box19941_20_gram326_leftRows.map Grid.ofRows
private theorem box19941_20_gram326_left_eq : splitChild? row19941Orientation.signs box19941_20_gram326_run32 0 0 4 11 (93128684350646) false = box19941_20_gram326_left := by decide +kernel

private def box19941_20_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram326_run32 0 0 4 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram326_right : Option (Grid 12) := box19941_20_gram326_rightRows.map Grid.ofRows
private theorem box19941_20_gram326_right_eq : splitChild? row19941Orientation.signs box19941_20_gram326_run32 0 0 4 11 (93128684350646) true = box19941_20_gram326_right := by decide +kernel

private def box19941_20_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram326_left.bind (run row19941Orientation.signs 32 0x653161306320321065a775b4a5b354b3a653215353626052a351b730632074ba65a775b470b4b754a5b3a653605265326571a351b041504140316320612074ba75b4b754a5b36052a35143515041403143b074ba43ba75b4a1b4b75454b1))).map Grid.toRows)
private def box19941_20_gram327_run0 : Option (Grid 12) := box19941_20_gram327_run0Rows.map Grid.ofRows
private theorem box19941_20_gram327_run0_eq : (box19941_20_gram326_left.bind (run row19941Orientation.signs 32 0x653161306320321065a775b4a5b354b3a653215353626052a351b730632074ba65a775b470b4b754a5b3a653605265326571a351b041504140316320612074ba75b4b754a5b36052a35143515041403143b074ba43ba75b4a1b4b75454b1)) = box19941_20_gram327_run0 := by decide +kernel

private def box19941_20_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram327_run0.bind (run row19941Orientation.signs 15 0x653161306320321065a775b4a5b354b3a653215353626052a351b7306320))).map Grid.toRows)
private def box19941_20_gram327_run32 : Option (Grid 12) := box19941_20_gram327_run32Rows.map Grid.ofRows
private theorem box19941_20_gram327_run32_eq : (box19941_20_gram327_run0.bind (run row19941Orientation.signs 15 0x653161306320321065a775b4a5b354b3a653215353626052a351b7306320)) = box19941_20_gram327_run32 := by decide +kernel

private theorem box19941_20_gram327_run : box19941_20_gram326_left.bind (run row19941Orientation.signs 47 0x653161306320321065a775b4a5b354b3a653215353626052a351b730632074ba65a775b470b4b754a5b3a653605265326571a351b041504140316320612074ba75b4b754a5b36052a35143515041403143b074ba43ba75b4a1b4b75454b1) = box19941_20_gram327_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x653161306320321065a775b4a5b354b3a653215353626052a351b730632074ba65a775b470b4b754a5b3a653605265326571a351b041504140316320612074ba75b4b754a5b36052a35143515041403143b074ba43ba75b4a1b4b75454b1 box19941_20_gram327_run0_eq (box19941_20_gram327_run32_eq)

def box19941_20_gram327 : Tree 12 := .close 47 0x653161306320321065a775b4a5b354b3a653215353626052a351b730632074ba65a775b470b4b754a5b3a653605265326571a351b041504140316320612074ba75b4b754a5b36052a35143515041403143b074ba43ba75b4a1b4b75454b1
private theorem box19941_20_gram327_checked : box19941_20_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram326_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram327_run (by decide +kernel)

private def box19941_20_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram326_right.bind (run row19941Orientation.signs 32 0x32baa276a37575b47294a5b3a2b3a65365326391974074ba93b87296a37575b47094b97491749074a5b392b3978390b290626152653263919371b74174ba93b8a37575b4b974917487b392b3978390819371b741904174ba93b8b974917487b39781b741403174ba91a4a97487b3b74174ba43baa1b454b142b1b730))).map Grid.toRows)
private def box19941_20_gram328_run0 : Option (Grid 12) := box19941_20_gram328_run0Rows.map Grid.ofRows
private theorem box19941_20_gram328_run0_eq : (box19941_20_gram326_right.bind (run row19941Orientation.signs 32 0x32baa276a37575b47294a5b3a2b3a65365326391974074ba93b87296a37575b47094b97491749074a5b392b3978390b290626152653263919371b74174ba93b8a37575b4b974917487b392b3978390819371b741904174ba93b8b974917487b39781b741403174ba91a4a97487b3b74174ba43baa1b454b142b1b730)) = box19941_20_gram328_run0 := by decide +kernel

private def box19941_20_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram328_run0.bind (run row19941Orientation.signs 30 0x32baa276a37575b47294a5b3a2b3a65365326391974074ba93b87296a37575b47094b97491749074a5b392b3978390b290626152653263919371b741))).map Grid.toRows)
private def box19941_20_gram328_run32 : Option (Grid 12) := box19941_20_gram328_run32Rows.map Grid.ofRows
private theorem box19941_20_gram328_run32_eq : (box19941_20_gram328_run0.bind (run row19941Orientation.signs 30 0x32baa276a37575b47294a5b3a2b3a65365326391974074ba93b87296a37575b47094b97491749074a5b392b3978390b290626152653263919371b741)) = box19941_20_gram328_run32 := by decide +kernel

private theorem box19941_20_gram328_run : box19941_20_gram326_right.bind (run row19941Orientation.signs 62 0x32baa276a37575b47294a5b3a2b3a65365326391974074ba93b87296a37575b47094b97491749074a5b392b3978390b290626152653263919371b74174ba93b8a37575b4b974917487b392b3978390819371b741904174ba93b8b974917487b39781b741403174ba91a4a97487b3b74174ba43baa1b454b142b1b730) = box19941_20_gram328_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x32baa276a37575b47294a5b3a2b3a65365326391974074ba93b87296a37575b47094b97491749074a5b392b3978390b290626152653263919371b74174ba93b8a37575b4b974917487b392b3978390819371b741904174ba93b8b974917487b39781b741403174ba91a4a97487b3b74174ba43baa1b454b142b1b730 box19941_20_gram328_run0_eq (box19941_20_gram328_run32_eq)

def box19941_20_gram328 : Tree 12 := .close 62 0x32baa276a37575b47294a5b3a2b3a65365326391974074ba93b87296a37575b47094b97491749074a5b392b3978390b290626152653263919371b74174ba93b8a37575b4b974917487b392b3978390819371b741904174ba93b8b974917487b39781b741403174ba91a4a97487b3b74174ba43baa1b454b142b1b730
private theorem box19941_20_gram328_checked : box19941_20_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram326_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram328_run (by decide +kernel)

def box19941_20_gram326 : Tree 12 := .split 42 0x74ba75b470b4b73074ba70b4b73070b474bab73070b4a5b3321074bab7302130321021b5b754a354a5b3b253603240312130321021b574a5a354a5b3b25370814351754181b03210a5b4a35487b354b1b051b731 4 11 (93128684350646) box19941_20_gram327 box19941_20_gram328
private theorem box19941_20_gram326_checked : box19941_20_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram325_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram326_run box19941_20_gram326_left_eq box19941_20_gram326_right_eq box19941_20_gram327_checked box19941_20_gram328_checked

private def box19941_20_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram325_right.bind (run row19941Orientation.signs 5 0xa354435154b1b051b731))).map Grid.toRows)
private def box19941_20_gram329_run0 : Option (Grid 12) := box19941_20_gram329_run0Rows.map Grid.ofRows
private theorem box19941_20_gram329_run0_eq : (box19941_20_gram325_right.bind (run row19941Orientation.signs 5 0xa354435154b1b051b731)) = box19941_20_gram329_run0 := by decide +kernel

private theorem box19941_20_gram329_run : box19941_20_gram325_right.bind (run row19941Orientation.signs 5 0xa354435154b1b051b731) = box19941_20_gram329_run0 :=
  box19941_20_gram329_run0_eq

private def box19941_20_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram329_run0 0 0 4 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram329_left : Option (Grid 12) := box19941_20_gram329_leftRows.map Grid.ofRows
private theorem box19941_20_gram329_left_eq : splitChild? row19941Orientation.signs box19941_20_gram329_run0 0 0 4 11 (93128684350646) false = box19941_20_gram329_left := by decide +kernel

private def box19941_20_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram329_run0 0 0 4 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram329_right : Option (Grid 12) := box19941_20_gram329_rightRows.map Grid.ofRows
private theorem box19941_20_gram329_right_eq : splitChild? row19941Orientation.signs box19941_20_gram329_run0 0 0 4 11 (93128684350646) true = box19941_20_gram329_right := by decide +kernel

private def box19941_20_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram329_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b253605265326381a351b341652043ba74a575b450b4a5b381b3b341a341b041403174ba43baa5b4a1b4))).map Grid.toRows)
private def box19941_20_gram330_run0 : Option (Grid 12) := box19941_20_gram330_run0Rows.map Grid.ofRows
private theorem box19941_20_gram330_run0_eq : (box19941_20_gram329_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b253605265326381a351b341652043ba74a575b450b4a5b381b3b341a341b041403174ba43baa5b4a1b4)) = box19941_20_gram330_run0 := by decide +kernel

private theorem box19941_20_gram330_run : box19941_20_gram329_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b253605265326381a351b341652043ba74a575b450b4a5b381b3b341a341b041403174ba43baa5b4a1b4) = box19941_20_gram330_run0 :=
  box19941_20_gram330_run0_eq

def box19941_20_gram330 : Tree 12 := .close 32 0x653263b0b630b6206320b6a765a775b4b754b7a3a653b253605265326381a351b341652043ba74a575b450b4a5b381b3b341a341b041403174ba43baa5b4a1b4
private theorem box19941_20_gram330_checked : box19941_20_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram329_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram330_run (by decide +kernel)

private def box19941_20_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram329_right.bind (run row19941Orientation.signs 16 0x5362635265a775b4a5b3a65365326381a351b34174ba43baa1b4a5b381b3b341))).map Grid.toRows)
private def box19941_20_gram331_run0 : Option (Grid 12) := box19941_20_gram331_run0Rows.map Grid.ofRows
private theorem box19941_20_gram331_run0_eq : (box19941_20_gram329_right.bind (run row19941Orientation.signs 16 0x5362635265a775b4a5b3a65365326381a351b34174ba43baa1b4a5b381b3b341)) = box19941_20_gram331_run0 := by decide +kernel

private theorem box19941_20_gram331_run : box19941_20_gram329_right.bind (run row19941Orientation.signs 16 0x5362635265a775b4a5b3a65365326381a351b34174ba43baa1b4a5b381b3b341) = box19941_20_gram331_run0 :=
  box19941_20_gram331_run0_eq

def box19941_20_gram331 : Tree 12 := .close 16 0x5362635265a775b4a5b3a65365326381a351b34174ba43baa1b4a5b381b3b341
private theorem box19941_20_gram331_checked : box19941_20_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram329_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram331_run (by decide +kernel)

def box19941_20_gram329 : Tree 12 := .split 5 0xa354435154b1b051b731 4 11 (93128684350646) box19941_20_gram330 box19941_20_gram331
private theorem box19941_20_gram329_checked : box19941_20_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram325_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram329_run box19941_20_gram329_left_eq box19941_20_gram329_right_eq box19941_20_gram330_checked box19941_20_gram331_checked

def box19941_20_gram325 : Tree 12 := .split 2 0x743043ba 1 11 (138943994674910) box19941_20_gram326 box19941_20_gram329
private theorem box19941_20_gram325_checked : box19941_20_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram324_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram325_run box19941_20_gram325_left_eq box19941_20_gram325_right_eq box19941_20_gram326_checked box19941_20_gram329_checked

private def box19941_20_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram324_right.bind (run row19941Orientation.signs 8 0x632063b260b2b671b730b683b083b253))).map Grid.toRows)
private def box19941_20_gram332_run0 : Option (Grid 12) := box19941_20_gram332_run0Rows.map Grid.ofRows
private theorem box19941_20_gram332_run0_eq : (box19941_20_gram324_right.bind (run row19941Orientation.signs 8 0x632063b260b2b671b730b683b083b253)) = box19941_20_gram332_run0 := by decide +kernel

private theorem box19941_20_gram332_run : box19941_20_gram324_right.bind (run row19941Orientation.signs 8 0x632063b260b2b671b730b683b083b253) = box19941_20_gram332_run0 :=
  box19941_20_gram332_run0_eq

def box19941_20_gram332 : Tree 12 := .close 8 0x632063b260b2b671b730b683b083b253
private theorem box19941_20_gram332_checked : box19941_20_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram324_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram332_run (by decide +kernel)

def box19941_20_gram324 : Tree 12 := .split 4 0x4351a2b5a5b454b1 3 11 (-52433074235834) box19941_20_gram325 box19941_20_gram332
private theorem box19941_20_gram324_checked : box19941_20_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram322_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram324_run box19941_20_gram324_left_eq box19941_20_gram324_right_eq box19941_20_gram325_checked box19941_20_gram332_checked

def box19941_20_gram322 : Tree 12 := .split 3 0x708181b0b051 4 11 (70221029188514) box19941_20_gram323 box19941_20_gram324
private theorem box19941_20_gram322_checked : box19941_20_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram321_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram322_run box19941_20_gram322_left_eq box19941_20_gram322_right_eq box19941_20_gram323_checked box19941_20_gram324_checked

private def box19941_20_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram321_right.bind (run row19941Orientation.signs 30 0xb031b386b6326381b652615265326381615265326381615265326381615265326381615265326381615265326381618361526532638181b3b253b351))).map Grid.toRows)
private def box19941_20_gram333_run0 : Option (Grid 12) := box19941_20_gram333_run0Rows.map Grid.ofRows
private theorem box19941_20_gram333_run0_eq : (box19941_20_gram321_right.bind (run row19941Orientation.signs 30 0xb031b386b6326381b652615265326381615265326381615265326381615265326381615265326381615265326381618361526532638181b3b253b351)) = box19941_20_gram333_run0 := by decide +kernel

private theorem box19941_20_gram333_run : box19941_20_gram321_right.bind (run row19941Orientation.signs 30 0xb031b386b6326381b652615265326381615265326381615265326381615265326381615265326381615265326381618361526532638181b3b253b351) = box19941_20_gram333_run0 :=
  box19941_20_gram333_run0_eq

def box19941_20_gram333 : Tree 12 := .close 30 0xb031b386b6326381b652615265326381615265326381615265326381615265326381615265326381615265326381618361526532638181b3b253b351
private theorem box19941_20_gram333_checked : box19941_20_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram321_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram333_run (by decide +kernel)

def box19941_20_gram321 : Tree 12 := .split 2 0xb083b253 1 11 (161851649837042) box19941_20_gram322 box19941_20_gram333
private theorem box19941_20_gram321_checked : box19941_20_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram301_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram321_run box19941_20_gram321_left_eq box19941_20_gram321_right_eq box19941_20_gram322_checked box19941_20_gram333_checked

def box19941_20_gram301 : Tree 12 := .split 0 0x0 3 11 (-80460429607417) box19941_20_gram302 box19941_20_gram321
theorem box19941_20_gram301_checked : box19941_20_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram300_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram301_run box19941_20_gram301_left_eq box19941_20_gram301_right_eq box19941_20_gram302_checked box19941_20_gram321_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
