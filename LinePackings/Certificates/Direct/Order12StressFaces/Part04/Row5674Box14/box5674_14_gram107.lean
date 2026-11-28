module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

/-! # Gram checks for row 5674 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram49_right.bind (run row5674Orientation.signs 8 0x93626032532032102130321021303210506260322130321021303296))).map Grid.toRows)
private def box5674_14_gram107_run0 : Option (Grid 12) := box5674_14_gram107_run0Rows.map Grid.ofRows
private theorem box5674_14_gram107_run0_eq : (box5674_14_gram49_right.bind (run row5674Orientation.signs 8 0x93626032532032102130321021303210506260322130321021303296)) = box5674_14_gram107_run0 := by decide +kernel

private def box5674_14_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram107_run0.bind (run row5674Orientation.signs 6 0x936260325320321021303210))).map Grid.toRows)
private def box5674_14_gram107_run8 : Option (Grid 12) := box5674_14_gram107_run8Rows.map Grid.ofRows
private theorem box5674_14_gram107_run8_eq : (box5674_14_gram107_run0.bind (run row5674Orientation.signs 6 0x936260325320321021303210)) = box5674_14_gram107_run8 := by decide +kernel

private theorem box5674_14_gram107_run : box5674_14_gram49_right.bind (run row5674Orientation.signs 14 0x93626032532032102130321021303210506260322130321021303296) = box5674_14_gram107_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x93626032532032102130321021303210506260322130321021303296 box5674_14_gram107_run0_eq (box5674_14_gram107_run8_eq)

private def box5674_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram107_run8 0 0 7 9 (-73916127129659) false).map Grid.toRows)
private def box5674_14_gram107_left : Option (Grid 12) := box5674_14_gram107_leftRows.map Grid.ofRows
private theorem box5674_14_gram107_left_eq : splitChild? row5674Orientation.signs box5674_14_gram107_run8 0 0 7 9 (-73916127129659) false = box5674_14_gram107_left := by decide +kernel

private def box5674_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram107_run8 0 0 7 9 (-73916127129659) true).map Grid.toRows)
private def box5674_14_gram107_right : Option (Grid 12) := box5674_14_gram107_rightRows.map Grid.ofRows
private theorem box5674_14_gram107_right_eq : splitChild? row5674Orientation.signs box5674_14_gram107_run8 0 0 7 9 (-73916127129659) true = box5674_14_gram107_right := by decide +kernel

private theorem box5674_14_gram108_run : box5674_14_gram107_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram107_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram107_left

private def box5674_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram107_left 0 0 1 9 (69851712734813) false).map Grid.toRows)
private def box5674_14_gram108_left : Option (Grid 12) := box5674_14_gram108_leftRows.map Grid.ofRows
private theorem box5674_14_gram108_left_eq : splitChild? row5674Orientation.signs box5674_14_gram107_left 0 0 1 9 (69851712734813) false = box5674_14_gram108_left := by decide +kernel

private def box5674_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram107_left 0 0 1 9 (69851712734813) true).map Grid.toRows)
private def box5674_14_gram108_right : Option (Grid 12) := box5674_14_gram108_rightRows.map Grid.ofRows
private theorem box5674_14_gram108_right_eq : splitChild? row5674Orientation.signs box5674_14_gram107_left 0 0 1 9 (69851712734813) true = box5674_14_gram108_right := by decide +kernel

private theorem box5674_14_gram109_run : box5674_14_gram108_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram108_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram108_left

private def box5674_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram108_left 0 0 7 9 (-96485009565134) false).map Grid.toRows)
private def box5674_14_gram109_left : Option (Grid 12) := box5674_14_gram109_leftRows.map Grid.ofRows
private theorem box5674_14_gram109_left_eq : splitChild? row5674Orientation.signs box5674_14_gram108_left 0 0 7 9 (-96485009565134) false = box5674_14_gram109_left := by decide +kernel

private def box5674_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram108_left 0 0 7 9 (-96485009565134) true).map Grid.toRows)
private def box5674_14_gram109_right : Option (Grid 12) := box5674_14_gram109_rightRows.map Grid.ofRows
private theorem box5674_14_gram109_right_eq : splitChild? row5674Orientation.signs box5674_14_gram108_left 0 0 7 9 (-96485009565134) true = box5674_14_gram109_right := by decide +kernel

private theorem box5674_14_gram110_run : box5674_14_gram109_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram109_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram109_left

private def box5674_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram109_left 0 0 1 9 (50771849358866) false).map Grid.toRows)
private def box5674_14_gram110_left : Option (Grid 12) := box5674_14_gram110_leftRows.map Grid.ofRows
private theorem box5674_14_gram110_left_eq : splitChild? row5674Orientation.signs box5674_14_gram109_left 0 0 1 9 (50771849358866) false = box5674_14_gram110_left := by decide +kernel

private def box5674_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram109_left 0 0 1 9 (50771849358866) true).map Grid.toRows)
private def box5674_14_gram110_right : Option (Grid 12) := box5674_14_gram110_rightRows.map Grid.ofRows
private theorem box5674_14_gram110_right_eq : splitChild? row5674Orientation.signs box5674_14_gram109_left 0 0 1 9 (50771849358866) true = box5674_14_gram110_right := by decide +kernel

private def box5674_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram110_left.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_14_gram111_run0 : Option (Grid 12) := box5674_14_gram111_run0Rows.map Grid.ofRows
private theorem box5674_14_gram111_run0_eq : (box5674_14_gram110_left.bind (run row5674Orientation.signs 1 0x9231)) = box5674_14_gram111_run0 := by decide +kernel

private theorem box5674_14_gram111_run : box5674_14_gram110_left.bind (run row5674Orientation.signs 1 0x9231) = box5674_14_gram111_run0 :=
  box5674_14_gram111_run0_eq

def box5674_14_gram111 : Tree 12 := .close 1 0x9231
private theorem box5674_14_gram111_checked : box5674_14_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram111_run (by decide +kernel)

private def box5674_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram110_right.bind (run row5674Orientation.signs 7 0xa29595b6b396b932a397b2939321))).map Grid.toRows)
private def box5674_14_gram112_run0 : Option (Grid 12) := box5674_14_gram112_run0Rows.map Grid.ofRows
private theorem box5674_14_gram112_run0_eq : (box5674_14_gram110_right.bind (run row5674Orientation.signs 7 0xa29595b6b396b932a397b2939321)) = box5674_14_gram112_run0 := by decide +kernel

private theorem box5674_14_gram112_run : box5674_14_gram110_right.bind (run row5674Orientation.signs 7 0xa29595b6b396b932a397b2939321) = box5674_14_gram112_run0 :=
  box5674_14_gram112_run0_eq

private def box5674_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram112_run0 0 0 3 9 (-114614097390877) false).map Grid.toRows)
private def box5674_14_gram112_left : Option (Grid 12) := box5674_14_gram112_leftRows.map Grid.ofRows
private theorem box5674_14_gram112_left_eq : splitChild? row5674Orientation.signs box5674_14_gram112_run0 0 0 3 9 (-114614097390877) false = box5674_14_gram112_left := by decide +kernel

private def box5674_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram112_run0 0 0 3 9 (-114614097390877) true).map Grid.toRows)
private def box5674_14_gram112_right : Option (Grid 12) := box5674_14_gram112_rightRows.map Grid.ofRows
private theorem box5674_14_gram112_right_eq : splitChild? row5674Orientation.signs box5674_14_gram112_run0 0 0 3 9 (-114614097390877) true = box5674_14_gram112_right := by decide +kernel

private def box5674_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram112_left.bind (run row5674Orientation.signs 8 0x7632329792a572a5a2b3ba32759095bab396a2b3ba937693b29372939063))).map Grid.toRows)
private def box5674_14_gram113_run0 : Option (Grid 12) := box5674_14_gram113_run0Rows.map Grid.ofRows
private theorem box5674_14_gram113_run0_eq : (box5674_14_gram112_left.bind (run row5674Orientation.signs 8 0x7632329792a572a5a2b3ba32759095bab396a2b3ba937693b29372939063)) = box5674_14_gram113_run0 := by decide +kernel

private def box5674_14_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram113_run0.bind (run row5674Orientation.signs 7 0x7632329792a572a5a2b3ba327590))).map Grid.toRows)
private def box5674_14_gram113_run8 : Option (Grid 12) := box5674_14_gram113_run8Rows.map Grid.ofRows
private theorem box5674_14_gram113_run8_eq : (box5674_14_gram113_run0.bind (run row5674Orientation.signs 7 0x7632329792a572a5a2b3ba327590)) = box5674_14_gram113_run8 := by decide +kernel

private theorem box5674_14_gram113_run : box5674_14_gram112_left.bind (run row5674Orientation.signs 15 0x7632329792a572a5a2b3ba32759095bab396a2b3ba937693b29372939063) = box5674_14_gram113_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x7632329792a572a5a2b3ba32759095bab396a2b3ba937693b29372939063 box5674_14_gram113_run0_eq (box5674_14_gram113_run8_eq)

def box5674_14_gram113 : Tree 12 := .close 15 0x7632329792a572a5a2b3ba32759095bab396a2b3ba937693b29372939063
private theorem box5674_14_gram113_checked : box5674_14_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram112_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram113_run (by decide +kernel)

private def box5674_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram112_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_14_gram114_run0 : Option (Grid 12) := box5674_14_gram114_run0Rows.map Grid.ofRows
private theorem box5674_14_gram114_run0_eq : (box5674_14_gram112_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_14_gram114_run0 := by decide +kernel

private theorem box5674_14_gram114_run : box5674_14_gram112_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_14_gram114_run0 :=
  box5674_14_gram114_run0_eq

def box5674_14_gram114 : Tree 12 := .close 1 0x9231
private theorem box5674_14_gram114_checked : box5674_14_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram112_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram114_run (by decide +kernel)

def box5674_14_gram112 : Tree 12 := .split 7 0xa29595b6b396b932a397b2939321 3 9 (-114614097390877) box5674_14_gram113 box5674_14_gram114
private theorem box5674_14_gram112_checked : box5674_14_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram110_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram112_run box5674_14_gram112_left_eq box5674_14_gram112_right_eq box5674_14_gram113_checked box5674_14_gram114_checked

def box5674_14_gram110 : Tree 12 := .split 0 0x0 1 9 (50771849358866) box5674_14_gram111 box5674_14_gram112
private theorem box5674_14_gram110_checked : box5674_14_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram110_run box5674_14_gram110_left_eq box5674_14_gram110_right_eq box5674_14_gram111_checked box5674_14_gram112_checked

private def box5674_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram109_right.bind (run row5674Orientation.signs 8 0x7590a39795b6b3969063b932b2939321))).map Grid.toRows)
private def box5674_14_gram115_run0 : Option (Grid 12) := box5674_14_gram115_run0Rows.map Grid.ofRows
private theorem box5674_14_gram115_run0_eq : (box5674_14_gram109_right.bind (run row5674Orientation.signs 8 0x7590a39795b6b3969063b932b2939321)) = box5674_14_gram115_run0 := by decide +kernel

private theorem box5674_14_gram115_run : box5674_14_gram109_right.bind (run row5674Orientation.signs 8 0x7590a39795b6b3969063b932b2939321) = box5674_14_gram115_run0 :=
  box5674_14_gram115_run0_eq

private def box5674_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram115_run0 0 0 3 9 (-114554883525575) false).map Grid.toRows)
private def box5674_14_gram115_left : Option (Grid 12) := box5674_14_gram115_leftRows.map Grid.ofRows
private theorem box5674_14_gram115_left_eq : splitChild? row5674Orientation.signs box5674_14_gram115_run0 0 0 3 9 (-114554883525575) false = box5674_14_gram115_left := by decide +kernel

private def box5674_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram115_run0 0 0 3 9 (-114554883525575) true).map Grid.toRows)
private def box5674_14_gram115_right : Option (Grid 12) := box5674_14_gram115_rightRows.map Grid.ofRows
private theorem box5674_14_gram115_right_eq : splitChild? row5674Orientation.signs box5674_14_gram115_run0 0 0 3 9 (-114554883525575) true = box5674_14_gram115_right := by decide +kernel

private def box5674_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram115_left.bind (run row5674Orientation.signs 8 0x72a5a295927392637590a297329772a5a29595b3a2b3ba93b932759095ba53a7a397b396ba93b29372939063b932))).map Grid.toRows)
private def box5674_14_gram116_run0 : Option (Grid 12) := box5674_14_gram116_run0Rows.map Grid.ofRows
private theorem box5674_14_gram116_run0_eq : (box5674_14_gram115_left.bind (run row5674Orientation.signs 8 0x72a5a295927392637590a297329772a5a29595b3a2b3ba93b932759095ba53a7a397b396ba93b29372939063b932)) = box5674_14_gram116_run0 := by decide +kernel

private def box5674_14_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram116_run0.bind (run row5674Orientation.signs 8 0x72a5a295927392637590a297329772a5a29595b3a2b3ba93b932759095ba))).map Grid.toRows)
private def box5674_14_gram116_run8 : Option (Grid 12) := box5674_14_gram116_run8Rows.map Grid.ofRows
private theorem box5674_14_gram116_run8_eq : (box5674_14_gram116_run0.bind (run row5674Orientation.signs 8 0x72a5a295927392637590a297329772a5a29595b3a2b3ba93b932759095ba)) = box5674_14_gram116_run8 := by decide +kernel

private def box5674_14_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram116_run8.bind (run row5674Orientation.signs 7 0x72a5a295927392637590a2973297))).map Grid.toRows)
private def box5674_14_gram116_run16 : Option (Grid 12) := box5674_14_gram116_run16Rows.map Grid.ofRows
private theorem box5674_14_gram116_run16_eq : (box5674_14_gram116_run8.bind (run row5674Orientation.signs 7 0x72a5a295927392637590a2973297)) = box5674_14_gram116_run16 := by decide +kernel

private theorem box5674_14_gram116_run : box5674_14_gram115_left.bind (run row5674Orientation.signs 23 0x72a5a295927392637590a297329772a5a29595b3a2b3ba93b932759095ba53a7a397b396ba93b29372939063b932) = box5674_14_gram116_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x72a5a295927392637590a297329772a5a29595b3a2b3ba93b932759095ba53a7a397b396ba93b29372939063b932 box5674_14_gram116_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x72a5a295927392637590a297329772a5a29595b3a2b3ba93b932759095ba box5674_14_gram116_run8_eq (box5674_14_gram116_run16_eq))

def box5674_14_gram116 : Tree 12 := .close 23 0x72a5a295927392637590a297329772a5a29595b3a2b3ba93b932759095ba53a7a397b396ba93b29372939063b932
private theorem box5674_14_gram116_checked : box5674_14_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram116_run (by decide +kernel)

private def box5674_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram115_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_14_gram117_run0 : Option (Grid 12) := box5674_14_gram117_run0Rows.map Grid.ofRows
private theorem box5674_14_gram117_run0_eq : (box5674_14_gram115_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_14_gram117_run0 := by decide +kernel

private theorem box5674_14_gram117_run : box5674_14_gram115_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_14_gram117_run0 :=
  box5674_14_gram117_run0_eq

def box5674_14_gram117 : Tree 12 := .close 1 0x9231
private theorem box5674_14_gram117_checked : box5674_14_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram117_run (by decide +kernel)

def box5674_14_gram115 : Tree 12 := .split 8 0x7590a39795b6b3969063b932b2939321 3 9 (-114554883525575) box5674_14_gram116 box5674_14_gram117
private theorem box5674_14_gram115_checked : box5674_14_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram109_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram115_run box5674_14_gram115_left_eq box5674_14_gram115_right_eq box5674_14_gram116_checked box5674_14_gram117_checked

def box5674_14_gram109 : Tree 12 := .split 0 0x0 7 9 (-96485009565134) box5674_14_gram110 box5674_14_gram115
private theorem box5674_14_gram109_checked : box5674_14_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram108_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram109_run box5674_14_gram109_left_eq box5674_14_gram109_right_eq box5674_14_gram110_checked box5674_14_gram115_checked

private theorem box5674_14_gram118_run : box5674_14_gram108_right.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram108_right :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram108_right

private def box5674_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram108_right 0 0 3 9 (-98710370438704) false).map Grid.toRows)
private def box5674_14_gram118_left : Option (Grid 12) := box5674_14_gram118_leftRows.map Grid.ofRows
private theorem box5674_14_gram118_left_eq : splitChild? row5674Orientation.signs box5674_14_gram108_right 0 0 3 9 (-98710370438704) false = box5674_14_gram118_left := by decide +kernel

private def box5674_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram108_right 0 0 3 9 (-98710370438704) true).map Grid.toRows)
private def box5674_14_gram118_right : Option (Grid 12) := box5674_14_gram118_rightRows.map Grid.ofRows
private theorem box5674_14_gram118_right_eq : splitChild? row5674Orientation.signs box5674_14_gram108_right 0 0 3 9 (-98710370438704) true = box5674_14_gram118_right := by decide +kernel

private def box5674_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram118_left.bind (run row5674Orientation.signs 6 0xa29595b6b396b932b2939063))).map Grid.toRows)
private def box5674_14_gram119_run0 : Option (Grid 12) := box5674_14_gram119_run0Rows.map Grid.ofRows
private theorem box5674_14_gram119_run0_eq : (box5674_14_gram118_left.bind (run row5674Orientation.signs 6 0xa29595b6b396b932b2939063)) = box5674_14_gram119_run0 := by decide +kernel

private theorem box5674_14_gram119_run : box5674_14_gram118_left.bind (run row5674Orientation.signs 6 0xa29595b6b396b932b2939063) = box5674_14_gram119_run0 :=
  box5674_14_gram119_run0_eq

private def box5674_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram119_run0 0 0 7 9 (-96485009565134) false).map Grid.toRows)
private def box5674_14_gram119_left : Option (Grid 12) := box5674_14_gram119_leftRows.map Grid.ofRows
private theorem box5674_14_gram119_left_eq : splitChild? row5674Orientation.signs box5674_14_gram119_run0 0 0 7 9 (-96485009565134) false = box5674_14_gram119_left := by decide +kernel

private def box5674_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram119_run0 0 0 7 9 (-96485009565134) true).map Grid.toRows)
private def box5674_14_gram119_right : Option (Grid 12) := box5674_14_gram119_rightRows.map Grid.ofRows
private theorem box5674_14_gram119_right_eq : splitChild? row5674Orientation.signs box5674_14_gram119_run0 0 0 7 9 (-96485009565134) true = box5674_14_gram119_right := by decide +kernel

private def box5674_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram119_left.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_14_gram120_run0 : Option (Grid 12) := box5674_14_gram120_run0Rows.map Grid.ofRows
private theorem box5674_14_gram120_run0_eq : (box5674_14_gram119_left.bind (run row5674Orientation.signs 1 0xa397)) = box5674_14_gram120_run0 := by decide +kernel

private theorem box5674_14_gram120_run : box5674_14_gram119_left.bind (run row5674Orientation.signs 1 0xa397) = box5674_14_gram120_run0 :=
  box5674_14_gram120_run0_eq

private def box5674_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram120_run0 0 0 1 9 (89560031916522) false).map Grid.toRows)
private def box5674_14_gram120_left : Option (Grid 12) := box5674_14_gram120_leftRows.map Grid.ofRows
private theorem box5674_14_gram120_left_eq : splitChild? row5674Orientation.signs box5674_14_gram120_run0 0 0 1 9 (89560031916522) false = box5674_14_gram120_left := by decide +kernel

private def box5674_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram120_run0 0 0 1 9 (89560031916522) true).map Grid.toRows)
private def box5674_14_gram120_right : Option (Grid 12) := box5674_14_gram120_rightRows.map Grid.ofRows
private theorem box5674_14_gram120_right_eq : splitChild? row5674Orientation.signs box5674_14_gram120_run0 0 0 1 9 (89560031916522) true = box5674_14_gram120_right := by decide +kernel

private theorem box5674_14_gram121_run : box5674_14_gram120_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram120_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram120_left

private def box5674_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram120_left 0 0 3 9 (-114426663055675) false).map Grid.toRows)
private def box5674_14_gram121_left : Option (Grid 12) := box5674_14_gram121_leftRows.map Grid.ofRows
private theorem box5674_14_gram121_left_eq : splitChild? row5674Orientation.signs box5674_14_gram120_left 0 0 3 9 (-114426663055675) false = box5674_14_gram121_left := by decide +kernel

private def box5674_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram120_left 0 0 3 9 (-114426663055675) true).map Grid.toRows)
private def box5674_14_gram121_right : Option (Grid 12) := box5674_14_gram121_rightRows.map Grid.ofRows
private theorem box5674_14_gram121_right_eq : splitChild? row5674Orientation.signs box5674_14_gram120_left 0 0 3 9 (-114426663055675) true = box5674_14_gram121_right := by decide +kernel

private def box5674_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram121_left.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3ba32759095bab396a2b3ba937693b29372939063))).map Grid.toRows)
private def box5674_14_gram122_run0 : Option (Grid 12) := box5674_14_gram122_run0Rows.map Grid.ofRows
private theorem box5674_14_gram122_run0_eq : (box5674_14_gram121_left.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3ba32759095bab396a2b3ba937693b29372939063)) = box5674_14_gram122_run0 := by decide +kernel

private def box5674_14_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram122_run0.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3ba327590))).map Grid.toRows)
private def box5674_14_gram122_run8 : Option (Grid 12) := box5674_14_gram122_run8Rows.map Grid.ofRows
private theorem box5674_14_gram122_run8_eq : (box5674_14_gram122_run0.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3ba327590)) = box5674_14_gram122_run8 := by decide +kernel

private theorem box5674_14_gram122_run : box5674_14_gram121_left.bind (run row5674Orientation.signs 16 0x7632329792a572a5a295a2b3ba32759095bab396a2b3ba937693b29372939063) = box5674_14_gram122_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x7632329792a572a5a295a2b3ba32759095bab396a2b3ba937693b29372939063 box5674_14_gram122_run0_eq (box5674_14_gram122_run8_eq)

def box5674_14_gram122 : Tree 12 := .close 16 0x7632329792a572a5a295a2b3ba32759095bab396a2b3ba937693b29372939063
private theorem box5674_14_gram122_checked : box5674_14_gram122.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram121_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram122_run (by decide +kernel)

private def box5674_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram121_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32759095baa2b3ba93b293729392639063b932))).map Grid.toRows)
private def box5674_14_gram123_run0 : Option (Grid 12) := box5674_14_gram123_run0Rows.map Grid.ofRows
private theorem box5674_14_gram123_run0_eq : (box5674_14_gram121_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32759095baa2b3ba93b293729392639063b932)) = box5674_14_gram123_run0 := by decide +kernel

private def box5674_14_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram123_run0.bind (run row5674Orientation.signs 5 0x72a5a295a2b3ba327590))).map Grid.toRows)
private def box5674_14_gram123_run8 : Option (Grid 12) := box5674_14_gram123_run8Rows.map Grid.ofRows
private theorem box5674_14_gram123_run8_eq : (box5674_14_gram123_run0.bind (run row5674Orientation.signs 5 0x72a5a295a2b3ba327590)) = box5674_14_gram123_run8 := by decide +kernel

private theorem box5674_14_gram123_run : box5674_14_gram121_right.bind (run row5674Orientation.signs 13 0x72a5a295a2b3ba32759095baa2b3ba93b293729392639063b932) = box5674_14_gram123_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x72a5a295a2b3ba32759095baa2b3ba93b293729392639063b932 box5674_14_gram123_run0_eq (box5674_14_gram123_run8_eq)

def box5674_14_gram123 : Tree 12 := .close 13 0x72a5a295a2b3ba32759095baa2b3ba93b293729392639063b932
private theorem box5674_14_gram123_checked : box5674_14_gram123.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram121_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram123_run (by decide +kernel)

def box5674_14_gram121 : Tree 12 := .split 0 0x0 3 9 (-114426663055675) box5674_14_gram122 box5674_14_gram123
private theorem box5674_14_gram121_checked : box5674_14_gram121.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram120_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram121_run box5674_14_gram121_left_eq box5674_14_gram121_right_eq box5674_14_gram122_checked box5674_14_gram123_checked

private def box5674_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram120_right.bind (run row5674Orientation.signs 8 0x53a7b496a1b36492b162429175904210b396b293b93240919261))).map Grid.toRows)
private def box5674_14_gram124_run0 : Option (Grid 12) := box5674_14_gram124_run0Rows.map Grid.ofRows
private theorem box5674_14_gram124_run0_eq : (box5674_14_gram120_right.bind (run row5674Orientation.signs 8 0x53a7b496a1b36492b162429175904210b396b293b93240919261)) = box5674_14_gram124_run0 := by decide +kernel

private def box5674_14_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram124_run0.bind (run row5674Orientation.signs 5 0x53a7b496a1b36492b162))).map Grid.toRows)
private def box5674_14_gram124_run8 : Option (Grid 12) := box5674_14_gram124_run8Rows.map Grid.ofRows
private theorem box5674_14_gram124_run8_eq : (box5674_14_gram124_run0.bind (run row5674Orientation.signs 5 0x53a7b496a1b36492b162)) = box5674_14_gram124_run8 := by decide +kernel

private theorem box5674_14_gram124_run : box5674_14_gram120_right.bind (run row5674Orientation.signs 13 0x53a7b496a1b36492b162429175904210b396b293b93240919261) = box5674_14_gram124_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x53a7b496a1b36492b162429175904210b396b293b93240919261 box5674_14_gram124_run0_eq (box5674_14_gram124_run8_eq)

private def box5674_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram124_run8 0 0 3 9 (-114426663055675) false).map Grid.toRows)
private def box5674_14_gram124_left : Option (Grid 12) := box5674_14_gram124_leftRows.map Grid.ofRows
private theorem box5674_14_gram124_left_eq : splitChild? row5674Orientation.signs box5674_14_gram124_run8 0 0 3 9 (-114426663055675) false = box5674_14_gram124_left := by decide +kernel

private def box5674_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram124_run8 0 0 3 9 (-114426663055675) true).map Grid.toRows)
private def box5674_14_gram124_right : Option (Grid 12) := box5674_14_gram124_rightRows.map Grid.ofRows
private theorem box5674_14_gram124_right_eq : splitChild? row5674Orientation.signs box5674_14_gram124_run8 0 0 3 9 (-114426663055675) true = box5674_14_gram124_right := by decide +kernel

private def box5674_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram124_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram125_run0 : Option (Grid 12) := box5674_14_gram125_run0Rows.map Grid.ofRows
private theorem box5674_14_gram125_run0_eq : (box5674_14_gram124_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram125_run0 := by decide +kernel

private theorem box5674_14_gram125_run : box5674_14_gram124_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram125_run0 :=
  box5674_14_gram125_run0_eq

def box5674_14_gram125 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram125_checked : box5674_14_gram125.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram124_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram125_run (by decide +kernel)

private def box5674_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram124_right.bind (run row5674Orientation.signs 8 0xa1b2a132b261ba212130a3973296a295b19495b3a2b3ba93b293a1939263b932))).map Grid.toRows)
private def box5674_14_gram126_run0 : Option (Grid 12) := box5674_14_gram126_run0Rows.map Grid.ofRows
private theorem box5674_14_gram126_run0_eq : (box5674_14_gram124_right.bind (run row5674Orientation.signs 8 0xa1b2a132b261ba212130a3973296a295b19495b3a2b3ba93b293a1939263b932)) = box5674_14_gram126_run0 := by decide +kernel

private def box5674_14_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram126_run0.bind (run row5674Orientation.signs 8 0xa1b2a132b261ba212130a3973296a295))).map Grid.toRows)
private def box5674_14_gram126_run8 : Option (Grid 12) := box5674_14_gram126_run8Rows.map Grid.ofRows
private theorem box5674_14_gram126_run8_eq : (box5674_14_gram126_run0.bind (run row5674Orientation.signs 8 0xa1b2a132b261ba212130a3973296a295)) = box5674_14_gram126_run8 := by decide +kernel

private theorem box5674_14_gram126_run : box5674_14_gram124_right.bind (run row5674Orientation.signs 16 0xa1b2a132b261ba212130a3973296a295b19495b3a2b3ba93b293a1939263b932) = box5674_14_gram126_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0xa1b2a132b261ba212130a3973296a295b19495b3a2b3ba93b293a1939263b932 box5674_14_gram126_run0_eq (box5674_14_gram126_run8_eq)

def box5674_14_gram126 : Tree 12 := .close 16 0xa1b2a132b261ba212130a3973296a295b19495b3a2b3ba93b293a1939263b932
private theorem box5674_14_gram126_checked : box5674_14_gram126.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram124_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram126_run (by decide +kernel)

def box5674_14_gram124 : Tree 12 := .split 13 0x53a7b496a1b36492b162429175904210b396b293b93240919261 3 9 (-114426663055675) box5674_14_gram125 box5674_14_gram126
private theorem box5674_14_gram124_checked : box5674_14_gram124.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram120_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram124_run box5674_14_gram124_left_eq box5674_14_gram124_right_eq box5674_14_gram125_checked box5674_14_gram126_checked

def box5674_14_gram120 : Tree 12 := .split 1 0xa397 1 9 (89560031916522) box5674_14_gram121 box5674_14_gram124
private theorem box5674_14_gram120_checked : box5674_14_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram119_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram120_run box5674_14_gram120_left_eq box5674_14_gram120_right_eq box5674_14_gram121_checked box5674_14_gram124_checked

private def box5674_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram119_right.bind (run row5674Orientation.signs 3 0x53a7a3977590))).map Grid.toRows)
private def box5674_14_gram127_run0 : Option (Grid 12) := box5674_14_gram127_run0Rows.map Grid.ofRows
private theorem box5674_14_gram127_run0_eq : (box5674_14_gram119_right.bind (run row5674Orientation.signs 3 0x53a7a3977590)) = box5674_14_gram127_run0 := by decide +kernel

private theorem box5674_14_gram127_run : box5674_14_gram119_right.bind (run row5674Orientation.signs 3 0x53a7a3977590) = box5674_14_gram127_run0 :=
  box5674_14_gram127_run0_eq

private def box5674_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram127_run0 0 0 1 9 (89560031916522) false).map Grid.toRows)
private def box5674_14_gram127_left : Option (Grid 12) := box5674_14_gram127_leftRows.map Grid.ofRows
private theorem box5674_14_gram127_left_eq : splitChild? row5674Orientation.signs box5674_14_gram127_run0 0 0 1 9 (89560031916522) false = box5674_14_gram127_left := by decide +kernel

private def box5674_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram127_run0 0 0 1 9 (89560031916522) true).map Grid.toRows)
private def box5674_14_gram127_right : Option (Grid 12) := box5674_14_gram127_rightRows.map Grid.ofRows
private theorem box5674_14_gram127_right_eq : splitChild? row5674Orientation.signs box5674_14_gram127_run0 0 0 1 9 (89560031916522) true = box5674_14_gram127_right := by decide +kernel

private theorem box5674_14_gram128_run : box5674_14_gram127_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram127_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram127_left

private def box5674_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram127_left 0 0 3 9 (-114426663055675) false).map Grid.toRows)
private def box5674_14_gram128_left : Option (Grid 12) := box5674_14_gram128_leftRows.map Grid.ofRows
private theorem box5674_14_gram128_left_eq : splitChild? row5674Orientation.signs box5674_14_gram127_left 0 0 3 9 (-114426663055675) false = box5674_14_gram128_left := by decide +kernel

private def box5674_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram127_left 0 0 3 9 (-114426663055675) true).map Grid.toRows)
private def box5674_14_gram128_right : Option (Grid 12) := box5674_14_gram128_rightRows.map Grid.ofRows
private theorem box5674_14_gram128_right_eq : splitChild? row5674Orientation.signs box5674_14_gram127_left 0 0 3 9 (-114426663055675) true = box5674_14_gram128_right := by decide +kernel

private def box5674_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram128_left.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3a2b3ba93b9327590532095ba53a7a3975097b39695b3ba93b29372939063b932))).map Grid.toRows)
private def box5674_14_gram129_run0 : Option (Grid 12) := box5674_14_gram129_run0Rows.map Grid.ofRows
private theorem box5674_14_gram129_run0_eq : (box5674_14_gram128_left.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3a2b3ba93b9327590532095ba53a7a3975097b39695b3ba93b29372939063b932)) = box5674_14_gram129_run0 := by decide +kernel

private def box5674_14_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram129_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3a2b3ba93b9327590532095ba53a7a397))).map Grid.toRows)
private def box5674_14_gram129_run8 : Option (Grid 12) := box5674_14_gram129_run8Rows.map Grid.ofRows
private theorem box5674_14_gram129_run8_eq : (box5674_14_gram129_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3a2b3ba93b9327590532095ba53a7a397)) = box5674_14_gram129_run8 := by decide +kernel

private def box5674_14_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram129_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3))).map Grid.toRows)
private def box5674_14_gram129_run16 : Option (Grid 12) := box5674_14_gram129_run16Rows.map Grid.ofRows
private theorem box5674_14_gram129_run16_eq : (box5674_14_gram129_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3)) = box5674_14_gram129_run16 := by decide +kernel

private def box5674_14_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram129_run16.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293926353b29372b932))).map Grid.toRows)
private def box5674_14_gram129_run24 : Option (Grid 12) := box5674_14_gram129_run24Rows.map Grid.ofRows
private theorem box5674_14_gram129_run24_eq : (box5674_14_gram129_run16.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293926353b29372b932)) = box5674_14_gram129_run24 := by decide +kernel

private def box5674_14_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram129_run24.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_14_gram129_run32 : Option (Grid 12) := box5674_14_gram129_run32Rows.map Grid.ofRows
private theorem box5674_14_gram129_run32_eq : (box5674_14_gram129_run24.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_14_gram129_run32 := by decide +kernel

private theorem box5674_14_gram129_run : box5674_14_gram128_left.bind (run row5674Orientation.signs 33 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3a2b3ba93b9327590532095ba53a7a3975097b39695b3ba93b29372939063b932) = box5674_14_gram129_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3a2b3ba93b9327590532095ba53a7a3975097b39695b3ba93b29372939063b932 box5674_14_gram129_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3a2b3ba93b9327590532095ba53a7a397 box5674_14_gram129_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3 box5674_14_gram129_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a29595b375937293926353b29372b932 box5674_14_gram129_run24_eq (box5674_14_gram129_run32_eq))))

def box5674_14_gram129 : Tree 12 := .close 33 0x72a5a29595b375937293926353b29372b932532053a7a2973297509772a5a29595b3a2b3ba93b9327590532095ba53a7a3975097b39695b3ba93b29372939063b932
private theorem box5674_14_gram129_checked : box5674_14_gram129.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram128_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram129_run (by decide +kernel)

private def box5674_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram128_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b29353b23296ba93b29372939263))).map Grid.toRows)
private def box5674_14_gram130_run0 : Option (Grid 12) := box5674_14_gram130_run0Rows.map Grid.ofRows
private theorem box5674_14_gram130_run0_eq : (box5674_14_gram128_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b29353b23296ba93b29372939263)) = box5674_14_gram130_run0 := by decide +kernel

private def box5674_14_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram130_run0.bind (run row5674Orientation.signs 4 0x72a5a29595b3a2b3))).map Grid.toRows)
private def box5674_14_gram130_run8 : Option (Grid 12) := box5674_14_gram130_run8Rows.map Grid.ofRows
private theorem box5674_14_gram130_run8_eq : (box5674_14_gram130_run0.bind (run row5674Orientation.signs 4 0x72a5a29595b3a2b3)) = box5674_14_gram130_run8 := by decide +kernel

private theorem box5674_14_gram130_run : box5674_14_gram128_right.bind (run row5674Orientation.signs 12 0x72a5a29595b3a2b37593b29353b23296ba93b29372939263) = box5674_14_gram130_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x72a5a29595b3a2b37593b29353b23296ba93b29372939263 box5674_14_gram130_run0_eq (box5674_14_gram130_run8_eq)

def box5674_14_gram130 : Tree 12 := .close 12 0x72a5a29595b3a2b37593b29353b23296ba93b29372939263
private theorem box5674_14_gram130_checked : box5674_14_gram130.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram128_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram130_run (by decide +kernel)

def box5674_14_gram128 : Tree 12 := .split 0 0x0 3 9 (-114426663055675) box5674_14_gram129 box5674_14_gram130
private theorem box5674_14_gram128_checked : box5674_14_gram128.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram127_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram128_run box5674_14_gram128_left_eq box5674_14_gram128_right_eq box5674_14_gram129_checked box5674_14_gram130_checked

private def box5674_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram127_right.bind (run row5674Orientation.signs 8 0x42b66492b43053a7b0317590b062b291b194a1b3b430b162b062b932402150624291421095b6b396b2936592b9326491439140919261))).map Grid.toRows)
private def box5674_14_gram131_run0 : Option (Grid 12) := box5674_14_gram131_run0Rows.map Grid.ofRows
private theorem box5674_14_gram131_run0_eq : (box5674_14_gram127_right.bind (run row5674Orientation.signs 8 0x42b66492b43053a7b0317590b062b291b194a1b3b430b162b062b932402150624291421095b6b396b2936592b9326491439140919261)) = box5674_14_gram131_run0 := by decide +kernel

private def box5674_14_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram131_run0.bind (run row5674Orientation.signs 8 0x42b66492b43053a7b0317590b062b291b194a1b3b430b162b062b932402150624291421095b6))).map Grid.toRows)
private def box5674_14_gram131_run8 : Option (Grid 12) := box5674_14_gram131_run8Rows.map Grid.ofRows
private theorem box5674_14_gram131_run8_eq : (box5674_14_gram131_run0.bind (run row5674Orientation.signs 8 0x42b66492b43053a7b0317590b062b291b194a1b3b430b162b062b932402150624291421095b6)) = box5674_14_gram131_run8 := by decide +kernel

private def box5674_14_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram131_run8.bind (run row5674Orientation.signs 8 0x42b66492b43053a7b0317590b062b291b194a1b3b430))).map Grid.toRows)
private def box5674_14_gram131_run16 : Option (Grid 12) := box5674_14_gram131_run16Rows.map Grid.ofRows
private theorem box5674_14_gram131_run16_eq : (box5674_14_gram131_run8.bind (run row5674Orientation.signs 8 0x42b66492b43053a7b0317590b062b291b194a1b3b430)) = box5674_14_gram131_run16 := by decide +kernel

private def box5674_14_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram131_run16.bind (run row5674Orientation.signs 3 0x42b66492b430))).map Grid.toRows)
private def box5674_14_gram131_run24 : Option (Grid 12) := box5674_14_gram131_run24Rows.map Grid.ofRows
private theorem box5674_14_gram131_run24_eq : (box5674_14_gram131_run16.bind (run row5674Orientation.signs 3 0x42b66492b430)) = box5674_14_gram131_run24 := by decide +kernel

private theorem box5674_14_gram131_run : box5674_14_gram127_right.bind (run row5674Orientation.signs 27 0x42b66492b43053a7b0317590b062b291b194a1b3b430b162b062b932402150624291421095b6b396b2936592b9326491439140919261) = box5674_14_gram131_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x42b66492b43053a7b0317590b062b291b194a1b3b430b162b062b932402150624291421095b6b396b2936592b9326491439140919261 box5674_14_gram131_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x42b66492b43053a7b0317590b062b291b194a1b3b430b162b062b932402150624291421095b6 box5674_14_gram131_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x42b66492b43053a7b0317590b062b291b194a1b3b430 box5674_14_gram131_run16_eq (box5674_14_gram131_run24_eq)))

private def box5674_14_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram131_run24 0 0 3 9 (-114426663055675) false).map Grid.toRows)
private def box5674_14_gram131_left : Option (Grid 12) := box5674_14_gram131_leftRows.map Grid.ofRows
private theorem box5674_14_gram131_left_eq : splitChild? row5674Orientation.signs box5674_14_gram131_run24 0 0 3 9 (-114426663055675) false = box5674_14_gram131_left := by decide +kernel

private def box5674_14_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram131_run24 0 0 3 9 (-114426663055675) true).map Grid.toRows)
private def box5674_14_gram131_right : Option (Grid 12) := box5674_14_gram131_rightRows.map Grid.ofRows
private theorem box5674_14_gram131_right_eq : splitChild? row5674Orientation.signs box5674_14_gram131_run24 0 0 3 9 (-114426663055675) true = box5674_14_gram131_right := by decide +kernel

private def box5674_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram131_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram132_run0 : Option (Grid 12) := box5674_14_gram132_run0Rows.map Grid.ofRows
private theorem box5674_14_gram132_run0_eq : (box5674_14_gram131_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram132_run0 := by decide +kernel

private theorem box5674_14_gram132_run : box5674_14_gram131_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram132_run0 :=
  box5674_14_gram132_run0_eq

def box5674_14_gram132 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram132_checked : box5674_14_gram132.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram131_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram132_run (by decide +kernel)

private def box5674_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram131_right.bind (run row5674Orientation.signs 8 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b261213074b8a397b796329672a5a295b19495b3a2b3ba937693b2937293a1939263b932))).map Grid.toRows)
private def box5674_14_gram133_run0 : Option (Grid 12) := box5674_14_gram133_run0Rows.map Grid.ofRows
private theorem box5674_14_gram133_run0_eq : (box5674_14_gram131_right.bind (run row5674Orientation.signs 8 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b261213074b8a397b796329672a5a295b19495b3a2b3ba937693b2937293a1939263b932)) = box5674_14_gram133_run0 := by decide +kernel

private def box5674_14_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram133_run0.bind (run row5674Orientation.signs 8 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b261213074b8a397b796329672a5a295b19495b3))).map Grid.toRows)
private def box5674_14_gram133_run8 : Option (Grid 12) := box5674_14_gram133_run8Rows.map Grid.ofRows
private theorem box5674_14_gram133_run8_eq : (box5674_14_gram133_run0.bind (run row5674Orientation.signs 8 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b261213074b8a397b796329672a5a295b19495b3)) = box5674_14_gram133_run8 := by decide +kernel

private def box5674_14_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram133_run8.bind (run row5674Orientation.signs 8 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b2612130))).map Grid.toRows)
private def box5674_14_gram133_run16 : Option (Grid 12) := box5674_14_gram133_run16Rows.map Grid.ofRows
private theorem box5674_14_gram133_run16_eq : (box5674_14_gram133_run8.bind (run row5674Orientation.signs 8 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b2612130)) = box5674_14_gram133_run16 := by decide +kernel

private def box5674_14_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram133_run16.bind (run row5674Orientation.signs 5 0xa173714374b243b2a1b2))).map Grid.toRows)
private def box5674_14_gram133_run24 : Option (Grid 12) := box5674_14_gram133_run24Rows.map Grid.ofRows
private theorem box5674_14_gram133_run24_eq : (box5674_14_gram133_run16.bind (run row5674Orientation.signs 5 0xa173714374b243b2a1b2)) = box5674_14_gram133_run24 := by decide +kernel

private theorem box5674_14_gram133_run : box5674_14_gram131_right.bind (run row5674Orientation.signs 29 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b261213074b8a397b796329672a5a295b19495b3a2b3ba937693b2937293a1939263b932) = box5674_14_gram133_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b261213074b8a397b796329672a5a295b19495b3a2b3ba937693b2937293a1939263b932 box5674_14_gram133_run0_eq (run_from_eq row5674Orientation.signs 8 13 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b261213074b8a397b796329672a5a295b19495b3 box5674_14_gram133_run8_eq (run_from_eq row5674Orientation.signs 8 5 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b2612130 box5674_14_gram133_run16_eq (box5674_14_gram133_run24_eq)))

def box5674_14_gram133 : Tree 12 := .close 29 0xa173714374b243b2a1b2b7a2b3a27192b472a2b14291b261213074b8a397b796329672a5a295b19495b3a2b3ba937693b2937293a1939263b932
private theorem box5674_14_gram133_checked : box5674_14_gram133.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram131_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram133_run (by decide +kernel)

def box5674_14_gram131 : Tree 12 := .split 27 0x42b66492b43053a7b0317590b062b291b194a1b3b430b162b062b932402150624291421095b6b396b2936592b9326491439140919261 3 9 (-114426663055675) box5674_14_gram132 box5674_14_gram133
private theorem box5674_14_gram131_checked : box5674_14_gram131.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram131_run box5674_14_gram131_left_eq box5674_14_gram131_right_eq box5674_14_gram132_checked box5674_14_gram133_checked

def box5674_14_gram127 : Tree 12 := .split 3 0x53a7a3977590 1 9 (89560031916522) box5674_14_gram128 box5674_14_gram131
private theorem box5674_14_gram127_checked : box5674_14_gram127.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram119_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram127_run box5674_14_gram127_left_eq box5674_14_gram127_right_eq box5674_14_gram128_checked box5674_14_gram131_checked

def box5674_14_gram119 : Tree 12 := .split 6 0xa29595b6b396b932b2939063 7 9 (-96485009565134) box5674_14_gram120 box5674_14_gram127
private theorem box5674_14_gram119_checked : box5674_14_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram118_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram119_run box5674_14_gram119_left_eq box5674_14_gram119_right_eq box5674_14_gram120_checked box5674_14_gram127_checked

private def box5674_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram118_right.bind (run row5674Orientation.signs 6 0xb095b9323296b2939263b932))).map Grid.toRows)
private def box5674_14_gram134_run0 : Option (Grid 12) := box5674_14_gram134_run0Rows.map Grid.ofRows
private theorem box5674_14_gram134_run0_eq : (box5674_14_gram118_right.bind (run row5674Orientation.signs 6 0xb095b9323296b2939263b932)) = box5674_14_gram134_run0 := by decide +kernel

private theorem box5674_14_gram134_run : box5674_14_gram118_right.bind (run row5674Orientation.signs 6 0xb095b9323296b2939263b932) = box5674_14_gram134_run0 :=
  box5674_14_gram134_run0_eq

def box5674_14_gram134 : Tree 12 := .close 6 0xb095b9323296b2939263b932
private theorem box5674_14_gram134_checked : box5674_14_gram134.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram134_run (by decide +kernel)

def box5674_14_gram118 : Tree 12 := .split 0 0x0 3 9 (-98710370438704) box5674_14_gram119 box5674_14_gram134
private theorem box5674_14_gram118_checked : box5674_14_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram108_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram118_run box5674_14_gram118_left_eq box5674_14_gram118_right_eq box5674_14_gram119_checked box5674_14_gram134_checked

def box5674_14_gram108 : Tree 12 := .split 0 0x0 1 9 (69851712734813) box5674_14_gram109 box5674_14_gram118
private theorem box5674_14_gram108_checked : box5674_14_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram107_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram108_run box5674_14_gram108_left_eq box5674_14_gram108_right_eq box5674_14_gram109_checked box5674_14_gram118_checked

private theorem box5674_14_gram135_run : box5674_14_gram107_right.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram107_right :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram107_right

private def box5674_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram107_right 0 0 1 9 (69851712734813) false).map Grid.toRows)
private def box5674_14_gram135_left : Option (Grid 12) := box5674_14_gram135_leftRows.map Grid.ofRows
private theorem box5674_14_gram135_left_eq : splitChild? row5674Orientation.signs box5674_14_gram107_right 0 0 1 9 (69851712734813) false = box5674_14_gram135_left := by decide +kernel

private def box5674_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram107_right 0 0 1 9 (69851712734813) true).map Grid.toRows)
private def box5674_14_gram135_right : Option (Grid 12) := box5674_14_gram135_rightRows.map Grid.ofRows
private theorem box5674_14_gram135_right_eq : splitChild? row5674Orientation.signs box5674_14_gram107_right 0 0 1 9 (69851712734813) true = box5674_14_gram135_right := by decide +kernel

private def box5674_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram135_left.bind (run row5674Orientation.signs 2 0x76939321))).map Grid.toRows)
private def box5674_14_gram136_run0 : Option (Grid 12) := box5674_14_gram136_run0Rows.map Grid.ofRows
private theorem box5674_14_gram136_run0_eq : (box5674_14_gram135_left.bind (run row5674Orientation.signs 2 0x76939321)) = box5674_14_gram136_run0 := by decide +kernel

private theorem box5674_14_gram136_run : box5674_14_gram135_left.bind (run row5674Orientation.signs 2 0x76939321) = box5674_14_gram136_run0 :=
  box5674_14_gram136_run0_eq

private def box5674_14_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram136_run0 0 0 7 9 (-51347244694185) false).map Grid.toRows)
private def box5674_14_gram136_left : Option (Grid 12) := box5674_14_gram136_leftRows.map Grid.ofRows
private theorem box5674_14_gram136_left_eq : splitChild? row5674Orientation.signs box5674_14_gram136_run0 0 0 7 9 (-51347244694185) false = box5674_14_gram136_left := by decide +kernel

private def box5674_14_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram136_run0 0 0 7 9 (-51347244694185) true).map Grid.toRows)
private def box5674_14_gram136_right : Option (Grid 12) := box5674_14_gram136_rightRows.map Grid.ofRows
private theorem box5674_14_gram136_right_eq : splitChild? row5674Orientation.signs box5674_14_gram136_run0 0 0 7 9 (-51347244694185) true = box5674_14_gram136_right := by decide +kernel

private def box5674_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram136_left.bind (run row5674Orientation.signs 8 0xa39795b65062b93265a7a6977693b2939063))).map Grid.toRows)
private def box5674_14_gram137_run0 : Option (Grid 12) := box5674_14_gram137_run0Rows.map Grid.ofRows
private theorem box5674_14_gram137_run0_eq : (box5674_14_gram136_left.bind (run row5674Orientation.signs 8 0xa39795b65062b93265a7a6977693b2939063)) = box5674_14_gram137_run0 := by decide +kernel

private def box5674_14_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram137_run0.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_14_gram137_run8 : Option (Grid 12) := box5674_14_gram137_run8Rows.map Grid.ofRows
private theorem box5674_14_gram137_run8_eq : (box5674_14_gram137_run0.bind (run row5674Orientation.signs 1 0xa397)) = box5674_14_gram137_run8 := by decide +kernel

private theorem box5674_14_gram137_run : box5674_14_gram136_left.bind (run row5674Orientation.signs 9 0xa39795b65062b93265a7a6977693b2939063) = box5674_14_gram137_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa39795b65062b93265a7a6977693b2939063 box5674_14_gram137_run0_eq (box5674_14_gram137_run8_eq)

private def box5674_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram137_run8 0 0 3 9 (-114536274787847) false).map Grid.toRows)
private def box5674_14_gram137_left : Option (Grid 12) := box5674_14_gram137_leftRows.map Grid.ofRows
private theorem box5674_14_gram137_left_eq : splitChild? row5674Orientation.signs box5674_14_gram137_run8 0 0 3 9 (-114536274787847) false = box5674_14_gram137_left := by decide +kernel

private def box5674_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram137_run8 0 0 3 9 (-114536274787847) true).map Grid.toRows)
private def box5674_14_gram137_right : Option (Grid 12) := box5674_14_gram137_rightRows.map Grid.ofRows
private theorem box5674_14_gram137_right_eq : splitChild? row5674Orientation.signs box5674_14_gram137_run8 0 0 3 9 (-114536274787847) true = box5674_14_gram137_right := by decide +kernel

private def box5674_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram137_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b9327590532095ba65a753a7a697a397509795b6b396ba937693b293729390739063b9327590))).map Grid.toRows)
private def box5674_14_gram138_run0 : Option (Grid 12) := box5674_14_gram138_run0Rows.map Grid.ofRows
private theorem box5674_14_gram138_run0_eq : (box5674_14_gram137_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b9327590532095ba65a753a7a697a397509795b6b396ba937693b293729390739063b9327590)) = box5674_14_gram138_run0 := by decide +kernel

private def box5674_14_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b9327590532095ba65a753a7a697a397509795b6b396))).map Grid.toRows)
private def box5674_14_gram138_run8 : Option (Grid 12) := box5674_14_gram138_run8Rows.map Grid.ofRows
private theorem box5674_14_gram138_run8_eq : (box5674_14_gram138_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b9327590532095ba65a753a7a697a397509795b6b396)) = box5674_14_gram138_run8 := by decide +kernel

private def box5674_14_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b93275905320))).map Grid.toRows)
private def box5674_14_gram138_run16 : Option (Grid 12) := box5674_14_gram138_run16Rows.map Grid.ofRows
private theorem box5674_14_gram138_run16_eq : (box5674_14_gram138_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b93275905320)) = box5674_14_gram138_run16 := by decide +kernel

private def box5674_14_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b396))).map Grid.toRows)
private def box5674_14_gram138_run24 : Option (Grid 12) := box5674_14_gram138_run24Rows.map Grid.ofRows
private theorem box5674_14_gram138_run24_eq : (box5674_14_gram138_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b396)) = box5674_14_gram138_run24 := by decide +kernel

private def box5674_14_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba93))).map Grid.toRows)
private def box5674_14_gram138_run32 : Option (Grid 12) := box5674_14_gram138_run32Rows.map Grid.ofRows
private theorem box5674_14_gram138_run32_eq : (box5674_14_gram138_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba93)) = box5674_14_gram138_run32 := by decide +kernel

private def box5674_14_gram138_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b391737192506275905320))).map Grid.toRows)
private def box5674_14_gram138_run40 : Option (Grid 12) := box5674_14_gram138_run40Rows.map Grid.ofRows
private theorem box5674_14_gram138_run40_eq : (box5674_14_gram138_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b391737192506275905320)) = box5674_14_gram138_run40 := by decide +kernel

private def box5674_14_gram138_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7))).map Grid.toRows)
private def box5674_14_gram138_run48 : Option (Grid 12) := box5674_14_gram138_run48Rows.map Grid.ofRows
private theorem box5674_14_gram138_run48_eq : (box5674_14_gram138_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7)) = box5674_14_gram138_run48 := by decide +kernel

private def box5674_14_gram138_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b391737192))).map Grid.toRows)
private def box5674_14_gram138_run56 : Option (Grid 12) := box5674_14_gram138_run56Rows.map Grid.ofRows
private theorem box5674_14_gram138_run56_eq : (box5674_14_gram138_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b391737192)) = box5674_14_gram138_run56 := by decide +kernel

private def box5674_14_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320))).map Grid.toRows)
private def box5674_14_gram138_run64 : Option (Grid 12) := box5674_14_gram138_run64Rows.map Grid.ofRows
private theorem box5674_14_gram138_run64_eq : (box5674_14_gram138_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320)) = box5674_14_gram138_run64 := by decide +kernel

private def box5674_14_gram138_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run64.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b39173))).map Grid.toRows)
private def box5674_14_gram138_run72 : Option (Grid 12) := box5674_14_gram138_run72Rows.map Grid.ofRows
private theorem box5674_14_gram138_run72_eq : (box5674_14_gram138_run64.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b39173)) = box5674_14_gram138_run72 := by decide +kernel

private def box5674_14_gram138_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run72.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b932439140916521))).map Grid.toRows)
private def box5674_14_gram138_run80 : Option (Grid 12) := box5674_14_gram138_run80Rows.map Grid.ofRows
private theorem box5674_14_gram138_run80_eq : (box5674_14_gram138_run72.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b932439140916521)) = box5674_14_gram138_run80 := by decide +kernel

private def box5674_14_gram138_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run80.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b396))).map Grid.toRows)
private def box5674_14_gram138_run88 : Option (Grid 12) := box5674_14_gram138_run88Rows.map Grid.ofRows
private theorem box5674_14_gram138_run88_eq : (box5674_14_gram138_run80.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b396)) = box5674_14_gram138_run88 := by decide +kernel

private def box5674_14_gram138_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram138_run88.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a173))).map Grid.toRows)
private def box5674_14_gram138_run96 : Option (Grid 12) := box5674_14_gram138_run96Rows.map Grid.ofRows
private theorem box5674_14_gram138_run96_eq : (box5674_14_gram138_run88.bind (run row5674Orientation.signs 8 0x72a5a295a2b1b184817495b3ba93a173)) = box5674_14_gram138_run96 := by decide +kernel

private theorem box5674_14_gram138_run : box5674_14_gram137_left.bind (run row5674Orientation.signs 104 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b9327590532095ba65a753a7a697a397509795b6b396ba937693b293729390739063b9327590) = box5674_14_gram138_run96 :=
  run_from_eq row5674Orientation.signs 8 96 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b9327590532095ba65a753a7a697a397509795b6b396ba937693b293729390739063b9327590 box5674_14_gram138_run0_eq (run_from_eq row5674Orientation.signs 8 88 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b9327590532095ba65a753a7a697a397509795b6b396 box5674_14_gram138_run8_eq (run_from_eq row5674Orientation.signs 8 80 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b93275905320 box5674_14_gram138_run16_eq (run_from_eq row5674Orientation.signs 8 72 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b396 box5674_14_gram138_run24_eq (run_from_eq row5674Orientation.signs 8 64 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba93 box5674_14_gram138_run32_eq (run_from_eq row5674Orientation.signs 8 56 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b391737192506275905320 box5674_14_gram138_run40_eq (run_from_eq row5674Orientation.signs 8 48 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7 box5674_14_gram138_run48_eq (run_from_eq row5674Orientation.signs 8 40 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b391737192 box5674_14_gram138_run56_eq (run_from_eq row5674Orientation.signs 8 32 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320 box5674_14_gram138_run64_eq (run_from_eq row5674Orientation.signs 8 24 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b39173 box5674_14_gram138_run72_eq (run_from_eq row5674Orientation.signs 8 16 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b932439140916521 box5674_14_gram138_run80_eq (run_from_eq row5674Orientation.signs 8 8 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b396 box5674_14_gram138_run88_eq (box5674_14_gram138_run96_eq))))))))))))

def box5674_14_gram138 : Tree 12 := .close 104 0x72a5a295a2b1b184817495b3ba93a1737192b162b932b430532074b853a7b39672b5b265b062b052b9324391409165217590b470512074b85097b26595b3917371925192b052409165217590b4305320512053a7509772b595b351b3917371925062b0524391409175906520532053a7509772b595b39173719250627590532065a753a7509772a5a29595b3a2b3ba9350627590532065a753a75097b796b39695b353b2b162b0625062b9327590532095ba65a753a7a697a397509795b6b396ba937693b293729390739063b9327590
private theorem box5674_14_gram138_checked : box5674_14_gram138.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram137_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram138_run (by decide +kernel)

private def box5674_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram137_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_14_gram139_run0 : Option (Grid 12) := box5674_14_gram139_run0Rows.map Grid.ofRows
private theorem box5674_14_gram139_run0_eq : (box5674_14_gram137_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_14_gram139_run0 := by decide +kernel

private theorem box5674_14_gram139_run : box5674_14_gram137_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_14_gram139_run0 :=
  box5674_14_gram139_run0_eq

def box5674_14_gram139 : Tree 12 := .close 1 0x9231
private theorem box5674_14_gram139_checked : box5674_14_gram139.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram137_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram139_run (by decide +kernel)

def box5674_14_gram137 : Tree 12 := .split 9 0xa39795b65062b93265a7a6977693b2939063 3 9 (-114536274787847) box5674_14_gram138 box5674_14_gram139
private theorem box5674_14_gram137_checked : box5674_14_gram137.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram136_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram137_run box5674_14_gram137_left_eq box5674_14_gram137_right_eq box5674_14_gram138_checked box5674_14_gram139_checked

private def box5674_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram136_right.bind (run row5674Orientation.signs 8 0xb052403150974391759095baba96b396b062b932b2939173506265a7a697719690767691))).map Grid.toRows)
private def box5674_14_gram140_run0 : Option (Grid 12) := box5674_14_gram140_run0Rows.map Grid.ofRows
private theorem box5674_14_gram140_run0_eq : (box5674_14_gram136_right.bind (run row5674Orientation.signs 8 0xb052403150974391759095baba96b396b062b932b2939173506265a7a697719690767691)) = box5674_14_gram140_run0 := by decide +kernel

private def box5674_14_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram140_run0.bind (run row5674Orientation.signs 8 0xb052403150974391759095baba96b396b062b932))).map Grid.toRows)
private def box5674_14_gram140_run8 : Option (Grid 12) := box5674_14_gram140_run8Rows.map Grid.ofRows
private theorem box5674_14_gram140_run8_eq : (box5674_14_gram140_run0.bind (run row5674Orientation.signs 8 0xb052403150974391759095baba96b396b062b932)) = box5674_14_gram140_run8 := by decide +kernel

private def box5674_14_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram140_run8.bind (run row5674Orientation.signs 2 0xb0524031))).map Grid.toRows)
private def box5674_14_gram140_run16 : Option (Grid 12) := box5674_14_gram140_run16Rows.map Grid.ofRows
private theorem box5674_14_gram140_run16_eq : (box5674_14_gram140_run8.bind (run row5674Orientation.signs 2 0xb0524031)) = box5674_14_gram140_run16 := by decide +kernel

private theorem box5674_14_gram140_run : box5674_14_gram136_right.bind (run row5674Orientation.signs 18 0xb052403150974391759095baba96b396b062b932b2939173506265a7a697719690767691) = box5674_14_gram140_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xb052403150974391759095baba96b396b062b932b2939173506265a7a697719690767691 box5674_14_gram140_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xb052403150974391759095baba96b396b062b932 box5674_14_gram140_run8_eq (box5674_14_gram140_run16_eq))

private def box5674_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram140_run16 0 0 3 9 (-114551494102827) false).map Grid.toRows)
private def box5674_14_gram140_left : Option (Grid 12) := box5674_14_gram140_leftRows.map Grid.ofRows
private theorem box5674_14_gram140_left_eq : splitChild? row5674Orientation.signs box5674_14_gram140_run16 0 0 3 9 (-114551494102827) false = box5674_14_gram140_left := by decide +kernel

private def box5674_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram140_run16 0 0 3 9 (-114551494102827) true).map Grid.toRows)
private def box5674_14_gram140_right : Option (Grid 12) := box5674_14_gram140_rightRows.map Grid.ofRows
private theorem box5674_14_gram140_right_eq : splitChild? row5674Orientation.signs box5674_14_gram140_run16 0 0 3 9 (-114551494102827) true = box5674_14_gram140_right := by decide +kernel

private def box5674_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram140_left.bind (run row5674Orientation.signs 8 0x90747093749290414031729042304310421074b8409772b5b43074b8b05240917590b4305097b796b3967693b0937093917390739063b9324391))).map Grid.toRows)
private def box5674_14_gram141_run0 : Option (Grid 12) := box5674_14_gram141_run0Rows.map Grid.ofRows
private theorem box5674_14_gram141_run0_eq : (box5674_14_gram140_left.bind (run row5674Orientation.signs 8 0x90747093749290414031729042304310421074b8409772b5b43074b8b05240917590b4305097b796b3967693b0937093917390739063b9324391)) = box5674_14_gram141_run0 := by decide +kernel

private def box5674_14_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram141_run0.bind (run row5674Orientation.signs 8 0x90747093749290414031729042304310421074b8409772b5b43074b8b05240917590b4305097b796b396))).map Grid.toRows)
private def box5674_14_gram141_run8 : Option (Grid 12) := box5674_14_gram141_run8Rows.map Grid.ofRows
private theorem box5674_14_gram141_run8_eq : (box5674_14_gram141_run0.bind (run row5674Orientation.signs 8 0x90747093749290414031729042304310421074b8409772b5b43074b8b05240917590b4305097b796b396)) = box5674_14_gram141_run8 := by decide +kernel

private def box5674_14_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram141_run8.bind (run row5674Orientation.signs 8 0x90747093749290414031729042304310421074b8409772b5b430))).map Grid.toRows)
private def box5674_14_gram141_run16 : Option (Grid 12) := box5674_14_gram141_run16Rows.map Grid.ofRows
private theorem box5674_14_gram141_run16_eq : (box5674_14_gram141_run8.bind (run row5674Orientation.signs 8 0x90747093749290414031729042304310421074b8409772b5b430)) = box5674_14_gram141_run16 := by decide +kernel

private def box5674_14_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram141_run16.bind (run row5674Orientation.signs 5 0x90747093749290414031))).map Grid.toRows)
private def box5674_14_gram141_run24 : Option (Grid 12) := box5674_14_gram141_run24Rows.map Grid.ofRows
private theorem box5674_14_gram141_run24_eq : (box5674_14_gram141_run16.bind (run row5674Orientation.signs 5 0x90747093749290414031)) = box5674_14_gram141_run24 := by decide +kernel

private theorem box5674_14_gram141_run : box5674_14_gram140_left.bind (run row5674Orientation.signs 29 0x90747093749290414031729042304310421074b8409772b5b43074b8b05240917590b4305097b796b3967693b0937093917390739063b9324391) = box5674_14_gram141_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x90747093749290414031729042304310421074b8409772b5b43074b8b05240917590b4305097b796b3967693b0937093917390739063b9324391 box5674_14_gram141_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x90747093749290414031729042304310421074b8409772b5b43074b8b05240917590b4305097b796b396 box5674_14_gram141_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x90747093749290414031729042304310421074b8409772b5b430 box5674_14_gram141_run16_eq (box5674_14_gram141_run24_eq)))

def box5674_14_gram141 : Tree 12 := .close 29 0x90747093749290414031729042304310421074b8409772b5b43074b8b05240917590b4305097b796b3967693b0937093917390739063b9324391
private theorem box5674_14_gram141_checked : box5674_14_gram141.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram140_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram141_run (by decide +kernel)

private def box5674_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram140_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_14_gram142_run0 : Option (Grid 12) := box5674_14_gram142_run0Rows.map Grid.ofRows
private theorem box5674_14_gram142_run0_eq : (box5674_14_gram140_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_14_gram142_run0 := by decide +kernel

private theorem box5674_14_gram142_run : box5674_14_gram140_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_14_gram142_run0 :=
  box5674_14_gram142_run0_eq

def box5674_14_gram142 : Tree 12 := .close 1 0x9231
private theorem box5674_14_gram142_checked : box5674_14_gram142.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram142_run (by decide +kernel)

def box5674_14_gram140 : Tree 12 := .split 18 0xb052403150974391759095baba96b396b062b932b2939173506265a7a697719690767691 3 9 (-114551494102827) box5674_14_gram141 box5674_14_gram142
private theorem box5674_14_gram140_checked : box5674_14_gram140.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram136_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram140_run box5674_14_gram140_left_eq box5674_14_gram140_right_eq box5674_14_gram141_checked box5674_14_gram142_checked

def box5674_14_gram136 : Tree 12 := .split 2 0x76939321 7 9 (-51347244694185) box5674_14_gram137 box5674_14_gram140
private theorem box5674_14_gram136_checked : box5674_14_gram136.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram135_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram136_run box5674_14_gram136_left_eq box5674_14_gram136_right_eq box5674_14_gram137_checked box5674_14_gram140_checked

private theorem box5674_14_gram143_run : box5674_14_gram135_right.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram135_right :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram135_right

private def box5674_14_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram135_right 0 0 3 9 (-98710370438704) false).map Grid.toRows)
private def box5674_14_gram143_left : Option (Grid 12) := box5674_14_gram143_leftRows.map Grid.ofRows
private theorem box5674_14_gram143_left_eq : splitChild? row5674Orientation.signs box5674_14_gram135_right 0 0 3 9 (-98710370438704) false = box5674_14_gram143_left := by decide +kernel

private def box5674_14_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram135_right 0 0 3 9 (-98710370438704) true).map Grid.toRows)
private def box5674_14_gram143_right : Option (Grid 12) := box5674_14_gram143_rightRows.map Grid.ofRows
private theorem box5674_14_gram143_right_eq : splitChild? row5674Orientation.signs box5674_14_gram135_right 0 0 3 9 (-98710370438704) true = box5674_14_gram143_right := by decide +kernel

private def box5674_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram143_left.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063))).map Grid.toRows)
private def box5674_14_gram144_run0 : Option (Grid 12) := box5674_14_gram144_run0Rows.map Grid.ofRows
private theorem box5674_14_gram144_run0_eq : (box5674_14_gram143_left.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063)) = box5674_14_gram144_run0 := by decide +kernel

private theorem box5674_14_gram144_run : box5674_14_gram143_left.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063) = box5674_14_gram144_run0 :=
  box5674_14_gram144_run0_eq

private def box5674_14_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram144_run0 0 0 7 9 (-51347244694185) false).map Grid.toRows)
private def box5674_14_gram144_left : Option (Grid 12) := box5674_14_gram144_leftRows.map Grid.ofRows
private theorem box5674_14_gram144_left_eq : splitChild? row5674Orientation.signs box5674_14_gram144_run0 0 0 7 9 (-51347244694185) false = box5674_14_gram144_left := by decide +kernel

private def box5674_14_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram144_run0 0 0 7 9 (-51347244694185) true).map Grid.toRows)
private def box5674_14_gram144_right : Option (Grid 12) := box5674_14_gram144_rightRows.map Grid.ofRows
private theorem box5674_14_gram144_right_eq : splitChild? row5674Orientation.signs box5674_14_gram144_run0 0 0 7 9 (-51347244694185) true = box5674_14_gram144_right := by decide +kernel

private def box5674_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram144_left.bind (run row5674Orientation.signs 2 0xa3977693))).map Grid.toRows)
private def box5674_14_gram145_run0 : Option (Grid 12) := box5674_14_gram145_run0Rows.map Grid.ofRows
private theorem box5674_14_gram145_run0_eq : (box5674_14_gram144_left.bind (run row5674Orientation.signs 2 0xa3977693)) = box5674_14_gram145_run0 := by decide +kernel

private theorem box5674_14_gram145_run : box5674_14_gram144_left.bind (run row5674Orientation.signs 2 0xa3977693) = box5674_14_gram145_run0 :=
  box5674_14_gram145_run0_eq

private def box5674_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram145_run0 0 0 1 9 (89560031916522) false).map Grid.toRows)
private def box5674_14_gram145_left : Option (Grid 12) := box5674_14_gram145_leftRows.map Grid.ofRows
private theorem box5674_14_gram145_left_eq : splitChild? row5674Orientation.signs box5674_14_gram145_run0 0 0 1 9 (89560031916522) false = box5674_14_gram145_left := by decide +kernel

private def box5674_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram145_run0 0 0 1 9 (89560031916522) true).map Grid.toRows)
private def box5674_14_gram145_right : Option (Grid 12) := box5674_14_gram145_rightRows.map Grid.ofRows
private theorem box5674_14_gram145_right_eq : splitChild? row5674Orientation.signs box5674_14_gram145_run0 0 0 1 9 (89560031916522) true = box5674_14_gram145_right := by decide +kernel

private def box5674_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram145_left.bind (run row5674Orientation.signs 8 0x4021b496649242914230421043914091))).map Grid.toRows)
private def box5674_14_gram146_run0 : Option (Grid 12) := box5674_14_gram146_run0Rows.map Grid.ofRows
private theorem box5674_14_gram146_run0_eq : (box5674_14_gram145_left.bind (run row5674Orientation.signs 8 0x4021b496649242914230421043914091)) = box5674_14_gram146_run0 := by decide +kernel

private theorem box5674_14_gram146_run : box5674_14_gram145_left.bind (run row5674Orientation.signs 8 0x4021b496649242914230421043914091) = box5674_14_gram146_run0 :=
  box5674_14_gram146_run0_eq

private def box5674_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram146_run0 0 0 3 9 (-114426663055675) false).map Grid.toRows)
private def box5674_14_gram146_left : Option (Grid 12) := box5674_14_gram146_leftRows.map Grid.ofRows
private theorem box5674_14_gram146_left_eq : splitChild? row5674Orientation.signs box5674_14_gram146_run0 0 0 3 9 (-114426663055675) false = box5674_14_gram146_left := by decide +kernel

private def box5674_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram146_run0 0 0 3 9 (-114426663055675) true).map Grid.toRows)
private def box5674_14_gram146_right : Option (Grid 12) := box5674_14_gram146_rightRows.map Grid.ofRows
private theorem box5674_14_gram146_right_eq : splitChild? row5674Orientation.signs box5674_14_gram146_run0 0 0 3 9 (-114426663055675) true = box5674_14_gram146_right := by decide +kernel

private def box5674_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram146_left.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b43074b8b796b39676939063b4324391))).map Grid.toRows)
private def box5674_14_gram147_run0 : Option (Grid 12) := box5674_14_gram147_run0Rows.map Grid.ofRows
private theorem box5674_14_gram147_run0_eq : (box5674_14_gram146_left.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b43074b8b796b39676939063b4324391)) = box5674_14_gram147_run0 := by decide +kernel

private def box5674_14_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram147_run0.bind (run row5674Orientation.signs 7 0x9074709340919041749074b84097))).map Grid.toRows)
private def box5674_14_gram147_run8 : Option (Grid 12) := box5674_14_gram147_run8Rows.map Grid.ofRows
private theorem box5674_14_gram147_run8_eq : (box5674_14_gram147_run0.bind (run row5674Orientation.signs 7 0x9074709340919041749074b84097)) = box5674_14_gram147_run8 := by decide +kernel

private theorem box5674_14_gram147_run : box5674_14_gram146_left.bind (run row5674Orientation.signs 15 0x9074709340919041749074b84097b43074b8b796b39676939063b4324391) = box5674_14_gram147_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x9074709340919041749074b84097b43074b8b796b39676939063b4324391 box5674_14_gram147_run0_eq (box5674_14_gram147_run8_eq)

def box5674_14_gram147 : Tree 12 := .close 15 0x9074709340919041749074b84097b43074b8b796b39676939063b4324391
private theorem box5674_14_gram147_checked : box5674_14_gram147.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram146_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram147_run (by decide +kernel)

private def box5674_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram146_right.bind (run row5674Orientation.signs 8 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b93275907490213095ba74b8a397b796b496b3963296ba937693b293729392639063b932))).map Grid.toRows)
private def box5674_14_gram148_run0 : Option (Grid 12) := box5674_14_gram148_run0Rows.map Grid.ofRows
private theorem box5674_14_gram148_run0_eq : (box5674_14_gram146_right.bind (run row5674Orientation.signs 8 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b93275907490213095ba74b8a397b796b496b3963296ba937693b293729392639063b932)) = box5674_14_gram148_run0 := by decide +kernel

private def box5674_14_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram148_run0.bind (run row5674Orientation.signs 8 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b93275907490213095ba74b8a397b796b496b396))).map Grid.toRows)
private def box5674_14_gram148_run8 : Option (Grid 12) := box5674_14_gram148_run8Rows.map Grid.ofRows
private theorem box5674_14_gram148_run8_eq : (box5674_14_gram148_run0.bind (run row5674Orientation.signs 8 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b93275907490213095ba74b8a397b796b496b396)) = box5674_14_gram148_run8 := by decide +kernel

private def box5674_14_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram148_run8.bind (run row5674Orientation.signs 8 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b9327590))).map Grid.toRows)
private def box5674_14_gram148_run16 : Option (Grid 12) := box5674_14_gram148_run16Rows.map Grid.ofRows
private theorem box5674_14_gram148_run16_eq : (box5674_14_gram148_run8.bind (run row5674Orientation.signs 8 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b9327590)) = box5674_14_gram148_run16 := by decide +kernel

private def box5674_14_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram148_run16.bind (run row5674Orientation.signs 8 0xba2121303210a1b8a8b73297b79672a5a295b1948174))).map Grid.toRows)
private def box5674_14_gram148_run24 : Option (Grid 12) := box5674_14_gram148_run24Rows.map Grid.ofRows
private theorem box5674_14_gram148_run24_eq : (box5674_14_gram148_run16.bind (run row5674Orientation.signs 8 0xba2121303210a1b8a8b73297b79672a5a295b1948174)) = box5674_14_gram148_run24 := by decide +kernel

private def box5674_14_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram148_run24.bind (run row5674Orientation.signs 3 0xba2121303210))).map Grid.toRows)
private def box5674_14_gram148_run32 : Option (Grid 12) := box5674_14_gram148_run32Rows.map Grid.ofRows
private theorem box5674_14_gram148_run32_eq : (box5674_14_gram148_run24.bind (run row5674Orientation.signs 3 0xba2121303210)) = box5674_14_gram148_run32 := by decide +kernel

private theorem box5674_14_gram148_run : box5674_14_gram146_right.bind (run row5674Orientation.signs 35 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b93275907490213095ba74b8a397b796b496b3963296ba937693b293729392639063b932) = box5674_14_gram148_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b93275907490213095ba74b8a397b796b496b3963296ba937693b293729392639063b932 box5674_14_gram148_run0_eq (run_from_eq row5674Orientation.signs 8 19 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b93275907490213095ba74b8a397b796b496b396 box5674_14_gram148_run8_eq (run_from_eq row5674Orientation.signs 8 11 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b9327590 box5674_14_gram148_run16_eq (run_from_eq row5674Orientation.signs 8 3 0xba2121303210a1b8a8b73297b79672a5a295b1948174 box5674_14_gram148_run24_eq (box5674_14_gram148_run32_eq))))

def box5674_14_gram148 : Tree 12 := .close 35 0xba2121303210a1b8a8b73297b79672a5a295b1948174a2b3ba93a17392637192b162b93275907490213095ba74b8a397b796b496b3963296ba937693b293729392639063b932
private theorem box5674_14_gram148_checked : box5674_14_gram148.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram146_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram148_run (by decide +kernel)

def box5674_14_gram146 : Tree 12 := .split 8 0x4021b496649242914230421043914091 3 9 (-114426663055675) box5674_14_gram147 box5674_14_gram148
private theorem box5674_14_gram146_checked : box5674_14_gram146.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram145_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram146_run box5674_14_gram146_left_eq box5674_14_gram146_right_eq box5674_14_gram147_checked box5674_14_gram148_checked

private def box5674_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram145_right.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b796b0317490b396b194b062b932b2914021b194b162b9324291b4304210439140919261))).map Grid.toRows)
private def box5674_14_gram149_run0 : Option (Grid 12) := box5674_14_gram149_run0Rows.map Grid.ofRows
private theorem box5674_14_gram149_run0_eq : (box5674_14_gram145_right.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b796b0317490b396b194b062b932b2914021b194b162b9324291b4304210439140919261)) = box5674_14_gram149_run0 := by decide +kernel

private def box5674_14_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram149_run0.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b796b0317490b396b194b062b932b2914021b194))).map Grid.toRows)
private def box5674_14_gram149_run8 : Option (Grid 12) := box5674_14_gram149_run8Rows.map Grid.ofRows
private theorem box5674_14_gram149_run8_eq : (box5674_14_gram149_run0.bind (run row5674Orientation.signs 8 0x90414097907474b8b430b796b0317490b396b194b062b932b2914021b194)) = box5674_14_gram149_run8 := by decide +kernel

private def box5674_14_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram149_run8.bind (run row5674Orientation.signs 7 0x90414097907474b8b430b796b031))).map Grid.toRows)
private def box5674_14_gram149_run16 : Option (Grid 12) := box5674_14_gram149_run16Rows.map Grid.ofRows
private theorem box5674_14_gram149_run16_eq : (box5674_14_gram149_run8.bind (run row5674Orientation.signs 7 0x90414097907474b8b430b796b031)) = box5674_14_gram149_run16 := by decide +kernel

private theorem box5674_14_gram149_run : box5674_14_gram145_right.bind (run row5674Orientation.signs 23 0x90414097907474b8b430b796b0317490b396b194b062b932b2914021b194b162b9324291b4304210439140919261) = box5674_14_gram149_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x90414097907474b8b430b796b0317490b396b194b062b932b2914021b194b162b9324291b4304210439140919261 box5674_14_gram149_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x90414097907474b8b430b796b0317490b396b194b062b932b2914021b194 box5674_14_gram149_run8_eq (box5674_14_gram149_run16_eq))

def box5674_14_gram149 : Tree 12 := .close 23 0x90414097907474b8b430b796b0317490b396b194b062b932b2914021b194b162b9324291b4304210439140919261
private theorem box5674_14_gram149_checked : box5674_14_gram149.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram145_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram149_run (by decide +kernel)

def box5674_14_gram145 : Tree 12 := .split 2 0xa3977693 1 9 (89560031916522) box5674_14_gram146 box5674_14_gram149
private theorem box5674_14_gram145_checked : box5674_14_gram145.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram144_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram145_run box5674_14_gram145_left_eq box5674_14_gram145_right_eq box5674_14_gram146_checked box5674_14_gram149_checked

private def box5674_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram144_right.bind (run row5674Orientation.signs 8 0x72b5759095baba965062729065a7a697b79676939073))).map Grid.toRows)
private def box5674_14_gram150_run0 : Option (Grid 12) := box5674_14_gram150_run0Rows.map Grid.ofRows
private theorem box5674_14_gram150_run0_eq : (box5674_14_gram144_right.bind (run row5674Orientation.signs 8 0x72b5759095baba965062729065a7a697b79676939073)) = box5674_14_gram150_run0 := by decide +kernel

private def box5674_14_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram150_run0.bind (run row5674Orientation.signs 3 0x72b5759095ba))).map Grid.toRows)
private def box5674_14_gram150_run8 : Option (Grid 12) := box5674_14_gram150_run8Rows.map Grid.ofRows
private theorem box5674_14_gram150_run8_eq : (box5674_14_gram150_run0.bind (run row5674Orientation.signs 3 0x72b5759095ba)) = box5674_14_gram150_run8 := by decide +kernel

private theorem box5674_14_gram150_run : box5674_14_gram144_right.bind (run row5674Orientation.signs 11 0x72b5759095baba965062729065a7a697b79676939073) = box5674_14_gram150_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x72b5759095baba965062729065a7a697b79676939073 box5674_14_gram150_run0_eq (box5674_14_gram150_run8_eq)

private def box5674_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram150_run8 0 0 1 9 (89560031916522) false).map Grid.toRows)
private def box5674_14_gram150_left : Option (Grid 12) := box5674_14_gram150_leftRows.map Grid.ofRows
private theorem box5674_14_gram150_left_eq : splitChild? row5674Orientation.signs box5674_14_gram150_run8 0 0 1 9 (89560031916522) false = box5674_14_gram150_left := by decide +kernel

private def box5674_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram150_run8 0 0 1 9 (89560031916522) true).map Grid.toRows)
private def box5674_14_gram150_right : Option (Grid 12) := box5674_14_gram150_rightRows.map Grid.ofRows
private theorem box5674_14_gram150_right_eq : splitChild? row5674Orientation.signs box5674_14_gram150_run8 0 0 1 9 (89560031916522) true = box5674_14_gram150_right := by decide +kernel

private def box5674_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram150_left.bind (run row5674Orientation.signs 8 0x421042974097729474b8b4966492429174904230421043914091))).map Grid.toRows)
private def box5674_14_gram151_run0 : Option (Grid 12) := box5674_14_gram151_run0Rows.map Grid.ofRows
private theorem box5674_14_gram151_run0_eq : (box5674_14_gram150_left.bind (run row5674Orientation.signs 8 0x421042974097729474b8b4966492429174904230421043914091)) = box5674_14_gram151_run0 := by decide +kernel

private def box5674_14_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram151_run0.bind (run row5674Orientation.signs 5 0x421042974097729474b8))).map Grid.toRows)
private def box5674_14_gram151_run8 : Option (Grid 12) := box5674_14_gram151_run8Rows.map Grid.ofRows
private theorem box5674_14_gram151_run8_eq : (box5674_14_gram151_run0.bind (run row5674Orientation.signs 5 0x421042974097729474b8)) = box5674_14_gram151_run8 := by decide +kernel

private theorem box5674_14_gram151_run : box5674_14_gram150_left.bind (run row5674Orientation.signs 13 0x421042974097729474b8b4966492429174904230421043914091) = box5674_14_gram151_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x421042974097729474b8b4966492429174904230421043914091 box5674_14_gram151_run0_eq (box5674_14_gram151_run8_eq)

def box5674_14_gram151 : Tree 12 := .close 13 0x421042974097729474b8b4966492429174904230421043914091
private theorem box5674_14_gram151_checked : box5674_14_gram151.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram150_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram151_run (by decide +kernel)

private def box5674_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram150_right.bind (run row5674Orientation.signs 8 0x7094402174b8b4966492b9324291421040919261))).map Grid.toRows)
private def box5674_14_gram152_run0 : Option (Grid 12) := box5674_14_gram152_run0Rows.map Grid.ofRows
private theorem box5674_14_gram152_run0_eq : (box5674_14_gram150_right.bind (run row5674Orientation.signs 8 0x7094402174b8b4966492b9324291421040919261)) = box5674_14_gram152_run0 := by decide +kernel

private def box5674_14_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram152_run0.bind (run row5674Orientation.signs 2 0x70944021))).map Grid.toRows)
private def box5674_14_gram152_run8 : Option (Grid 12) := box5674_14_gram152_run8Rows.map Grid.ofRows
private theorem box5674_14_gram152_run8_eq : (box5674_14_gram152_run0.bind (run row5674Orientation.signs 2 0x70944021)) = box5674_14_gram152_run8 := by decide +kernel

private theorem box5674_14_gram152_run : box5674_14_gram150_right.bind (run row5674Orientation.signs 10 0x7094402174b8b4966492b9324291421040919261) = box5674_14_gram152_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x7094402174b8b4966492b9324291421040919261 box5674_14_gram152_run0_eq (box5674_14_gram152_run8_eq)

def box5674_14_gram152 : Tree 12 := .close 10 0x7094402174b8b4966492b9324291421040919261
private theorem box5674_14_gram152_checked : box5674_14_gram152.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram150_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram152_run (by decide +kernel)

def box5674_14_gram150 : Tree 12 := .split 11 0x72b5759095baba965062729065a7a697b79676939073 1 9 (89560031916522) box5674_14_gram151 box5674_14_gram152
private theorem box5674_14_gram150_checked : box5674_14_gram150.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram144_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram150_run box5674_14_gram150_left_eq box5674_14_gram150_right_eq box5674_14_gram151_checked box5674_14_gram152_checked

def box5674_14_gram144 : Tree 12 := .split 5 0xb396b062b932b2939063 7 9 (-51347244694185) box5674_14_gram145 box5674_14_gram150
private theorem box5674_14_gram144_checked : box5674_14_gram144.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram143_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram144_run box5674_14_gram144_left_eq box5674_14_gram144_right_eq box5674_14_gram145_checked box5674_14_gram150_checked

private def box5674_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram143_right.bind (run row5674Orientation.signs 6 0xb095b9323296b2939263b932))).map Grid.toRows)
private def box5674_14_gram153_run0 : Option (Grid 12) := box5674_14_gram153_run0Rows.map Grid.ofRows
private theorem box5674_14_gram153_run0_eq : (box5674_14_gram143_right.bind (run row5674Orientation.signs 6 0xb095b9323296b2939263b932)) = box5674_14_gram153_run0 := by decide +kernel

private theorem box5674_14_gram153_run : box5674_14_gram143_right.bind (run row5674Orientation.signs 6 0xb095b9323296b2939263b932) = box5674_14_gram153_run0 :=
  box5674_14_gram153_run0_eq

def box5674_14_gram153 : Tree 12 := .close 6 0xb095b9323296b2939263b932
private theorem box5674_14_gram153_checked : box5674_14_gram153.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram143_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram153_run (by decide +kernel)

def box5674_14_gram143 : Tree 12 := .split 0 0x0 3 9 (-98710370438704) box5674_14_gram144 box5674_14_gram153
private theorem box5674_14_gram143_checked : box5674_14_gram143.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram135_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram143_run box5674_14_gram143_left_eq box5674_14_gram143_right_eq box5674_14_gram144_checked box5674_14_gram153_checked

def box5674_14_gram135 : Tree 12 := .split 0 0x0 1 9 (69851712734813) box5674_14_gram136 box5674_14_gram143
private theorem box5674_14_gram135_checked : box5674_14_gram135.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram107_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram135_run box5674_14_gram135_left_eq box5674_14_gram135_right_eq box5674_14_gram136_checked box5674_14_gram143_checked

def box5674_14_gram107 : Tree 12 := .split 14 0x93626032532032102130321021303210506260322130321021303296 7 9 (-73916127129659) box5674_14_gram108 box5674_14_gram135
theorem box5674_14_gram107_checked : box5674_14_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram107_run box5674_14_gram107_left_eq box5674_14_gram107_right_eq box5674_14_gram108_checked box5674_14_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
