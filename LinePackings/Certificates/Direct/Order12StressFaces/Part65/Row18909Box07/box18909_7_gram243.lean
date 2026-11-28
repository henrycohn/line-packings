module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram242_left.bind (run row18909Orientation.signs 1 0x9251))).map Grid.toRows)
private def box18909_7_gram243_run0 : Option (Grid 12) := box18909_7_gram243_run0Rows.map Grid.ofRows
private theorem box18909_7_gram243_run0_eq : (box18909_7_gram242_left.bind (run row18909Orientation.signs 1 0x9251)) = box18909_7_gram243_run0 := by decide +kernel

private theorem box18909_7_gram243_run : box18909_7_gram242_left.bind (run row18909Orientation.signs 1 0x9251) = box18909_7_gram243_run0 :=
  box18909_7_gram243_run0_eq

private def box18909_7_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram243_run0 0 0 3 9 (-71180489354969) false).map Grid.toRows)
private def box18909_7_gram243_left : Option (Grid 12) := box18909_7_gram243_leftRows.map Grid.ofRows
private theorem box18909_7_gram243_left_eq : splitChild? row18909Orientation.signs box18909_7_gram243_run0 0 0 3 9 (-71180489354969) false = box18909_7_gram243_left := by decide +kernel

private def box18909_7_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram243_run0 0 0 3 9 (-71180489354969) true).map Grid.toRows)
private def box18909_7_gram243_right : Option (Grid 12) := box18909_7_gram243_rightRows.map Grid.ofRows
private theorem box18909_7_gram243_right_eq : splitChild? row18909Orientation.signs box18909_7_gram243_run0 0 0 3 9 (-71180489354969) true = box18909_7_gram243_right := by decide +kernel

private theorem box18909_7_gram244_run : box18909_7_gram243_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram243_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram243_left

private def box18909_7_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram243_left 0 0 5 9 (162113372253629) false).map Grid.toRows)
private def box18909_7_gram244_left : Option (Grid 12) := box18909_7_gram244_leftRows.map Grid.ofRows
private theorem box18909_7_gram244_left_eq : splitChild? row18909Orientation.signs box18909_7_gram243_left 0 0 5 9 (162113372253629) false = box18909_7_gram244_left := by decide +kernel

private def box18909_7_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram243_left 0 0 5 9 (162113372253629) true).map Grid.toRows)
private def box18909_7_gram244_right : Option (Grid 12) := box18909_7_gram244_rightRows.map Grid.ofRows
private theorem box18909_7_gram244_right_eq : splitChild? row18909Orientation.signs box18909_7_gram243_left 0 0 5 9 (162113372253629) true = box18909_7_gram244_right := by decide +kernel

private def box18909_7_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram244_left.bind (run row18909Orientation.signs 31 0xa397a195a971a951a195a971a951a195a971a9513210a195a971a95121303210a195a971a95121303210a195a971a951a195a971a951a195a951a1952195))).map Grid.toRows)
private def box18909_7_gram245_run0 : Option (Grid 12) := box18909_7_gram245_run0Rows.map Grid.ofRows
private theorem box18909_7_gram245_run0_eq : (box18909_7_gram244_left.bind (run row18909Orientation.signs 31 0xa397a195a971a951a195a971a951a195a971a9513210a195a971a95121303210a195a971a95121303210a195a971a951a195a971a951a195a951a1952195)) = box18909_7_gram245_run0 := by decide +kernel

private theorem box18909_7_gram245_run : box18909_7_gram244_left.bind (run row18909Orientation.signs 31 0xa397a195a971a951a195a971a951a195a971a9513210a195a971a95121303210a195a971a95121303210a195a971a951a195a971a951a195a951a1952195) = box18909_7_gram245_run0 :=
  box18909_7_gram245_run0_eq

private def box18909_7_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram245_run0 0 0 1 9 (51736125059987) false).map Grid.toRows)
private def box18909_7_gram245_left : Option (Grid 12) := box18909_7_gram245_leftRows.map Grid.ofRows
private theorem box18909_7_gram245_left_eq : splitChild? row18909Orientation.signs box18909_7_gram245_run0 0 0 1 9 (51736125059987) false = box18909_7_gram245_left := by decide +kernel

private def box18909_7_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram245_run0 0 0 1 9 (51736125059987) true).map Grid.toRows)
private def box18909_7_gram245_right : Option (Grid 12) := box18909_7_gram245_rightRows.map Grid.ofRows
private theorem box18909_7_gram245_right_eq : splitChild? row18909Orientation.signs box18909_7_gram245_run0 0 0 1 9 (51736125059987) true = box18909_7_gram245_right := by decide +kernel

private def box18909_7_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram245_left.bind (run row18909Orientation.signs 6 0x91a5a973a352a29132919251))).map Grid.toRows)
private def box18909_7_gram246_run0 : Option (Grid 12) := box18909_7_gram246_run0Rows.map Grid.ofRows
private theorem box18909_7_gram246_run0_eq : (box18909_7_gram245_left.bind (run row18909Orientation.signs 6 0x91a5a973a352a29132919251)) = box18909_7_gram246_run0 := by decide +kernel

private theorem box18909_7_gram246_run : box18909_7_gram245_left.bind (run row18909Orientation.signs 6 0x91a5a973a352a29132919251) = box18909_7_gram246_run0 :=
  box18909_7_gram246_run0_eq

def box18909_7_gram246 : Tree 12 := .close 6 0x91a5a973a352a29132919251
private theorem box18909_7_gram246_checked : box18909_7_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram245_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram246_run (by decide +kernel)

private def box18909_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram245_right.bind (run row18909Orientation.signs 12 0x3251213032a5a291a971a397a195a951a195a971a9519251))).map Grid.toRows)
private def box18909_7_gram247_run0 : Option (Grid 12) := box18909_7_gram247_run0Rows.map Grid.ofRows
private theorem box18909_7_gram247_run0_eq : (box18909_7_gram245_right.bind (run row18909Orientation.signs 12 0x3251213032a5a291a971a397a195a951a195a971a9519251)) = box18909_7_gram247_run0 := by decide +kernel

private theorem box18909_7_gram247_run : box18909_7_gram245_right.bind (run row18909Orientation.signs 12 0x3251213032a5a291a971a397a195a951a195a971a9519251) = box18909_7_gram247_run0 :=
  box18909_7_gram247_run0_eq

def box18909_7_gram247 : Tree 12 := .close 12 0x3251213032a5a291a971a397a195a951a195a971a9519251
private theorem box18909_7_gram247_checked : box18909_7_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram245_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram247_run (by decide +kernel)

def box18909_7_gram245 : Tree 12 := .split 31 0xa397a195a971a951a195a971a951a195a971a9513210a195a971a95121303210a195a971a95121303210a195a971a951a195a971a951a195a951a1952195 1 9 (51736125059987) box18909_7_gram246 box18909_7_gram247
private theorem box18909_7_gram245_checked : box18909_7_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram244_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram245_run box18909_7_gram245_left_eq box18909_7_gram245_right_eq box18909_7_gram246_checked box18909_7_gram247_checked

private def box18909_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram244_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_7_gram248_run0 : Option (Grid 12) := box18909_7_gram248_run0Rows.map Grid.ofRows
private theorem box18909_7_gram248_run0_eq : (box18909_7_gram244_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_7_gram248_run0 := by decide +kernel

private theorem box18909_7_gram248_run : box18909_7_gram244_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_7_gram248_run0 :=
  box18909_7_gram248_run0_eq

def box18909_7_gram248 : Tree 12 := .close 2 0x31202195
private theorem box18909_7_gram248_checked : box18909_7_gram248.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram244_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram248_run (by decide +kernel)

def box18909_7_gram244 : Tree 12 := .split 0 0x0 5 9 (162113372253629) box18909_7_gram245 box18909_7_gram248
private theorem box18909_7_gram244_checked : box18909_7_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram243_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram244_run box18909_7_gram244_left_eq box18909_7_gram244_right_eq box18909_7_gram245_checked box18909_7_gram248_checked

private def box18909_7_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram243_right.bind (run row18909Orientation.signs 7 0x9251923121303210219391323291))).map Grid.toRows)
private def box18909_7_gram249_run0 : Option (Grid 12) := box18909_7_gram249_run0Rows.map Grid.ofRows
private theorem box18909_7_gram249_run0_eq : (box18909_7_gram243_right.bind (run row18909Orientation.signs 7 0x9251923121303210219391323291)) = box18909_7_gram249_run0 := by decide +kernel

private theorem box18909_7_gram249_run : box18909_7_gram243_right.bind (run row18909Orientation.signs 7 0x9251923121303210219391323291) = box18909_7_gram249_run0 :=
  box18909_7_gram249_run0_eq

def box18909_7_gram249 : Tree 12 := .close 7 0x9251923121303210219391323291
private theorem box18909_7_gram249_checked : box18909_7_gram249.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram243_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram249_run (by decide +kernel)

def box18909_7_gram243 : Tree 12 := .split 1 0x9251 3 9 (-71180489354969) box18909_7_gram244 box18909_7_gram249
theorem box18909_7_gram243_checked : box18909_7_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram242_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram243_run box18909_7_gram243_left_eq box18909_7_gram243_right_eq box18909_7_gram244_checked box18909_7_gram249_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
