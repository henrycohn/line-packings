module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram241_left.bind (run row18909Orientation.signs 4 0x9251213032102195))).map Grid.toRows)
private def box18909_15_gram242_run0 : Option (Grid 12) := box18909_15_gram242_run0Rows.map Grid.ofRows
private theorem box18909_15_gram242_run0_eq : (box18909_15_gram241_left.bind (run row18909Orientation.signs 4 0x9251213032102195)) = box18909_15_gram242_run0 := by decide +kernel

private theorem box18909_15_gram242_run : box18909_15_gram241_left.bind (run row18909Orientation.signs 4 0x9251213032102195) = box18909_15_gram242_run0 :=
  box18909_15_gram242_run0_eq

private def box18909_15_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram242_run0 0 0 3 9 (-97309804089542) false).map Grid.toRows)
private def box18909_15_gram242_left : Option (Grid 12) := box18909_15_gram242_leftRows.map Grid.ofRows
private theorem box18909_15_gram242_left_eq : splitChild? row18909Orientation.signs box18909_15_gram242_run0 0 0 3 9 (-97309804089542) false = box18909_15_gram242_left := by decide +kernel

private def box18909_15_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram242_run0 0 0 3 9 (-97309804089542) true).map Grid.toRows)
private def box18909_15_gram242_right : Option (Grid 12) := box18909_15_gram242_rightRows.map Grid.ofRows
private theorem box18909_15_gram242_right_eq : splitChild? row18909Orientation.signs box18909_15_gram242_run0 0 0 3 9 (-97309804089542) true = box18909_15_gram242_right := by decide +kernel

private def box18909_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram242_left.bind (run row18909Orientation.signs 14 0xa397a195a971a951a195a971a951a195a971a195a971a951a1957193))).map Grid.toRows)
private def box18909_15_gram243_run0 : Option (Grid 12) := box18909_15_gram243_run0Rows.map Grid.ofRows
private theorem box18909_15_gram243_run0_eq : (box18909_15_gram242_left.bind (run row18909Orientation.signs 14 0xa397a195a971a951a195a971a951a195a971a195a971a951a1957193)) = box18909_15_gram243_run0 := by decide +kernel

private theorem box18909_15_gram243_run : box18909_15_gram242_left.bind (run row18909Orientation.signs 14 0xa397a195a971a951a195a971a951a195a971a195a971a951a1957193) = box18909_15_gram243_run0 :=
  box18909_15_gram243_run0_eq

private def box18909_15_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram243_run0 0 0 5 9 (118101394998275) false).map Grid.toRows)
private def box18909_15_gram243_left : Option (Grid 12) := box18909_15_gram243_leftRows.map Grid.ofRows
private theorem box18909_15_gram243_left_eq : splitChild? row18909Orientation.signs box18909_15_gram243_run0 0 0 5 9 (118101394998275) false = box18909_15_gram243_left := by decide +kernel

private def box18909_15_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram243_run0 0 0 5 9 (118101394998275) true).map Grid.toRows)
private def box18909_15_gram243_right : Option (Grid 12) := box18909_15_gram243_rightRows.map Grid.ofRows
private theorem box18909_15_gram243_right_eq : splitChild? row18909Orientation.signs box18909_15_gram243_run0 0 0 5 9 (118101394998275) true = box18909_15_gram243_right := by decide +kernel

private def box18909_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram243_left.bind (run row18909Orientation.signs 19 0x10a3a052a031a397a195a253a052a291a951a9313210a3975397a395a1952195a95375a1a951))).map Grid.toRows)
private def box18909_15_gram244_run0 : Option (Grid 12) := box18909_15_gram244_run0Rows.map Grid.ofRows
private theorem box18909_15_gram244_run0_eq : (box18909_15_gram243_left.bind (run row18909Orientation.signs 19 0x10a3a052a031a397a195a253a052a291a951a9313210a3975397a395a1952195a95375a1a951)) = box18909_15_gram244_run0 := by decide +kernel

private theorem box18909_15_gram244_run : box18909_15_gram243_left.bind (run row18909Orientation.signs 19 0x10a3a052a031a397a195a253a052a291a951a9313210a3975397a395a1952195a95375a1a951) = box18909_15_gram244_run0 :=
  box18909_15_gram244_run0_eq

def box18909_15_gram244 : Tree 12 := .close 19 0x10a3a052a031a397a195a253a052a291a951a9313210a3975397a395a1952195a95375a1a951
private theorem box18909_15_gram244_checked : box18909_15_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram243_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram244_run (by decide +kernel)

private def box18909_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram243_right.bind (run row18909Orientation.signs 4 0xa931a397a195a951))).map Grid.toRows)
private def box18909_15_gram245_run0 : Option (Grid 12) := box18909_15_gram245_run0Rows.map Grid.ofRows
private theorem box18909_15_gram245_run0_eq : (box18909_15_gram243_right.bind (run row18909Orientation.signs 4 0xa931a397a195a951)) = box18909_15_gram245_run0 := by decide +kernel

private theorem box18909_15_gram245_run : box18909_15_gram243_right.bind (run row18909Orientation.signs 4 0xa931a397a195a951) = box18909_15_gram245_run0 :=
  box18909_15_gram245_run0_eq

def box18909_15_gram245 : Tree 12 := .close 4 0xa931a397a195a951
private theorem box18909_15_gram245_checked : box18909_15_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram243_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram245_run (by decide +kernel)

def box18909_15_gram243 : Tree 12 := .split 14 0xa397a195a971a951a195a971a951a195a971a195a971a951a1957193 5 9 (118101394998275) box18909_15_gram244 box18909_15_gram245
private theorem box18909_15_gram243_checked : box18909_15_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram242_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram243_run box18909_15_gram243_left_eq box18909_15_gram243_right_eq box18909_15_gram244_checked box18909_15_gram245_checked

private def box18909_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram242_right.bind (run row18909Orientation.signs 21 0x925192312130321021959532913232919251923121303210219591329251923121303210219332919231))).map Grid.toRows)
private def box18909_15_gram246_run0 : Option (Grid 12) := box18909_15_gram246_run0Rows.map Grid.ofRows
private theorem box18909_15_gram246_run0_eq : (box18909_15_gram242_right.bind (run row18909Orientation.signs 21 0x925192312130321021959532913232919251923121303210219591329251923121303210219332919231)) = box18909_15_gram246_run0 := by decide +kernel

private theorem box18909_15_gram246_run : box18909_15_gram242_right.bind (run row18909Orientation.signs 21 0x925192312130321021959532913232919251923121303210219591329251923121303210219332919231) = box18909_15_gram246_run0 :=
  box18909_15_gram246_run0_eq

def box18909_15_gram246 : Tree 12 := .close 21 0x925192312130321021959532913232919251923121303210219591329251923121303210219332919231
private theorem box18909_15_gram246_checked : box18909_15_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram242_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram246_run (by decide +kernel)

def box18909_15_gram242 : Tree 12 := .split 4 0x9251213032102195 3 9 (-97309804089542) box18909_15_gram243 box18909_15_gram246
theorem box18909_15_gram242_checked : box18909_15_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram241_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram242_run box18909_15_gram242_left_eq box18909_15_gram242_right_eq box18909_15_gram243_checked box18909_15_gram246_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
