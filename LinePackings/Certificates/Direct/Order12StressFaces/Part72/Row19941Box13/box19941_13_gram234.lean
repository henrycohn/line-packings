module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram0_right.bind (run row19941Orientation.signs 15 0x753260326571b251823021306320612032107253615360526032b3515021))).map Grid.toRows)
private def box19941_13_gram234_run0 : Option (Grid 12) := box19941_13_gram234_run0Rows.map Grid.ofRows
private theorem box19941_13_gram234_run0_eq : (box19941_13_gram0_right.bind (run row19941Orientation.signs 15 0x753260326571b251823021306320612032107253615360526032b3515021)) = box19941_13_gram234_run0 := by decide +kernel

private theorem box19941_13_gram234_run : box19941_13_gram0_right.bind (run row19941Orientation.signs 15 0x753260326571b251823021306320612032107253615360526032b3515021) = box19941_13_gram234_run0 :=
  box19941_13_gram234_run0_eq

private def box19941_13_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram234_run0 0 0 4 11 (113489523412052) false).map Grid.toRows)
private def box19941_13_gram234_left : Option (Grid 12) := box19941_13_gram234_leftRows.map Grid.ofRows
private theorem box19941_13_gram234_left_eq : splitChild? row19941Orientation.signs box19941_13_gram234_run0 0 0 4 11 (113489523412052) false = box19941_13_gram234_left := by decide +kernel

private def box19941_13_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram234_run0 0 0 4 11 (113489523412052) true).map Grid.toRows)
private def box19941_13_gram234_right : Option (Grid 12) := box19941_13_gram234_rightRows.map Grid.ofRows
private theorem box19941_13_gram234_right_eq : splitChild? row19941Orientation.signs box19941_13_gram234_run0 0 0 4 11 (113489523412052) true = box19941_13_gram234_right := by decide +kernel

private theorem box19941_13_gram235_run : box19941_13_gram234_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram234_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram234_left

private def box19941_13_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram234_left 0 0 3 11 (-80898370204612) false).map Grid.toRows)
private def box19941_13_gram235_left : Option (Grid 12) := box19941_13_gram235_leftRows.map Grid.ofRows
private theorem box19941_13_gram235_left_eq : splitChild? row19941Orientation.signs box19941_13_gram234_left 0 0 3 11 (-80898370204612) false = box19941_13_gram235_left := by decide +kernel

private def box19941_13_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram234_left 0 0 3 11 (-80898370204612) true).map Grid.toRows)
private def box19941_13_gram235_right : Option (Grid 12) := box19941_13_gram235_rightRows.map Grid.ofRows
private theorem box19941_13_gram235_right_eq : splitChild? row19941Orientation.signs box19941_13_gram234_left 0 0 3 11 (-80898370204612) true = box19941_13_gram235_right := by decide +kernel

private theorem box19941_13_gram236_run : box19941_13_gram235_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram235_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram235_left

private def box19941_13_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram235_left 0 0 4 11 (67047317874557) false).map Grid.toRows)
private def box19941_13_gram236_left : Option (Grid 12) := box19941_13_gram236_leftRows.map Grid.ofRows
private theorem box19941_13_gram236_left_eq : splitChild? row19941Orientation.signs box19941_13_gram235_left 0 0 4 11 (67047317874557) false = box19941_13_gram236_left := by decide +kernel

private def box19941_13_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram235_left 0 0 4 11 (67047317874557) true).map Grid.toRows)
private def box19941_13_gram236_right : Option (Grid 12) := box19941_13_gram236_rightRows.map Grid.ofRows
private theorem box19941_13_gram236_right_eq : splitChild? row19941Orientation.signs box19941_13_gram235_left 0 0 4 11 (67047317874557) true = box19941_13_gram236_right := by decide +kernel

private def box19941_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram236_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_13_gram237_run0 : Option (Grid 12) := box19941_13_gram237_run0Rows.map Grid.ofRows
private theorem box19941_13_gram237_run0_eq : (box19941_13_gram236_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_13_gram237_run0 := by decide +kernel

private theorem box19941_13_gram237_run : box19941_13_gram236_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_13_gram237_run0 :=
  box19941_13_gram237_run0_eq

private def box19941_13_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram237_run0 0 0 1 11 (147837706050355) false).map Grid.toRows)
private def box19941_13_gram237_left : Option (Grid 12) := box19941_13_gram237_leftRows.map Grid.ofRows
private theorem box19941_13_gram237_left_eq : splitChild? row19941Orientation.signs box19941_13_gram237_run0 0 0 1 11 (147837706050355) false = box19941_13_gram237_left := by decide +kernel

private def box19941_13_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram237_run0 0 0 1 11 (147837706050355) true).map Grid.toRows)
private def box19941_13_gram237_right : Option (Grid 12) := box19941_13_gram237_rightRows.map Grid.ofRows
private theorem box19941_13_gram237_right_eq : splitChild? row19941Orientation.signs box19941_13_gram237_run0 0 0 1 11 (147837706050355) true = box19941_13_gram237_right := by decide +kernel

private def box19941_13_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram237_left.bind (run row19941Orientation.signs 5 0xa341a2b5a5b143b1b251))).map Grid.toRows)
private def box19941_13_gram238_run0 : Option (Grid 12) := box19941_13_gram238_run0Rows.map Grid.ofRows
private theorem box19941_13_gram238_run0_eq : (box19941_13_gram237_left.bind (run row19941Orientation.signs 5 0xa341a2b5a5b143b1b251)) = box19941_13_gram238_run0 := by decide +kernel

private theorem box19941_13_gram238_run : box19941_13_gram237_left.bind (run row19941Orientation.signs 5 0xa341a2b5a5b143b1b251) = box19941_13_gram238_run0 :=
  box19941_13_gram238_run0_eq

private def box19941_13_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram238_run0 0 0 3 11 (-105025534430209) false).map Grid.toRows)
private def box19941_13_gram238_left : Option (Grid 12) := box19941_13_gram238_leftRows.map Grid.ofRows
private theorem box19941_13_gram238_left_eq : splitChild? row19941Orientation.signs box19941_13_gram238_run0 0 0 3 11 (-105025534430209) false = box19941_13_gram238_left := by decide +kernel

private def box19941_13_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram238_run0 0 0 3 11 (-105025534430209) true).map Grid.toRows)
private def box19941_13_gram238_right : Option (Grid 12) := box19941_13_gram238_rightRows.map Grid.ofRows
private theorem box19941_13_gram238_right_eq : splitChild? row19941Orientation.signs box19941_13_gram238_run0 0 0 3 11 (-105025534430209) true = box19941_13_gram238_right := by decide +kernel

private def box19941_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram238_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram239_run0 : Option (Grid 12) := box19941_13_gram239_run0Rows.map Grid.ofRows
private theorem box19941_13_gram239_run0_eq : (box19941_13_gram238_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram239_run0 := by decide +kernel

private theorem box19941_13_gram239_run : box19941_13_gram238_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram239_run0 :=
  box19941_13_gram239_run0_eq

def box19941_13_gram239 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram239_checked : box19941_13_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram238_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram239_run (by decide +kernel)

private def box19941_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram238_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253))).map Grid.toRows)
private def box19941_13_gram240_run0 : Option (Grid 12) := box19941_13_gram240_run0Rows.map Grid.ofRows
private theorem box19941_13_gram240_run0_eq : (box19941_13_gram238_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253)) = box19941_13_gram240_run0 := by decide +kernel

private theorem box19941_13_gram240_run : box19941_13_gram238_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253) = box19941_13_gram240_run0 :=
  box19941_13_gram240_run0_eq

private def box19941_13_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram240_run0 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram240_left : Option (Grid 12) := box19941_13_gram240_leftRows.map Grid.ofRows
private theorem box19941_13_gram240_left_eq : splitChild? row19941Orientation.signs box19941_13_gram240_run0 0 0 4 11 (43826215105809) false = box19941_13_gram240_left := by decide +kernel

private def box19941_13_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram240_run0 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram240_right : Option (Grid 12) := box19941_13_gram240_rightRows.map Grid.ofRows
private theorem box19941_13_gram240_right_eq : splitChild? row19941Orientation.signs box19941_13_gram240_run0 0 0 4 11 (43826215105809) true = box19941_13_gram240_right := by decide +kernel

private def box19941_13_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram240_left.bind (run row19941Orientation.signs 2 0xa531a1b4))).map Grid.toRows)
private def box19941_13_gram241_run0 : Option (Grid 12) := box19941_13_gram241_run0Rows.map Grid.ofRows
private theorem box19941_13_gram241_run0_eq : (box19941_13_gram240_left.bind (run row19941Orientation.signs 2 0xa531a1b4)) = box19941_13_gram241_run0 := by decide +kernel

private theorem box19941_13_gram241_run : box19941_13_gram240_left.bind (run row19941Orientation.signs 2 0xa531a1b4) = box19941_13_gram241_run0 :=
  box19941_13_gram241_run0_eq

def box19941_13_gram241 : Tree 12 := .close 2 0xa531a1b4
private theorem box19941_13_gram241_checked : box19941_13_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram240_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram241_run (by decide +kernel)

private def box19941_13_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram240_right.bind (run row19941Orientation.signs 1 0xb041))).map Grid.toRows)
private def box19941_13_gram242_run0 : Option (Grid 12) := box19941_13_gram242_run0Rows.map Grid.ofRows
private theorem box19941_13_gram242_run0_eq : (box19941_13_gram240_right.bind (run row19941Orientation.signs 1 0xb041)) = box19941_13_gram242_run0 := by decide +kernel

private theorem box19941_13_gram242_run : box19941_13_gram240_right.bind (run row19941Orientation.signs 1 0xb041) = box19941_13_gram242_run0 :=
  box19941_13_gram242_run0_eq

private def box19941_13_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram242_run0 0 0 1 11 (130663614731203) false).map Grid.toRows)
private def box19941_13_gram242_left : Option (Grid 12) := box19941_13_gram242_leftRows.map Grid.ofRows
private theorem box19941_13_gram242_left_eq : splitChild? row19941Orientation.signs box19941_13_gram242_run0 0 0 1 11 (130663614731203) false = box19941_13_gram242_left := by decide +kernel

private def box19941_13_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram242_run0 0 0 1 11 (130663614731203) true).map Grid.toRows)
private def box19941_13_gram242_right : Option (Grid 12) := box19941_13_gram242_rightRows.map Grid.ofRows
private theorem box19941_13_gram242_right_eq : splitChild? row19941Orientation.signs box19941_13_gram242_run0 0 0 1 11 (130663614731203) true = box19941_13_gram242_right := by decide +kernel

private def box19941_13_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram242_left.bind (run row19941Orientation.signs 13 0xa65374536532a341632075b4b75474536052435150b454b1b051))).map Grid.toRows)
private def box19941_13_gram243_run0 : Option (Grid 12) := box19941_13_gram243_run0Rows.map Grid.ofRows
private theorem box19941_13_gram243_run0_eq : (box19941_13_gram242_left.bind (run row19941Orientation.signs 13 0xa65374536532a341632075b4b75474536052435150b454b1b051)) = box19941_13_gram243_run0 := by decide +kernel

private theorem box19941_13_gram243_run : box19941_13_gram242_left.bind (run row19941Orientation.signs 13 0xa65374536532a341632075b4b75474536052435150b454b1b051) = box19941_13_gram243_run0 :=
  box19941_13_gram243_run0_eq

private def box19941_13_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram243_run0 0 0 3 11 (-92961952317411) false).map Grid.toRows)
private def box19941_13_gram243_left : Option (Grid 12) := box19941_13_gram243_leftRows.map Grid.ofRows
private theorem box19941_13_gram243_left_eq : splitChild? row19941Orientation.signs box19941_13_gram243_run0 0 0 3 11 (-92961952317411) false = box19941_13_gram243_left := by decide +kernel

private def box19941_13_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram243_run0 0 0 3 11 (-92961952317411) true).map Grid.toRows)
private def box19941_13_gram243_right : Option (Grid 12) := box19941_13_gram243_rightRows.map Grid.ofRows
private theorem box19941_13_gram243_right_eq : splitChild? row19941Orientation.signs box19941_13_gram243_run0 0 0 3 11 (-92961952317411) true = box19941_13_gram243_right := by decide +kernel

private def box19941_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram243_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram244_run0 : Option (Grid 12) := box19941_13_gram244_run0Rows.map Grid.ofRows
private theorem box19941_13_gram244_run0_eq : (box19941_13_gram243_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram244_run0 := by decide +kernel

private theorem box19941_13_gram244_run : box19941_13_gram243_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram244_run0 :=
  box19941_13_gram244_run0_eq

def box19941_13_gram244 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram244_checked : box19941_13_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram243_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram244_run (by decide +kernel)

private def box19941_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram243_right.bind (run row19941Orientation.signs 5 0x5362635265a775b4a5b3))).map Grid.toRows)
private def box19941_13_gram245_run0 : Option (Grid 12) := box19941_13_gram245_run0Rows.map Grid.ofRows
private theorem box19941_13_gram245_run0_eq : (box19941_13_gram243_right.bind (run row19941Orientation.signs 5 0x5362635265a775b4a5b3)) = box19941_13_gram245_run0 := by decide +kernel

private theorem box19941_13_gram245_run : box19941_13_gram243_right.bind (run row19941Orientation.signs 5 0x5362635265a775b4a5b3) = box19941_13_gram245_run0 :=
  box19941_13_gram245_run0_eq

def box19941_13_gram245 : Tree 12 := .close 5 0x5362635265a775b4a5b3
private theorem box19941_13_gram245_checked : box19941_13_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram243_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram245_run (by decide +kernel)

def box19941_13_gram243 : Tree 12 := .split 13 0xa65374536532a341632075b4b75474536052435150b454b1b051 3 11 (-92961952317411) box19941_13_gram244 box19941_13_gram245
private theorem box19941_13_gram243_checked : box19941_13_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram242_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram243_run box19941_13_gram243_left_eq box19941_13_gram243_right_eq box19941_13_gram244_checked box19941_13_gram245_checked

private def box19941_13_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram242_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram246_run0 : Option (Grid 12) := box19941_13_gram246_run0Rows.map Grid.ofRows
private theorem box19941_13_gram246_run0_eq : (box19941_13_gram242_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram246_run0 := by decide +kernel

private theorem box19941_13_gram246_run : box19941_13_gram242_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram246_run0 :=
  box19941_13_gram246_run0_eq

def box19941_13_gram246 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram246_checked : box19941_13_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram242_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram246_run (by decide +kernel)

def box19941_13_gram242 : Tree 12 := .split 1 0xb041 1 11 (130663614731203) box19941_13_gram243 box19941_13_gram246
private theorem box19941_13_gram242_checked : box19941_13_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram240_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram242_run box19941_13_gram242_left_eq box19941_13_gram242_right_eq box19941_13_gram243_checked box19941_13_gram246_checked

def box19941_13_gram240 : Tree 12 := .split 4 0xa5b3a532a2b3b253 4 11 (43826215105809) box19941_13_gram241 box19941_13_gram242
private theorem box19941_13_gram240_checked : box19941_13_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram238_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram240_run box19941_13_gram240_left_eq box19941_13_gram240_right_eq box19941_13_gram241_checked box19941_13_gram242_checked

def box19941_13_gram238 : Tree 12 := .split 5 0xa341a2b5a5b143b1b251 3 11 (-105025534430209) box19941_13_gram239 box19941_13_gram240
private theorem box19941_13_gram238_checked : box19941_13_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram237_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram238_run box19941_13_gram238_left_eq box19941_13_gram238_right_eq box19941_13_gram239_checked box19941_13_gram240_checked

private def box19941_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram237_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram247_run0 : Option (Grid 12) := box19941_13_gram247_run0Rows.map Grid.ofRows
private theorem box19941_13_gram247_run0_eq : (box19941_13_gram237_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram247_run0 := by decide +kernel

private theorem box19941_13_gram247_run : box19941_13_gram237_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram247_run0 :=
  box19941_13_gram247_run0_eq

def box19941_13_gram247 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram247_checked : box19941_13_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram237_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram247_run (by decide +kernel)

def box19941_13_gram237 : Tree 12 := .split 1 0xa1b4 1 11 (147837706050355) box19941_13_gram238 box19941_13_gram247
private theorem box19941_13_gram237_checked : box19941_13_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram236_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram237_run box19941_13_gram237_left_eq box19941_13_gram237_right_eq box19941_13_gram238_checked box19941_13_gram247_checked

private def box19941_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram236_right.bind (run row19941Orientation.signs 2 0xb251b153))).map Grid.toRows)
private def box19941_13_gram248_run0 : Option (Grid 12) := box19941_13_gram248_run0Rows.map Grid.ofRows
private theorem box19941_13_gram248_run0_eq : (box19941_13_gram236_right.bind (run row19941Orientation.signs 2 0xb251b153)) = box19941_13_gram248_run0 := by decide +kernel

private theorem box19941_13_gram248_run : box19941_13_gram236_right.bind (run row19941Orientation.signs 2 0xb251b153) = box19941_13_gram248_run0 :=
  box19941_13_gram248_run0_eq

private def box19941_13_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram248_run0 0 0 1 11 (146094215882353) false).map Grid.toRows)
private def box19941_13_gram248_left : Option (Grid 12) := box19941_13_gram248_leftRows.map Grid.ofRows
private theorem box19941_13_gram248_left_eq : splitChild? row19941Orientation.signs box19941_13_gram248_run0 0 0 1 11 (146094215882353) false = box19941_13_gram248_left := by decide +kernel

private def box19941_13_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram248_run0 0 0 1 11 (146094215882353) true).map Grid.toRows)
private def box19941_13_gram248_right : Option (Grid 12) := box19941_13_gram248_rightRows.map Grid.ofRows
private theorem box19941_13_gram248_right_eq : splitChild? row19941Orientation.signs box19941_13_gram248_run0 0 0 1 11 (146094215882353) true = box19941_13_gram248_right := by decide +kernel

private def box19941_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram248_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731))).map Grid.toRows)
private def box19941_13_gram249_run0 : Option (Grid 12) := box19941_13_gram249_run0Rows.map Grid.ofRows
private theorem box19941_13_gram249_run0_eq : (box19941_13_gram248_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731)) = box19941_13_gram249_run0 := by decide +kernel

private theorem box19941_13_gram249_run : box19941_13_gram248_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731) = box19941_13_gram249_run0 :=
  box19941_13_gram249_run0_eq

private def box19941_13_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram249_run0 0 0 4 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram249_left : Option (Grid 12) := box19941_13_gram249_leftRows.map Grid.ofRows
private theorem box19941_13_gram249_left_eq : splitChild? row19941Orientation.signs box19941_13_gram249_run0 0 0 4 11 (90268420643304) false = box19941_13_gram249_left := by decide +kernel

private def box19941_13_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram249_run0 0 0 4 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram249_right : Option (Grid 12) := box19941_13_gram249_rightRows.map Grid.ofRows
private theorem box19941_13_gram249_right_eq : splitChild? row19941Orientation.signs box19941_13_gram249_run0 0 0 4 11 (90268420643304) true = box19941_13_gram249_right := by decide +kernel

private def box19941_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram249_left.bind (run row19941Orientation.signs 2 0x75b470b4))).map Grid.toRows)
private def box19941_13_gram250_run0 : Option (Grid 12) := box19941_13_gram250_run0Rows.map Grid.ofRows
private theorem box19941_13_gram250_run0_eq : (box19941_13_gram249_left.bind (run row19941Orientation.signs 2 0x75b470b4)) = box19941_13_gram250_run0 := by decide +kernel

private theorem box19941_13_gram250_run : box19941_13_gram249_left.bind (run row19941Orientation.signs 2 0x75b470b4) = box19941_13_gram250_run0 :=
  box19941_13_gram250_run0_eq

private def box19941_13_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram250_run0 0 0 1 11 (129791869647202) false).map Grid.toRows)
private def box19941_13_gram250_left : Option (Grid 12) := box19941_13_gram250_leftRows.map Grid.ofRows
private theorem box19941_13_gram250_left_eq : splitChild? row19941Orientation.signs box19941_13_gram250_run0 0 0 1 11 (129791869647202) false = box19941_13_gram250_left := by decide +kernel

private def box19941_13_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram250_run0 0 0 1 11 (129791869647202) true).map Grid.toRows)
private def box19941_13_gram250_right : Option (Grid 12) := box19941_13_gram250_rightRows.map Grid.ofRows
private theorem box19941_13_gram250_right_eq : splitChild? row19941Orientation.signs box19941_13_gram250_run0 0 0 1 11 (129791869647202) true = box19941_13_gram250_right := by decide +kernel

private def box19941_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram250_left.bind (run row19941Orientation.signs 32 0x327663a5a675a375a5b3a563a653725353626532b34165a7637575b4a632653274ba43baa276637575b4b754a2b3a653b25372536532b341a341632074ba43ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341))).map Grid.toRows)
private def box19941_13_gram251_run0 : Option (Grid 12) := box19941_13_gram251_run0Rows.map Grid.ofRows
private theorem box19941_13_gram251_run0_eq : (box19941_13_gram250_left.bind (run row19941Orientation.signs 32 0x327663a5a675a375a5b3a563a653725353626532b34165a7637575b4a632653274ba43baa276637575b4b754a2b3a653b25372536532b341a341632074ba43ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341)) = box19941_13_gram251_run0 := by decide +kernel

private def box19941_13_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram251_run0.bind (run row19941Orientation.signs 13 0x327663a5a675a375a5b3a563a653725353626532b34165a76375))).map Grid.toRows)
private def box19941_13_gram251_run32 : Option (Grid 12) := box19941_13_gram251_run32Rows.map Grid.ofRows
private theorem box19941_13_gram251_run32_eq : (box19941_13_gram251_run0.bind (run row19941Orientation.signs 13 0x327663a5a675a375a5b3a563a653725353626532b34165a76375)) = box19941_13_gram251_run32 := by decide +kernel

private theorem box19941_13_gram251_run : box19941_13_gram250_left.bind (run row19941Orientation.signs 45 0x327663a5a675a375a5b3a563a653725353626532b34165a7637575b4a632653274ba43baa276637575b4b754a2b3a653b25372536532b341a341632074ba43ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341) = box19941_13_gram251_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x327663a5a675a375a5b3a563a653725353626532b34165a7637575b4a632653274ba43baa276637575b4b754a2b3a653b25372536532b341a341632074ba43ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341 box19941_13_gram251_run0_eq (box19941_13_gram251_run32_eq)

def box19941_13_gram251 : Tree 12 := .close 45 0x327663a5a675a375a5b3a563a653725353626532b34165a7637575b4a632653274ba43baa276637575b4b754a2b3a653b25372536532b341a341632074ba43ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341
private theorem box19941_13_gram251_checked : box19941_13_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram250_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram251_run (by decide +kernel)

private def box19941_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram250_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram252_run0 : Option (Grid 12) := box19941_13_gram252_run0Rows.map Grid.ofRows
private theorem box19941_13_gram252_run0_eq : (box19941_13_gram250_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram252_run0 := by decide +kernel

private theorem box19941_13_gram252_run : box19941_13_gram250_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram252_run0 :=
  box19941_13_gram252_run0_eq

def box19941_13_gram252 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram252_checked : box19941_13_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram250_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram252_run (by decide +kernel)

def box19941_13_gram250 : Tree 12 := .split 2 0x75b470b4 1 11 (129791869647202) box19941_13_gram251 box19941_13_gram252
private theorem box19941_13_gram250_checked : box19941_13_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram249_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram250_run box19941_13_gram250_left_eq box19941_13_gram250_right_eq box19941_13_gram251_checked box19941_13_gram252_checked

private def box19941_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram249_right.bind (run row19941Orientation.signs 9 0x74bab6a7a674b74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_13_gram253_run0 : Option (Grid 12) := box19941_13_gram253_run0Rows.map Grid.ofRows
private theorem box19941_13_gram253_run0_eq : (box19941_13_gram249_right.bind (run row19941Orientation.signs 9 0x74bab6a7a674b74174bab74174bab74174ba)) = box19941_13_gram253_run0 := by decide +kernel

private theorem box19941_13_gram253_run : box19941_13_gram249_right.bind (run row19941Orientation.signs 9 0x74bab6a7a674b74174bab74174bab74174ba) = box19941_13_gram253_run0 :=
  box19941_13_gram253_run0_eq

private def box19941_13_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram253_run0 0 0 1 11 (129791869647202) false).map Grid.toRows)
private def box19941_13_gram253_left : Option (Grid 12) := box19941_13_gram253_leftRows.map Grid.ofRows
private theorem box19941_13_gram253_left_eq : splitChild? row19941Orientation.signs box19941_13_gram253_run0 0 0 1 11 (129791869647202) false = box19941_13_gram253_left := by decide +kernel

private def box19941_13_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram253_run0 0 0 1 11 (129791869647202) true).map Grid.toRows)
private def box19941_13_gram253_right : Option (Grid 12) := box19941_13_gram253_rightRows.map Grid.ofRows
private theorem box19941_13_gram253_right_eq : splitChild? row19941Orientation.signs box19941_13_gram253_run0 0 0 1 11 (129791869647202) true = box19941_13_gram253_right := by decide +kernel

private def box19941_13_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram253_left.bind (run row19941Orientation.signs 12 0x53626352653265a7a5b475b4a67465b264b154b1b671b741))).map Grid.toRows)
private def box19941_13_gram254_run0 : Option (Grid 12) := box19941_13_gram254_run0Rows.map Grid.ofRows
private theorem box19941_13_gram254_run0_eq : (box19941_13_gram253_left.bind (run row19941Orientation.signs 12 0x53626352653265a7a5b475b4a67465b264b154b1b671b741)) = box19941_13_gram254_run0 := by decide +kernel

private theorem box19941_13_gram254_run : box19941_13_gram253_left.bind (run row19941Orientation.signs 12 0x53626352653265a7a5b475b4a67465b264b154b1b671b741) = box19941_13_gram254_run0 :=
  box19941_13_gram254_run0_eq

def box19941_13_gram254 : Tree 12 := .close 12 0x53626352653265a7a5b475b4a67465b264b154b1b671b741
private theorem box19941_13_gram254_checked : box19941_13_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram253_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram254_run (by decide +kernel)

private def box19941_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram253_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram255_run0 : Option (Grid 12) := box19941_13_gram255_run0Rows.map Grid.ofRows
private theorem box19941_13_gram255_run0_eq : (box19941_13_gram253_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram255_run0 := by decide +kernel

private theorem box19941_13_gram255_run : box19941_13_gram253_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram255_run0 :=
  box19941_13_gram255_run0_eq

def box19941_13_gram255 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram255_checked : box19941_13_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram253_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram255_run (by decide +kernel)

def box19941_13_gram253 : Tree 12 := .split 9 0x74bab6a7a674b74174bab74174bab74174ba 1 11 (129791869647202) box19941_13_gram254 box19941_13_gram255
private theorem box19941_13_gram253_checked : box19941_13_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram249_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram253_run box19941_13_gram253_left_eq box19941_13_gram253_right_eq box19941_13_gram254_checked box19941_13_gram255_checked

def box19941_13_gram249 : Tree 12 := .split 6 0x74baa2b5a5b454b1b051b731 4 11 (90268420643304) box19941_13_gram250 box19941_13_gram253
private theorem box19941_13_gram249_checked : box19941_13_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram249_run box19941_13_gram249_left_eq box19941_13_gram249_right_eq box19941_13_gram250_checked box19941_13_gram253_checked

private def box19941_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram248_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram256_run0 : Option (Grid 12) := box19941_13_gram256_run0Rows.map Grid.ofRows
private theorem box19941_13_gram256_run0_eq : (box19941_13_gram248_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram256_run0 := by decide +kernel

private theorem box19941_13_gram256_run : box19941_13_gram248_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram256_run0 :=
  box19941_13_gram256_run0_eq

def box19941_13_gram256 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram256_checked : box19941_13_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram256_run (by decide +kernel)

def box19941_13_gram248 : Tree 12 := .split 2 0xb251b153 1 11 (146094215882353) box19941_13_gram249 box19941_13_gram256
private theorem box19941_13_gram248_checked : box19941_13_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram236_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram248_run box19941_13_gram248_left_eq box19941_13_gram248_right_eq box19941_13_gram249_checked box19941_13_gram256_checked

def box19941_13_gram236 : Tree 12 := .split 0 0x0 4 11 (67047317874557) box19941_13_gram237 box19941_13_gram248
private theorem box19941_13_gram236_checked : box19941_13_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram235_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram236_run box19941_13_gram236_left_eq box19941_13_gram236_right_eq box19941_13_gram237_checked box19941_13_gram248_checked

private def box19941_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram235_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_13_gram257_run0 : Option (Grid 12) := box19941_13_gram257_run0Rows.map Grid.ofRows
private theorem box19941_13_gram257_run0_eq : (box19941_13_gram235_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_13_gram257_run0 := by decide +kernel

private theorem box19941_13_gram257_run : box19941_13_gram235_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_13_gram257_run0 :=
  box19941_13_gram257_run0_eq

private def box19941_13_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram257_run0 0 0 1 11 (159931728949547) false).map Grid.toRows)
private def box19941_13_gram257_left : Option (Grid 12) := box19941_13_gram257_leftRows.map Grid.ofRows
private theorem box19941_13_gram257_left_eq : splitChild? row19941Orientation.signs box19941_13_gram257_run0 0 0 1 11 (159931728949547) false = box19941_13_gram257_left := by decide +kernel

private def box19941_13_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram257_run0 0 0 1 11 (159931728949547) true).map Grid.toRows)
private def box19941_13_gram257_right : Option (Grid 12) := box19941_13_gram257_rightRows.map Grid.ofRows
private theorem box19941_13_gram257_right_eq : splitChild? row19941Orientation.signs box19941_13_gram257_run0 0 0 1 11 (159931728949547) true = box19941_13_gram257_right := by decide +kernel

private def box19941_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram257_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_13_gram258_run0 : Option (Grid 12) := box19941_13_gram258_run0Rows.map Grid.ofRows
private theorem box19941_13_gram258_run0_eq : (box19941_13_gram257_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_13_gram258_run0 := by decide +kernel

private theorem box19941_13_gram258_run : box19941_13_gram257_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_13_gram258_run0 :=
  box19941_13_gram258_run0_eq

private def box19941_13_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram258_run0 0 0 4 11 (67047317874557) false).map Grid.toRows)
private def box19941_13_gram258_left : Option (Grid 12) := box19941_13_gram258_leftRows.map Grid.ofRows
private theorem box19941_13_gram258_left_eq : splitChild? row19941Orientation.signs box19941_13_gram258_run0 0 0 4 11 (67047317874557) false = box19941_13_gram258_left := by decide +kernel

private def box19941_13_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram258_run0 0 0 4 11 (67047317874557) true).map Grid.toRows)
private def box19941_13_gram258_right : Option (Grid 12) := box19941_13_gram258_rightRows.map Grid.ofRows
private theorem box19941_13_gram258_right_eq : splitChild? row19941Orientation.signs box19941_13_gram258_run0 0 0 4 11 (67047317874557) true = box19941_13_gram258_right := by decide +kernel

private def box19941_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram258_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6a765a7a675637575b4b754b054a5b3b7a3a65360526532632075bab4a574a5a5b475b4b754b35474536052a3514351b0415041403154ba43baa5b3a5b1a34143b5a1b454b1))).map Grid.toRows)
private def box19941_13_gram259_run0 : Option (Grid 12) := box19941_13_gram259_run0Rows.map Grid.ofRows
private theorem box19941_13_gram259_run0_eq : (box19941_13_gram258_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6a765a7a675637575b4b754b054a5b3b7a3a65360526532632075bab4a574a5a5b475b4b754b35474536052a3514351b0415041403154ba43baa5b3a5b1a34143b5a1b454b1)) = box19941_13_gram259_run0 := by decide +kernel

private def box19941_13_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram259_run0.bind (run row19941Orientation.signs 6 0x653263b0b630b6a765a7a675))).map Grid.toRows)
private def box19941_13_gram259_run32 : Option (Grid 12) := box19941_13_gram259_run32Rows.map Grid.ofRows
private theorem box19941_13_gram259_run32_eq : (box19941_13_gram259_run0.bind (run row19941Orientation.signs 6 0x653263b0b630b6a765a7a675)) = box19941_13_gram259_run32 := by decide +kernel

private theorem box19941_13_gram259_run : box19941_13_gram258_left.bind (run row19941Orientation.signs 38 0x653263b0b630b6a765a7a675637575b4b754b054a5b3b7a3a65360526532632075bab4a574a5a5b475b4b754b35474536052a3514351b0415041403154ba43baa5b3a5b1a34143b5a1b454b1) = box19941_13_gram259_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x653263b0b630b6a765a7a675637575b4b754b054a5b3b7a3a65360526532632075bab4a574a5a5b475b4b754b35474536052a3514351b0415041403154ba43baa5b3a5b1a34143b5a1b454b1 box19941_13_gram259_run0_eq (box19941_13_gram259_run32_eq)

def box19941_13_gram259 : Tree 12 := .close 38 0x653263b0b630b6a765a7a675637575b4b754b054a5b3b7a3a65360526532632075bab4a574a5a5b475b4b754b35474536052a3514351b0415041403154ba43baa5b3a5b1a34143b5a1b454b1
private theorem box19941_13_gram259_checked : box19941_13_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram258_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram259_run (by decide +kernel)

private def box19941_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram258_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_13_gram260_run0 : Option (Grid 12) := box19941_13_gram260_run0Rows.map Grid.ofRows
private theorem box19941_13_gram260_run0_eq : (box19941_13_gram258_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_13_gram260_run0 := by decide +kernel

private theorem box19941_13_gram260_run : box19941_13_gram258_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_13_gram260_run0 :=
  box19941_13_gram260_run0_eq

private def box19941_13_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram260_run0 0 0 3 11 (-50751741270837) false).map Grid.toRows)
private def box19941_13_gram260_left : Option (Grid 12) := box19941_13_gram260_leftRows.map Grid.ofRows
private theorem box19941_13_gram260_left_eq : splitChild? row19941Orientation.signs box19941_13_gram260_run0 0 0 3 11 (-50751741270837) false = box19941_13_gram260_left := by decide +kernel

private def box19941_13_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram260_run0 0 0 3 11 (-50751741270837) true).map Grid.toRows)
private def box19941_13_gram260_right : Option (Grid 12) := box19941_13_gram260_rightRows.map Grid.ofRows
private theorem box19941_13_gram260_right_eq : splitChild? row19941Orientation.signs box19941_13_gram260_run0 0 0 3 11 (-50751741270837) true = box19941_13_gram260_right := by decide +kernel

private def box19941_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram260_left.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_13_gram261_run0 : Option (Grid 12) := box19941_13_gram261_run0Rows.map Grid.ofRows
private theorem box19941_13_gram261_run0_eq : (box19941_13_gram260_left.bind (run row19941Orientation.signs 1 0xb253)) = box19941_13_gram261_run0 := by decide +kernel

private theorem box19941_13_gram261_run : box19941_13_gram260_left.bind (run row19941Orientation.signs 1 0xb253) = box19941_13_gram261_run0 :=
  box19941_13_gram261_run0_eq

private def box19941_13_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram261_run0 0 0 1 11 (136710626180799) false).map Grid.toRows)
private def box19941_13_gram261_left : Option (Grid 12) := box19941_13_gram261_leftRows.map Grid.ofRows
private theorem box19941_13_gram261_left_eq : splitChild? row19941Orientation.signs box19941_13_gram261_run0 0 0 1 11 (136710626180799) false = box19941_13_gram261_left := by decide +kernel

private def box19941_13_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram261_run0 0 0 1 11 (136710626180799) true).map Grid.toRows)
private def box19941_13_gram261_right : Option (Grid 12) := box19941_13_gram261_rightRows.map Grid.ofRows
private theorem box19941_13_gram261_right_eq : splitChild? row19941Orientation.signs box19941_13_gram261_run0 0 0 1 11 (136710626180799) true = box19941_13_gram261_right := by decide +kernel

private def box19941_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram261_left.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a7a5b3a653215353626320321065a721b5a37575b4a5b3a653b253653221306320321074ba21b5a37575b4a5b3b25360525021b7302130321021b5a37575b470b4a5b3b25374baa354b730a5b170814351754181b02130321021b5a1b487b354b1b051b721))).map Grid.toRows)
private def box19941_13_gram262_run0 : Option (Grid 12) := box19941_13_gram262_run0Rows.map Grid.ofRows
private theorem box19941_13_gram262_run0_eq : (box19941_13_gram261_left.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a7a5b3a653215353626320321065a721b5a37575b4a5b3a653b253653221306320321074ba21b5a37575b4a5b3b25360525021b7302130321021b5a37575b470b4a5b3b25374baa354b730a5b170814351754181b02130321021b5a1b487b354b1b051b721)) = box19941_13_gram262_run0 := by decide +kernel

private def box19941_13_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram262_run0.bind (run row19941Orientation.signs 26 0x306263526052503150212130321065a7a5b3a653215353626320321065a721b5a37575b4a5b3a653b253653221306320321074ba))).map Grid.toRows)
private def box19941_13_gram262_run32 : Option (Grid 12) := box19941_13_gram262_run32Rows.map Grid.ofRows
private theorem box19941_13_gram262_run32_eq : (box19941_13_gram262_run0.bind (run row19941Orientation.signs 26 0x306263526052503150212130321065a7a5b3a653215353626320321065a721b5a37575b4a5b3a653b253653221306320321074ba)) = box19941_13_gram262_run32 := by decide +kernel

private theorem box19941_13_gram262_run : box19941_13_gram261_left.bind (run row19941Orientation.signs 58 0x306263526052503150212130321065a7a5b3a653215353626320321065a721b5a37575b4a5b3a653b253653221306320321074ba21b5a37575b4a5b3b25360525021b7302130321021b5a37575b470b4a5b3b25374baa354b730a5b170814351754181b02130321021b5a1b487b354b1b051b721) = box19941_13_gram262_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x306263526052503150212130321065a7a5b3a653215353626320321065a721b5a37575b4a5b3a653b253653221306320321074ba21b5a37575b4a5b3b25360525021b7302130321021b5a37575b470b4a5b3b25374baa354b730a5b170814351754181b02130321021b5a1b487b354b1b051b721 box19941_13_gram262_run0_eq (box19941_13_gram262_run32_eq)

def box19941_13_gram262 : Tree 12 := .close 58 0x306263526052503150212130321065a7a5b3a653215353626320321065a721b5a37575b4a5b3a653b253653221306320321074ba21b5a37575b4a5b3b25360525021b7302130321021b5a37575b470b4a5b3b25374baa354b730a5b170814351754181b02130321021b5a1b487b354b1b051b721
private theorem box19941_13_gram262_checked : box19941_13_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram261_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram262_run (by decide +kernel)

private def box19941_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram261_right.bind (run row19941Orientation.signs 9 0x43517541a34143b074baa1b454b1b051b731))).map Grid.toRows)
private def box19941_13_gram263_run0 : Option (Grid 12) := box19941_13_gram263_run0Rows.map Grid.ofRows
private theorem box19941_13_gram263_run0_eq : (box19941_13_gram261_right.bind (run row19941Orientation.signs 9 0x43517541a34143b074baa1b454b1b051b731)) = box19941_13_gram263_run0 := by decide +kernel

private theorem box19941_13_gram263_run : box19941_13_gram261_right.bind (run row19941Orientation.signs 9 0x43517541a34143b074baa1b454b1b051b731) = box19941_13_gram263_run0 :=
  box19941_13_gram263_run0_eq

private def box19941_13_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram263_run0 0 0 4 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram263_left : Option (Grid 12) := box19941_13_gram263_leftRows.map Grid.ofRows
private theorem box19941_13_gram263_left_eq : splitChild? row19941Orientation.signs box19941_13_gram263_run0 0 0 4 11 (90268420643304) false = box19941_13_gram263_left := by decide +kernel

private def box19941_13_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram263_run0 0 0 4 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram263_right : Option (Grid 12) := box19941_13_gram263_rightRows.map Grid.ofRows
private theorem box19941_13_gram263_right_eq : splitChild? row19941Orientation.signs box19941_13_gram263_run0 0 0 4 11 (90268420643304) true = box19941_13_gram263_right := by decide +kernel

private def box19941_13_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram263_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652043ba74a5a5b475b4a1b450b454b1b041))).map Grid.toRows)
private def box19941_13_gram264_run0 : Option (Grid 12) := box19941_13_gram264_run0Rows.map Grid.ofRows
private theorem box19941_13_gram264_run0_eq : (box19941_13_gram263_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652043ba74a5a5b475b4a1b450b454b1b041)) = box19941_13_gram264_run0 := by decide +kernel

private def box19941_13_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram264_run0.bind (run row19941Orientation.signs 1 0x6532))).map Grid.toRows)
private def box19941_13_gram264_run32 : Option (Grid 12) := box19941_13_gram264_run32Rows.map Grid.ofRows
private theorem box19941_13_gram264_run32_eq : (box19941_13_gram264_run0.bind (run row19941Orientation.signs 1 0x6532)) = box19941_13_gram264_run32 := by decide +kernel

private theorem box19941_13_gram264_run : box19941_13_gram263_left.bind (run row19941Orientation.signs 33 0x653263b0b630b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652043ba74a5a5b475b4a1b450b454b1b041) = box19941_13_gram264_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x653263b0b630b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652043ba74a5a5b475b4a1b450b454b1b041 box19941_13_gram264_run0_eq (box19941_13_gram264_run32_eq)

def box19941_13_gram264 : Tree 12 := .close 33 0x653263b0b630b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652043ba74a5a5b475b4a1b450b454b1b041
private theorem box19941_13_gram264_checked : box19941_13_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram263_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram264_run (by decide +kernel)

private def box19941_13_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram263_right.bind (run row19941Orientation.signs 24 0x30626352605265a775b4a5b3a6536532632074baa37575b4b754a5b36052b3415041403174ba43baa37575b4a5b354b1))).map Grid.toRows)
private def box19941_13_gram265_run0 : Option (Grid 12) := box19941_13_gram265_run0Rows.map Grid.ofRows
private theorem box19941_13_gram265_run0_eq : (box19941_13_gram263_right.bind (run row19941Orientation.signs 24 0x30626352605265a775b4a5b3a6536532632074baa37575b4b754a5b36052b3415041403174ba43baa37575b4a5b354b1)) = box19941_13_gram265_run0 := by decide +kernel

private theorem box19941_13_gram265_run : box19941_13_gram263_right.bind (run row19941Orientation.signs 24 0x30626352605265a775b4a5b3a6536532632074baa37575b4b754a5b36052b3415041403174ba43baa37575b4a5b354b1) = box19941_13_gram265_run0 :=
  box19941_13_gram265_run0_eq

def box19941_13_gram265 : Tree 12 := .close 24 0x30626352605265a775b4a5b3a6536532632074baa37575b4b754a5b36052b3415041403174ba43baa37575b4a5b354b1
private theorem box19941_13_gram265_checked : box19941_13_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram265_run (by decide +kernel)

def box19941_13_gram263 : Tree 12 := .split 9 0x43517541a34143b074baa1b454b1b051b731 4 11 (90268420643304) box19941_13_gram264 box19941_13_gram265
private theorem box19941_13_gram263_checked : box19941_13_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram261_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram263_run box19941_13_gram263_left_eq box19941_13_gram263_right_eq box19941_13_gram264_checked box19941_13_gram265_checked

def box19941_13_gram261 : Tree 12 := .split 1 0xb253 1 11 (136710626180799) box19941_13_gram262 box19941_13_gram263
private theorem box19941_13_gram261_checked : box19941_13_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram260_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram261_run box19941_13_gram261_left_eq box19941_13_gram261_right_eq box19941_13_gram262_checked box19941_13_gram263_checked

private def box19941_13_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram260_right.bind (run row19941Orientation.signs 24 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a34132b043ba43b5a5b3b683b083b253a34143b0))).map Grid.toRows)
private def box19941_13_gram266_run0 : Option (Grid 12) := box19941_13_gram266_run0Rows.map Grid.ofRows
private theorem box19941_13_gram266_run0_eq : (box19941_13_gram260_right.bind (run row19941Orientation.signs 24 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a34132b043ba43b5a5b3b683b083b253a34143b0)) = box19941_13_gram266_run0 := by decide +kernel

private theorem box19941_13_gram266_run : box19941_13_gram260_right.bind (run row19941Orientation.signs 24 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a34132b043ba43b5a5b3b683b083b253a34143b0) = box19941_13_gram266_run0 :=
  box19941_13_gram266_run0_eq

def box19941_13_gram266 : Tree 12 := .close 24 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a34132b043ba43b5a5b3b683b083b253a34143b0
private theorem box19941_13_gram266_checked : box19941_13_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram260_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram266_run (by decide +kernel)

def box19941_13_gram260 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-50751741270837) box19941_13_gram261 box19941_13_gram266
private theorem box19941_13_gram260_checked : box19941_13_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram258_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram260_run box19941_13_gram260_left_eq box19941_13_gram260_right_eq box19941_13_gram261_checked box19941_13_gram266_checked

def box19941_13_gram258 : Tree 12 := .split 1 0xb051 4 11 (67047317874557) box19941_13_gram259 box19941_13_gram260
private theorem box19941_13_gram258_checked : box19941_13_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram258_run box19941_13_gram258_left_eq box19941_13_gram258_right_eq box19941_13_gram259_checked box19941_13_gram260_checked

private def box19941_13_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram257_right.bind (run row19941Orientation.signs 12 0x65326320605250b4b0817081873181b354b1b451b351b051))).map Grid.toRows)
private def box19941_13_gram267_run0 : Option (Grid 12) := box19941_13_gram267_run0Rows.map Grid.ofRows
private theorem box19941_13_gram267_run0_eq : (box19941_13_gram257_right.bind (run row19941Orientation.signs 12 0x65326320605250b4b0817081873181b354b1b451b351b051)) = box19941_13_gram267_run0 := by decide +kernel

private theorem box19941_13_gram267_run : box19941_13_gram257_right.bind (run row19941Orientation.signs 12 0x65326320605250b4b0817081873181b354b1b451b351b051) = box19941_13_gram267_run0 :=
  box19941_13_gram267_run0_eq

private def box19941_13_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram267_run0 0 0 4 11 (86321827359126) false).map Grid.toRows)
private def box19941_13_gram267_left : Option (Grid 12) := box19941_13_gram267_leftRows.map Grid.ofRows
private theorem box19941_13_gram267_left_eq : splitChild? row19941Orientation.signs box19941_13_gram267_run0 0 0 4 11 (86321827359126) false = box19941_13_gram267_left := by decide +kernel

private def box19941_13_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram267_run0 0 0 4 11 (86321827359126) true).map Grid.toRows)
private def box19941_13_gram267_right : Option (Grid 12) := box19941_13_gram267_rightRows.map Grid.ofRows
private theorem box19941_13_gram267_right_eq : splitChild? row19941Orientation.signs box19941_13_gram267_run0 0 0 4 11 (86321827359126) true = box19941_13_gram267_right := by decide +kernel

private def box19941_13_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram267_left.bind (run row19941Orientation.signs 7 0xa3b5b341a341a53143ba43b5a1b4))).map Grid.toRows)
private def box19941_13_gram268_run0 : Option (Grid 12) := box19941_13_gram268_run0Rows.map Grid.ofRows
private theorem box19941_13_gram268_run0_eq : (box19941_13_gram267_left.bind (run row19941Orientation.signs 7 0xa3b5b341a341a53143ba43b5a1b4)) = box19941_13_gram268_run0 := by decide +kernel

private theorem box19941_13_gram268_run : box19941_13_gram267_left.bind (run row19941Orientation.signs 7 0xa3b5b341a341a53143ba43b5a1b4) = box19941_13_gram268_run0 :=
  box19941_13_gram268_run0_eq

def box19941_13_gram268 : Tree 12 := .close 7 0xa3b5b341a341a53143ba43b5a1b4
private theorem box19941_13_gram268_checked : box19941_13_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram267_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram268_run (by decide +kernel)

private def box19941_13_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram267_right.bind (run row19941Orientation.signs 24 0x6052603265a763a575b475a4a5b3a6536532a351b341632074baa5b36052a341b73043ba43b5a5b4a1b450b454b1b341))).map Grid.toRows)
private def box19941_13_gram269_run0 : Option (Grid 12) := box19941_13_gram269_run0Rows.map Grid.ofRows
private theorem box19941_13_gram269_run0_eq : (box19941_13_gram267_right.bind (run row19941Orientation.signs 24 0x6052603265a763a575b475a4a5b3a6536532a351b341632074baa5b36052a341b73043ba43b5a5b4a1b450b454b1b341)) = box19941_13_gram269_run0 := by decide +kernel

private theorem box19941_13_gram269_run : box19941_13_gram267_right.bind (run row19941Orientation.signs 24 0x6052603265a763a575b475a4a5b3a6536532a351b341632074baa5b36052a341b73043ba43b5a5b4a1b450b454b1b341) = box19941_13_gram269_run0 :=
  box19941_13_gram269_run0_eq

def box19941_13_gram269 : Tree 12 := .close 24 0x6052603265a763a575b475a4a5b3a6536532a351b341632074baa5b36052a341b73043ba43b5a5b4a1b450b454b1b341
private theorem box19941_13_gram269_checked : box19941_13_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram267_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram269_run (by decide +kernel)

def box19941_13_gram267 : Tree 12 := .split 12 0x65326320605250b4b0817081873181b354b1b451b351b051 4 11 (86321827359126) box19941_13_gram268 box19941_13_gram269
private theorem box19941_13_gram267_checked : box19941_13_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram257_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram267_run box19941_13_gram267_left_eq box19941_13_gram267_right_eq box19941_13_gram268_checked box19941_13_gram269_checked

def box19941_13_gram257 : Tree 12 := .split 1 0xb083 1 11 (159931728949547) box19941_13_gram258 box19941_13_gram267
private theorem box19941_13_gram257_checked : box19941_13_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram235_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram257_run box19941_13_gram257_left_eq box19941_13_gram257_right_eq box19941_13_gram258_checked box19941_13_gram267_checked

def box19941_13_gram235 : Tree 12 := .split 0 0x0 3 11 (-80898370204612) box19941_13_gram236 box19941_13_gram257
private theorem box19941_13_gram235_checked : box19941_13_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram234_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram235_run box19941_13_gram235_left_eq box19941_13_gram235_right_eq box19941_13_gram236_checked box19941_13_gram257_checked

private theorem box19941_13_gram270_run : box19941_13_gram234_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram234_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram234_right

private def box19941_13_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram234_right 0 0 3 11 (-80898370204612) false).map Grid.toRows)
private def box19941_13_gram270_left : Option (Grid 12) := box19941_13_gram270_leftRows.map Grid.ofRows
private theorem box19941_13_gram270_left_eq : splitChild? row19941Orientation.signs box19941_13_gram234_right 0 0 3 11 (-80898370204612) false = box19941_13_gram270_left := by decide +kernel

private def box19941_13_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram234_right 0 0 3 11 (-80898370204612) true).map Grid.toRows)
private def box19941_13_gram270_right : Option (Grid 12) := box19941_13_gram270_rightRows.map Grid.ofRows
private theorem box19941_13_gram270_right_eq : splitChild? row19941Orientation.signs box19941_13_gram234_right 0 0 3 11 (-80898370204612) true = box19941_13_gram270_right := by decide +kernel

private def box19941_13_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram270_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731))).map Grid.toRows)
private def box19941_13_gram271_run0 : Option (Grid 12) := box19941_13_gram271_run0Rows.map Grid.ofRows
private theorem box19941_13_gram271_run0_eq : (box19941_13_gram270_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731)) = box19941_13_gram271_run0 := by decide +kernel

private theorem box19941_13_gram271_run : box19941_13_gram270_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731) = box19941_13_gram271_run0 :=
  box19941_13_gram271_run0_eq

private def box19941_13_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram271_run0 0 0 4 11 (159931728949547) false).map Grid.toRows)
private def box19941_13_gram271_left : Option (Grid 12) := box19941_13_gram271_leftRows.map Grid.ofRows
private theorem box19941_13_gram271_left_eq : splitChild? row19941Orientation.signs box19941_13_gram271_run0 0 0 4 11 (159931728949547) false = box19941_13_gram271_left := by decide +kernel

private def box19941_13_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram271_run0 0 0 4 11 (159931728949547) true).map Grid.toRows)
private def box19941_13_gram271_right : Option (Grid 12) := box19941_13_gram271_rightRows.map Grid.ofRows
private theorem box19941_13_gram271_right_eq : splitChild? row19941Orientation.signs box19941_13_gram271_run0 0 0 4 11 (159931728949547) true = box19941_13_gram271_right := by decide +kernel

private def box19941_13_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram271_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_13_gram272_run0 : Option (Grid 12) := box19941_13_gram272_run0Rows.map Grid.ofRows
private theorem box19941_13_gram272_run0_eq : (box19941_13_gram271_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_13_gram272_run0 := by decide +kernel

private theorem box19941_13_gram272_run : box19941_13_gram271_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_13_gram272_run0 :=
  box19941_13_gram272_run0_eq

private def box19941_13_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram272_run0 0 0 1 11 (147953408431094) false).map Grid.toRows)
private def box19941_13_gram272_left : Option (Grid 12) := box19941_13_gram272_leftRows.map Grid.ofRows
private theorem box19941_13_gram272_left_eq : splitChild? row19941Orientation.signs box19941_13_gram272_run0 0 0 1 11 (147953408431094) false = box19941_13_gram272_left := by decide +kernel

private def box19941_13_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram272_run0 0 0 1 11 (147953408431094) true).map Grid.toRows)
private def box19941_13_gram272_right : Option (Grid 12) := box19941_13_gram272_rightRows.map Grid.ofRows
private theorem box19941_13_gram272_right_eq : splitChild? row19941Orientation.signs box19941_13_gram272_run0 0 0 1 11 (147953408431094) true = box19941_13_gram272_right := by decide +kernel

private def box19941_13_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram272_left.bind (run row19941Orientation.signs 32 0x962121902130912061209210321061b960b9b6a72196b096b7a46184b97491749074906264b1b6918691847192719761b7418741612074ba81b961b960b9b6a764a7b7a487946184b974a67491749074906264b192b1b69186919081b67186718471b7418741904174ba81b997b4b7a487946194b97491748471b74174bab6a764a797b4b7a491a4a974a674a174b74184b0874074bab251b051b741))).map Grid.toRows)
private def box19941_13_gram273_run0 : Option (Grid 12) := box19941_13_gram273_run0Rows.map Grid.ofRows
private theorem box19941_13_gram273_run0_eq : (box19941_13_gram272_left.bind (run row19941Orientation.signs 32 0x962121902130912061209210321061b960b9b6a72196b096b7a46184b97491749074906264b1b6918691847192719761b7418741612074ba81b961b960b9b6a764a7b7a487946184b974a67491749074906264b192b1b69186919081b67186718471b7418741904174ba81b997b4b7a487946194b97491748471b74174bab6a764a797b4b7a491a4a974a674a174b74184b0874074bab251b051b741)) = box19941_13_gram273_run0 := by decide +kernel

private def box19941_13_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram273_run0.bind (run row19941Orientation.signs 32 0x962121902130912061209210321061b960b9b6a72196b096b7a46184b97491749074906264b1b6918691847192719761b7418741612074ba81b961b960b9b6a764a7b7a487946184b974a67491749074906264b192b1b69186919081))).map Grid.toRows)
private def box19941_13_gram273_run32 : Option (Grid 12) := box19941_13_gram273_run32Rows.map Grid.ofRows
private theorem box19941_13_gram273_run32_eq : (box19941_13_gram273_run0.bind (run row19941Orientation.signs 32 0x962121902130912061209210321061b960b9b6a72196b096b7a46184b97491749074906264b1b6918691847192719761b7418741612074ba81b961b960b9b6a764a7b7a487946184b974a67491749074906264b192b1b69186919081)) = box19941_13_gram273_run32 := by decide +kernel

private def box19941_13_gram273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram273_run32.bind (run row19941Orientation.signs 14 0x962121902130912061209210321061b960b9b6a72196b096b7a46184))).map Grid.toRows)
private def box19941_13_gram273_run64 : Option (Grid 12) := box19941_13_gram273_run64Rows.map Grid.ofRows
private theorem box19941_13_gram273_run64_eq : (box19941_13_gram273_run32.bind (run row19941Orientation.signs 14 0x962121902130912061209210321061b960b9b6a72196b096b7a46184)) = box19941_13_gram273_run64 := by decide +kernel

private theorem box19941_13_gram273_run : box19941_13_gram272_left.bind (run row19941Orientation.signs 78 0x962121902130912061209210321061b960b9b6a72196b096b7a46184b97491749074906264b1b6918691847192719761b7418741612074ba81b961b960b9b6a764a7b7a487946184b974a67491749074906264b192b1b69186919081b67186718471b7418741904174ba81b997b4b7a487946194b97491748471b74174bab6a764a797b4b7a491a4a974a674a174b74184b0874074bab251b051b741) = box19941_13_gram273_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x962121902130912061209210321061b960b9b6a72196b096b7a46184b97491749074906264b1b6918691847192719761b7418741612074ba81b961b960b9b6a764a7b7a487946184b974a67491749074906264b192b1b69186919081b67186718471b7418741904174ba81b997b4b7a487946194b97491748471b74174bab6a764a797b4b7a491a4a974a674a174b74184b0874074bab251b051b741 box19941_13_gram273_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x962121902130912061209210321061b960b9b6a72196b096b7a46184b97491749074906264b1b6918691847192719761b7418741612074ba81b961b960b9b6a764a7b7a487946184b974a67491749074906264b192b1b69186919081 box19941_13_gram273_run32_eq (box19941_13_gram273_run64_eq))

def box19941_13_gram273 : Tree 12 := .close 78 0x962121902130912061209210321061b960b9b6a72196b096b7a46184b97491749074906264b1b6918691847192719761b7418741612074ba81b961b960b9b6a764a7b7a487946184b974a67491749074906264b192b1b69186919081b67186718471b7418741904174ba81b997b4b7a487946194b97491748471b74174bab6a764a797b4b7a491a4a974a674a174b74184b0874074bab251b051b741
private theorem box19941_13_gram273_checked : box19941_13_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram272_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram273_run (by decide +kernel)

private def box19941_13_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram272_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram274_run0 : Option (Grid 12) := box19941_13_gram274_run0Rows.map Grid.ofRows
private theorem box19941_13_gram274_run0_eq : (box19941_13_gram272_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram274_run0 := by decide +kernel

private theorem box19941_13_gram274_run : box19941_13_gram272_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram274_run0 :=
  box19941_13_gram274_run0_eq

def box19941_13_gram274 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram274_checked : box19941_13_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram272_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram274_run (by decide +kernel)

def box19941_13_gram272 : Tree 12 := .split 1 0x74ba 1 11 (147953408431094) box19941_13_gram273 box19941_13_gram274
private theorem box19941_13_gram272_checked : box19941_13_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram271_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram272_run box19941_13_gram272_left_eq box19941_13_gram272_right_eq box19941_13_gram273_checked box19941_13_gram274_checked

private def box19941_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram271_right.bind (run row19941Orientation.signs 9 0xb7a4b783874174ba74b9b7a4b783874184b0))).map Grid.toRows)
private def box19941_13_gram275_run0 : Option (Grid 12) := box19941_13_gram275_run0Rows.map Grid.ofRows
private theorem box19941_13_gram275_run0_eq : (box19941_13_gram271_right.bind (run row19941Orientation.signs 9 0xb7a4b783874174ba74b9b7a4b783874184b0)) = box19941_13_gram275_run0 := by decide +kernel

private theorem box19941_13_gram275_run : box19941_13_gram271_right.bind (run row19941Orientation.signs 9 0xb7a4b783874174ba74b9b7a4b783874184b0) = box19941_13_gram275_run0 :=
  box19941_13_gram275_run0_eq

def box19941_13_gram275 : Tree 12 := .close 9 0xb7a4b783874174ba74b9b7a4b783874184b0
private theorem box19941_13_gram275_checked : box19941_13_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram271_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram275_run (by decide +kernel)

def box19941_13_gram271 : Tree 12 := .split 6 0xb051b73174ba81b3b153b731 4 11 (159931728949547) box19941_13_gram272 box19941_13_gram275
private theorem box19941_13_gram271_checked : box19941_13_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram270_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram271_run box19941_13_gram271_left_eq box19941_13_gram271_right_eq box19941_13_gram272_checked box19941_13_gram275_checked

private def box19941_13_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram270_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_13_gram276_run0 : Option (Grid 12) := box19941_13_gram276_run0Rows.map Grid.ofRows
private theorem box19941_13_gram276_run0_eq : (box19941_13_gram270_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_13_gram276_run0 := by decide +kernel

private theorem box19941_13_gram276_run : box19941_13_gram270_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_13_gram276_run0 :=
  box19941_13_gram276_run0_eq

private def box19941_13_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram276_run0 0 0 1 11 (159931728949547) false).map Grid.toRows)
private def box19941_13_gram276_left : Option (Grid 12) := box19941_13_gram276_leftRows.map Grid.ofRows
private theorem box19941_13_gram276_left_eq : splitChild? row19941Orientation.signs box19941_13_gram276_run0 0 0 1 11 (159931728949547) false = box19941_13_gram276_left := by decide +kernel

private def box19941_13_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram276_run0 0 0 1 11 (159931728949547) true).map Grid.toRows)
private def box19941_13_gram276_right : Option (Grid 12) := box19941_13_gram276_rightRows.map Grid.ofRows
private theorem box19941_13_gram276_right_eq : splitChild? row19941Orientation.signs box19941_13_gram276_run0 0 0 1 11 (159931728949547) true = box19941_13_gram276_right := by decide +kernel

private def box19941_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram276_left.bind (run row19941Orientation.signs 2 0xb051b721))).map Grid.toRows)
private def box19941_13_gram277_run0 : Option (Grid 12) := box19941_13_gram277_run0Rows.map Grid.ofRows
private theorem box19941_13_gram277_run0_eq : (box19941_13_gram276_left.bind (run row19941Orientation.signs 2 0xb051b721)) = box19941_13_gram277_run0 := by decide +kernel

private theorem box19941_13_gram277_run : box19941_13_gram276_left.bind (run row19941Orientation.signs 2 0xb051b721) = box19941_13_gram277_run0 :=
  box19941_13_gram277_run0_eq

private def box19941_13_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram277_run0 0 0 4 11 (159931728949547) false).map Grid.toRows)
private def box19941_13_gram277_left : Option (Grid 12) := box19941_13_gram277_leftRows.map Grid.ofRows
private theorem box19941_13_gram277_left_eq : splitChild? row19941Orientation.signs box19941_13_gram277_run0 0 0 4 11 (159931728949547) false = box19941_13_gram277_left := by decide +kernel

private def box19941_13_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram277_run0 0 0 4 11 (159931728949547) true).map Grid.toRows)
private def box19941_13_gram277_right : Option (Grid 12) := box19941_13_gram277_rightRows.map Grid.ofRows
private theorem box19941_13_gram277_right_eq : splitChild? row19941Orientation.signs box19941_13_gram277_run0 0 0 4 11 (159931728949547) true = box19941_13_gram277_right := by decide +kernel

private def box19941_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram277_left.bind (run row19941Orientation.signs 32 0x21baa276a6b3a2b3b253b632639172919740b398b6a772967094b674a674a3749174907492b390b29062615265326391439193719271904197319174978374ba93b891a4b974a974a17487b3b74174bab74174bab74174bab74174bab74174bab74174baa2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_13_gram278_run0 : Option (Grid 12) := box19941_13_gram278_run0Rows.map Grid.ofRows
private theorem box19941_13_gram278_run0_eq : (box19941_13_gram277_left.bind (run row19941Orientation.signs 32 0x21baa276a6b3a2b3b253b632639172919740b398b6a772967094b674a674a3749174907492b390b29062615265326391439193719271904197319174978374ba93b891a4b974a974a17487b3b74174bab74174bab74174bab74174bab74174bab74174baa2b5a5b4a1b454b1)) = box19941_13_gram278_run0 := by decide +kernel

private def box19941_13_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram278_run0.bind (run row19941Orientation.signs 22 0x21baa276a6b3a2b3b253b632639172919740b398b6a772967094b674a674a3749174907492b390b290626152))).map Grid.toRows)
private def box19941_13_gram278_run32 : Option (Grid 12) := box19941_13_gram278_run32Rows.map Grid.ofRows
private theorem box19941_13_gram278_run32_eq : (box19941_13_gram278_run0.bind (run row19941Orientation.signs 22 0x21baa276a6b3a2b3b253b632639172919740b398b6a772967094b674a674a3749174907492b390b290626152)) = box19941_13_gram278_run32 := by decide +kernel

private theorem box19941_13_gram278_run : box19941_13_gram277_left.bind (run row19941Orientation.signs 54 0x21baa276a6b3a2b3b253b632639172919740b398b6a772967094b674a674a3749174907492b390b29062615265326391439193719271904197319174978374ba93b891a4b974a974a17487b3b74174bab74174bab74174bab74174bab74174bab74174baa2b5a5b4a1b454b1) = box19941_13_gram278_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x21baa276a6b3a2b3b253b632639172919740b398b6a772967094b674a674a3749174907492b390b29062615265326391439193719271904197319174978374ba93b891a4b974a974a17487b3b74174bab74174bab74174bab74174bab74174bab74174baa2b5a5b4a1b454b1 box19941_13_gram278_run0_eq (box19941_13_gram278_run32_eq)

def box19941_13_gram278 : Tree 12 := .close 54 0x21baa276a6b3a2b3b253b632639172919740b398b6a772967094b674a674a3749174907492b390b29062615265326391439193719271904197319174978374ba93b891a4b974a974a17487b3b74174bab74174bab74174bab74174bab74174bab74174baa2b5a5b4a1b454b1
private theorem box19941_13_gram278_checked : box19941_13_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram277_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram278_run (by decide +kernel)

private def box19941_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram277_right.bind (run row19941Orientation.signs 4 0x93b8b9a4918484b0))).map Grid.toRows)
private def box19941_13_gram279_run0 : Option (Grid 12) := box19941_13_gram279_run0Rows.map Grid.ofRows
private theorem box19941_13_gram279_run0_eq : (box19941_13_gram277_right.bind (run row19941Orientation.signs 4 0x93b8b9a4918484b0)) = box19941_13_gram279_run0 := by decide +kernel

private theorem box19941_13_gram279_run : box19941_13_gram277_right.bind (run row19941Orientation.signs 4 0x93b8b9a4918484b0) = box19941_13_gram279_run0 :=
  box19941_13_gram279_run0_eq

private def box19941_13_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram279_run0 0 0 3 11 (-50751741270837) false).map Grid.toRows)
private def box19941_13_gram279_left : Option (Grid 12) := box19941_13_gram279_leftRows.map Grid.ofRows
private theorem box19941_13_gram279_left_eq : splitChild? row19941Orientation.signs box19941_13_gram279_run0 0 0 3 11 (-50751741270837) false = box19941_13_gram279_left := by decide +kernel

private def box19941_13_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram279_run0 0 0 3 11 (-50751741270837) true).map Grid.toRows)
private def box19941_13_gram279_right : Option (Grid 12) := box19941_13_gram279_rightRows.map Grid.ofRows
private theorem box19941_13_gram279_right_eq : splitChild? row19941Orientation.signs box19941_13_gram279_run0 0 0 3 11 (-50751741270837) true = box19941_13_gram279_right := by decide +kernel

private def box19941_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram279_left.bind (run row19941Orientation.signs 4 0x74bab72181b3b253))).map Grid.toRows)
private def box19941_13_gram280_run0 : Option (Grid 12) := box19941_13_gram280_run0Rows.map Grid.ofRows
private theorem box19941_13_gram280_run0_eq : (box19941_13_gram279_left.bind (run row19941Orientation.signs 4 0x74bab72181b3b253)) = box19941_13_gram280_run0 := by decide +kernel

private theorem box19941_13_gram280_run : box19941_13_gram279_left.bind (run row19941Orientation.signs 4 0x74bab72181b3b253) = box19941_13_gram280_run0 :=
  box19941_13_gram280_run0_eq

private def box19941_13_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram280_run0 0 0 4 11 (183152831718295) false).map Grid.toRows)
private def box19941_13_gram280_left : Option (Grid 12) := box19941_13_gram280_leftRows.map Grid.ofRows
private theorem box19941_13_gram280_left_eq : splitChild? row19941Orientation.signs box19941_13_gram280_run0 0 0 4 11 (183152831718295) false = box19941_13_gram280_left := by decide +kernel

private def box19941_13_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram280_run0 0 0 4 11 (183152831718295) true).map Grid.toRows)
private def box19941_13_gram280_right : Option (Grid 12) := box19941_13_gram280_rightRows.map Grid.ofRows
private theorem box19941_13_gram280_right_eq : splitChild? row19941Orientation.signs box19941_13_gram280_run0 0 0 4 11 (183152831718295) true = box19941_13_gram280_right := by decide +kernel

private def box19941_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram280_left.bind (run row19941Orientation.signs 9 0x91a7a97491749783874174baa9b4a1b4b741))).map Grid.toRows)
private def box19941_13_gram281_run0 : Option (Grid 12) := box19941_13_gram281_run0Rows.map Grid.ofRows
private theorem box19941_13_gram281_run0_eq : (box19941_13_gram280_left.bind (run row19941Orientation.signs 9 0x91a7a97491749783874174baa9b4a1b4b741)) = box19941_13_gram281_run0 := by decide +kernel

private theorem box19941_13_gram281_run : box19941_13_gram280_left.bind (run row19941Orientation.signs 9 0x91a7a97491749783874174baa9b4a1b4b741) = box19941_13_gram281_run0 :=
  box19941_13_gram281_run0_eq

def box19941_13_gram281 : Tree 12 := .close 9 0x91a7a97491749783874174baa9b4a1b4b741
private theorem box19941_13_gram281_checked : box19941_13_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram280_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram281_run (by decide +kernel)

private def box19941_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram280_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_13_gram282_run0 : Option (Grid 12) := box19941_13_gram282_run0Rows.map Grid.ofRows
private theorem box19941_13_gram282_run0_eq : (box19941_13_gram280_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_13_gram282_run0 := by decide +kernel

private theorem box19941_13_gram282_run : box19941_13_gram280_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_13_gram282_run0 :=
  box19941_13_gram282_run0_eq

def box19941_13_gram282 : Tree 12 := .close 1 0xb084
private theorem box19941_13_gram282_checked : box19941_13_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram280_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram282_run (by decide +kernel)

def box19941_13_gram280 : Tree 12 := .split 4 0x74bab72181b3b253 4 11 (183152831718295) box19941_13_gram281 box19941_13_gram282
private theorem box19941_13_gram280_checked : box19941_13_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram279_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram280_run box19941_13_gram280_left_eq box19941_13_gram280_right_eq box19941_13_gram281_checked box19941_13_gram282_checked

private def box19941_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram279_right.bind (run row19941Orientation.signs 8 0x906363b2b652653263b993b8b683b253))).map Grid.toRows)
private def box19941_13_gram283_run0 : Option (Grid 12) := box19941_13_gram283_run0Rows.map Grid.ofRows
private theorem box19941_13_gram283_run0_eq : (box19941_13_gram279_right.bind (run row19941Orientation.signs 8 0x906363b2b652653263b993b8b683b253)) = box19941_13_gram283_run0 := by decide +kernel

private theorem box19941_13_gram283_run : box19941_13_gram279_right.bind (run row19941Orientation.signs 8 0x906363b2b652653263b993b8b683b253) = box19941_13_gram283_run0 :=
  box19941_13_gram283_run0_eq

def box19941_13_gram283 : Tree 12 := .close 8 0x906363b2b652653263b993b8b683b253
private theorem box19941_13_gram283_checked : box19941_13_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram279_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram283_run (by decide +kernel)

def box19941_13_gram279 : Tree 12 := .split 4 0x93b8b9a4918484b0 3 11 (-50751741270837) box19941_13_gram280 box19941_13_gram283
private theorem box19941_13_gram279_checked : box19941_13_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram277_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram279_run box19941_13_gram279_left_eq box19941_13_gram279_right_eq box19941_13_gram280_checked box19941_13_gram283_checked

def box19941_13_gram277 : Tree 12 := .split 2 0xb051b721 4 11 (159931728949547) box19941_13_gram278 box19941_13_gram279
private theorem box19941_13_gram277_checked : box19941_13_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram276_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram277_run box19941_13_gram277_left_eq box19941_13_gram277_right_eq box19941_13_gram278_checked box19941_13_gram279_checked

private def box19941_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram276_right.bind (run row19941Orientation.signs 16 0xb73074bab0817081b73081b2b08170818731821082b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_13_gram284_run0 : Option (Grid 12) := box19941_13_gram284_run0Rows.map Grid.ofRows
private theorem box19941_13_gram284_run0_eq : (box19941_13_gram276_right.bind (run row19941Orientation.signs 16 0xb73074bab0817081b73081b2b08170818731821082b381b3b253b351b051b731)) = box19941_13_gram284_run0 := by decide +kernel

private theorem box19941_13_gram284_run : box19941_13_gram276_right.bind (run row19941Orientation.signs 16 0xb73074bab0817081b73081b2b08170818731821082b381b3b253b351b051b731) = box19941_13_gram284_run0 :=
  box19941_13_gram284_run0_eq

private def box19941_13_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram284_run0 0 0 4 11 (159931728949547) false).map Grid.toRows)
private def box19941_13_gram284_left : Option (Grid 12) := box19941_13_gram284_leftRows.map Grid.ofRows
private theorem box19941_13_gram284_left_eq : splitChild? row19941Orientation.signs box19941_13_gram284_run0 0 0 4 11 (159931728949547) false = box19941_13_gram284_left := by decide +kernel

private def box19941_13_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram284_run0 0 0 4 11 (159931728949547) true).map Grid.toRows)
private def box19941_13_gram284_right : Option (Grid 12) := box19941_13_gram284_rightRows.map Grid.ofRows
private theorem box19941_13_gram284_right_eq : splitChild? row19941Orientation.signs box19941_13_gram284_run0 0 0 4 11 (159931728949547) true = box19941_13_gram284_right := by decide +kernel

private def box19941_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram284_left.bind (run row19941Orientation.signs 4 0xb253b341435154b1))).map Grid.toRows)
private def box19941_13_gram285_run0 : Option (Grid 12) := box19941_13_gram285_run0Rows.map Grid.ofRows
private theorem box19941_13_gram285_run0_eq : (box19941_13_gram284_left.bind (run row19941Orientation.signs 4 0xb253b341435154b1)) = box19941_13_gram285_run0 := by decide +kernel

private theorem box19941_13_gram285_run : box19941_13_gram284_left.bind (run row19941Orientation.signs 4 0xb253b341435154b1) = box19941_13_gram285_run0 :=
  box19941_13_gram285_run0_eq

private def box19941_13_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram285_run0 0 0 1 11 (183152831718295) false).map Grid.toRows)
private def box19941_13_gram285_left : Option (Grid 12) := box19941_13_gram285_leftRows.map Grid.ofRows
private theorem box19941_13_gram285_left_eq : splitChild? row19941Orientation.signs box19941_13_gram285_run0 0 0 1 11 (183152831718295) false = box19941_13_gram285_left := by decide +kernel

private def box19941_13_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram285_run0 0 0 1 11 (183152831718295) true).map Grid.toRows)
private def box19941_13_gram285_right : Option (Grid 12) := box19941_13_gram285_rightRows.map Grid.ofRows
private theorem box19941_13_gram285_right_eq : splitChild? row19941Orientation.signs box19941_13_gram285_run0 0 0 1 11 (183152831718295) true = box19941_13_gram285_right := by decide +kernel

private def box19941_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram285_left.bind (run row19941Orientation.signs 13 0xb031b386b6326381b67132b081b0b7306120605280b150b1b051))).map Grid.toRows)
private def box19941_13_gram286_run0 : Option (Grid 12) := box19941_13_gram286_run0Rows.map Grid.ofRows
private theorem box19941_13_gram286_run0_eq : (box19941_13_gram285_left.bind (run row19941Orientation.signs 13 0xb031b386b6326381b67132b081b0b7306120605280b150b1b051)) = box19941_13_gram286_run0 := by decide +kernel

private theorem box19941_13_gram286_run : box19941_13_gram285_left.bind (run row19941Orientation.signs 13 0xb031b386b6326381b67132b081b0b7306120605280b150b1b051) = box19941_13_gram286_run0 :=
  box19941_13_gram286_run0_eq

def box19941_13_gram286 : Tree 12 := .close 13 0xb031b386b6326381b67132b081b0b7306120605280b150b1b051
private theorem box19941_13_gram286_checked : box19941_13_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram285_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram286_run (by decide +kernel)

private def box19941_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram285_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram287_run0 : Option (Grid 12) := box19941_13_gram287_run0Rows.map Grid.ofRows
private theorem box19941_13_gram287_run0_eq : (box19941_13_gram285_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram287_run0 := by decide +kernel

private theorem box19941_13_gram287_run : box19941_13_gram285_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram287_run0 :=
  box19941_13_gram287_run0_eq

def box19941_13_gram287 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram287_checked : box19941_13_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram285_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram287_run (by decide +kernel)

def box19941_13_gram285 : Tree 12 := .split 4 0xb253b341435154b1 1 11 (183152831718295) box19941_13_gram286 box19941_13_gram287
private theorem box19941_13_gram285_checked : box19941_13_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram285_run box19941_13_gram285_left_eq box19941_13_gram285_right_eq box19941_13_gram286_checked box19941_13_gram287_checked

private def box19941_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram284_right.bind (run row19941Orientation.signs 24 0x40b88497879497847481874184b074bab7a4879471949784918474814081874184b0b73074bab7a470844081874184b0))).map Grid.toRows)
private def box19941_13_gram288_run0 : Option (Grid 12) := box19941_13_gram288_run0Rows.map Grid.ofRows
private theorem box19941_13_gram288_run0_eq : (box19941_13_gram284_right.bind (run row19941Orientation.signs 24 0x40b88497879497847481874184b074bab7a4879471949784918474814081874184b0b73074bab7a470844081874184b0)) = box19941_13_gram288_run0 := by decide +kernel

private theorem box19941_13_gram288_run : box19941_13_gram284_right.bind (run row19941Orientation.signs 24 0x40b88497879497847481874184b074bab7a4879471949784918474814081874184b0b73074bab7a470844081874184b0) = box19941_13_gram288_run0 :=
  box19941_13_gram288_run0_eq

def box19941_13_gram288 : Tree 12 := .close 24 0x40b88497879497847481874184b074bab7a4879471949784918474814081874184b0b73074bab7a470844081874184b0
private theorem box19941_13_gram288_checked : box19941_13_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram284_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram288_run (by decide +kernel)

def box19941_13_gram284 : Tree 12 := .split 16 0xb73074bab0817081b73081b2b08170818731821082b381b3b253b351b051b731 4 11 (159931728949547) box19941_13_gram285 box19941_13_gram288
private theorem box19941_13_gram284_checked : box19941_13_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram276_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram284_run box19941_13_gram284_left_eq box19941_13_gram284_right_eq box19941_13_gram285_checked box19941_13_gram288_checked

def box19941_13_gram276 : Tree 12 := .split 2 0xb083b253 1 11 (159931728949547) box19941_13_gram277 box19941_13_gram284
private theorem box19941_13_gram276_checked : box19941_13_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram270_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram276_run box19941_13_gram276_left_eq box19941_13_gram276_right_eq box19941_13_gram277_checked box19941_13_gram284_checked

def box19941_13_gram270 : Tree 12 := .split 0 0x0 3 11 (-80898370204612) box19941_13_gram271 box19941_13_gram276
private theorem box19941_13_gram270_checked : box19941_13_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram234_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram270_run box19941_13_gram270_left_eq box19941_13_gram270_right_eq box19941_13_gram271_checked box19941_13_gram276_checked

def box19941_13_gram234 : Tree 12 := .split 15 0x753260326571b251823021306320612032107253615360526032b3515021 4 11 (113489523412052) box19941_13_gram235 box19941_13_gram270
theorem box19941_13_gram234_checked : box19941_13_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram234_run box19941_13_gram234_left_eq box19941_13_gram234_right_eq box19941_13_gram235_checked box19941_13_gram270_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
