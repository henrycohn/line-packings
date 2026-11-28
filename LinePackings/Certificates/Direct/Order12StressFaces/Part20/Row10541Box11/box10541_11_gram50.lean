module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box11.Bounds

/-! # Gram checks for row 10541 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram0_right.bind (run row10541Orientation.signs 1 0x6073))).map Grid.toRows)
private def box10541_11_gram50_run0 : Option (Grid 12) := box10541_11_gram50_run0Rows.map Grid.ofRows
private theorem box10541_11_gram50_run0_eq : (box10541_11_gram0_right.bind (run row10541Orientation.signs 1 0x6073)) = box10541_11_gram50_run0 := by decide +kernel

private theorem box10541_11_gram50_run : box10541_11_gram0_right.bind (run row10541Orientation.signs 1 0x6073) = box10541_11_gram50_run0 :=
  box10541_11_gram50_run0_eq

private def box10541_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram50_run0 0 0 4 6 (-116858542213403) false).map Grid.toRows)
private def box10541_11_gram50_left : Option (Grid 12) := box10541_11_gram50_leftRows.map Grid.ofRows
private theorem box10541_11_gram50_left_eq : splitChild? row10541Orientation.signs box10541_11_gram50_run0 0 0 4 6 (-116858542213403) false = box10541_11_gram50_left := by decide +kernel

private def box10541_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram50_run0 0 0 4 6 (-116858542213403) true).map Grid.toRows)
private def box10541_11_gram50_right : Option (Grid 12) := box10541_11_gram50_rightRows.map Grid.ofRows
private theorem box10541_11_gram50_right_eq : splitChild? row10541Orientation.signs box10541_11_gram50_run0 0 0 4 6 (-116858542213403) true = box10541_11_gram50_right := by decide +kernel

private def box10541_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram50_left.bind (run row10541Orientation.signs 1 0x4380))).map Grid.toRows)
private def box10541_11_gram51_run0 : Option (Grid 12) := box10541_11_gram51_run0Rows.map Grid.ofRows
private theorem box10541_11_gram51_run0_eq : (box10541_11_gram50_left.bind (run row10541Orientation.signs 1 0x4380)) = box10541_11_gram51_run0 := by decide +kernel

private theorem box10541_11_gram51_run : box10541_11_gram50_left.bind (run row10541Orientation.signs 1 0x4380) = box10541_11_gram51_run0 :=
  box10541_11_gram51_run0_eq

private def box10541_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram51_run0 0 0 3 4 (97285269099407) false).map Grid.toRows)
private def box10541_11_gram51_left : Option (Grid 12) := box10541_11_gram51_leftRows.map Grid.ofRows
private theorem box10541_11_gram51_left_eq : splitChild? row10541Orientation.signs box10541_11_gram51_run0 0 0 3 4 (97285269099407) false = box10541_11_gram51_left := by decide +kernel

private def box10541_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram51_run0 0 0 3 4 (97285269099407) true).map Grid.toRows)
private def box10541_11_gram51_right : Option (Grid 12) := box10541_11_gram51_rightRows.map Grid.ofRows
private theorem box10541_11_gram51_right_eq : splitChild? row10541Orientation.signs box10541_11_gram51_run0 0 0 3 4 (97285269099407) true = box10541_11_gram51_right := by decide +kernel

private def box10541_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram51_left.bind (run row10541Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box10541_11_gram52_run0 : Option (Grid 12) := box10541_11_gram52_run0Rows.map Grid.ofRows
private theorem box10541_11_gram52_run0_eq : (box10541_11_gram51_left.bind (run row10541Orientation.signs 2 0x90414031)) = box10541_11_gram52_run0 := by decide +kernel

private theorem box10541_11_gram52_run : box10541_11_gram51_left.bind (run row10541Orientation.signs 2 0x90414031) = box10541_11_gram52_run0 :=
  box10541_11_gram52_run0_eq

private def box10541_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram52_run0 0 0 3 6 (162539828117554) false).map Grid.toRows)
private def box10541_11_gram52_left : Option (Grid 12) := box10541_11_gram52_leftRows.map Grid.ofRows
private theorem box10541_11_gram52_left_eq : splitChild? row10541Orientation.signs box10541_11_gram52_run0 0 0 3 6 (162539828117554) false = box10541_11_gram52_left := by decide +kernel

private def box10541_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram52_run0 0 0 3 6 (162539828117554) true).map Grid.toRows)
private def box10541_11_gram52_right : Option (Grid 12) := box10541_11_gram52_rightRows.map Grid.ofRows
private theorem box10541_11_gram52_right_eq : splitChild? row10541Orientation.signs box10541_11_gram52_run0 0 0 3 6 (162539828117554) true = box10541_11_gram52_right := by decide +kernel

private def box10541_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram52_left.bind (run row10541Orientation.signs 2 0x60737063))).map Grid.toRows)
private def box10541_11_gram53_run0 : Option (Grid 12) := box10541_11_gram53_run0Rows.map Grid.ofRows
private theorem box10541_11_gram53_run0_eq : (box10541_11_gram52_left.bind (run row10541Orientation.signs 2 0x60737063)) = box10541_11_gram53_run0 := by decide +kernel

private theorem box10541_11_gram53_run : box10541_11_gram52_left.bind (run row10541Orientation.signs 2 0x60737063) = box10541_11_gram53_run0 :=
  box10541_11_gram53_run0_eq

private def box10541_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram53_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box10541_11_gram53_left : Option (Grid 12) := box10541_11_gram53_leftRows.map Grid.ofRows
private theorem box10541_11_gram53_left_eq : splitChild? row10541Orientation.signs box10541_11_gram53_run0 0 0 4 6 (-162539828117555) false = box10541_11_gram53_left := by decide +kernel

private def box10541_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram53_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box10541_11_gram53_right : Option (Grid 12) := box10541_11_gram53_rightRows.map Grid.ofRows
private theorem box10541_11_gram53_right_eq : splitChild? row10541Orientation.signs box10541_11_gram53_run0 0 0 4 6 (-162539828117555) true = box10541_11_gram53_right := by decide +kernel

private theorem box10541_11_gram54_run : box10541_11_gram53_left.bind (run row10541Orientation.signs 0 0x0) = box10541_11_gram53_left :=
  run_from_zero row10541Orientation.signs 0 box10541_11_gram53_left

private def box10541_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram53_left 0 0 3 4 (73812364361793) false).map Grid.toRows)
private def box10541_11_gram54_left : Option (Grid 12) := box10541_11_gram54_leftRows.map Grid.ofRows
private theorem box10541_11_gram54_left_eq : splitChild? row10541Orientation.signs box10541_11_gram53_left 0 0 3 4 (73812364361793) false = box10541_11_gram54_left := by decide +kernel

private def box10541_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram53_left 0 0 3 4 (73812364361793) true).map Grid.toRows)
private def box10541_11_gram54_right : Option (Grid 12) := box10541_11_gram54_rightRows.map Grid.ofRows
private theorem box10541_11_gram54_right_eq : splitChild? row10541Orientation.signs box10541_11_gram53_left 0 0 3 4 (73812364361793) true = box10541_11_gram54_right := by decide +kernel

private def box10541_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram54_left.bind (run row10541Orientation.signs 4 0x8043438040839341))).map Grid.toRows)
private def box10541_11_gram55_run0 : Option (Grid 12) := box10541_11_gram55_run0Rows.map Grid.ofRows
private theorem box10541_11_gram55_run0_eq : (box10541_11_gram54_left.bind (run row10541Orientation.signs 4 0x8043438040839341)) = box10541_11_gram55_run0 := by decide +kernel

private theorem box10541_11_gram55_run : box10541_11_gram54_left.bind (run row10541Orientation.signs 4 0x8043438040839341) = box10541_11_gram55_run0 :=
  box10541_11_gram55_run0_eq

private def box10541_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram55_run0 0 0 3 6 (139699185165478) false).map Grid.toRows)
private def box10541_11_gram55_left : Option (Grid 12) := box10541_11_gram55_leftRows.map Grid.ofRows
private theorem box10541_11_gram55_left_eq : splitChild? row10541Orientation.signs box10541_11_gram55_run0 0 0 3 6 (139699185165478) false = box10541_11_gram55_left := by decide +kernel

private def box10541_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram55_run0 0 0 3 6 (139699185165478) true).map Grid.toRows)
private def box10541_11_gram55_right : Option (Grid 12) := box10541_11_gram55_rightRows.map Grid.ofRows
private theorem box10541_11_gram55_right_eq : splitChild? row10541Orientation.signs box10541_11_gram55_run0 0 0 3 6 (139699185165478) true = box10541_11_gram55_right := by decide +kernel

private def box10541_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram55_left.bind (run row10541Orientation.signs 31 0x9043936290626032927197619764743261323240213042969271324021307263426332404296927121707263426361433210976421707430726370634380))).map Grid.toRows)
private def box10541_11_gram56_run0 : Option (Grid 12) := box10541_11_gram56_run0Rows.map Grid.ofRows
private theorem box10541_11_gram56_run0_eq : (box10541_11_gram55_left.bind (run row10541Orientation.signs 31 0x9043936290626032927197619764743261323240213042969271324021307263426332404296927121707263426361433210976421707430726370634380)) = box10541_11_gram56_run0 := by decide +kernel

private theorem box10541_11_gram56_run : box10541_11_gram55_left.bind (run row10541Orientation.signs 31 0x9043936290626032927197619764743261323240213042969271324021307263426332404296927121707263426361433210976421707430726370634380) = box10541_11_gram56_run0 :=
  box10541_11_gram56_run0_eq

def box10541_11_gram56 : Tree 12 := .close 31 0x9043936290626032927197619764743261323240213042969271324021307263426332404296927121707263426361433210976421707430726370634380
private theorem box10541_11_gram56_checked : box10541_11_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram56_run (by decide +kernel)

private def box10541_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram55_right.bind (run row10541Orientation.signs 26 0x93109376908490629271972198a02170a0737263a0439062603292713240421042969764927121707430a96472637063a6434380))).map Grid.toRows)
private def box10541_11_gram57_run0 : Option (Grid 12) := box10541_11_gram57_run0Rows.map Grid.ofRows
private theorem box10541_11_gram57_run0_eq : (box10541_11_gram55_right.bind (run row10541Orientation.signs 26 0x93109376908490629271972198a02170a0737263a0439062603292713240421042969764927121707430a96472637063a6434380)) = box10541_11_gram57_run0 := by decide +kernel

private theorem box10541_11_gram57_run : box10541_11_gram55_right.bind (run row10541Orientation.signs 26 0x93109376908490629271972198a02170a0737263a0439062603292713240421042969764927121707430a96472637063a6434380) = box10541_11_gram57_run0 :=
  box10541_11_gram57_run0_eq

def box10541_11_gram57 : Tree 12 := .close 26 0x93109376908490629271972198a02170a0737263a0439062603292713240421042969764927121707430a96472637063a6434380
private theorem box10541_11_gram57_checked : box10541_11_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram57_run (by decide +kernel)

def box10541_11_gram55 : Tree 12 := .split 4 0x8043438040839341 3 6 (139699185165478) box10541_11_gram56 box10541_11_gram57
private theorem box10541_11_gram55_checked : box10541_11_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram55_run box10541_11_gram55_left_eq box10541_11_gram55_right_eq box10541_11_gram56_checked box10541_11_gram57_checked

private def box10541_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram54_right.bind (run row10541Orientation.signs 3 0xa643a0434031))).map Grid.toRows)
private def box10541_11_gram58_run0 : Option (Grid 12) := box10541_11_gram58_run0Rows.map Grid.ofRows
private theorem box10541_11_gram58_run0_eq : (box10541_11_gram54_right.bind (run row10541Orientation.signs 3 0xa643a0434031)) = box10541_11_gram58_run0 := by decide +kernel

private theorem box10541_11_gram58_run : box10541_11_gram54_right.bind (run row10541Orientation.signs 3 0xa643a0434031) = box10541_11_gram58_run0 :=
  box10541_11_gram58_run0_eq

private def box10541_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram58_run0 0 0 3 6 (139699185165478) false).map Grid.toRows)
private def box10541_11_gram58_left : Option (Grid 12) := box10541_11_gram58_leftRows.map Grid.ofRows
private theorem box10541_11_gram58_left_eq : splitChild? row10541Orientation.signs box10541_11_gram58_run0 0 0 3 6 (139699185165478) false = box10541_11_gram58_left := by decide +kernel

private def box10541_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram58_run0 0 0 3 6 (139699185165478) true).map Grid.toRows)
private def box10541_11_gram58_right : Option (Grid 12) := box10541_11_gram58_rightRows.map Grid.ofRows
private theorem box10541_11_gram58_right_eq : splitChild? row10541Orientation.signs box10541_11_gram58_run0 0 0 3 6 (139699185165478) true = box10541_11_gram58_right := by decide +kernel

private def box10541_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram58_left.bind (run row10541Orientation.signs 4 0x2170743072637063))).map Grid.toRows)
private def box10541_11_gram59_run0 : Option (Grid 12) := box10541_11_gram59_run0Rows.map Grid.ofRows
private theorem box10541_11_gram59_run0_eq : (box10541_11_gram58_left.bind (run row10541Orientation.signs 4 0x2170743072637063)) = box10541_11_gram59_run0 := by decide +kernel

private theorem box10541_11_gram59_run : box10541_11_gram58_left.bind (run row10541Orientation.signs 4 0x2170743072637063) = box10541_11_gram59_run0 :=
  box10541_11_gram59_run0_eq

private def box10541_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram59_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box10541_11_gram59_left : Option (Grid 12) := box10541_11_gram59_leftRows.map Grid.ofRows
private theorem box10541_11_gram59_left_eq : splitChild? row10541Orientation.signs box10541_11_gram59_run0 0 0 4 6 (-185380471069631) false = box10541_11_gram59_left := by decide +kernel

private def box10541_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram59_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box10541_11_gram59_right : Option (Grid 12) := box10541_11_gram59_rightRows.map Grid.ofRows
private theorem box10541_11_gram59_right_eq : splitChild? row10541Orientation.signs box10541_11_gram59_run0 0 0 4 6 (-185380471069631) true = box10541_11_gram59_right := by decide +kernel

private def box10541_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram59_left.bind (run row10541Orientation.signs 18 0x908490626032927198a032404296976490629271a04197a67496a194a9647263a6433210))).map Grid.toRows)
private def box10541_11_gram60_run0 : Option (Grid 12) := box10541_11_gram60_run0Rows.map Grid.ofRows
private theorem box10541_11_gram60_run0_eq : (box10541_11_gram59_left.bind (run row10541Orientation.signs 18 0x908490626032927198a032404296976490629271a04197a67496a194a9647263a6433210)) = box10541_11_gram60_run0 := by decide +kernel

private theorem box10541_11_gram60_run : box10541_11_gram59_left.bind (run row10541Orientation.signs 18 0x908490626032927198a032404296976490629271a04197a67496a194a9647263a6433210) = box10541_11_gram60_run0 :=
  box10541_11_gram60_run0_eq

def box10541_11_gram60 : Tree 12 := .close 18 0x908490626032927198a032404296976490629271a04197a67496a194a9647263a6433210
private theorem box10541_11_gram60_checked : box10541_11_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram60_run (by decide +kernel)

private def box10541_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram59_right.bind (run row10541Orientation.signs 17 0x908490629271976198a061306094908490629271a04198a4a194a964976472633210))).map Grid.toRows)
private def box10541_11_gram61_run0 : Option (Grid 12) := box10541_11_gram61_run0Rows.map Grid.ofRows
private theorem box10541_11_gram61_run0_eq : (box10541_11_gram59_right.bind (run row10541Orientation.signs 17 0x908490629271976198a061306094908490629271a04198a4a194a964976472633210)) = box10541_11_gram61_run0 := by decide +kernel

private theorem box10541_11_gram61_run : box10541_11_gram59_right.bind (run row10541Orientation.signs 17 0x908490629271976198a061306094908490629271a04198a4a194a964976472633210) = box10541_11_gram61_run0 :=
  box10541_11_gram61_run0_eq

def box10541_11_gram61 : Tree 12 := .close 17 0x908490629271976198a061306094908490629271a04198a4a194a964976472633210
private theorem box10541_11_gram61_checked : box10541_11_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram61_run (by decide +kernel)

def box10541_11_gram59 : Tree 12 := .split 4 0x2170743072637063 4 6 (-185380471069631) box10541_11_gram60 box10541_11_gram61
private theorem box10541_11_gram59_checked : box10541_11_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram59_run box10541_11_gram59_left_eq box10541_11_gram59_right_eq box10541_11_gram60_checked box10541_11_gram61_checked

private def box10541_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram58_right.bind (run row10541Orientation.signs 11 0x76437496972121707263324042969271217072637063))).map Grid.toRows)
private def box10541_11_gram62_run0 : Option (Grid 12) := box10541_11_gram62_run0Rows.map Grid.ofRows
private theorem box10541_11_gram62_run0_eq : (box10541_11_gram58_right.bind (run row10541Orientation.signs 11 0x76437496972121707263324042969271217072637063)) = box10541_11_gram62_run0 := by decide +kernel

private theorem box10541_11_gram62_run : box10541_11_gram58_right.bind (run row10541Orientation.signs 11 0x76437496972121707263324042969271217072637063) = box10541_11_gram62_run0 :=
  box10541_11_gram62_run0_eq

def box10541_11_gram62 : Tree 12 := .close 11 0x76437496972121707263324042969271217072637063
private theorem box10541_11_gram62_checked : box10541_11_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram62_run (by decide +kernel)

def box10541_11_gram58 : Tree 12 := .split 3 0xa643a0434031 3 6 (139699185165478) box10541_11_gram59 box10541_11_gram62
private theorem box10541_11_gram58_checked : box10541_11_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram58_run box10541_11_gram58_left_eq box10541_11_gram58_right_eq box10541_11_gram59_checked box10541_11_gram62_checked

def box10541_11_gram54 : Tree 12 := .split 0 0x0 3 4 (73812364361793) box10541_11_gram55 box10541_11_gram58
private theorem box10541_11_gram54_checked : box10541_11_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram54_run box10541_11_gram54_left_eq box10541_11_gram54_right_eq box10541_11_gram55_checked box10541_11_gram58_checked

private theorem box10541_11_gram63_run : box10541_11_gram53_right.bind (run row10541Orientation.signs 0 0x0) = box10541_11_gram53_right :=
  run_from_zero row10541Orientation.signs 0 box10541_11_gram53_right

private def box10541_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram53_right 0 0 3 4 (73812364361793) false).map Grid.toRows)
private def box10541_11_gram63_left : Option (Grid 12) := box10541_11_gram63_leftRows.map Grid.ofRows
private theorem box10541_11_gram63_left_eq : splitChild? row10541Orientation.signs box10541_11_gram53_right 0 0 3 4 (73812364361793) false = box10541_11_gram63_left := by decide +kernel

private def box10541_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram53_right 0 0 3 4 (73812364361793) true).map Grid.toRows)
private def box10541_11_gram63_right : Option (Grid 12) := box10541_11_gram63_rightRows.map Grid.ofRows
private theorem box10541_11_gram63_right_eq : splitChild? row10541Orientation.signs box10541_11_gram53_right 0 0 3 4 (73812364361793) true = box10541_11_gram63_right := by decide +kernel

private def box10541_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram63_left.bind (run row10541Orientation.signs 23 0x31909340937690849062987192719761613021309764726360434380326074308143804360434380408380439341))).map Grid.toRows)
private def box10541_11_gram64_run0 : Option (Grid 12) := box10541_11_gram64_run0Rows.map Grid.ofRows
private theorem box10541_11_gram64_run0_eq : (box10541_11_gram63_left.bind (run row10541Orientation.signs 23 0x31909340937690849062987192719761613021309764726360434380326074308143804360434380408380439341)) = box10541_11_gram64_run0 := by decide +kernel

private theorem box10541_11_gram64_run : box10541_11_gram63_left.bind (run row10541Orientation.signs 23 0x31909340937690849062987192719761613021309764726360434380326074308143804360434380408380439341) = box10541_11_gram64_run0 :=
  box10541_11_gram64_run0_eq

def box10541_11_gram64 : Tree 12 := .close 23 0x31909340937690849062987192719761613021309764726360434380326074308143804360434380408380439341
private theorem box10541_11_gram64_checked : box10541_11_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram64_run (by decide +kernel)

private def box10541_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram63_right.bind (run row10541Orientation.signs 4 0x9764743081434031))).map Grid.toRows)
private def box10541_11_gram65_run0 : Option (Grid 12) := box10541_11_gram65_run0Rows.map Grid.ofRows
private theorem box10541_11_gram65_run0_eq : (box10541_11_gram63_right.bind (run row10541Orientation.signs 4 0x9764743081434031)) = box10541_11_gram65_run0 := by decide +kernel

private theorem box10541_11_gram65_run : box10541_11_gram63_right.bind (run row10541Orientation.signs 4 0x9764743081434031) = box10541_11_gram65_run0 :=
  box10541_11_gram65_run0_eq

private def box10541_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram65_run0 0 0 3 6 (139699185165478) false).map Grid.toRows)
private def box10541_11_gram65_left : Option (Grid 12) := box10541_11_gram65_leftRows.map Grid.ofRows
private theorem box10541_11_gram65_left_eq : splitChild? row10541Orientation.signs box10541_11_gram65_run0 0 0 3 6 (139699185165478) false = box10541_11_gram65_left := by decide +kernel

private def box10541_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram65_run0 0 0 3 6 (139699185165478) true).map Grid.toRows)
private def box10541_11_gram65_right : Option (Grid 12) := box10541_11_gram65_rightRows.map Grid.ofRows
private theorem box10541_11_gram65_right_eq : splitChild? row10541Orientation.signs box10541_11_gram65_run0 0 0 3 6 (139699185165478) true = box10541_11_gram65_right := by decide +kernel

private def box10541_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram65_left.bind (run row10541Orientation.signs 14 0x91309310937693849084906298719271976121706130726370636043))).map Grid.toRows)
private def box10541_11_gram66_run0 : Option (Grid 12) := box10541_11_gram66_run0Rows.map Grid.ofRows
private theorem box10541_11_gram66_run0_eq : (box10541_11_gram65_left.bind (run row10541Orientation.signs 14 0x91309310937693849084906298719271976121706130726370636043)) = box10541_11_gram66_run0 := by decide +kernel

private theorem box10541_11_gram66_run : box10541_11_gram65_left.bind (run row10541Orientation.signs 14 0x91309310937693849084906298719271976121706130726370636043) = box10541_11_gram66_run0 :=
  box10541_11_gram66_run0_eq

def box10541_11_gram66 : Tree 12 := .close 14 0x91309310937693849084906298719271976121706130726370636043
private theorem box10541_11_gram66_checked : box10541_11_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram66_run (by decide +kernel)

private def box10541_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram65_right.bind (run row10541Orientation.signs 18 0x908490629871927197617240743061306042423132402140429692712170607372637063))).map Grid.toRows)
private def box10541_11_gram67_run0 : Option (Grid 12) := box10541_11_gram67_run0Rows.map Grid.ofRows
private theorem box10541_11_gram67_run0_eq : (box10541_11_gram65_right.bind (run row10541Orientation.signs 18 0x908490629871927197617240743061306042423132402140429692712170607372637063)) = box10541_11_gram67_run0 := by decide +kernel

private theorem box10541_11_gram67_run : box10541_11_gram65_right.bind (run row10541Orientation.signs 18 0x908490629871927197617240743061306042423132402140429692712170607372637063) = box10541_11_gram67_run0 :=
  box10541_11_gram67_run0_eq

def box10541_11_gram67 : Tree 12 := .close 18 0x908490629871927197617240743061306042423132402140429692712170607372637063
private theorem box10541_11_gram67_checked : box10541_11_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram67_run (by decide +kernel)

def box10541_11_gram65 : Tree 12 := .split 4 0x9764743081434031 3 6 (139699185165478) box10541_11_gram66 box10541_11_gram67
private theorem box10541_11_gram65_checked : box10541_11_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram65_run box10541_11_gram65_left_eq box10541_11_gram65_right_eq box10541_11_gram66_checked box10541_11_gram67_checked

def box10541_11_gram63 : Tree 12 := .split 0 0x0 3 4 (73812364361793) box10541_11_gram64 box10541_11_gram65
private theorem box10541_11_gram63_checked : box10541_11_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram63_run box10541_11_gram63_left_eq box10541_11_gram63_right_eq box10541_11_gram64_checked box10541_11_gram65_checked

def box10541_11_gram53 : Tree 12 := .split 2 0x60737063 4 6 (-162539828117555) box10541_11_gram54 box10541_11_gram63
private theorem box10541_11_gram53_checked : box10541_11_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram53_run box10541_11_gram53_left_eq box10541_11_gram53_right_eq box10541_11_gram54_checked box10541_11_gram63_checked

private def box10541_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram52_right.bind (run row10541Orientation.signs 18 0x321043802130321040314380213032104031213032104380726021303276807360737063))).map Grid.toRows)
private def box10541_11_gram68_run0 : Option (Grid 12) := box10541_11_gram68_run0Rows.map Grid.ofRows
private theorem box10541_11_gram68_run0_eq : (box10541_11_gram52_right.bind (run row10541Orientation.signs 18 0x321043802130321040314380213032104031213032104380726021303276807360737063)) = box10541_11_gram68_run0 := by decide +kernel

private theorem box10541_11_gram68_run : box10541_11_gram52_right.bind (run row10541Orientation.signs 18 0x321043802130321040314380213032104031213032104380726021303276807360737063) = box10541_11_gram68_run0 :=
  box10541_11_gram68_run0_eq

private def box10541_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram68_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box10541_11_gram68_left : Option (Grid 12) := box10541_11_gram68_leftRows.map Grid.ofRows
private theorem box10541_11_gram68_left_eq : splitChild? row10541Orientation.signs box10541_11_gram68_run0 0 0 4 6 (-162539828117555) false = box10541_11_gram68_left := by decide +kernel

private def box10541_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram68_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box10541_11_gram68_right : Option (Grid 12) := box10541_11_gram68_rightRows.map Grid.ofRows
private theorem box10541_11_gram68_right_eq : splitChild? row10541Orientation.signs box10541_11_gram68_run0 0 0 4 6 (-162539828117555) true = box10541_11_gram68_right := by decide +kernel

private def box10541_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram68_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_11_gram69_run0 : Option (Grid 12) := box10541_11_gram69_run0Rows.map Grid.ofRows
private theorem box10541_11_gram69_run0_eq : (box10541_11_gram68_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_11_gram69_run0 := by decide +kernel

private theorem box10541_11_gram69_run : box10541_11_gram68_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_11_gram69_run0 :=
  box10541_11_gram69_run0_eq

private def box10541_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram69_run0 0 0 3 4 (73881821439232) false).map Grid.toRows)
private def box10541_11_gram69_left : Option (Grid 12) := box10541_11_gram69_leftRows.map Grid.ofRows
private theorem box10541_11_gram69_left_eq : splitChild? row10541Orientation.signs box10541_11_gram69_run0 0 0 3 4 (73881821439232) false = box10541_11_gram69_left := by decide +kernel

private def box10541_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram69_run0 0 0 3 4 (73881821439232) true).map Grid.toRows)
private def box10541_11_gram69_right : Option (Grid 12) := box10541_11_gram69_rightRows.map Grid.ofRows
private theorem box10541_11_gram69_right_eq : splitChild? row10541Orientation.signs box10541_11_gram69_run0 0 0 3 4 (73881821439232) true = box10541_11_gram69_right := by decide +kernel

private def box10541_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram69_left.bind (run row10541Orientation.signs 29 0x4296426364329271726132404230213032104296219692717261976472637430613063a760737063a643438063a74263a6438043438040838043))).map Grid.toRows)
private def box10541_11_gram70_run0 : Option (Grid 12) := box10541_11_gram70_run0Rows.map Grid.ofRows
private theorem box10541_11_gram70_run0_eq : (box10541_11_gram69_left.bind (run row10541Orientation.signs 29 0x4296426364329271726132404230213032104296219692717261976472637430613063a760737063a643438063a74263a6438043438040838043)) = box10541_11_gram70_run0 := by decide +kernel

private theorem box10541_11_gram70_run : box10541_11_gram69_left.bind (run row10541Orientation.signs 29 0x4296426364329271726132404230213032104296219692717261976472637430613063a760737063a643438063a74263a6438043438040838043) = box10541_11_gram70_run0 :=
  box10541_11_gram70_run0_eq

def box10541_11_gram70 : Tree 12 := .close 29 0x4296426364329271726132404230213032104296219692717261976472637430613063a760737063a643438063a74263a6438043438040838043
private theorem box10541_11_gram70_checked : box10541_11_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram70_run (by decide +kernel)

private def box10541_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram69_right.bind (run row10541Orientation.signs 21 0x71909740743097207120219690847263706361439062987192719761613063a797a6a964a64381434031))).map Grid.toRows)
private def box10541_11_gram71_run0 : Option (Grid 12) := box10541_11_gram71_run0Rows.map Grid.ofRows
private theorem box10541_11_gram71_run0_eq : (box10541_11_gram69_right.bind (run row10541Orientation.signs 21 0x71909740743097207120219690847263706361439062987192719761613063a797a6a964a64381434031)) = box10541_11_gram71_run0 := by decide +kernel

private theorem box10541_11_gram71_run : box10541_11_gram69_right.bind (run row10541Orientation.signs 21 0x71909740743097207120219690847263706361439062987192719761613063a797a6a964a64381434031) = box10541_11_gram71_run0 :=
  box10541_11_gram71_run0_eq

def box10541_11_gram71 : Tree 12 := .close 21 0x71909740743097207120219690847263706361439062987192719761613063a797a6a964a64381434031
private theorem box10541_11_gram71_checked : box10541_11_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram71_run (by decide +kernel)

def box10541_11_gram69 : Tree 12 := .split 1 0x6194 3 4 (73881821439232) box10541_11_gram70 box10541_11_gram71
private theorem box10541_11_gram69_checked : box10541_11_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram68_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram69_run box10541_11_gram69_left_eq box10541_11_gram69_right_eq box10541_11_gram70_checked box10541_11_gram71_checked

private theorem box10541_11_gram72_run : box10541_11_gram68_right.bind (run row10541Orientation.signs 0 0x0) = box10541_11_gram68_right :=
  run_from_zero row10541Orientation.signs 0 box10541_11_gram68_right

private def box10541_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram68_right 0 0 3 4 (73881821439232) false).map Grid.toRows)
private def box10541_11_gram72_left : Option (Grid 12) := box10541_11_gram72_leftRows.map Grid.ofRows
private theorem box10541_11_gram72_left_eq : splitChild? row10541Orientation.signs box10541_11_gram68_right 0 0 3 4 (73881821439232) false = box10541_11_gram72_left := by decide +kernel

private def box10541_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram68_right 0 0 3 4 (73881821439232) true).map Grid.toRows)
private def box10541_11_gram72_right : Option (Grid 12) := box10541_11_gram72_rightRows.map Grid.ofRows
private theorem box10541_11_gram72_right_eq : splitChild? row10541Orientation.signs box10541_11_gram68_right 0 0 3 4 (73881821439232) true = box10541_11_gram72_right := by decide +kernel

private def box10541_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram72_left.bind (run row10541Orientation.signs 28 0x976197217240214072304230613021306320426361326032324021404296927172a897648231873074308143804382414380421040838043))).map Grid.toRows)
private def box10541_11_gram73_run0 : Option (Grid 12) := box10541_11_gram73_run0Rows.map Grid.ofRows
private theorem box10541_11_gram73_run0_eq : (box10541_11_gram72_left.bind (run row10541Orientation.signs 28 0x976197217240214072304230613021306320426361326032324021404296927172a897648231873074308143804382414380421040838043)) = box10541_11_gram73_run0 := by decide +kernel

private theorem box10541_11_gram73_run : box10541_11_gram72_left.bind (run row10541Orientation.signs 28 0x976197217240214072304230613021306320426361326032324021404296927172a897648231873074308143804382414380421040838043) = box10541_11_gram73_run0 :=
  box10541_11_gram73_run0_eq

def box10541_11_gram73 : Tree 12 := .close 28 0x976197217240214072304230613021306320426361326032324021404296927172a897648231873074308143804382414380421040838043
private theorem box10541_11_gram73_checked : box10541_11_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram73_run (by decide +kernel)

private def box10541_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram72_right.bind (run row10541Orientation.signs 5 0x97647430421090414031))).map Grid.toRows)
private def box10541_11_gram74_run0 : Option (Grid 12) := box10541_11_gram74_run0Rows.map Grid.ofRows
private theorem box10541_11_gram74_run0_eq : (box10541_11_gram72_right.bind (run row10541Orientation.signs 5 0x97647430421090414031)) = box10541_11_gram74_run0 := by decide +kernel

private theorem box10541_11_gram74_run : box10541_11_gram72_right.bind (run row10541Orientation.signs 5 0x97647430421090414031) = box10541_11_gram74_run0 :=
  box10541_11_gram74_run0_eq

private def box10541_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram74_run0 0 0 3 6 (185380471069630) false).map Grid.toRows)
private def box10541_11_gram74_left : Option (Grid 12) := box10541_11_gram74_leftRows.map Grid.ofRows
private theorem box10541_11_gram74_left_eq : splitChild? row10541Orientation.signs box10541_11_gram74_run0 0 0 3 6 (185380471069630) false = box10541_11_gram74_left := by decide +kernel

private def box10541_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram74_run0 0 0 3 6 (185380471069630) true).map Grid.toRows)
private def box10541_11_gram74_right : Option (Grid 12) := box10541_11_gram74_rightRows.map Grid.ofRows
private theorem box10541_11_gram74_right_eq : splitChild? row10541Orientation.signs box10541_11_gram74_run0 0 0 3 6 (185380471069630) true = box10541_11_gram74_right := by decide +kernel

private def box10541_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram74_left.bind (run row10541Orientation.signs 13 0x7291217097407240743074204296726370639062927197616130))).map Grid.toRows)
private def box10541_11_gram75_run0 : Option (Grid 12) := box10541_11_gram75_run0Rows.map Grid.ofRows
private theorem box10541_11_gram75_run0_eq : (box10541_11_gram74_left.bind (run row10541Orientation.signs 13 0x7291217097407240743074204296726370639062927197616130)) = box10541_11_gram75_run0 := by decide +kernel

private theorem box10541_11_gram75_run : box10541_11_gram74_left.bind (run row10541Orientation.signs 13 0x7291217097407240743074204296726370639062927197616130) = box10541_11_gram75_run0 :=
  box10541_11_gram75_run0_eq

def box10541_11_gram75 : Tree 12 := .close 13 0x7291217097407240743074204296726370639062927197616130
private theorem box10541_11_gram75_checked : box10541_11_gram75.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram75_run (by decide +kernel)

private def box10541_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram74_right.bind (run row10541Orientation.signs 7 0x7291976172616130213032766073))).map Grid.toRows)
private def box10541_11_gram76_run0 : Option (Grid 12) := box10541_11_gram76_run0Rows.map Grid.ofRows
private theorem box10541_11_gram76_run0_eq : (box10541_11_gram74_right.bind (run row10541Orientation.signs 7 0x7291976172616130213032766073)) = box10541_11_gram76_run0 := by decide +kernel

private theorem box10541_11_gram76_run : box10541_11_gram74_right.bind (run row10541Orientation.signs 7 0x7291976172616130213032766073) = box10541_11_gram76_run0 :=
  box10541_11_gram76_run0_eq

def box10541_11_gram76 : Tree 12 := .close 7 0x7291976172616130213032766073
private theorem box10541_11_gram76_checked : box10541_11_gram76.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram76_run (by decide +kernel)

def box10541_11_gram74 : Tree 12 := .split 5 0x97647430421090414031 3 6 (185380471069630) box10541_11_gram75 box10541_11_gram76
private theorem box10541_11_gram74_checked : box10541_11_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram74_run box10541_11_gram74_left_eq box10541_11_gram74_right_eq box10541_11_gram75_checked box10541_11_gram76_checked

def box10541_11_gram72 : Tree 12 := .split 0 0x0 3 4 (73881821439232) box10541_11_gram73 box10541_11_gram74
private theorem box10541_11_gram72_checked : box10541_11_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram72_run box10541_11_gram72_left_eq box10541_11_gram72_right_eq box10541_11_gram73_checked box10541_11_gram74_checked

def box10541_11_gram68 : Tree 12 := .split 18 0x321043802130321040314380213032104031213032104380726021303276807360737063 4 6 (-162539828117555) box10541_11_gram69 box10541_11_gram72
private theorem box10541_11_gram68_checked : box10541_11_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram68_run box10541_11_gram68_left_eq box10541_11_gram68_right_eq box10541_11_gram69_checked box10541_11_gram72_checked

def box10541_11_gram52 : Tree 12 := .split 2 0x90414031 3 6 (162539828117554) box10541_11_gram53 box10541_11_gram68
private theorem box10541_11_gram52_checked : box10541_11_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram52_run box10541_11_gram52_left_eq box10541_11_gram52_right_eq box10541_11_gram53_checked box10541_11_gram68_checked

private def box10541_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram51_right.bind (run row10541Orientation.signs 11 0x70838043403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_11_gram77_run0 : Option (Grid 12) := box10541_11_gram77_run0Rows.map Grid.ofRows
private theorem box10541_11_gram77_run0_eq : (box10541_11_gram51_right.bind (run row10541Orientation.signs 11 0x70838043403143104031431040314310403143104031)) = box10541_11_gram77_run0 := by decide +kernel

private theorem box10541_11_gram77_run : box10541_11_gram51_right.bind (run row10541Orientation.signs 11 0x70838043403143104031431040314310403143104031) = box10541_11_gram77_run0 :=
  box10541_11_gram77_run0_eq

private def box10541_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram77_run0 0 0 3 6 (162539828117554) false).map Grid.toRows)
private def box10541_11_gram77_left : Option (Grid 12) := box10541_11_gram77_leftRows.map Grid.ofRows
private theorem box10541_11_gram77_left_eq : splitChild? row10541Orientation.signs box10541_11_gram77_run0 0 0 3 6 (162539828117554) false = box10541_11_gram77_left := by decide +kernel

private def box10541_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram77_run0 0 0 3 6 (162539828117554) true).map Grid.toRows)
private def box10541_11_gram77_right : Option (Grid 12) := box10541_11_gram77_rightRows.map Grid.ofRows
private theorem box10541_11_gram77_right_eq : splitChild? row10541Orientation.signs box10541_11_gram77_run0 0 0 3 6 (162539828117554) true = box10541_11_gram77_right := by decide +kernel

private def box10541_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram77_left.bind (run row10541Orientation.signs 17 0x607381438043743043104210938470838043904140314310a0437263706340314310))).map Grid.toRows)
private def box10541_11_gram78_run0 : Option (Grid 12) := box10541_11_gram78_run0Rows.map Grid.ofRows
private theorem box10541_11_gram78_run0_eq : (box10541_11_gram77_left.bind (run row10541Orientation.signs 17 0x607381438043743043104210938470838043904140314310a0437263706340314310)) = box10541_11_gram78_run0 := by decide +kernel

private theorem box10541_11_gram78_run : box10541_11_gram77_left.bind (run row10541Orientation.signs 17 0x607381438043743043104210938470838043904140314310a0437263706340314310) = box10541_11_gram78_run0 :=
  box10541_11_gram78_run0_eq

private def box10541_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram78_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box10541_11_gram78_left : Option (Grid 12) := box10541_11_gram78_leftRows.map Grid.ofRows
private theorem box10541_11_gram78_left_eq : splitChild? row10541Orientation.signs box10541_11_gram78_run0 0 0 4 6 (-162539828117555) false = box10541_11_gram78_left := by decide +kernel

private def box10541_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram78_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box10541_11_gram78_right : Option (Grid 12) := box10541_11_gram78_rightRows.map Grid.ofRows
private theorem box10541_11_gram78_right_eq : splitChild? row10541Orientation.signs box10541_11_gram78_run0 0 0 4 6 (-162539828117555) true = box10541_11_gram78_right := by decide +kernel

private def box10541_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram78_left.bind (run row10541Orientation.signs 32 0x90849062927198a021309764726374a29062a04292714231324021304296726392713240213042a3726342633240a3949384976442a3749698a4a394a9644263a643))).map Grid.toRows)
private def box10541_11_gram79_run0 : Option (Grid 12) := box10541_11_gram79_run0Rows.map Grid.ofRows
private theorem box10541_11_gram79_run0_eq : (box10541_11_gram78_left.bind (run row10541Orientation.signs 32 0x90849062927198a021309764726374a29062a04292714231324021304296726392713240213042a3726342633240a3949384976442a3749698a4a394a9644263a643)) = box10541_11_gram79_run0 := by decide +kernel

private def box10541_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram79_run0.bind (run row10541Orientation.signs 1 0x9084))).map Grid.toRows)
private def box10541_11_gram79_run32 : Option (Grid 12) := box10541_11_gram79_run32Rows.map Grid.ofRows
private theorem box10541_11_gram79_run32_eq : (box10541_11_gram79_run0.bind (run row10541Orientation.signs 1 0x9084)) = box10541_11_gram79_run32 := by decide +kernel

private theorem box10541_11_gram79_run : box10541_11_gram78_left.bind (run row10541Orientation.signs 33 0x90849062927198a021309764726374a29062a04292714231324021304296726392713240213042a3726342633240a3949384976442a3749698a4a394a9644263a643) = box10541_11_gram79_run32 :=
  run_from_eq row10541Orientation.signs 32 1 0x90849062927198a021309764726374a29062a04292714231324021304296726392713240213042a3726342633240a3949384976442a3749698a4a394a9644263a643 box10541_11_gram79_run0_eq (box10541_11_gram79_run32_eq)

def box10541_11_gram79 : Tree 12 := .close 33 0x90849062927198a021309764726374a29062a04292714231324021304296726392713240213042a3726342633240a3949384976442a3749698a4a394a9644263a643
private theorem box10541_11_gram79_checked : box10541_11_gram79.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram79_run (by decide +kernel)

private def box10541_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram78_right.bind (run row10541Orientation.signs 17 0x98408094906292717240213042967263927142313240214042969084987192719764))).map Grid.toRows)
private def box10541_11_gram80_run0 : Option (Grid 12) := box10541_11_gram80_run0Rows.map Grid.ofRows
private theorem box10541_11_gram80_run0_eq : (box10541_11_gram78_right.bind (run row10541Orientation.signs 17 0x98408094906292717240213042967263927142313240214042969084987192719764)) = box10541_11_gram80_run0 := by decide +kernel

private theorem box10541_11_gram80_run : box10541_11_gram78_right.bind (run row10541Orientation.signs 17 0x98408094906292717240213042967263927142313240214042969084987192719764) = box10541_11_gram80_run0 :=
  box10541_11_gram80_run0_eq

def box10541_11_gram80 : Tree 12 := .close 17 0x98408094906292717240213042967263927142313240214042969084987192719764
private theorem box10541_11_gram80_checked : box10541_11_gram80.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram80_run (by decide +kernel)

def box10541_11_gram78 : Tree 12 := .split 17 0x607381438043743043104210938470838043904140314310a0437263706340314310 4 6 (-162539828117555) box10541_11_gram79 box10541_11_gram80
private theorem box10541_11_gram78_checked : box10541_11_gram78.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram78_run box10541_11_gram78_left_eq box10541_11_gram78_right_eq box10541_11_gram79_checked box10541_11_gram80_checked

private def box10541_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram77_right.bind (run row10541Orientation.signs 32 0x904393729362906263429271976140319721724032406140214061306420432042969764607374a29271726140314270217072606140743064306130431042103276708360737063804340314310))).map Grid.toRows)
private def box10541_11_gram81_run0 : Option (Grid 12) := box10541_11_gram81_run0Rows.map Grid.ofRows
private theorem box10541_11_gram81_run0_eq : (box10541_11_gram77_right.bind (run row10541Orientation.signs 32 0x904393729362906263429271976140319721724032406140214061306420432042969764607374a29271726140314270217072606140743064306130431042103276708360737063804340314310)) = box10541_11_gram81_run0 := by decide +kernel

private def box10541_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram81_run0.bind (run row10541Orientation.signs 7 0x9043937293629062634292719761))).map Grid.toRows)
private def box10541_11_gram81_run32 : Option (Grid 12) := box10541_11_gram81_run32Rows.map Grid.ofRows
private theorem box10541_11_gram81_run32_eq : (box10541_11_gram81_run0.bind (run row10541Orientation.signs 7 0x9043937293629062634292719761)) = box10541_11_gram81_run32 := by decide +kernel

private theorem box10541_11_gram81_run : box10541_11_gram77_right.bind (run row10541Orientation.signs 39 0x904393729362906263429271976140319721724032406140214061306420432042969764607374a29271726140314270217072606140743064306130431042103276708360737063804340314310) = box10541_11_gram81_run32 :=
  run_from_eq row10541Orientation.signs 32 7 0x904393729362906263429271976140319721724032406140214061306420432042969764607374a29271726140314270217072606140743064306130431042103276708360737063804340314310 box10541_11_gram81_run0_eq (box10541_11_gram81_run32_eq)

def box10541_11_gram81 : Tree 12 := .close 39 0x904393729362906263429271976140319721724032406140214061306420432042969764607374a29271726140314270217072606140743064306130431042103276708360737063804340314310
private theorem box10541_11_gram81_checked : box10541_11_gram81.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram81_run (by decide +kernel)

def box10541_11_gram77 : Tree 12 := .split 11 0x70838043403143104031431040314310403143104031 3 6 (162539828117554) box10541_11_gram78 box10541_11_gram81
private theorem box10541_11_gram77_checked : box10541_11_gram77.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram77_run box10541_11_gram77_left_eq box10541_11_gram77_right_eq box10541_11_gram78_checked box10541_11_gram81_checked

def box10541_11_gram51 : Tree 12 := .split 1 0x4380 3 4 (97285269099407) box10541_11_gram52 box10541_11_gram77
private theorem box10541_11_gram51_checked : box10541_11_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram51_run box10541_11_gram51_left_eq box10541_11_gram51_right_eq box10541_11_gram52_checked box10541_11_gram77_checked

private theorem box10541_11_gram82_run : box10541_11_gram50_right.bind (run row10541Orientation.signs 0 0x0) = box10541_11_gram50_right :=
  run_from_zero row10541Orientation.signs 0 box10541_11_gram50_right

private def box10541_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram50_right 0 0 3 4 (97285269099407) false).map Grid.toRows)
private def box10541_11_gram82_left : Option (Grid 12) := box10541_11_gram82_leftRows.map Grid.ofRows
private theorem box10541_11_gram82_left_eq : splitChild? row10541Orientation.signs box10541_11_gram50_right 0 0 3 4 (97285269099407) false = box10541_11_gram82_left := by decide +kernel

private def box10541_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram50_right 0 0 3 4 (97285269099407) true).map Grid.toRows)
private def box10541_11_gram82_right : Option (Grid 12) := box10541_11_gram82_rightRows.map Grid.ofRows
private theorem box10541_11_gram82_right_eq : splitChild? row10541Orientation.signs box10541_11_gram50_right 0 0 3 4 (97285269099407) true = box10541_11_gram82_right := by decide +kernel

private def box10541_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram82_left.bind (run row10541Orientation.signs 3 0x403143804031))).map Grid.toRows)
private def box10541_11_gram83_run0 : Option (Grid 12) := box10541_11_gram83_run0Rows.map Grid.ofRows
private theorem box10541_11_gram83_run0_eq : (box10541_11_gram82_left.bind (run row10541Orientation.signs 3 0x403143804031)) = box10541_11_gram83_run0 := by decide +kernel

private theorem box10541_11_gram83_run : box10541_11_gram82_left.bind (run row10541Orientation.signs 3 0x403143804031) = box10541_11_gram83_run0 :=
  box10541_11_gram83_run0_eq

private def box10541_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram83_run0 0 0 3 6 (162539828117554) false).map Grid.toRows)
private def box10541_11_gram83_left : Option (Grid 12) := box10541_11_gram83_leftRows.map Grid.ofRows
private theorem box10541_11_gram83_left_eq : splitChild? row10541Orientation.signs box10541_11_gram83_run0 0 0 3 6 (162539828117554) false = box10541_11_gram83_left := by decide +kernel

private def box10541_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram83_run0 0 0 3 6 (162539828117554) true).map Grid.toRows)
private def box10541_11_gram83_right : Option (Grid 12) := box10541_11_gram83_rightRows.map Grid.ofRows
private theorem box10541_11_gram83_right_eq : splitChild? row10541Orientation.signs box10541_11_gram83_run0 0 0 3 6 (162539828117554) true = box10541_11_gram83_right := by decide +kernel

private def box10541_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram83_left.bind (run row10541Orientation.signs 2 0x64306043))).map Grid.toRows)
private def box10541_11_gram84_run0 : Option (Grid 12) := box10541_11_gram84_run0Rows.map Grid.ofRows
private theorem box10541_11_gram84_run0_eq : (box10541_11_gram83_left.bind (run row10541Orientation.signs 2 0x64306043)) = box10541_11_gram84_run0 := by decide +kernel

private theorem box10541_11_gram84_run : box10541_11_gram83_left.bind (run row10541Orientation.signs 2 0x64306043) = box10541_11_gram84_run0 :=
  box10541_11_gram84_run0_eq

private def box10541_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram84_run0 0 0 3 4 (73812364361793) false).map Grid.toRows)
private def box10541_11_gram84_left : Option (Grid 12) := box10541_11_gram84_leftRows.map Grid.ofRows
private theorem box10541_11_gram84_left_eq : splitChild? row10541Orientation.signs box10541_11_gram84_run0 0 0 3 4 (73812364361793) false = box10541_11_gram84_left := by decide +kernel

private def box10541_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram84_run0 0 0 3 4 (73812364361793) true).map Grid.toRows)
private def box10541_11_gram84_right : Option (Grid 12) := box10541_11_gram84_rightRows.map Grid.ofRows
private theorem box10541_11_gram84_right_eq : splitChild? row10541Orientation.signs box10541_11_gram84_run0 0 0 3 4 (73812364361793) true = box10541_11_gram84_right := by decide +kernel

private def box10541_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram84_left.bind (run row10541Orientation.signs 3 0x643040836043))).map Grid.toRows)
private def box10541_11_gram85_run0 : Option (Grid 12) := box10541_11_gram85_run0Rows.map Grid.ofRows
private theorem box10541_11_gram85_run0_eq : (box10541_11_gram84_left.bind (run row10541Orientation.signs 3 0x643040836043)) = box10541_11_gram85_run0 := by decide +kernel

private theorem box10541_11_gram85_run : box10541_11_gram84_left.bind (run row10541Orientation.signs 3 0x643040836043) = box10541_11_gram85_run0 :=
  box10541_11_gram85_run0_eq

def box10541_11_gram85 : Tree 12 := .close 3 0x643040836043
private theorem box10541_11_gram85_checked : box10541_11_gram85.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram84_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram85_run (by decide +kernel)

private def box10541_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram84_right.bind (run row10541Orientation.signs 5 0x60436340643060434031))).map Grid.toRows)
private def box10541_11_gram86_run0 : Option (Grid 12) := box10541_11_gram86_run0Rows.map Grid.ofRows
private theorem box10541_11_gram86_run0_eq : (box10541_11_gram84_right.bind (run row10541Orientation.signs 5 0x60436340643060434031)) = box10541_11_gram86_run0 := by decide +kernel

private theorem box10541_11_gram86_run : box10541_11_gram84_right.bind (run row10541Orientation.signs 5 0x60436340643060434031) = box10541_11_gram86_run0 :=
  box10541_11_gram86_run0_eq

def box10541_11_gram86 : Tree 12 := .close 5 0x60436340643060434031
private theorem box10541_11_gram86_checked : box10541_11_gram86.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram86_run (by decide +kernel)

def box10541_11_gram84 : Tree 12 := .split 2 0x64306043 3 4 (73812364361793) box10541_11_gram85 box10541_11_gram86
private theorem box10541_11_gram84_checked : box10541_11_gram84.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram83_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram84_run box10541_11_gram84_left_eq box10541_11_gram84_right_eq box10541_11_gram85_checked box10541_11_gram86_checked

private def box10541_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram83_right.bind (run row10541Orientation.signs 9 0x421021304031438040314380327660737063))).map Grid.toRows)
private def box10541_11_gram87_run0 : Option (Grid 12) := box10541_11_gram87_run0Rows.map Grid.ofRows
private theorem box10541_11_gram87_run0_eq : (box10541_11_gram83_right.bind (run row10541Orientation.signs 9 0x421021304031438040314380327660737063)) = box10541_11_gram87_run0 := by decide +kernel

private theorem box10541_11_gram87_run : box10541_11_gram83_right.bind (run row10541Orientation.signs 9 0x421021304031438040314380327660737063) = box10541_11_gram87_run0 :=
  box10541_11_gram87_run0_eq

private def box10541_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram87_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box10541_11_gram87_left : Option (Grid 12) := box10541_11_gram87_leftRows.map Grid.ofRows
private theorem box10541_11_gram87_left_eq : splitChild? row10541Orientation.signs box10541_11_gram87_run0 0 0 4 6 (-71177256309251) false = box10541_11_gram87_left := by decide +kernel

private def box10541_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram87_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box10541_11_gram87_right : Option (Grid 12) := box10541_11_gram87_rightRows.map Grid.ofRows
private theorem box10541_11_gram87_right_eq : splitChild? row10541Orientation.signs box10541_11_gram87_run0 0 0 4 6 (-71177256309251) true = box10541_11_gram87_right := by decide +kernel

private theorem box10541_11_gram88_run : box10541_11_gram87_left.bind (run row10541Orientation.signs 0 0x0) = box10541_11_gram87_left :=
  run_from_zero row10541Orientation.signs 0 box10541_11_gram87_left

private def box10541_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram87_left 0 0 3 4 (73881821439232) false).map Grid.toRows)
private def box10541_11_gram88_left : Option (Grid 12) := box10541_11_gram88_leftRows.map Grid.ofRows
private theorem box10541_11_gram88_left_eq : splitChild? row10541Orientation.signs box10541_11_gram87_left 0 0 3 4 (73881821439232) false = box10541_11_gram88_left := by decide +kernel

private def box10541_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram87_left 0 0 3 4 (73881821439232) true).map Grid.toRows)
private def box10541_11_gram88_right : Option (Grid 12) := box10541_11_gram88_rightRows.map Grid.ofRows
private theorem box10541_11_gram88_right_eq : splitChild? row10541Orientation.signs box10541_11_gram87_left 0 0 3 4 (73881821439232) true = box10541_11_gram88_right := by decide +kernel

private def box10541_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram88_left.bind (run row10541Orientation.signs 16 0x4320429632769271726143806180726086406340613081438043604340838643))).map Grid.toRows)
private def box10541_11_gram89_run0 : Option (Grid 12) := box10541_11_gram89_run0Rows.map Grid.ofRows
private theorem box10541_11_gram89_run0_eq : (box10541_11_gram88_left.bind (run row10541Orientation.signs 16 0x4320429632769271726143806180726086406340613081438043604340838643)) = box10541_11_gram89_run0 := by decide +kernel

private theorem box10541_11_gram89_run : box10541_11_gram88_left.bind (run row10541Orientation.signs 16 0x4320429632769271726143806180726086406340613081438043604340838643) = box10541_11_gram89_run0 :=
  box10541_11_gram89_run0_eq

def box10541_11_gram89 : Tree 12 := .close 16 0x4320429632769271726143806180726086406340613081438043604340838643
private theorem box10541_11_gram89_checked : box10541_11_gram89.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram88_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram89_run (by decide +kernel)

private def box10541_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram88_right.bind (run row10541Orientation.signs 4 0x9764743042104031))).map Grid.toRows)
private def box10541_11_gram90_run0 : Option (Grid 12) := box10541_11_gram90_run0Rows.map Grid.ofRows
private theorem box10541_11_gram90_run0_eq : (box10541_11_gram88_right.bind (run row10541Orientation.signs 4 0x9764743042104031)) = box10541_11_gram90_run0 := by decide +kernel

private theorem box10541_11_gram90_run : box10541_11_gram88_right.bind (run row10541Orientation.signs 4 0x9764743042104031) = box10541_11_gram90_run0 :=
  box10541_11_gram90_run0_eq

private def box10541_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram90_run0 0 0 3 6 (185380471069630) false).map Grid.toRows)
private def box10541_11_gram90_left : Option (Grid 12) := box10541_11_gram90_leftRows.map Grid.ofRows
private theorem box10541_11_gram90_left_eq : splitChild? row10541Orientation.signs box10541_11_gram90_run0 0 0 3 6 (185380471069630) false = box10541_11_gram90_left := by decide +kernel

private def box10541_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram90_run0 0 0 3 6 (185380471069630) true).map Grid.toRows)
private def box10541_11_gram90_right : Option (Grid 12) := box10541_11_gram90_rightRows.map Grid.ofRows
private theorem box10541_11_gram90_right_eq : splitChild? row10541Orientation.signs box10541_11_gram90_run0 0 0 3 6 (185380471069630) true = box10541_11_gram90_right := by decide +kernel

private def box10541_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram90_left.bind (run row10541Orientation.signs 8 0x97619721217072606130706470636043))).map Grid.toRows)
private def box10541_11_gram91_run0 : Option (Grid 12) := box10541_11_gram91_run0Rows.map Grid.ofRows
private theorem box10541_11_gram91_run0_eq : (box10541_11_gram90_left.bind (run row10541Orientation.signs 8 0x97619721217072606130706470636043)) = box10541_11_gram91_run0 := by decide +kernel

private theorem box10541_11_gram91_run : box10541_11_gram90_left.bind (run row10541Orientation.signs 8 0x97619721217072606130706470636043) = box10541_11_gram91_run0 :=
  box10541_11_gram91_run0_eq

def box10541_11_gram91 : Tree 12 := .close 8 0x97619721217072606130706470636043
private theorem box10541_11_gram91_checked : box10541_11_gram91.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram91_run (by decide +kernel)

private def box10541_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram90_right.bind (run row10541Orientation.signs 14 0x70949074976474a29062927197217260743042302130327660737063))).map Grid.toRows)
private def box10541_11_gram92_run0 : Option (Grid 12) := box10541_11_gram92_run0Rows.map Grid.ofRows
private theorem box10541_11_gram92_run0_eq : (box10541_11_gram90_right.bind (run row10541Orientation.signs 14 0x70949074976474a29062927197217260743042302130327660737063)) = box10541_11_gram92_run0 := by decide +kernel

private theorem box10541_11_gram92_run : box10541_11_gram90_right.bind (run row10541Orientation.signs 14 0x70949074976474a29062927197217260743042302130327660737063) = box10541_11_gram92_run0 :=
  box10541_11_gram92_run0_eq

def box10541_11_gram92 : Tree 12 := .close 14 0x70949074976474a29062927197217260743042302130327660737063
private theorem box10541_11_gram92_checked : box10541_11_gram92.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram92_run (by decide +kernel)

def box10541_11_gram90 : Tree 12 := .split 4 0x9764743042104031 3 6 (185380471069630) box10541_11_gram91 box10541_11_gram92
private theorem box10541_11_gram90_checked : box10541_11_gram90.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram88_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram90_run box10541_11_gram90_left_eq box10541_11_gram90_right_eq box10541_11_gram91_checked box10541_11_gram92_checked

def box10541_11_gram88 : Tree 12 := .split 0 0x0 3 4 (73881821439232) box10541_11_gram89 box10541_11_gram90
private theorem box10541_11_gram88_checked : box10541_11_gram88.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram88_run box10541_11_gram88_left_eq box10541_11_gram88_right_eq box10541_11_gram89_checked box10541_11_gram90_checked

private def box10541_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram87_right.bind (run row10541Orientation.signs 8 0x64304320427632764063726063406043))).map Grid.toRows)
private def box10541_11_gram93_run0 : Option (Grid 12) := box10541_11_gram93_run0Rows.map Grid.ofRows
private theorem box10541_11_gram93_run0_eq : (box10541_11_gram87_right.bind (run row10541Orientation.signs 8 0x64304320427632764063726063406043)) = box10541_11_gram93_run0 := by decide +kernel

private theorem box10541_11_gram93_run : box10541_11_gram87_right.bind (run row10541Orientation.signs 8 0x64304320427632764063726063406043) = box10541_11_gram93_run0 :=
  box10541_11_gram93_run0_eq

def box10541_11_gram93 : Tree 12 := .close 8 0x64304320427632764063726063406043
private theorem box10541_11_gram93_checked : box10541_11_gram93.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram93_run (by decide +kernel)

def box10541_11_gram87 : Tree 12 := .split 9 0x421021304031438040314380327660737063 4 6 (-71177256309251) box10541_11_gram88 box10541_11_gram93
private theorem box10541_11_gram87_checked : box10541_11_gram87.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram83_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram87_run box10541_11_gram87_left_eq box10541_11_gram87_right_eq box10541_11_gram88_checked box10541_11_gram93_checked

def box10541_11_gram83 : Tree 12 := .split 3 0x403143804031 3 6 (162539828117554) box10541_11_gram84 box10541_11_gram87
private theorem box10541_11_gram83_checked : box10541_11_gram83.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram82_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram83_run box10541_11_gram83_left_eq box10541_11_gram83_right_eq box10541_11_gram84_checked box10541_11_gram87_checked

private def box10541_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram82_right.bind (run row10541Orientation.signs 12 0x607370838043403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_11_gram94_run0 : Option (Grid 12) := box10541_11_gram94_run0Rows.map Grid.ofRows
private theorem box10541_11_gram94_run0_eq : (box10541_11_gram82_right.bind (run row10541Orientation.signs 12 0x607370838043403143104031431040314310403143104031)) = box10541_11_gram94_run0 := by decide +kernel

private theorem box10541_11_gram94_run : box10541_11_gram82_right.bind (run row10541Orientation.signs 12 0x607370838043403143104031431040314310403143104031) = box10541_11_gram94_run0 :=
  box10541_11_gram94_run0_eq

private def box10541_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram94_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box10541_11_gram94_left : Option (Grid 12) := box10541_11_gram94_leftRows.map Grid.ofRows
private theorem box10541_11_gram94_left_eq : splitChild? row10541Orientation.signs box10541_11_gram94_run0 0 0 4 6 (-71177256309251) false = box10541_11_gram94_left := by decide +kernel

private def box10541_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram94_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box10541_11_gram94_right : Option (Grid 12) := box10541_11_gram94_rightRows.map Grid.ofRows
private theorem box10541_11_gram94_right_eq : splitChild? row10541Orientation.signs box10541_11_gram94_run0 0 0 4 6 (-71177256309251) true = box10541_11_gram94_right := by decide +kernel

private def box10541_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram94_left.bind (run row10541Orientation.signs 2 0x97647430))).map Grid.toRows)
private def box10541_11_gram95_run0 : Option (Grid 12) := box10541_11_gram95_run0Rows.map Grid.ofRows
private theorem box10541_11_gram95_run0_eq : (box10541_11_gram94_left.bind (run row10541Orientation.signs 2 0x97647430)) = box10541_11_gram95_run0 := by decide +kernel

private theorem box10541_11_gram95_run : box10541_11_gram94_left.bind (run row10541Orientation.signs 2 0x97647430) = box10541_11_gram95_run0 :=
  box10541_11_gram95_run0_eq

private def box10541_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram95_run0 0 0 3 6 (163202809092741) false).map Grid.toRows)
private def box10541_11_gram95_left : Option (Grid 12) := box10541_11_gram95_leftRows.map Grid.ofRows
private theorem box10541_11_gram95_left_eq : splitChild? row10541Orientation.signs box10541_11_gram95_run0 0 0 3 6 (163202809092741) false = box10541_11_gram95_left := by decide +kernel

private def box10541_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram95_run0 0 0 3 6 (163202809092741) true).map Grid.toRows)
private def box10541_11_gram95_right : Option (Grid 12) := box10541_11_gram95_rightRows.map Grid.ofRows
private theorem box10541_11_gram95_right_eq : splitChild? row10541Orientation.signs box10541_11_gram95_run0 0 0 3 6 (163202809092741) true = box10541_11_gram95_right := by decide +kernel

private def box10541_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram95_left.bind (run row10541Orientation.signs 2 0x64306043))).map Grid.toRows)
private def box10541_11_gram96_run0 : Option (Grid 12) := box10541_11_gram96_run0Rows.map Grid.ofRows
private theorem box10541_11_gram96_run0_eq : (box10541_11_gram95_left.bind (run row10541Orientation.signs 2 0x64306043)) = box10541_11_gram96_run0 := by decide +kernel

private theorem box10541_11_gram96_run : box10541_11_gram95_left.bind (run row10541Orientation.signs 2 0x64306043) = box10541_11_gram96_run0 :=
  box10541_11_gram96_run0_eq

def box10541_11_gram96 : Tree 12 := .close 2 0x64306043
private theorem box10541_11_gram96_checked : box10541_11_gram96.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram95_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram96_run (by decide +kernel)

private def box10541_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram95_right.bind (run row10541Orientation.signs 10 0x9761972161702170726061407130706460737063))).map Grid.toRows)
private def box10541_11_gram97_run0 : Option (Grid 12) := box10541_11_gram97_run0Rows.map Grid.ofRows
private theorem box10541_11_gram97_run0_eq : (box10541_11_gram95_right.bind (run row10541Orientation.signs 10 0x9761972161702170726061407130706460737063)) = box10541_11_gram97_run0 := by decide +kernel

private theorem box10541_11_gram97_run : box10541_11_gram95_right.bind (run row10541Orientation.signs 10 0x9761972161702170726061407130706460737063) = box10541_11_gram97_run0 :=
  box10541_11_gram97_run0_eq

def box10541_11_gram97 : Tree 12 := .close 10 0x9761972161702170726061407130706460737063
private theorem box10541_11_gram97_checked : box10541_11_gram97.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram97_run (by decide +kernel)

def box10541_11_gram95 : Tree 12 := .split 2 0x97647430 3 6 (163202809092741) box10541_11_gram96 box10541_11_gram97
private theorem box10541_11_gram95_checked : box10541_11_gram95.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram95_run box10541_11_gram95_left_eq box10541_11_gram95_right_eq box10541_11_gram96_checked box10541_11_gram97_checked

private def box10541_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram94_right.bind (run row10541Orientation.signs 8 0x30766074706460737063634074304310))).map Grid.toRows)
private def box10541_11_gram98_run0 : Option (Grid 12) := box10541_11_gram98_run0Rows.map Grid.ofRows
private theorem box10541_11_gram98_run0_eq : (box10541_11_gram94_right.bind (run row10541Orientation.signs 8 0x30766074706460737063634074304310)) = box10541_11_gram98_run0 := by decide +kernel

private theorem box10541_11_gram98_run : box10541_11_gram94_right.bind (run row10541Orientation.signs 8 0x30766074706460737063634074304310) = box10541_11_gram98_run0 :=
  box10541_11_gram98_run0_eq

def box10541_11_gram98 : Tree 12 := .close 8 0x30766074706460737063634074304310
private theorem box10541_11_gram98_checked : box10541_11_gram98.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram94_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram98_run (by decide +kernel)

def box10541_11_gram94 : Tree 12 := .split 12 0x607370838043403143104031431040314310403143104031 4 6 (-71177256309251) box10541_11_gram95 box10541_11_gram98
private theorem box10541_11_gram94_checked : box10541_11_gram94.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram82_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram94_run box10541_11_gram94_left_eq box10541_11_gram94_right_eq box10541_11_gram95_checked box10541_11_gram98_checked

def box10541_11_gram82 : Tree 12 := .split 0 0x0 3 4 (97285269099407) box10541_11_gram83 box10541_11_gram94
private theorem box10541_11_gram82_checked : box10541_11_gram82.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram82_run box10541_11_gram82_left_eq box10541_11_gram82_right_eq box10541_11_gram83_checked box10541_11_gram94_checked

def box10541_11_gram50 : Tree 12 := .split 1 0x6073 4 6 (-116858542213403) box10541_11_gram51 box10541_11_gram82
theorem box10541_11_gram50_checked : box10541_11_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram50_run box10541_11_gram50_left_eq box10541_11_gram50_right_eq box10541_11_gram51_checked box10541_11_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
