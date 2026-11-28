module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram220_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75))).map Grid.toRows)
private def box30328_6_gram280_run0 : Option (Grid 12) := box30328_6_gram280_run0Rows.map Grid.ofRows
private theorem box30328_6_gram280_run0_eq : (box30328_6_gram220_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75)) = box30328_6_gram280_run0 := by decide +kernel

private theorem box30328_6_gram280_run : box30328_6_gram220_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75) = box30328_6_gram280_run0 :=
  box30328_6_gram280_run0_eq

private def box30328_6_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram280_run0 0 0 0 5 (158017747898744) false).map Grid.toRows)
private def box30328_6_gram280_left : Option (Grid 12) := box30328_6_gram280_leftRows.map Grid.ofRows
private theorem box30328_6_gram280_left_eq : splitChild? row30328Orientation.signs box30328_6_gram280_run0 0 0 0 5 (158017747898744) false = box30328_6_gram280_left := by decide +kernel

private def box30328_6_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram280_run0 0 0 0 5 (158017747898744) true).map Grid.toRows)
private def box30328_6_gram280_right : Option (Grid 12) := box30328_6_gram280_rightRows.map Grid.ofRows
private theorem box30328_6_gram280_right_eq : splitChild? row30328Orientation.signs box30328_6_gram280_run0 0 0 0 5 (158017747898744) true = box30328_6_gram280_right := by decide +kernel

private theorem box30328_6_gram281_run : box30328_6_gram280_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram280_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram280_left

private def box30328_6_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram280_left 0 0 0 7 (158017747898744) false).map Grid.toRows)
private def box30328_6_gram281_left : Option (Grid 12) := box30328_6_gram281_leftRows.map Grid.ofRows
private theorem box30328_6_gram281_left_eq : splitChild? row30328Orientation.signs box30328_6_gram280_left 0 0 0 7 (158017747898744) false = box30328_6_gram281_left := by decide +kernel

private def box30328_6_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram280_left 0 0 0 7 (158017747898744) true).map Grid.toRows)
private def box30328_6_gram281_right : Option (Grid 12) := box30328_6_gram281_rightRows.map Grid.ofRows
private theorem box30328_6_gram281_right_eq : splitChild? row30328Orientation.signs box30328_6_gram280_left 0 0 0 7 (158017747898744) true = box30328_6_gram281_right := by decide +kernel

private theorem box30328_6_gram282_run : box30328_6_gram281_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram281_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram281_left

private def box30328_6_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram281_left 0 0 5 7 (-72981370729288) false).map Grid.toRows)
private def box30328_6_gram282_left : Option (Grid 12) := box30328_6_gram282_leftRows.map Grid.ofRows
private theorem box30328_6_gram282_left_eq : splitChild? row30328Orientation.signs box30328_6_gram281_left 0 0 5 7 (-72981370729288) false = box30328_6_gram282_left := by decide +kernel

private def box30328_6_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram281_left 0 0 5 7 (-72981370729288) true).map Grid.toRows)
private def box30328_6_gram282_right : Option (Grid 12) := box30328_6_gram282_rightRows.map Grid.ofRows
private theorem box30328_6_gram282_right_eq : splitChild? row30328Orientation.signs box30328_6_gram281_left 0 0 5 7 (-72981370729288) true = box30328_6_gram282_right := by decide +kernel

private def box30328_6_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram282_left.bind (run row30328Orientation.signs 7 0xb2a680736052a6b765b787b5ba75))).map Grid.toRows)
private def box30328_6_gram283_run0 : Option (Grid 12) := box30328_6_gram283_run0Rows.map Grid.ofRows
private theorem box30328_6_gram283_run0_eq : (box30328_6_gram282_left.bind (run row30328Orientation.signs 7 0xb2a680736052a6b765b787b5ba75)) = box30328_6_gram283_run0 := by decide +kernel

private theorem box30328_6_gram283_run : box30328_6_gram282_left.bind (run row30328Orientation.signs 7 0xb2a680736052a6b765b787b5ba75) = box30328_6_gram283_run0 :=
  box30328_6_gram283_run0_eq

private def box30328_6_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram283_run0 0 0 0 5 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram283_left : Option (Grid 12) := box30328_6_gram283_leftRows.map Grid.ofRows
private theorem box30328_6_gram283_left_eq : splitChild? row30328Orientation.signs box30328_6_gram283_run0 0 0 0 5 (134486167441727) false = box30328_6_gram283_left := by decide +kernel

private def box30328_6_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram283_run0 0 0 0 5 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram283_right : Option (Grid 12) := box30328_6_gram283_rightRows.map Grid.ofRows
private theorem box30328_6_gram283_right_eq : splitChild? row30328Orientation.signs box30328_6_gram283_run0 0 0 0 5 (134486167441727) true = box30328_6_gram283_right := by decide +kernel

private def box30328_6_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram283_left.bind (run row30328Orientation.signs 25 0x762060b8b0a772867285a085867580757083a873b05280528250873082b6b285805282508230321082b63180865081502150))).map Grid.toRows)
private def box30328_6_gram284_run0 : Option (Grid 12) := box30328_6_gram284_run0Rows.map Grid.ofRows
private theorem box30328_6_gram284_run0_eq : (box30328_6_gram283_left.bind (run row30328Orientation.signs 25 0x762060b8b0a772867285a085867580757083a873b05280528250873082b6b285805282508230321082b63180865081502150)) = box30328_6_gram284_run0 := by decide +kernel

private theorem box30328_6_gram284_run : box30328_6_gram283_left.bind (run row30328Orientation.signs 25 0x762060b8b0a772867285a085867580757083a873b05280528250873082b6b285805282508230321082b63180865081502150) = box30328_6_gram284_run0 :=
  box30328_6_gram284_run0_eq

def box30328_6_gram284 : Tree 12 := .close 25 0x762060b8b0a772867285a085867580757083a873b05280528250873082b6b285805282508230321082b63180865081502150
private theorem box30328_6_gram284_checked : box30328_6_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram283_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram284_run (by decide +kernel)

private def box30328_6_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram283_right.bind (run row30328Orientation.signs 17 0x65206587608787b68675708380527680825087308052821082b66052865081502150))).map Grid.toRows)
private def box30328_6_gram285_run0 : Option (Grid 12) := box30328_6_gram285_run0Rows.map Grid.ofRows
private theorem box30328_6_gram285_run0_eq : (box30328_6_gram283_right.bind (run row30328Orientation.signs 17 0x65206587608787b68675708380527680825087308052821082b66052865081502150)) = box30328_6_gram285_run0 := by decide +kernel

private theorem box30328_6_gram285_run : box30328_6_gram283_right.bind (run row30328Orientation.signs 17 0x65206587608787b68675708380527680825087308052821082b66052865081502150) = box30328_6_gram285_run0 :=
  box30328_6_gram285_run0_eq

def box30328_6_gram285 : Tree 12 := .close 17 0x65206587608787b68675708380527680825087308052821082b66052865081502150
private theorem box30328_6_gram285_checked : box30328_6_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram283_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram285_run (by decide +kernel)

def box30328_6_gram283 : Tree 12 := .split 7 0xb2a680736052a6b765b787b5ba75 0 5 (134486167441727) box30328_6_gram284 box30328_6_gram285
private theorem box30328_6_gram283_checked : box30328_6_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram282_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram283_run box30328_6_gram283_left_eq box30328_6_gram283_right_eq box30328_6_gram284_checked box30328_6_gram285_checked

private def box30328_6_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram282_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_6_gram286_run0 : Option (Grid 12) := box30328_6_gram286_run0Rows.map Grid.ofRows
private theorem box30328_6_gram286_run0_eq : (box30328_6_gram282_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_6_gram286_run0 := by decide +kernel

private theorem box30328_6_gram286_run : box30328_6_gram282_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_6_gram286_run0 :=
  box30328_6_gram286_run0_eq

def box30328_6_gram286 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_6_gram286_checked : box30328_6_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram282_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram286_run (by decide +kernel)

def box30328_6_gram282 : Tree 12 := .split 0 0x0 5 7 (-72981370729288) box30328_6_gram283 box30328_6_gram286
private theorem box30328_6_gram282_checked : box30328_6_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram281_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram282_run box30328_6_gram282_left_eq box30328_6_gram282_right_eq box30328_6_gram283_checked box30328_6_gram286_checked

private def box30328_6_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram281_right.bind (run row30328Orientation.signs 16 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a6727230))).map Grid.toRows)
private def box30328_6_gram287_run0 : Option (Grid 12) := box30328_6_gram287_run0Rows.map Grid.ofRows
private theorem box30328_6_gram287_run0_eq : (box30328_6_gram281_right.bind (run row30328Orientation.signs 16 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a6727230)) = box30328_6_gram287_run0 := by decide +kernel

private theorem box30328_6_gram287_run : box30328_6_gram281_right.bind (run row30328Orientation.signs 16 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a6727230) = box30328_6_gram287_run0 :=
  box30328_6_gram287_run0_eq

def box30328_6_gram287 : Tree 12 := .close 16 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a6727230
private theorem box30328_6_gram287_checked : box30328_6_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram281_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram287_run (by decide +kernel)

def box30328_6_gram281 : Tree 12 := .split 0 0x0 0 7 (158017747898744) box30328_6_gram282 box30328_6_gram287
private theorem box30328_6_gram281_checked : box30328_6_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram280_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram281_run box30328_6_gram281_left_eq box30328_6_gram281_right_eq box30328_6_gram282_checked box30328_6_gram287_checked

private def box30328_6_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram280_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_6_gram288_run0 : Option (Grid 12) := box30328_6_gram288_run0Rows.map Grid.ofRows
private theorem box30328_6_gram288_run0_eq : (box30328_6_gram280_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_6_gram288_run0 := by decide +kernel

private theorem box30328_6_gram288_run : box30328_6_gram280_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_6_gram288_run0 :=
  box30328_6_gram288_run0_eq

private def box30328_6_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram288_run0 0 0 0 7 (158017747898744) false).map Grid.toRows)
private def box30328_6_gram288_left : Option (Grid 12) := box30328_6_gram288_leftRows.map Grid.ofRows
private theorem box30328_6_gram288_left_eq : splitChild? row30328Orientation.signs box30328_6_gram288_run0 0 0 0 7 (158017747898744) false = box30328_6_gram288_left := by decide +kernel

private def box30328_6_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram288_run0 0 0 0 7 (158017747898744) true).map Grid.toRows)
private def box30328_6_gram288_right : Option (Grid 12) := box30328_6_gram288_rightRows.map Grid.ofRows
private theorem box30328_6_gram288_right_eq : splitChild? row30328Orientation.signs box30328_6_gram288_run0 0 0 0 7 (158017747898744) true = box30328_6_gram288_right := by decide +kernel

private theorem box30328_6_gram289_run : box30328_6_gram288_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram288_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram288_left

private def box30328_6_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram288_left 0 0 5 7 (-72981370729288) false).map Grid.toRows)
private def box30328_6_gram289_left : Option (Grid 12) := box30328_6_gram289_leftRows.map Grid.ofRows
private theorem box30328_6_gram289_left_eq : splitChild? row30328Orientation.signs box30328_6_gram288_left 0 0 5 7 (-72981370729288) false = box30328_6_gram289_left := by decide +kernel

private def box30328_6_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram288_left 0 0 5 7 (-72981370729288) true).map Grid.toRows)
private def box30328_6_gram289_right : Option (Grid 12) := box30328_6_gram289_rightRows.map Grid.ofRows
private theorem box30328_6_gram289_right_eq : splitChild? row30328Orientation.signs box30328_6_gram288_left 0 0 5 7 (-72981370729288) true = box30328_6_gram289_right := by decide +kernel

private def box30328_6_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram289_left.bind (run row30328Orientation.signs 5 0x8073605265b787b5ba75))).map Grid.toRows)
private def box30328_6_gram290_run0 : Option (Grid 12) := box30328_6_gram290_run0Rows.map Grid.ofRows
private theorem box30328_6_gram290_run0_eq : (box30328_6_gram289_left.bind (run row30328Orientation.signs 5 0x8073605265b787b5ba75)) = box30328_6_gram290_run0 := by decide +kernel

private theorem box30328_6_gram290_run : box30328_6_gram289_left.bind (run row30328Orientation.signs 5 0x8073605265b787b5ba75) = box30328_6_gram290_run0 :=
  box30328_6_gram290_run0_eq

private def box30328_6_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram290_run0 0 0 0 5 (181549328355761) false).map Grid.toRows)
private def box30328_6_gram290_left : Option (Grid 12) := box30328_6_gram290_leftRows.map Grid.ofRows
private theorem box30328_6_gram290_left_eq : splitChild? row30328Orientation.signs box30328_6_gram290_run0 0 0 0 5 (181549328355761) false = box30328_6_gram290_left := by decide +kernel

private def box30328_6_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram290_run0 0 0 0 5 (181549328355761) true).map Grid.toRows)
private def box30328_6_gram290_right : Option (Grid 12) := box30328_6_gram290_rightRows.map Grid.ofRows
private theorem box30328_6_gram290_right_eq : splitChild? row30328Orientation.signs box30328_6_gram290_run0 0 0 0 5 (181549328355761) true = box30328_6_gram290_right := by decide +kernel

private def box30328_6_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram290_left.bind (run row30328Orientation.signs 5 0x865060526520b0766052))).map Grid.toRows)
private def box30328_6_gram291_run0 : Option (Grid 12) := box30328_6_gram291_run0Rows.map Grid.ofRows
private theorem box30328_6_gram291_run0_eq : (box30328_6_gram290_left.bind (run row30328Orientation.signs 5 0x865060526520b0766052)) = box30328_6_gram291_run0 := by decide +kernel

private theorem box30328_6_gram291_run : box30328_6_gram290_left.bind (run row30328Orientation.signs 5 0x865060526520b0766052) = box30328_6_gram291_run0 :=
  box30328_6_gram291_run0_eq

private def box30328_6_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram291_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram291_left : Option (Grid 12) := box30328_6_gram291_leftRows.map Grid.ofRows
private theorem box30328_6_gram291_left_eq : splitChild? row30328Orientation.signs box30328_6_gram291_run0 0 0 0 7 (134486167441727) false = box30328_6_gram291_left := by decide +kernel

private def box30328_6_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram291_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram291_right : Option (Grid 12) := box30328_6_gram291_rightRows.map Grid.ofRows
private theorem box30328_6_gram291_right_eq : splitChild? row30328Orientation.signs box30328_6_gram291_run0 0 0 0 7 (134486167441727) true = box30328_6_gram291_right := by decide +kernel

private def box30328_6_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram291_left.bind (run row30328Orientation.signs 7 0x60b8b0a780b6b085807386708760))).map Grid.toRows)
private def box30328_6_gram292_run0 : Option (Grid 12) := box30328_6_gram292_run0Rows.map Grid.ofRows
private theorem box30328_6_gram292_run0_eq : (box30328_6_gram291_left.bind (run row30328Orientation.signs 7 0x60b8b0a780b6b085807386708760)) = box30328_6_gram292_run0 := by decide +kernel

private theorem box30328_6_gram292_run : box30328_6_gram291_left.bind (run row30328Orientation.signs 7 0x60b8b0a780b6b085807386708760) = box30328_6_gram292_run0 :=
  box30328_6_gram292_run0_eq

def box30328_6_gram292 : Tree 12 := .close 7 0x60b8b0a780b6b085807386708760
private theorem box30328_6_gram292_checked : box30328_6_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram291_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram292_run (by decide +kernel)

private def box30328_6_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram291_right.bind (run row30328Orientation.signs 7 0x6580652060b8b0a7b076a0738073))).map Grid.toRows)
private def box30328_6_gram293_run0 : Option (Grid 12) := box30328_6_gram293_run0Rows.map Grid.ofRows
private theorem box30328_6_gram293_run0_eq : (box30328_6_gram291_right.bind (run row30328Orientation.signs 7 0x6580652060b8b0a7b076a0738073)) = box30328_6_gram293_run0 := by decide +kernel

private theorem box30328_6_gram293_run : box30328_6_gram291_right.bind (run row30328Orientation.signs 7 0x6580652060b8b0a7b076a0738073) = box30328_6_gram293_run0 :=
  box30328_6_gram293_run0_eq

def box30328_6_gram293 : Tree 12 := .close 7 0x6580652060b8b0a7b076a0738073
private theorem box30328_6_gram293_checked : box30328_6_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram291_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram293_run (by decide +kernel)

def box30328_6_gram291 : Tree 12 := .split 5 0x865060526520b0766052 0 7 (134486167441727) box30328_6_gram292 box30328_6_gram293
private theorem box30328_6_gram291_checked : box30328_6_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram290_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram291_run box30328_6_gram291_left_eq box30328_6_gram291_right_eq box30328_6_gram292_checked box30328_6_gram293_checked

private def box30328_6_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram290_right.bind (run row30328Orientation.signs 14 0x60b8b076b08580738760807360526520867587656052652060526520))).map Grid.toRows)
private def box30328_6_gram294_run0 : Option (Grid 12) := box30328_6_gram294_run0Rows.map Grid.ofRows
private theorem box30328_6_gram294_run0_eq : (box30328_6_gram290_right.bind (run row30328Orientation.signs 14 0x60b8b076b08580738760807360526520867587656052652060526520)) = box30328_6_gram294_run0 := by decide +kernel

private theorem box30328_6_gram294_run : box30328_6_gram290_right.bind (run row30328Orientation.signs 14 0x60b8b076b08580738760807360526520867587656052652060526520) = box30328_6_gram294_run0 :=
  box30328_6_gram294_run0_eq

def box30328_6_gram294 : Tree 12 := .close 14 0x60b8b076b08580738760807360526520867587656052652060526520
private theorem box30328_6_gram294_checked : box30328_6_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram290_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram294_run (by decide +kernel)

def box30328_6_gram290 : Tree 12 := .split 5 0x8073605265b787b5ba75 0 5 (181549328355761) box30328_6_gram291 box30328_6_gram294
private theorem box30328_6_gram290_checked : box30328_6_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram289_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram290_run box30328_6_gram290_left_eq box30328_6_gram290_right_eq box30328_6_gram291_checked box30328_6_gram294_checked

private def box30328_6_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram289_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_6_gram295_run0 : Option (Grid 12) := box30328_6_gram295_run0Rows.map Grid.ofRows
private theorem box30328_6_gram295_run0_eq : (box30328_6_gram289_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_6_gram295_run0 := by decide +kernel

private theorem box30328_6_gram295_run : box30328_6_gram289_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_6_gram295_run0 :=
  box30328_6_gram295_run0_eq

def box30328_6_gram295 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_6_gram295_checked : box30328_6_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram289_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram295_run (by decide +kernel)

def box30328_6_gram289 : Tree 12 := .split 0 0x0 5 7 (-72981370729288) box30328_6_gram290 box30328_6_gram295
private theorem box30328_6_gram289_checked : box30328_6_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram288_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram289_run box30328_6_gram289_left_eq box30328_6_gram289_right_eq box30328_6_gram290_checked box30328_6_gram295_checked

private def box30328_6_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram288_right.bind (run row30328Orientation.signs 11 0xa073a32032a7a37232a072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_6_gram296_run0 : Option (Grid 12) := box30328_6_gram296_run0Rows.map Grid.ofRows
private theorem box30328_6_gram296_run0_eq : (box30328_6_gram288_right.bind (run row30328Orientation.signs 11 0xa073a32032a7a37232a072a6a073a672a37232707230)) = box30328_6_gram296_run0 := by decide +kernel

private theorem box30328_6_gram296_run : box30328_6_gram288_right.bind (run row30328Orientation.signs 11 0xa073a32032a7a37232a072a6a073a672a37232707230) = box30328_6_gram296_run0 :=
  box30328_6_gram296_run0_eq

def box30328_6_gram296 : Tree 12 := .close 11 0xa073a32032a7a37232a072a6a073a672a37232707230
private theorem box30328_6_gram296_checked : box30328_6_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram288_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram296_run (by decide +kernel)

def box30328_6_gram288 : Tree 12 := .split 1 0xa052 0 7 (158017747898744) box30328_6_gram289 box30328_6_gram296
private theorem box30328_6_gram288_checked : box30328_6_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram280_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram288_run box30328_6_gram288_left_eq box30328_6_gram288_right_eq box30328_6_gram289_checked box30328_6_gram296_checked

def box30328_6_gram280 : Tree 12 := .split 4 0x72a6a6b765a7ba75 0 5 (158017747898744) box30328_6_gram281 box30328_6_gram288
theorem box30328_6_gram280_checked : box30328_6_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram220_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram280_run box30328_6_gram280_left_eq box30328_6_gram280_right_eq box30328_6_gram281_checked box30328_6_gram288_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
