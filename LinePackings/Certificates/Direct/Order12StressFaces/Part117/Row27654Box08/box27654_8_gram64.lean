module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box08.Bounds

/-! # Gram checks for row 27654 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_8_gram64_run : box27654_8_gram0_right.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram0_right :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram0_right

private def box27654_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram0_right 0 0 1 7 (-88297452897345) false).map Grid.toRows)
private def box27654_8_gram64_left : Option (Grid 12) := box27654_8_gram64_leftRows.map Grid.ofRows
private theorem box27654_8_gram64_left_eq : splitChild? row27654Orientation.signs box27654_8_gram0_right 0 0 1 7 (-88297452897345) false = box27654_8_gram64_left := by decide +kernel

private def box27654_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram0_right 0 0 1 7 (-88297452897345) true).map Grid.toRows)
private def box27654_8_gram64_right : Option (Grid 12) := box27654_8_gram64_rightRows.map Grid.ofRows
private theorem box27654_8_gram64_right_eq : splitChild? row27654Orientation.signs box27654_8_gram0_right 0 0 1 7 (-88297452897345) true = box27654_8_gram64_right := by decide +kernel

private theorem box27654_8_gram65_run : box27654_8_gram64_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram64_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram64_left

private def box27654_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram64_left 0 0 0 7 (145027697605762) false).map Grid.toRows)
private def box27654_8_gram65_left : Option (Grid 12) := box27654_8_gram65_leftRows.map Grid.ofRows
private theorem box27654_8_gram65_left_eq : splitChild? row27654Orientation.signs box27654_8_gram64_left 0 0 0 7 (145027697605762) false = box27654_8_gram65_left := by decide +kernel

private def box27654_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram64_left 0 0 0 7 (145027697605762) true).map Grid.toRows)
private def box27654_8_gram65_right : Option (Grid 12) := box27654_8_gram65_rightRows.map Grid.ofRows
private theorem box27654_8_gram65_right_eq : splitChild? row27654Orientation.signs box27654_8_gram64_left 0 0 0 7 (145027697605762) true = box27654_8_gram65_right := by decide +kernel

private def box27654_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram65_left.bind (run row27654Orientation.signs 7 0x4350b28750718721217071307310))).map Grid.toRows)
private def box27654_8_gram66_run0 : Option (Grid 12) := box27654_8_gram66_run0Rows.map Grid.ofRows
private theorem box27654_8_gram66_run0_eq : (box27654_8_gram65_left.bind (run row27654Orientation.signs 7 0x4350b28750718721217071307310)) = box27654_8_gram66_run0 := by decide +kernel

private theorem box27654_8_gram66_run : box27654_8_gram65_left.bind (run row27654Orientation.signs 7 0x4350b28750718721217071307310) = box27654_8_gram66_run0 :=
  box27654_8_gram66_run0_eq

private def box27654_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram66_run0 0 0 1 7 (-108696165360809) false).map Grid.toRows)
private def box27654_8_gram66_left : Option (Grid 12) := box27654_8_gram66_leftRows.map Grid.ofRows
private theorem box27654_8_gram66_left_eq : splitChild? row27654Orientation.signs box27654_8_gram66_run0 0 0 1 7 (-108696165360809) false = box27654_8_gram66_left := by decide +kernel

private def box27654_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram66_run0 0 0 1 7 (-108696165360809) true).map Grid.toRows)
private def box27654_8_gram66_right : Option (Grid 12) := box27654_8_gram66_rightRows.map Grid.ofRows
private theorem box27654_8_gram66_right_eq : splitChild? row27654Orientation.signs box27654_8_gram66_run0 0 0 1 7 (-108696165360809) true = box27654_8_gram66_right := by decide +kernel

private def box27654_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram66_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_8_gram67_run0 : Option (Grid 12) := box27654_8_gram67_run0Rows.map Grid.ofRows
private theorem box27654_8_gram67_run0_eq : (box27654_8_gram66_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_8_gram67_run0 := by decide +kernel

private theorem box27654_8_gram67_run : box27654_8_gram66_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_8_gram67_run0 :=
  box27654_8_gram67_run0_eq

def box27654_8_gram67 : Tree 12 := .close 1 0x7210
private theorem box27654_8_gram67_checked : box27654_8_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram67_run (by decide +kernel)

private def box27654_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram66_right.bind (run row27654Orientation.signs 12 0x9540b175905353414031b540954054714371b07150717310))).map Grid.toRows)
private def box27654_8_gram68_run0 : Option (Grid 12) := box27654_8_gram68_run0Rows.map Grid.ofRows
private theorem box27654_8_gram68_run0_eq : (box27654_8_gram66_right.bind (run row27654Orientation.signs 12 0x9540b175905353414031b540954054714371b07150717310)) = box27654_8_gram68_run0 := by decide +kernel

private theorem box27654_8_gram68_run : box27654_8_gram66_right.bind (run row27654Orientation.signs 12 0x9540b175905353414031b540954054714371b07150717310) = box27654_8_gram68_run0 :=
  box27654_8_gram68_run0_eq

private def box27654_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram68_run0 0 0 0 7 (130403147986445) false).map Grid.toRows)
private def box27654_8_gram68_left : Option (Grid 12) := box27654_8_gram68_leftRows.map Grid.ofRows
private theorem box27654_8_gram68_left_eq : splitChild? row27654Orientation.signs box27654_8_gram68_run0 0 0 0 7 (130403147986445) false = box27654_8_gram68_left := by decide +kernel

private def box27654_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram68_run0 0 0 0 7 (130403147986445) true).map Grid.toRows)
private def box27654_8_gram68_right : Option (Grid 12) := box27654_8_gram68_rightRows.map Grid.ofRows
private theorem box27654_8_gram68_right_eq : splitChild? row27654Orientation.signs box27654_8_gram68_run0 0 0 0 7 (130403147986445) true = box27654_8_gram68_right := by decide +kernel

private def box27654_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram68_left.bind (run row27654Orientation.signs 13 0x10baa095a052b071a295b17552739253b532b3213270b1707310))).map Grid.toRows)
private def box27654_8_gram69_run0 : Option (Grid 12) := box27654_8_gram69_run0Rows.map Grid.ofRows
private theorem box27654_8_gram69_run0_eq : (box27654_8_gram68_left.bind (run row27654Orientation.signs 13 0x10baa095a052b071a295b17552739253b532b3213270b1707310)) = box27654_8_gram69_run0 := by decide +kernel

private theorem box27654_8_gram69_run : box27654_8_gram68_left.bind (run row27654Orientation.signs 13 0x10baa095a052b071a295b17552739253b532b3213270b1707310) = box27654_8_gram69_run0 :=
  box27654_8_gram69_run0_eq

def box27654_8_gram69 : Tree 12 := .close 13 0x10baa095a052b071a295b17552739253b532b3213270b1707310
private theorem box27654_8_gram69_checked : box27654_8_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram69_run (by decide +kernel)

private def box27654_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram68_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_8_gram70_run0 : Option (Grid 12) := box27654_8_gram70_run0Rows.map Grid.ofRows
private theorem box27654_8_gram70_run0_eq : (box27654_8_gram68_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_8_gram70_run0 := by decide +kernel

private theorem box27654_8_gram70_run : box27654_8_gram68_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_8_gram70_run0 :=
  box27654_8_gram70_run0_eq

def box27654_8_gram70 : Tree 12 := .close 1 0x7210
private theorem box27654_8_gram70_checked : box27654_8_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram70_run (by decide +kernel)

def box27654_8_gram68 : Tree 12 := .split 12 0x9540b175905353414031b540954054714371b07150717310 0 7 (130403147986445) box27654_8_gram69 box27654_8_gram70
private theorem box27654_8_gram68_checked : box27654_8_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram68_run box27654_8_gram68_left_eq box27654_8_gram68_right_eq box27654_8_gram69_checked box27654_8_gram70_checked

def box27654_8_gram66 : Tree 12 := .split 7 0x4350b28750718721217071307310 1 7 (-108696165360809) box27654_8_gram67 box27654_8_gram68
private theorem box27654_8_gram66_checked : box27654_8_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram66_run box27654_8_gram66_left_eq box27654_8_gram66_right_eq box27654_8_gram67_checked box27654_8_gram68_checked

private def box27654_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram65_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_8_gram71_run0 : Option (Grid 12) := box27654_8_gram71_run0Rows.map Grid.ofRows
private theorem box27654_8_gram71_run0_eq : (box27654_8_gram65_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_8_gram71_run0 := by decide +kernel

private theorem box27654_8_gram71_run : box27654_8_gram65_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_8_gram71_run0 :=
  box27654_8_gram71_run0_eq

def box27654_8_gram71 : Tree 12 := .close 1 0x7210
private theorem box27654_8_gram71_checked : box27654_8_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram71_run (by decide +kernel)

def box27654_8_gram65 : Tree 12 := .split 0 0x0 0 7 (145027697605762) box27654_8_gram66 box27654_8_gram71
private theorem box27654_8_gram65_checked : box27654_8_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram65_run box27654_8_gram65_left_eq box27654_8_gram65_right_eq box27654_8_gram66_checked box27654_8_gram71_checked

private theorem box27654_8_gram72_run : box27654_8_gram64_right.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram64_right :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram64_right

private def box27654_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram64_right 0 0 0 7 (160079190798469) false).map Grid.toRows)
private def box27654_8_gram72_left : Option (Grid 12) := box27654_8_gram72_leftRows.map Grid.ofRows
private theorem box27654_8_gram72_left_eq : splitChild? row27654Orientation.signs box27654_8_gram64_right 0 0 0 7 (160079190798469) false = box27654_8_gram72_left := by decide +kernel

private def box27654_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram64_right 0 0 0 7 (160079190798469) true).map Grid.toRows)
private def box27654_8_gram72_right : Option (Grid 12) := box27654_8_gram72_rightRows.map Grid.ofRows
private theorem box27654_8_gram72_right_eq : splitChild? row27654Orientation.signs box27654_8_gram64_right 0 0 0 7 (160079190798469) true = box27654_8_gram72_right := by decide +kernel

private theorem box27654_8_gram73_run : box27654_8_gram72_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram72_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram72_left

private def box27654_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram72_left 0 0 1 7 (-55264243647719) false).map Grid.toRows)
private def box27654_8_gram73_left : Option (Grid 12) := box27654_8_gram73_leftRows.map Grid.ofRows
private theorem box27654_8_gram73_left_eq : splitChild? row27654Orientation.signs box27654_8_gram72_left 0 0 1 7 (-55264243647719) false = box27654_8_gram73_left := by decide +kernel

private def box27654_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram72_left 0 0 1 7 (-55264243647719) true).map Grid.toRows)
private def box27654_8_gram73_right : Option (Grid 12) := box27654_8_gram73_rightRows.map Grid.ofRows
private theorem box27654_8_gram73_right_eq : splitChild? row27654Orientation.signs box27654_8_gram72_left 0 0 1 7 (-55264243647719) true = box27654_8_gram73_right := by decide +kernel

private theorem box27654_8_gram74_run : box27654_8_gram73_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram73_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram73_left

private def box27654_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram73_left 0 0 0 7 (137928894582798) false).map Grid.toRows)
private def box27654_8_gram74_left : Option (Grid 12) := box27654_8_gram74_leftRows.map Grid.ofRows
private theorem box27654_8_gram74_left_eq : splitChild? row27654Orientation.signs box27654_8_gram73_left 0 0 0 7 (137928894582798) false = box27654_8_gram74_left := by decide +kernel

private def box27654_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram73_left 0 0 0 7 (137928894582798) true).map Grid.toRows)
private def box27654_8_gram74_right : Option (Grid 12) := box27654_8_gram74_rightRows.map Grid.ofRows
private theorem box27654_8_gram74_right_eq : splitChild? row27654Orientation.signs box27654_8_gram73_left 0 0 0 7 (137928894582798) true = box27654_8_gram74_right := by decide +kernel

private theorem box27654_8_gram75_run : box27654_8_gram74_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram74_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram74_left

private def box27654_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram74_left 0 0 1 7 (-71780848272532) false).map Grid.toRows)
private def box27654_8_gram75_left : Option (Grid 12) := box27654_8_gram75_leftRows.map Grid.ofRows
private theorem box27654_8_gram75_left_eq : splitChild? row27654Orientation.signs box27654_8_gram74_left 0 0 1 7 (-71780848272532) false = box27654_8_gram75_left := by decide +kernel

private def box27654_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram74_left 0 0 1 7 (-71780848272532) true).map Grid.toRows)
private def box27654_8_gram75_right : Option (Grid 12) := box27654_8_gram75_rightRows.map Grid.ofRows
private theorem box27654_8_gram75_right_eq : splitChild? row27654Orientation.signs box27654_8_gram74_left 0 0 1 7 (-71780848272532) true = box27654_8_gram75_right := by decide +kernel

private def box27654_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram75_left.bind (run row27654Orientation.signs 3 0x954054715071))).map Grid.toRows)
private def box27654_8_gram76_run0 : Option (Grid 12) := box27654_8_gram76_run0Rows.map Grid.ofRows
private theorem box27654_8_gram76_run0_eq : (box27654_8_gram75_left.bind (run row27654Orientation.signs 3 0x954054715071)) = box27654_8_gram76_run0 := by decide +kernel

private theorem box27654_8_gram76_run : box27654_8_gram75_left.bind (run row27654Orientation.signs 3 0x954054715071) = box27654_8_gram76_run0 :=
  box27654_8_gram76_run0_eq

private def box27654_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram76_run0 0 0 0 7 (126853746474963) false).map Grid.toRows)
private def box27654_8_gram76_left : Option (Grid 12) := box27654_8_gram76_leftRows.map Grid.ofRows
private theorem box27654_8_gram76_left_eq : splitChild? row27654Orientation.signs box27654_8_gram76_run0 0 0 0 7 (126853746474963) false = box27654_8_gram76_left := by decide +kernel

private def box27654_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram76_run0 0 0 0 7 (126853746474963) true).map Grid.toRows)
private def box27654_8_gram76_right : Option (Grid 12) := box27654_8_gram76_rightRows.map Grid.ofRows
private theorem box27654_8_gram76_right_eq : splitChild? row27654Orientation.signs box27654_8_gram76_run0 0 0 0 7 (126853746474963) true = box27654_8_gram76_right := by decide +kernel

private theorem box27654_8_gram77_run : box27654_8_gram76_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram76_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram76_left

private def box27654_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram76_left 0 0 1 7 (-80039150584939) false).map Grid.toRows)
private def box27654_8_gram77_left : Option (Grid 12) := box27654_8_gram77_leftRows.map Grid.ofRows
private theorem box27654_8_gram77_left_eq : splitChild? row27654Orientation.signs box27654_8_gram76_left 0 0 1 7 (-80039150584939) false = box27654_8_gram77_left := by decide +kernel

private def box27654_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram76_left 0 0 1 7 (-80039150584939) true).map Grid.toRows)
private def box27654_8_gram77_right : Option (Grid 12) := box27654_8_gram77_rightRows.map Grid.ofRows
private theorem box27654_8_gram77_right_eq : splitChild? row27654Orientation.signs box27654_8_gram76_left 0 0 1 7 (-80039150584939) true = box27654_8_gram77_right := by decide +kernel

private def box27654_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram77_left.bind (run row27654Orientation.signs 22 0xa4314350a31040b7a395a175a7b4b0a4a394a451a490a470a170a350a0959053534143509540905354715071))).map Grid.toRows)
private def box27654_8_gram78_run0 : Option (Grid 12) := box27654_8_gram78_run0Rows.map Grid.ofRows
private theorem box27654_8_gram78_run0_eq : (box27654_8_gram77_left.bind (run row27654Orientation.signs 22 0xa4314350a31040b7a395a175a7b4b0a4a394a451a490a470a170a350a0959053534143509540905354715071)) = box27654_8_gram78_run0 := by decide +kernel

private theorem box27654_8_gram78_run : box27654_8_gram77_left.bind (run row27654Orientation.signs 22 0xa4314350a31040b7a395a175a7b4b0a4a394a451a490a470a170a350a0959053534143509540905354715071) = box27654_8_gram78_run0 :=
  box27654_8_gram78_run0_eq

def box27654_8_gram78 : Tree 12 := .close 22 0xa4314350a31040b7a395a175a7b4b0a4a394a451a490a470a170a350a0959053534143509540905354715071
private theorem box27654_8_gram78_checked : box27654_8_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram77_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram78_run (by decide +kernel)

private def box27654_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram77_right.bind (run row27654Orientation.signs 4 0x9540b17454715071))).map Grid.toRows)
private def box27654_8_gram79_run0 : Option (Grid 12) := box27654_8_gram79_run0Rows.map Grid.ofRows
private theorem box27654_8_gram79_run0_eq : (box27654_8_gram77_right.bind (run row27654Orientation.signs 4 0x9540b17454715071)) = box27654_8_gram79_run0 := by decide +kernel

private theorem box27654_8_gram79_run : box27654_8_gram77_right.bind (run row27654Orientation.signs 4 0x9540b17454715071) = box27654_8_gram79_run0 :=
  box27654_8_gram79_run0_eq

private def box27654_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram79_run0 0 0 0 7 (121316172421045) false).map Grid.toRows)
private def box27654_8_gram79_left : Option (Grid 12) := box27654_8_gram79_leftRows.map Grid.ofRows
private theorem box27654_8_gram79_left_eq : splitChild? row27654Orientation.signs box27654_8_gram79_run0 0 0 0 7 (121316172421045) false = box27654_8_gram79_left := by decide +kernel

private def box27654_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram79_run0 0 0 0 7 (121316172421045) true).map Grid.toRows)
private def box27654_8_gram79_right : Option (Grid 12) := box27654_8_gram79_rightRows.map Grid.ofRows
private theorem box27654_8_gram79_right_eq : splitChild? row27654Orientation.signs box27654_8_gram79_run0 0 0 0 7 (121316172421045) true = box27654_8_gram79_right := by decide +kernel

private def box27654_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram79_left.bind (run row27654Orientation.signs 6 0xb5a2b2878072872121707310))).map Grid.toRows)
private def box27654_8_gram80_run0 : Option (Grid 12) := box27654_8_gram80_run0Rows.map Grid.ofRows
private theorem box27654_8_gram80_run0_eq : (box27654_8_gram79_left.bind (run row27654Orientation.signs 6 0xb5a2b2878072872121707310)) = box27654_8_gram80_run0 := by decide +kernel

private theorem box27654_8_gram80_run : box27654_8_gram79_left.bind (run row27654Orientation.signs 6 0xb5a2b2878072872121707310) = box27654_8_gram80_run0 :=
  box27654_8_gram80_run0_eq

private def box27654_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram80_run0 0 0 1 7 (-75909999428736) false).map Grid.toRows)
private def box27654_8_gram80_left : Option (Grid 12) := box27654_8_gram80_leftRows.map Grid.ofRows
private theorem box27654_8_gram80_left_eq : splitChild? row27654Orientation.signs box27654_8_gram80_run0 0 0 1 7 (-75909999428736) false = box27654_8_gram80_left := by decide +kernel

private def box27654_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram80_run0 0 0 1 7 (-75909999428736) true).map Grid.toRows)
private def box27654_8_gram80_right : Option (Grid 12) := box27654_8_gram80_rightRows.map Grid.ofRows
private theorem box27654_8_gram80_right_eq : splitChild? row27654Orientation.signs box27654_8_gram80_run0 0 0 1 7 (-75909999428736) true = box27654_8_gram80_right := by decide +kernel

private def box27654_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram80_left.bind (run row27654Orientation.signs 32 0x40a9a475a7b4a0b4b094b9839053b3829852b3528532b281b571a751a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b35285327341534132704350b5409540b28790535471b0715071872121707310))).map Grid.toRows)
private def box27654_8_gram81_run0 : Option (Grid 12) := box27654_8_gram81_run0Rows.map Grid.ofRows
private theorem box27654_8_gram81_run0_eq : (box27654_8_gram80_left.bind (run row27654Orientation.signs 32 0x40a9a475a7b4a0b4b094b9839053b3829852b3528532b281b571a751a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b35285327341534132704350b5409540b28790535471b0715071872121707310)) = box27654_8_gram81_run0 := by decide +kernel

private def box27654_8_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram81_run0.bind (run row27654Orientation.signs 14 0x40a9a475a7b4a0b4b094b9839053b3829852b3528532b281b571a751))).map Grid.toRows)
private def box27654_8_gram81_run32 : Option (Grid 12) := box27654_8_gram81_run32Rows.map Grid.ofRows
private theorem box27654_8_gram81_run32_eq : (box27654_8_gram81_run0.bind (run row27654Orientation.signs 14 0x40a9a475a7b4a0b4b094b9839053b3829852b3528532b281b571a751)) = box27654_8_gram81_run32 := by decide +kernel

private theorem box27654_8_gram81_run : box27654_8_gram80_left.bind (run row27654Orientation.signs 46 0x40a9a475a7b4a0b4b094b9839053b3829852b3528532b281b571a751a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b35285327341534132704350b5409540b28790535471b0715071872121707310) = box27654_8_gram81_run32 :=
  run_from_eq row27654Orientation.signs 32 14 0x40a9a475a7b4a0b4b094b9839053b3829852b3528532b281b571a751a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b35285327341534132704350b5409540b28790535471b0715071872121707310 box27654_8_gram81_run0_eq (box27654_8_gram81_run32_eq)

def box27654_8_gram81 : Tree 12 := .close 46 0x40a9a475a7b4a0b4b094b9839053b3829852b3528532b281b571a751a451b9a0a490b2703270b170a150b5409540b0a9a495a095b983925390539852b35285327341534132704350b5409540b28790535471b0715071872121707310
private theorem box27654_8_gram81_checked : box27654_8_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram81_run (by decide +kernel)

private def box27654_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram80_right.bind (run row27654Orientation.signs 32 0x80b4b0a48094b08484938073807287b184714371b071a451984184b0b170435084b750b791a5b175a175a7b4b0a487b1a451a490b170a150b540b0a9a0958493b98390539852b352a052853232709540a29592539053b07173413270435092509540a475b174905354715071))).map Grid.toRows)
private def box27654_8_gram82_run0 : Option (Grid 12) := box27654_8_gram82_run0Rows.map Grid.ofRows
private theorem box27654_8_gram82_run0_eq : (box27654_8_gram80_right.bind (run row27654Orientation.signs 32 0x80b4b0a48094b08484938073807287b184714371b071a451984184b0b170435084b750b791a5b175a175a7b4b0a487b1a451a490b170a150b540b0a9a0958493b98390539852b352a052853232709540a29592539053b07173413270435092509540a475b174905354715071)) = box27654_8_gram82_run0 := by decide +kernel

private def box27654_8_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram82_run0.bind (run row27654Orientation.signs 22 0x80b4b0a48094b08484938073807287b184714371b071a451984184b0b170435084b750b791a5b175a175a7b4))).map Grid.toRows)
private def box27654_8_gram82_run32 : Option (Grid 12) := box27654_8_gram82_run32Rows.map Grid.ofRows
private theorem box27654_8_gram82_run32_eq : (box27654_8_gram82_run0.bind (run row27654Orientation.signs 22 0x80b4b0a48094b08484938073807287b184714371b071a451984184b0b170435084b750b791a5b175a175a7b4)) = box27654_8_gram82_run32 := by decide +kernel

private theorem box27654_8_gram82_run : box27654_8_gram80_right.bind (run row27654Orientation.signs 54 0x80b4b0a48094b08484938073807287b184714371b071a451984184b0b170435084b750b791a5b175a175a7b4b0a487b1a451a490b170a150b540b0a9a0958493b98390539852b352a052853232709540a29592539053b07173413270435092509540a475b174905354715071) = box27654_8_gram82_run32 :=
  run_from_eq row27654Orientation.signs 32 22 0x80b4b0a48094b08484938073807287b184714371b071a451984184b0b170435084b750b791a5b175a175a7b4b0a487b1a451a490b170a150b540b0a9a0958493b98390539852b352a052853232709540a29592539053b07173413270435092509540a475b174905354715071 box27654_8_gram82_run0_eq (box27654_8_gram82_run32_eq)

def box27654_8_gram82 : Tree 12 := .close 54 0x80b4b0a48094b08484938073807287b184714371b071a451984184b0b170435084b750b791a5b175a175a7b4b0a487b1a451a490b170a150b540b0a9a0958493b98390539852b352a052853232709540a29592539053b07173413270435092509540a475b174905354715071
private theorem box27654_8_gram82_checked : box27654_8_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram82_run (by decide +kernel)

def box27654_8_gram80 : Tree 12 := .split 6 0xb5a2b2878072872121707310 1 7 (-75909999428736) box27654_8_gram81 box27654_8_gram82
private theorem box27654_8_gram80_checked : box27654_8_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram80_run box27654_8_gram80_left_eq box27654_8_gram80_right_eq box27654_8_gram81_checked box27654_8_gram82_checked

private def box27654_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram79_right.bind (run row27654Orientation.signs 32 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b352b270b5409540b0a5a09592539053a0529540a295925390538532b0715071327073207310))).map Grid.toRows)
private def box27654_8_gram83_run0 : Option (Grid 12) := box27654_8_gram83_run0Rows.map Grid.ofRows
private theorem box27654_8_gram83_run0_eq : (box27654_8_gram79_right.bind (run row27654Orientation.signs 32 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b352b270b5409540b0a5a09592539053a0529540a295925390538532b0715071327073207310)) = box27654_8_gram83_run0 := by decide +kernel

private def box27654_8_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram83_run0.bind (run row27654Orientation.signs 3 0xb094b983b382))).map Grid.toRows)
private def box27654_8_gram83_run32 : Option (Grid 12) := box27654_8_gram83_run32Rows.map Grid.ofRows
private theorem box27654_8_gram83_run32_eq : (box27654_8_gram83_run0.bind (run row27654Orientation.signs 3 0xb094b983b382)) = box27654_8_gram83_run32 := by decide +kernel

private theorem box27654_8_gram83_run : box27654_8_gram79_right.bind (run row27654Orientation.signs 35 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b352b270b5409540b0a5a09592539053a0529540a295925390538532b0715071327073207310) = box27654_8_gram83_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b352b270b5409540b0a5a09592539053a0529540a295925390538532b0715071327073207310 box27654_8_gram83_run0_eq (box27654_8_gram83_run32_eq)

def box27654_8_gram83 : Tree 12 := .close 35 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b352b270b5409540b0a5a09592539053a0529540a295925390538532b0715071327073207310
private theorem box27654_8_gram83_checked : box27654_8_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram83_run (by decide +kernel)

def box27654_8_gram79 : Tree 12 := .split 4 0x9540b17454715071 0 7 (121316172421045) box27654_8_gram80 box27654_8_gram83
private theorem box27654_8_gram79_checked : box27654_8_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram77_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram79_run box27654_8_gram79_left_eq box27654_8_gram79_right_eq box27654_8_gram80_checked box27654_8_gram83_checked

def box27654_8_gram77 : Tree 12 := .split 0 0x0 1 7 (-80039150584939) box27654_8_gram78 box27654_8_gram79
private theorem box27654_8_gram77_checked : box27654_8_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram76_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram77_run box27654_8_gram77_left_eq box27654_8_gram77_right_eq box27654_8_gram78_checked box27654_8_gram79_checked

private def box27654_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram76_right.bind (run row27654Orientation.signs 32 0xb983b38298b0b270b940b31040a9a475b175a7b4a0b4b0a4b98380729852b352a751a451b9a0a490a470b270a170b540b0a5a095905395409053853232509540b0745071))).map Grid.toRows)
private def box27654_8_gram84_run0 : Option (Grid 12) := box27654_8_gram84_run0Rows.map Grid.ofRows
private theorem box27654_8_gram84_run0_eq : (box27654_8_gram76_right.bind (run row27654Orientation.signs 32 0xb983b38298b0b270b940b31040a9a475b175a7b4a0b4b0a4b98380729852b352a751a451b9a0a490a470b270a170b540b0a5a095905395409053853232509540b0745071)) = box27654_8_gram84_run0 := by decide +kernel

private def box27654_8_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram84_run0.bind (run row27654Orientation.signs 2 0xb983b382))).map Grid.toRows)
private def box27654_8_gram84_run32 : Option (Grid 12) := box27654_8_gram84_run32Rows.map Grid.ofRows
private theorem box27654_8_gram84_run32_eq : (box27654_8_gram84_run0.bind (run row27654Orientation.signs 2 0xb983b382)) = box27654_8_gram84_run32 := by decide +kernel

private theorem box27654_8_gram84_run : box27654_8_gram76_right.bind (run row27654Orientation.signs 34 0xb983b38298b0b270b940b31040a9a475b175a7b4a0b4b0a4b98380729852b352a751a451b9a0a490a470b270a170b540b0a5a095905395409053853232509540b0745071) = box27654_8_gram84_run32 :=
  run_from_eq row27654Orientation.signs 32 2 0xb983b38298b0b270b940b31040a9a475b175a7b4a0b4b0a4b98380729852b352a751a451b9a0a490a470b270a170b540b0a5a095905395409053853232509540b0745071 box27654_8_gram84_run0_eq (box27654_8_gram84_run32_eq)

def box27654_8_gram84 : Tree 12 := .close 34 0xb983b38298b0b270b940b31040a9a475b175a7b4a0b4b0a4b98380729852b352a751a451b9a0a490a470b270a170b540b0a5a095905395409053853232509540b0745071
private theorem box27654_8_gram84_checked : box27654_8_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram84_run (by decide +kernel)

def box27654_8_gram76 : Tree 12 := .split 3 0x954054715071 0 7 (126853746474963) box27654_8_gram77 box27654_8_gram84
private theorem box27654_8_gram76_checked : box27654_8_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram76_run box27654_8_gram76_left_eq box27654_8_gram76_right_eq box27654_8_gram77_checked box27654_8_gram84_checked

private def box27654_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram75_right.bind (run row27654Orientation.signs 3 0xb17454717351))).map Grid.toRows)
private def box27654_8_gram85_run0 : Option (Grid 12) := box27654_8_gram85_run0Rows.map Grid.ofRows
private theorem box27654_8_gram85_run0_eq : (box27654_8_gram75_right.bind (run row27654Orientation.signs 3 0xb17454717351)) = box27654_8_gram85_run0 := by decide +kernel

private theorem box27654_8_gram85_run : box27654_8_gram75_right.bind (run row27654Orientation.signs 3 0xb17454717351) = box27654_8_gram85_run0 :=
  box27654_8_gram85_run0_eq

private def box27654_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram85_run0 0 0 0 7 (126853746474963) false).map Grid.toRows)
private def box27654_8_gram85_left : Option (Grid 12) := box27654_8_gram85_leftRows.map Grid.ofRows
private theorem box27654_8_gram85_left_eq : splitChild? row27654Orientation.signs box27654_8_gram85_run0 0 0 0 7 (126853746474963) false = box27654_8_gram85_left := by decide +kernel

private def box27654_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram85_run0 0 0 0 7 (126853746474963) true).map Grid.toRows)
private def box27654_8_gram85_right : Option (Grid 12) := box27654_8_gram85_rightRows.map Grid.ofRows
private theorem box27654_8_gram85_right_eq : splitChild? row27654Orientation.signs box27654_8_gram85_run0 0 0 0 7 (126853746474963) true = box27654_8_gram85_right := by decide +kernel

private theorem box27654_8_gram86_run : box27654_8_gram85_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram85_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram85_left

private def box27654_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram85_left 0 0 1 7 (-63522545960126) false).map Grid.toRows)
private def box27654_8_gram86_left : Option (Grid 12) := box27654_8_gram86_leftRows.map Grid.ofRows
private theorem box27654_8_gram86_left_eq : splitChild? row27654Orientation.signs box27654_8_gram85_left 0 0 1 7 (-63522545960126) false = box27654_8_gram86_left := by decide +kernel

private def box27654_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram85_left 0 0 1 7 (-63522545960126) true).map Grid.toRows)
private def box27654_8_gram86_right : Option (Grid 12) := box27654_8_gram86_rightRows.map Grid.ofRows
private theorem box27654_8_gram86_right_eq : splitChild? row27654Orientation.signs box27654_8_gram85_left 0 0 1 7 (-63522545960126) true = box27654_8_gram86_right := by decide +kernel

private def box27654_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram86_left.bind (run row27654Orientation.signs 9 0x954090539540905343509540a47554715071))).map Grid.toRows)
private def box27654_8_gram87_run0 : Option (Grid 12) := box27654_8_gram87_run0Rows.map Grid.ofRows
private theorem box27654_8_gram87_run0_eq : (box27654_8_gram86_left.bind (run row27654Orientation.signs 9 0x954090539540905343509540a47554715071)) = box27654_8_gram87_run0 := by decide +kernel

private theorem box27654_8_gram87_run : box27654_8_gram86_left.bind (run row27654Orientation.signs 9 0x954090539540905343509540a47554715071) = box27654_8_gram87_run0 :=
  box27654_8_gram87_run0_eq

private def box27654_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram87_run0 0 0 0 7 (121316172421045) false).map Grid.toRows)
private def box27654_8_gram87_left : Option (Grid 12) := box27654_8_gram87_leftRows.map Grid.ofRows
private theorem box27654_8_gram87_left_eq : splitChild? row27654Orientation.signs box27654_8_gram87_run0 0 0 0 7 (121316172421045) false = box27654_8_gram87_left := by decide +kernel

private def box27654_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram87_run0 0 0 0 7 (121316172421045) true).map Grid.toRows)
private def box27654_8_gram87_right : Option (Grid 12) := box27654_8_gram87_rightRows.map Grid.ofRows
private theorem box27654_8_gram87_right_eq : splitChild? row27654Orientation.signs box27654_8_gram87_run0 0 0 0 7 (121316172421045) true = box27654_8_gram87_right := by decide +kernel

private theorem box27654_8_gram88_run : box27654_8_gram87_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram87_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram87_left

private def box27654_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram87_left 0 0 1 7 (-67651697116329) false).map Grid.toRows)
private def box27654_8_gram88_left : Option (Grid 12) := box27654_8_gram88_leftRows.map Grid.ofRows
private theorem box27654_8_gram88_left_eq : splitChild? row27654Orientation.signs box27654_8_gram87_left 0 0 1 7 (-67651697116329) false = box27654_8_gram88_left := by decide +kernel

private def box27654_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram87_left 0 0 1 7 (-67651697116329) true).map Grid.toRows)
private def box27654_8_gram88_right : Option (Grid 12) := box27654_8_gram88_rightRows.map Grid.ofRows
private theorem box27654_8_gram88_right_eq : splitChild? row27654Orientation.signs box27654_8_gram87_left 0 0 1 7 (-67651697116329) true = box27654_8_gram88_right := by decide +kernel

private def box27654_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram88_left.bind (run row27654Orientation.signs 32 0x40b840b784a7b0a7a795a095a47584758075a7b497a485938493985287b15071a751a4519741a490b1704350a15085b750b791a5a095a175a7b4a0b4b0a4917487b1a451a490b170a1509740b5409540b0a5a0959053a0529540a2959253905395405471b07150718721327021707310))).map Grid.toRows)
private def box27654_8_gram89_run0 : Option (Grid 12) := box27654_8_gram89_run0Rows.map Grid.ofRows
private theorem box27654_8_gram89_run0_eq : (box27654_8_gram88_left.bind (run row27654Orientation.signs 32 0x40b840b784a7b0a7a795a095a47584758075a7b497a485938493985287b15071a751a4519741a490b1704350a15085b750b791a5a095a175a7b4a0b4b0a4917487b1a451a490b170a1509740b5409540b0a5a0959053a0529540a2959253905395405471b07150718721327021707310)) = box27654_8_gram89_run0 := by decide +kernel

private def box27654_8_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram89_run0.bind (run row27654Orientation.signs 24 0x40b840b784a7b0a7a795a095a47584758075a7b497a485938493985287b15071a751a4519741a490b1704350a15085b7))).map Grid.toRows)
private def box27654_8_gram89_run32 : Option (Grid 12) := box27654_8_gram89_run32Rows.map Grid.ofRows
private theorem box27654_8_gram89_run32_eq : (box27654_8_gram89_run0.bind (run row27654Orientation.signs 24 0x40b840b784a7b0a7a795a095a47584758075a7b497a485938493985287b15071a751a4519741a490b1704350a15085b7)) = box27654_8_gram89_run32 := by decide +kernel

private theorem box27654_8_gram89_run : box27654_8_gram88_left.bind (run row27654Orientation.signs 56 0x40b840b784a7b0a7a795a095a47584758075a7b497a485938493985287b15071a751a4519741a490b1704350a15085b750b791a5a095a175a7b4a0b4b0a4917487b1a451a490b170a1509740b5409540b0a5a0959053a0529540a2959253905395405471b07150718721327021707310) = box27654_8_gram89_run32 :=
  run_from_eq row27654Orientation.signs 32 24 0x40b840b784a7b0a7a795a095a47584758075a7b497a485938493985287b15071a751a4519741a490b1704350a15085b750b791a5a095a175a7b4a0b4b0a4917487b1a451a490b170a1509740b5409540b0a5a0959053a0529540a2959253905395405471b07150718721327021707310 box27654_8_gram89_run0_eq (box27654_8_gram89_run32_eq)

def box27654_8_gram89 : Tree 12 := .close 56 0x40b840b784a7b0a7a795a095a47584758075a7b497a485938493985287b15071a751a4519741a490b1704350a15085b750b791a5a095a175a7b4a0b4b0a4917487b1a451a490b170a1509740b5409540b0a5a0959053a0529540a2959253905395405471b07150718721327021707310
private theorem box27654_8_gram89_checked : box27654_8_gram89.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram88_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram89_run (by decide +kernel)

private def box27654_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram88_right.bind (run row27654Orientation.signs 12 0x80b4b0748493b07380739852873285324371407132707310))).map Grid.toRows)
private def box27654_8_gram90_run0 : Option (Grid 12) := box27654_8_gram90_run0Rows.map Grid.ofRows
private theorem box27654_8_gram90_run0_eq : (box27654_8_gram88_right.bind (run row27654Orientation.signs 12 0x80b4b0748493b07380739852873285324371407132707310)) = box27654_8_gram90_run0 := by decide +kernel

private theorem box27654_8_gram90_run : box27654_8_gram88_right.bind (run row27654Orientation.signs 12 0x80b4b0748493b07380739852873285324371407132707310) = box27654_8_gram90_run0 :=
  box27654_8_gram90_run0_eq

def box27654_8_gram90 : Tree 12 := .close 12 0x80b4b0748493b07380739852873285324371407132707310
private theorem box27654_8_gram90_checked : box27654_8_gram90.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram88_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram90_run (by decide +kernel)

def box27654_8_gram88 : Tree 12 := .split 0 0x0 1 7 (-67651697116329) box27654_8_gram89 box27654_8_gram90
private theorem box27654_8_gram88_checked : box27654_8_gram88.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram87_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram88_run box27654_8_gram88_left_eq box27654_8_gram88_right_eq box27654_8_gram89_checked box27654_8_gram90_checked

private def box27654_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram87_right.bind (run row27654Orientation.signs 32 0x74a5a795a7b497a4a751a4519741a490a15050b791a5a175a7b4a0b4b0a491749053b072b281a451a490b170a1509740b5409540b0a5a0959053a0529540a29592539053b0715071327021707310))).map Grid.toRows)
private def box27654_8_gram91_run0 : Option (Grid 12) := box27654_8_gram91_run0Rows.map Grid.ofRows
private theorem box27654_8_gram91_run0_eq : (box27654_8_gram87_right.bind (run row27654Orientation.signs 32 0x74a5a795a7b497a4a751a4519741a490a15050b791a5a175a7b4a0b4b0a491749053b072b281a451a490b170a1509740b5409540b0a5a0959053a0529540a29592539053b0715071327021707310)) = box27654_8_gram91_run0 := by decide +kernel

private def box27654_8_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram91_run0.bind (run row27654Orientation.signs 7 0x74a5a795a7b497a4a751a4519741))).map Grid.toRows)
private def box27654_8_gram91_run32 : Option (Grid 12) := box27654_8_gram91_run32Rows.map Grid.ofRows
private theorem box27654_8_gram91_run32_eq : (box27654_8_gram91_run0.bind (run row27654Orientation.signs 7 0x74a5a795a7b497a4a751a4519741)) = box27654_8_gram91_run32 := by decide +kernel

private theorem box27654_8_gram91_run : box27654_8_gram87_right.bind (run row27654Orientation.signs 39 0x74a5a795a7b497a4a751a4519741a490a15050b791a5a175a7b4a0b4b0a491749053b072b281a451a490b170a1509740b5409540b0a5a0959053a0529540a29592539053b0715071327021707310) = box27654_8_gram91_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0x74a5a795a7b497a4a751a4519741a490a15050b791a5a175a7b4a0b4b0a491749053b072b281a451a490b170a1509740b5409540b0a5a0959053a0529540a29592539053b0715071327021707310 box27654_8_gram91_run0_eq (box27654_8_gram91_run32_eq)

def box27654_8_gram91 : Tree 12 := .close 39 0x74a5a795a7b497a4a751a4519741a490a15050b791a5a175a7b4a0b4b0a491749053b072b281a451a490b170a1509740b5409540b0a5a0959053a0529540a29592539053b0715071327021707310
private theorem box27654_8_gram91_checked : box27654_8_gram91.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram87_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram91_run (by decide +kernel)

def box27654_8_gram87 : Tree 12 := .split 9 0x954090539540905343509540a47554715071 0 7 (121316172421045) box27654_8_gram88 box27654_8_gram91
private theorem box27654_8_gram87_checked : box27654_8_gram87.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram86_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram87_run box27654_8_gram87_left_eq box27654_8_gram87_right_eq box27654_8_gram88_checked box27654_8_gram91_checked

private def box27654_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram86_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_8_gram92_run0 : Option (Grid 12) := box27654_8_gram92_run0Rows.map Grid.ofRows
private theorem box27654_8_gram92_run0_eq : (box27654_8_gram86_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_8_gram92_run0 := by decide +kernel

private theorem box27654_8_gram92_run : box27654_8_gram86_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_8_gram92_run0 :=
  box27654_8_gram92_run0_eq

def box27654_8_gram92 : Tree 12 := .close 1 0x5471
private theorem box27654_8_gram92_checked : box27654_8_gram92.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram86_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram92_run (by decide +kernel)

def box27654_8_gram86 : Tree 12 := .split 0 0x0 1 7 (-63522545960126) box27654_8_gram87 box27654_8_gram92
private theorem box27654_8_gram86_checked : box27654_8_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram85_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram86_run box27654_8_gram86_left_eq box27654_8_gram86_right_eq box27654_8_gram87_checked box27654_8_gram92_checked

private def box27654_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram85_right.bind (run row27654Orientation.signs 9 0x95409053a0529540a29590539540b0745071))).map Grid.toRows)
private def box27654_8_gram93_run0 : Option (Grid 12) := box27654_8_gram93_run0Rows.map Grid.ofRows
private theorem box27654_8_gram93_run0_eq : (box27654_8_gram85_right.bind (run row27654Orientation.signs 9 0x95409053a0529540a29590539540b0745071)) = box27654_8_gram93_run0 := by decide +kernel

private theorem box27654_8_gram93_run : box27654_8_gram85_right.bind (run row27654Orientation.signs 9 0x95409053a0529540a29590539540b0745071) = box27654_8_gram93_run0 :=
  box27654_8_gram93_run0_eq

private def box27654_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram93_run0 0 0 1 7 (-63522545960126) false).map Grid.toRows)
private def box27654_8_gram93_left : Option (Grid 12) := box27654_8_gram93_leftRows.map Grid.ofRows
private theorem box27654_8_gram93_left_eq : splitChild? row27654Orientation.signs box27654_8_gram93_run0 0 0 1 7 (-63522545960126) false = box27654_8_gram93_left := by decide +kernel

private def box27654_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram93_run0 0 0 1 7 (-63522545960126) true).map Grid.toRows)
private def box27654_8_gram93_right : Option (Grid 12) := box27654_8_gram93_rightRows.map Grid.ofRows
private theorem box27654_8_gram93_right_eq : splitChild? row27654Orientation.signs box27654_8_gram93_run0 0 0 1 7 (-63522545960126) true = box27654_8_gram93_right := by decide +kernel

private def box27654_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram93_left.bind (run row27654Orientation.signs 30 0xb072b28121b0b270b0a9a095b9839053b382b0729852b3528532b281b270b17092503250b5409540b0a5a09592539053b5a254715071327021707310))).map Grid.toRows)
private def box27654_8_gram94_run0 : Option (Grid 12) := box27654_8_gram94_run0Rows.map Grid.ofRows
private theorem box27654_8_gram94_run0_eq : (box27654_8_gram93_left.bind (run row27654Orientation.signs 30 0xb072b28121b0b270b0a9a095b9839053b382b0729852b3528532b281b270b17092503250b5409540b0a5a09592539053b5a254715071327021707310)) = box27654_8_gram94_run0 := by decide +kernel

private theorem box27654_8_gram94_run : box27654_8_gram93_left.bind (run row27654Orientation.signs 30 0xb072b28121b0b270b0a9a095b9839053b382b0729852b3528532b281b270b17092503250b5409540b0a5a09592539053b5a254715071327021707310) = box27654_8_gram94_run0 :=
  box27654_8_gram94_run0_eq

def box27654_8_gram94 : Tree 12 := .close 30 0xb072b28121b0b270b0a9a095b9839053b382b0729852b3528532b281b270b17092503250b5409540b0a5a09592539053b5a254715071327021707310
private theorem box27654_8_gram94_checked : box27654_8_gram94.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram93_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram94_run (by decide +kernel)

private def box27654_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram93_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_8_gram95_run0 : Option (Grid 12) := box27654_8_gram95_run0Rows.map Grid.ofRows
private theorem box27654_8_gram95_run0_eq : (box27654_8_gram93_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_8_gram95_run0 := by decide +kernel

private theorem box27654_8_gram95_run : box27654_8_gram93_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_8_gram95_run0 :=
  box27654_8_gram95_run0_eq

def box27654_8_gram95 : Tree 12 := .close 1 0x5471
private theorem box27654_8_gram95_checked : box27654_8_gram95.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram93_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram95_run (by decide +kernel)

def box27654_8_gram93 : Tree 12 := .split 9 0x95409053a0529540a29590539540b0745071 1 7 (-63522545960126) box27654_8_gram94 box27654_8_gram95
private theorem box27654_8_gram93_checked : box27654_8_gram93.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram85_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram93_run box27654_8_gram93_left_eq box27654_8_gram93_right_eq box27654_8_gram94_checked box27654_8_gram95_checked

def box27654_8_gram85 : Tree 12 := .split 3 0xb17454717351 0 7 (126853746474963) box27654_8_gram86 box27654_8_gram93
private theorem box27654_8_gram85_checked : box27654_8_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram85_run box27654_8_gram85_left_eq box27654_8_gram85_right_eq box27654_8_gram86_checked box27654_8_gram93_checked

def box27654_8_gram75 : Tree 12 := .split 0 0x0 1 7 (-71780848272532) box27654_8_gram76 box27654_8_gram85
private theorem box27654_8_gram75_checked : box27654_8_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram74_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram75_run box27654_8_gram75_left_eq box27654_8_gram75_right_eq box27654_8_gram76_checked box27654_8_gram85_checked

private def box27654_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram74_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_8_gram96_run0 : Option (Grid 12) := box27654_8_gram96_run0Rows.map Grid.ofRows
private theorem box27654_8_gram96_run0_eq : (box27654_8_gram74_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_8_gram96_run0 := by decide +kernel

private theorem box27654_8_gram96_run : box27654_8_gram74_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_8_gram96_run0 :=
  box27654_8_gram96_run0_eq

private def box27654_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram96_run0 0 0 1 7 (-71780848272532) false).map Grid.toRows)
private def box27654_8_gram96_left : Option (Grid 12) := box27654_8_gram96_leftRows.map Grid.ofRows
private theorem box27654_8_gram96_left_eq : splitChild? row27654Orientation.signs box27654_8_gram96_run0 0 0 1 7 (-71780848272532) false = box27654_8_gram96_left := by decide +kernel

private def box27654_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram96_run0 0 0 1 7 (-71780848272532) true).map Grid.toRows)
private def box27654_8_gram96_right : Option (Grid 12) := box27654_8_gram96_rightRows.map Grid.ofRows
private theorem box27654_8_gram96_right_eq : splitChild? row27654Orientation.signs box27654_8_gram96_run0 0 0 1 7 (-71780848272532) true = box27654_8_gram96_right := by decide +kernel

private def box27654_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram96_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_8_gram97_run0 : Option (Grid 12) := box27654_8_gram97_run0Rows.map Grid.ofRows
private theorem box27654_8_gram97_run0_eq : (box27654_8_gram96_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_8_gram97_run0 := by decide +kernel

private theorem box27654_8_gram97_run : box27654_8_gram96_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_8_gram97_run0 :=
  box27654_8_gram97_run0_eq

def box27654_8_gram97 : Tree 12 := .close 1 0x7210
private theorem box27654_8_gram97_checked : box27654_8_gram97.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram96_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram97_run (by decide +kernel)

private def box27654_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram96_right.bind (run row27654Orientation.signs 5 0x10baa095954054715071))).map Grid.toRows)
private def box27654_8_gram98_run0 : Option (Grid 12) := box27654_8_gram98_run0Rows.map Grid.ofRows
private theorem box27654_8_gram98_run0_eq : (box27654_8_gram96_right.bind (run row27654Orientation.signs 5 0x10baa095954054715071)) = box27654_8_gram98_run0 := by decide +kernel

private theorem box27654_8_gram98_run : box27654_8_gram96_right.bind (run row27654Orientation.signs 5 0x10baa095954054715071) = box27654_8_gram98_run0 :=
  box27654_8_gram98_run0_eq

def box27654_8_gram98 : Tree 12 := .close 5 0x10baa095954054715071
private theorem box27654_8_gram98_checked : box27654_8_gram98.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram98_run (by decide +kernel)

def box27654_8_gram96 : Tree 12 := .split 1 0xb074 1 7 (-71780848272532) box27654_8_gram97 box27654_8_gram98
private theorem box27654_8_gram96_checked : box27654_8_gram96.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram74_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram96_run box27654_8_gram96_left_eq box27654_8_gram96_right_eq box27654_8_gram97_checked box27654_8_gram98_checked

def box27654_8_gram74 : Tree 12 := .split 0 0x0 0 7 (137928894582798) box27654_8_gram75 box27654_8_gram96
private theorem box27654_8_gram74_checked : box27654_8_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram73_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram74_run box27654_8_gram74_left_eq box27654_8_gram74_right_eq box27654_8_gram75_checked box27654_8_gram96_checked

private def box27654_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram73_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_8_gram99_run0 : Option (Grid 12) := box27654_8_gram99_run0Rows.map Grid.ofRows
private theorem box27654_8_gram99_run0_eq : (box27654_8_gram73_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_8_gram99_run0 := by decide +kernel

private theorem box27654_8_gram99_run : box27654_8_gram73_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_8_gram99_run0 :=
  box27654_8_gram99_run0_eq

def box27654_8_gram99 : Tree 12 := .close 1 0x5471
private theorem box27654_8_gram99_checked : box27654_8_gram99.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram73_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram99_run (by decide +kernel)

def box27654_8_gram73 : Tree 12 := .split 0 0x0 1 7 (-55264243647719) box27654_8_gram74 box27654_8_gram99
private theorem box27654_8_gram73_checked : box27654_8_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram72_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram73_run box27654_8_gram73_left_eq box27654_8_gram73_right_eq box27654_8_gram74_checked box27654_8_gram99_checked

private def box27654_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram72_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_8_gram100_run0 : Option (Grid 12) := box27654_8_gram100_run0Rows.map Grid.ofRows
private theorem box27654_8_gram100_run0_eq : (box27654_8_gram72_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_8_gram100_run0 := by decide +kernel

private theorem box27654_8_gram100_run : box27654_8_gram72_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_8_gram100_run0 :=
  box27654_8_gram100_run0_eq

def box27654_8_gram100 : Tree 12 := .close 1 0x5470
private theorem box27654_8_gram100_checked : box27654_8_gram100.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram100_run (by decide +kernel)

def box27654_8_gram72 : Tree 12 := .split 0 0x0 0 7 (160079190798469) box27654_8_gram73 box27654_8_gram100
private theorem box27654_8_gram72_checked : box27654_8_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram64_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram72_run box27654_8_gram72_left_eq box27654_8_gram72_right_eq box27654_8_gram73_checked box27654_8_gram100_checked

def box27654_8_gram64 : Tree 12 := .split 0 0x0 1 7 (-88297452897345) box27654_8_gram65 box27654_8_gram72
theorem box27654_8_gram64_checked : box27654_8_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram64_run box27654_8_gram64_left_eq box27654_8_gram64_right_eq box27654_8_gram65_checked box27654_8_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
