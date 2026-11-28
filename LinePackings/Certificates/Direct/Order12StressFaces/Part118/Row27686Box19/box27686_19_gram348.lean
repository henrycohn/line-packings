module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram348_run : box27686_19_gram347_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram347_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram347_left

private def box27686_19_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram347_left 0 0 1 10 (158658661986134) false).map Grid.toRows)
private def box27686_19_gram348_left : Option (Grid 12) := box27686_19_gram348_leftRows.map Grid.ofRows
private theorem box27686_19_gram348_left_eq : splitChild? row27686Orientation.signs box27686_19_gram347_left 0 0 1 10 (158658661986134) false = box27686_19_gram348_left := by decide +kernel

private def box27686_19_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram347_left 0 0 1 10 (158658661986134) true).map Grid.toRows)
private def box27686_19_gram348_right : Option (Grid 12) := box27686_19_gram348_rightRows.map Grid.ofRows
private theorem box27686_19_gram348_right_eq : splitChild? row27686Orientation.signs box27686_19_gram347_left 0 0 1 10 (158658661986134) true = box27686_19_gram348_right := by decide +kernel

private theorem box27686_19_gram349_run : box27686_19_gram348_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram348_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram348_left

private def box27686_19_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram348_left 0 0 1 7 (-74710986113180) false).map Grid.toRows)
private def box27686_19_gram349_left : Option (Grid 12) := box27686_19_gram349_leftRows.map Grid.ofRows
private theorem box27686_19_gram349_left_eq : splitChild? row27686Orientation.signs box27686_19_gram348_left 0 0 1 7 (-74710986113180) false = box27686_19_gram349_left := by decide +kernel

private def box27686_19_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram348_left 0 0 1 7 (-74710986113180) true).map Grid.toRows)
private def box27686_19_gram349_right : Option (Grid 12) := box27686_19_gram349_rightRows.map Grid.ofRows
private theorem box27686_19_gram349_right_eq : splitChild? row27686Orientation.signs box27686_19_gram348_left 0 0 1 7 (-74710986113180) true = box27686_19_gram349_right := by decide +kernel

private def box27686_19_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram349_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram350_run0 : Option (Grid 12) := box27686_19_gram350_run0Rows.map Grid.ofRows
private theorem box27686_19_gram350_run0_eq : (box27686_19_gram349_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_19_gram350_run0 := by decide +kernel

private theorem box27686_19_gram350_run : box27686_19_gram349_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_19_gram350_run0 :=
  box27686_19_gram350_run0_eq

private def box27686_19_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram350_run0 0 0 1 10 (137165221650219) false).map Grid.toRows)
private def box27686_19_gram350_left : Option (Grid 12) := box27686_19_gram350_leftRows.map Grid.ofRows
private theorem box27686_19_gram350_left_eq : splitChild? row27686Orientation.signs box27686_19_gram350_run0 0 0 1 10 (137165221650219) false = box27686_19_gram350_left := by decide +kernel

private def box27686_19_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram350_run0 0 0 1 10 (137165221650219) true).map Grid.toRows)
private def box27686_19_gram350_right : Option (Grid 12) := box27686_19_gram350_rightRows.map Grid.ofRows
private theorem box27686_19_gram350_right_eq : splitChild? row27686Orientation.signs box27686_19_gram350_run0 0 0 1 10 (137165221650219) true = box27686_19_gram350_right := by decide +kernel

private theorem box27686_19_gram351_run : box27686_19_gram350_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram350_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram350_left

private def box27686_19_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram350_left 0 0 1 7 (-95191383713743) false).map Grid.toRows)
private def box27686_19_gram351_left : Option (Grid 12) := box27686_19_gram351_leftRows.map Grid.ofRows
private theorem box27686_19_gram351_left_eq : splitChild? row27686Orientation.signs box27686_19_gram350_left 0 0 1 7 (-95191383713743) false = box27686_19_gram351_left := by decide +kernel

private def box27686_19_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram350_left 0 0 1 7 (-95191383713743) true).map Grid.toRows)
private def box27686_19_gram351_right : Option (Grid 12) := box27686_19_gram351_rightRows.map Grid.ofRows
private theorem box27686_19_gram351_right_eq : splitChild? row27686Orientation.signs box27686_19_gram350_left 0 0 1 7 (-95191383713743) true = box27686_19_gram351_right := by decide +kernel

private def box27686_19_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram351_left.bind (run row27686Orientation.signs 4 0x4173714343717341))).map Grid.toRows)
private def box27686_19_gram352_run0 : Option (Grid 12) := box27686_19_gram352_run0Rows.map Grid.ofRows
private theorem box27686_19_gram352_run0_eq : (box27686_19_gram351_left.bind (run row27686Orientation.signs 4 0x4173714343717341)) = box27686_19_gram352_run0 := by decide +kernel

private theorem box27686_19_gram352_run : box27686_19_gram351_left.bind (run row27686Orientation.signs 4 0x4173714343717341) = box27686_19_gram352_run0 :=
  box27686_19_gram352_run0_eq

def box27686_19_gram352 : Tree 12 := .close 4 0x4173714343717341
private theorem box27686_19_gram352_checked : box27686_19_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram351_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram352_run (by decide +kernel)

private def box27686_19_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram351_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_19_gram353_run0 : Option (Grid 12) := box27686_19_gram353_run0Rows.map Grid.ofRows
private theorem box27686_19_gram353_run0_eq : (box27686_19_gram351_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_19_gram353_run0 := by decide +kernel

private theorem box27686_19_gram353_run : box27686_19_gram351_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_19_gram353_run0 :=
  box27686_19_gram353_run0_eq

def box27686_19_gram353 : Tree 12 := .close 3 0x317443717341
private theorem box27686_19_gram353_checked : box27686_19_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram351_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram353_run (by decide +kernel)

def box27686_19_gram351 : Tree 12 := .split 0 0x0 1 7 (-95191383713743) box27686_19_gram352 box27686_19_gram353
private theorem box27686_19_gram351_checked : box27686_19_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram350_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram351_run box27686_19_gram351_left_eq box27686_19_gram351_right_eq box27686_19_gram352_checked box27686_19_gram353_checked

private theorem box27686_19_gram354_run : box27686_19_gram350_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram350_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram350_right

private def box27686_19_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram350_right 0 0 1 7 (-95191383713743) false).map Grid.toRows)
private def box27686_19_gram354_left : Option (Grid 12) := box27686_19_gram354_leftRows.map Grid.ofRows
private theorem box27686_19_gram354_left_eq : splitChild? row27686Orientation.signs box27686_19_gram350_right 0 0 1 7 (-95191383713743) false = box27686_19_gram354_left := by decide +kernel

private def box27686_19_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram350_right 0 0 1 7 (-95191383713743) true).map Grid.toRows)
private def box27686_19_gram354_right : Option (Grid 12) := box27686_19_gram354_rightRows.map Grid.ofRows
private theorem box27686_19_gram354_right_eq : splitChild? row27686Orientation.signs box27686_19_gram350_right 0 0 1 7 (-95191383713743) true = box27686_19_gram354_right := by decide +kernel

private def box27686_19_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram354_left.bind (run row27686Orientation.signs 4 0x4173714343717341))).map Grid.toRows)
private def box27686_19_gram355_run0 : Option (Grid 12) := box27686_19_gram355_run0Rows.map Grid.ofRows
private theorem box27686_19_gram355_run0_eq : (box27686_19_gram354_left.bind (run row27686Orientation.signs 4 0x4173714343717341)) = box27686_19_gram355_run0 := by decide +kernel

private theorem box27686_19_gram355_run : box27686_19_gram354_left.bind (run row27686Orientation.signs 4 0x4173714343717341) = box27686_19_gram355_run0 :=
  box27686_19_gram355_run0_eq

def box27686_19_gram355 : Tree 12 := .close 4 0x4173714343717341
private theorem box27686_19_gram355_checked : box27686_19_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram354_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram355_run (by decide +kernel)

private def box27686_19_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram354_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_19_gram356_run0 : Option (Grid 12) := box27686_19_gram356_run0Rows.map Grid.ofRows
private theorem box27686_19_gram356_run0_eq : (box27686_19_gram354_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_19_gram356_run0 := by decide +kernel

private theorem box27686_19_gram356_run : box27686_19_gram354_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_19_gram356_run0 :=
  box27686_19_gram356_run0_eq

def box27686_19_gram356 : Tree 12 := .close 3 0x317443717341
private theorem box27686_19_gram356_checked : box27686_19_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram354_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram356_run (by decide +kernel)

def box27686_19_gram354 : Tree 12 := .split 0 0x0 1 7 (-95191383713743) box27686_19_gram355 box27686_19_gram356
private theorem box27686_19_gram354_checked : box27686_19_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram350_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram354_run box27686_19_gram354_left_eq box27686_19_gram354_right_eq box27686_19_gram355_checked box27686_19_gram356_checked

def box27686_19_gram350 : Tree 12 := .split 4 0x437575a154a1a471 1 10 (137165221650219) box27686_19_gram351 box27686_19_gram354
private theorem box27686_19_gram350_checked : box27686_19_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram349_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram350_run box27686_19_gram350_left_eq box27686_19_gram350_right_eq box27686_19_gram351_checked box27686_19_gram354_checked

private def box27686_19_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram349_right.bind (run row27686Orientation.signs 6 0x703232702130a471a3717031))).map Grid.toRows)
private def box27686_19_gram357_run0 : Option (Grid 12) := box27686_19_gram357_run0Rows.map Grid.ofRows
private theorem box27686_19_gram357_run0_eq : (box27686_19_gram349_right.bind (run row27686Orientation.signs 6 0x703232702130a471a3717031)) = box27686_19_gram357_run0 := by decide +kernel

private theorem box27686_19_gram357_run : box27686_19_gram349_right.bind (run row27686Orientation.signs 6 0x703232702130a471a3717031) = box27686_19_gram357_run0 :=
  box27686_19_gram357_run0_eq

private def box27686_19_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram357_run0 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram357_left : Option (Grid 12) := box27686_19_gram357_leftRows.map Grid.ofRows
private theorem box27686_19_gram357_left_eq : splitChild? row27686Orientation.signs box27686_19_gram357_run0 0 0 3 7 (-54195792629854) false = box27686_19_gram357_left := by decide +kernel

private def box27686_19_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram357_run0 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram357_right : Option (Grid 12) := box27686_19_gram357_rightRows.map Grid.ofRows
private theorem box27686_19_gram357_right_eq : splitChild? row27686Orientation.signs box27686_19_gram357_run0 0 0 3 7 (-54195792629854) true = box27686_19_gram357_right := by decide +kernel

private def box27686_19_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram357_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_19_gram358_run0 : Option (Grid 12) := box27686_19_gram358_run0Rows.map Grid.ofRows
private theorem box27686_19_gram358_run0_eq : (box27686_19_gram357_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_19_gram358_run0 := by decide +kernel

private theorem box27686_19_gram358_run : box27686_19_gram357_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_19_gram358_run0 :=
  box27686_19_gram358_run0_eq

def box27686_19_gram358 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_19_gram358_checked : box27686_19_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram357_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram358_run (by decide +kernel)

private def box27686_19_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram357_right.bind (run row27686Orientation.signs 20 0x3174713243717321213032102173713273212130321021732130321021732130321043a721733270))).map Grid.toRows)
private def box27686_19_gram359_run0 : Option (Grid 12) := box27686_19_gram359_run0Rows.map Grid.ofRows
private theorem box27686_19_gram359_run0_eq : (box27686_19_gram357_right.bind (run row27686Orientation.signs 20 0x3174713243717321213032102173713273212130321021732130321021732130321043a721733270)) = box27686_19_gram359_run0 := by decide +kernel

private theorem box27686_19_gram359_run : box27686_19_gram357_right.bind (run row27686Orientation.signs 20 0x3174713243717321213032102173713273212130321021732130321021732130321043a721733270) = box27686_19_gram359_run0 :=
  box27686_19_gram359_run0_eq

def box27686_19_gram359 : Tree 12 := .close 20 0x3174713243717321213032102173713273212130321021732130321021732130321043a721733270
private theorem box27686_19_gram359_checked : box27686_19_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram357_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram359_run (by decide +kernel)

def box27686_19_gram357 : Tree 12 := .split 6 0x703232702130a471a3717031 3 7 (-54195792629854) box27686_19_gram358 box27686_19_gram359
private theorem box27686_19_gram357_checked : box27686_19_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram349_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram357_run box27686_19_gram357_left_eq box27686_19_gram357_right_eq box27686_19_gram358_checked box27686_19_gram359_checked

def box27686_19_gram349 : Tree 12 := .split 0 0x0 1 7 (-74710986113180) box27686_19_gram350 box27686_19_gram357
private theorem box27686_19_gram349_checked : box27686_19_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram348_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram349_run box27686_19_gram349_left_eq box27686_19_gram349_right_eq box27686_19_gram350_checked box27686_19_gram357_checked

private def box27686_19_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram348_right.bind (run row27686Orientation.signs 8 0x71434371437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_19_gram360_run0 : Option (Grid 12) := box27686_19_gram360_run0Rows.map Grid.ofRows
private theorem box27686_19_gram360_run0_eq : (box27686_19_gram348_right.bind (run row27686Orientation.signs 8 0x71434371437575a371a354a1a471a371)) = box27686_19_gram360_run0 := by decide +kernel

private theorem box27686_19_gram360_run : box27686_19_gram348_right.bind (run row27686Orientation.signs 8 0x71434371437575a371a354a1a471a371) = box27686_19_gram360_run0 :=
  box27686_19_gram360_run0_eq

def box27686_19_gram360 : Tree 12 := .close 8 0x71434371437575a371a354a1a471a371
private theorem box27686_19_gram360_checked : box27686_19_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram348_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram360_run (by decide +kernel)

def box27686_19_gram348 : Tree 12 := .split 0 0x0 1 10 (158658661986134) box27686_19_gram349 box27686_19_gram360
theorem box27686_19_gram348_checked : box27686_19_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram347_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram348_run box27686_19_gram348_left_eq box27686_19_gram348_right_eq box27686_19_gram349_checked box27686_19_gram360_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
