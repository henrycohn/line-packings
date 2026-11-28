module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (198946249656300, 199376114722296)))).map Grid.toRows)
private def box34449_11_start : Option (Grid 11) := box34449_11_startRows.map Grid.ofRows
private theorem box34449_11_start_eq : (some (angleStart row34449Pattern row34449Cuts (198946249656300, 199376114722296))) = box34449_11_start := by decide +kernel

private def box34449_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_start.bind (run row34449Orientation.signs 5 0x21303270a16570326031))).map Grid.toRows)
private def box34449_11_gram0_run0 : Option (Grid 11) := box34449_11_gram0_run0Rows.map Grid.ofRows
private theorem box34449_11_gram0_run0_eq : (box34449_11_start.bind (run row34449Orientation.signs 5 0x21303270a16570326031)) = box34449_11_gram0_run0 := by decide +kernel

private theorem box34449_11_gram0_run : box34449_11_start.bind (run row34449Orientation.signs 5 0x21303270a16570326031) = box34449_11_gram0_run0 :=
  box34449_11_gram0_run0_eq

private def box34449_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram0_run0 0 0 1 9 (99565591750783) false).map Grid.toRows)
private def box34449_11_gram0_left : Option (Grid 11) := box34449_11_gram0_leftRows.map Grid.ofRows
private theorem box34449_11_gram0_left_eq : splitChild? row34449Orientation.signs box34449_11_gram0_run0 0 0 1 9 (99565591750783) false = box34449_11_gram0_left := by decide +kernel

private def box34449_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram0_run0 0 0 1 9 (99565591750783) true).map Grid.toRows)
private def box34449_11_gram0_right : Option (Grid 11) := box34449_11_gram0_rightRows.map Grid.ofRows
private theorem box34449_11_gram0_right_eq : splitChild? row34449Orientation.signs box34449_11_gram0_run0 0 0 1 9 (99565591750783) true = box34449_11_gram0_right := by decide +kernel

private theorem box34449_11_gram1_run : box34449_11_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_11_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_11_gram0_left

private def box34449_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram0_left 0 0 3 9 (-99565591750783) false).map Grid.toRows)
private def box34449_11_gram1_left : Option (Grid 11) := box34449_11_gram1_leftRows.map Grid.ofRows
private theorem box34449_11_gram1_left_eq : splitChild? row34449Orientation.signs box34449_11_gram0_left 0 0 3 9 (-99565591750783) false = box34449_11_gram1_left := by decide +kernel

private def box34449_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram0_left 0 0 3 9 (-99565591750783) true).map Grid.toRows)
private def box34449_11_gram1_right : Option (Grid 11) := box34449_11_gram1_rightRows.map Grid.ofRows
private theorem box34449_11_gram1_right_eq : splitChild? row34449Orientation.signs box34449_11_gram0_left 0 0 3 9 (-99565591750783) true = box34449_11_gram1_right := by decide +kernel

private def box34449_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram1_left.bind (run row34449Orientation.signs 1 0x9043))).map Grid.toRows)
private def box34449_11_gram2_run0 : Option (Grid 11) := box34449_11_gram2_run0Rows.map Grid.ofRows
private theorem box34449_11_gram2_run0_eq : (box34449_11_gram1_left.bind (run row34449Orientation.signs 1 0x9043)) = box34449_11_gram2_run0 := by decide +kernel

private theorem box34449_11_gram2_run : box34449_11_gram1_left.bind (run row34449Orientation.signs 1 0x9043) = box34449_11_gram2_run0 :=
  box34449_11_gram2_run0_eq

private def box34449_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram2_run0 0 0 1 9 (49660330265026) false).map Grid.toRows)
private def box34449_11_gram2_left : Option (Grid 11) := box34449_11_gram2_leftRows.map Grid.ofRows
private theorem box34449_11_gram2_left_eq : splitChild? row34449Orientation.signs box34449_11_gram2_run0 0 0 1 9 (49660330265026) false = box34449_11_gram2_left := by decide +kernel

private def box34449_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram2_run0 0 0 1 9 (49660330265026) true).map Grid.toRows)
private def box34449_11_gram2_right : Option (Grid 11) := box34449_11_gram2_rightRows.map Grid.ofRows
private theorem box34449_11_gram2_right_eq : splitChild? row34449Orientation.signs box34449_11_gram2_run0 0 0 1 9 (49660330265026) true = box34449_11_gram2_right := by decide +kernel

private theorem box34449_11_gram3_run : box34449_11_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_11_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_11_gram2_left

private def box34449_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram2_left 0 0 3 9 (-148499919039796) false).map Grid.toRows)
private def box34449_11_gram3_left : Option (Grid 11) := box34449_11_gram3_leftRows.map Grid.ofRows
private theorem box34449_11_gram3_left_eq : splitChild? row34449Orientation.signs box34449_11_gram2_left 0 0 3 9 (-148499919039796) false = box34449_11_gram3_left := by decide +kernel

private def box34449_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram2_left 0 0 3 9 (-148499919039796) true).map Grid.toRows)
private def box34449_11_gram3_right : Option (Grid 11) := box34449_11_gram3_rightRows.map Grid.ofRows
private theorem box34449_11_gram3_right_eq : splitChild? row34449Orientation.signs box34449_11_gram2_left 0 0 3 9 (-148499919039796) true = box34449_11_gram3_right := by decide +kernel

private def box34449_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram3_left.bind (run row34449Orientation.signs 1 0x7398))).map Grid.toRows)
private def box34449_11_gram4_run0 : Option (Grid 11) := box34449_11_gram4_run0Rows.map Grid.ofRows
private theorem box34449_11_gram4_run0_eq : (box34449_11_gram3_left.bind (run row34449Orientation.signs 1 0x7398)) = box34449_11_gram4_run0 := by decide +kernel

private theorem box34449_11_gram4_run : box34449_11_gram3_left.bind (run row34449Orientation.signs 1 0x7398) = box34449_11_gram4_run0 :=
  box34449_11_gram4_run0_eq

def box34449_11_gram4 : Tree 11 := .close 1 0x7398
private theorem box34449_11_gram4_checked : box34449_11_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram4_run (by decide +kernel)

private def box34449_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram3_right.bind (run row34449Orientation.signs 1 0x8793))).map Grid.toRows)
private def box34449_11_gram5_run0 : Option (Grid 11) := box34449_11_gram5_run0Rows.map Grid.ofRows
private theorem box34449_11_gram5_run0_eq : (box34449_11_gram3_right.bind (run row34449Orientation.signs 1 0x8793)) = box34449_11_gram5_run0 := by decide +kernel

private theorem box34449_11_gram5_run : box34449_11_gram3_right.bind (run row34449Orientation.signs 1 0x8793) = box34449_11_gram5_run0 :=
  box34449_11_gram5_run0_eq

private def box34449_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram5_run0 0 0 1 9 (24707699522148) false).map Grid.toRows)
private def box34449_11_gram5_left : Option (Grid 11) := box34449_11_gram5_leftRows.map Grid.ofRows
private theorem box34449_11_gram5_left_eq : splitChild? row34449Orientation.signs box34449_11_gram5_run0 0 0 1 9 (24707699522148) false = box34449_11_gram5_left := by decide +kernel

private def box34449_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram5_run0 0 0 1 9 (24707699522148) true).map Grid.toRows)
private def box34449_11_gram5_right : Option (Grid 11) := box34449_11_gram5_rightRows.map Grid.ofRows
private theorem box34449_11_gram5_right_eq : splitChild? row34449Orientation.signs box34449_11_gram5_run0 0 0 1 9 (24707699522148) true = box34449_11_gram5_right := by decide +kernel

private def box34449_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram5_left.bind (run row34449Orientation.signs 8 0x7064607276919671764071407064607270646072769170539681504171948691549150919651964194319031))).map Grid.toRows)
private def box34449_11_gram6_run0 : Option (Grid 11) := box34449_11_gram6_run0Rows.map Grid.ofRows
private theorem box34449_11_gram6_run0_eq : (box34449_11_gram5_left.bind (run row34449Orientation.signs 8 0x7064607276919671764071407064607270646072769170539681504171948691549150919651964194319031)) = box34449_11_gram6_run0 := by decide +kernel

private def box34449_11_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram6_run0.bind (run row34449Orientation.signs 8 0x70646072769196717640714070646072706460727691705396815041))).map Grid.toRows)
private def box34449_11_gram6_run8 : Option (Grid 11) := box34449_11_gram6_run8Rows.map Grid.ofRows
private theorem box34449_11_gram6_run8_eq : (box34449_11_gram6_run0.bind (run row34449Orientation.signs 8 0x70646072769196717640714070646072706460727691705396815041)) = box34449_11_gram6_run8 := by decide +kernel

private def box34449_11_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram6_run8.bind (run row34449Orientation.signs 6 0x706460727691967176407140))).map Grid.toRows)
private def box34449_11_gram6_run16 : Option (Grid 11) := box34449_11_gram6_run16Rows.map Grid.ofRows
private theorem box34449_11_gram6_run16_eq : (box34449_11_gram6_run8.bind (run row34449Orientation.signs 6 0x706460727691967176407140)) = box34449_11_gram6_run16 := by decide +kernel

private theorem box34449_11_gram6_run : box34449_11_gram5_left.bind (run row34449Orientation.signs 22 0x7064607276919671764071407064607270646072769170539681504171948691549150919651964194319031) = box34449_11_gram6_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x7064607276919671764071407064607270646072769170539681504171948691549150919651964194319031 box34449_11_gram6_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x70646072769196717640714070646072706460727691705396815041 box34449_11_gram6_run8_eq (box34449_11_gram6_run16_eq))

def box34449_11_gram6 : Tree 11 := .close 22 0x7064607276919671764071407064607270646072769170539681504171948691549150919651964194319031
private theorem box34449_11_gram6_checked : box34449_11_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram6_run (by decide +kernel)

private def box34449_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram5_right.bind (run row34449Orientation.signs 4 0x7681879171949431))).map Grid.toRows)
private def box34449_11_gram7_run0 : Option (Grid 11) := box34449_11_gram7_run0Rows.map Grid.ofRows
private theorem box34449_11_gram7_run0_eq : (box34449_11_gram5_right.bind (run row34449Orientation.signs 4 0x7681879171949431)) = box34449_11_gram7_run0 := by decide +kernel

private theorem box34449_11_gram7_run : box34449_11_gram5_right.bind (run row34449Orientation.signs 4 0x7681879171949431) = box34449_11_gram7_run0 :=
  box34449_11_gram7_run0_eq

private def box34449_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram7_run0 0 0 3 9 (-124032755395290) false).map Grid.toRows)
private def box34449_11_gram7_left : Option (Grid 11) := box34449_11_gram7_leftRows.map Grid.ofRows
private theorem box34449_11_gram7_left_eq : splitChild? row34449Orientation.signs box34449_11_gram7_run0 0 0 3 9 (-124032755395290) false = box34449_11_gram7_left := by decide +kernel

private def box34449_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram7_run0 0 0 3 9 (-124032755395290) true).map Grid.toRows)
private def box34449_11_gram7_right : Option (Grid 11) := box34449_11_gram7_rightRows.map Grid.ofRows
private theorem box34449_11_gram7_right_eq : splitChild? row34449Orientation.signs box34449_11_gram7_run0 0 0 3 9 (-124032755395290) true = box34449_11_gram7_right := by decide +kernel

private def box34449_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram7_left.bind (run row34449Orientation.signs 8 0x9672927396817180327096a88610a398857390738073a9536072768187937143704373987593))).map Grid.toRows)
private def box34449_11_gram8_run0 : Option (Grid 11) := box34449_11_gram8_run0Rows.map Grid.ofRows
private theorem box34449_11_gram8_run0_eq : (box34449_11_gram7_left.bind (run row34449Orientation.signs 8 0x9672927396817180327096a88610a398857390738073a9536072768187937143704373987593)) = box34449_11_gram8_run0 := by decide +kernel

private def box34449_11_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram8_run0.bind (run row34449Orientation.signs 8 0x9672927396817180327096a88610a398857390738073))).map Grid.toRows)
private def box34449_11_gram8_run8 : Option (Grid 11) := box34449_11_gram8_run8Rows.map Grid.ofRows
private theorem box34449_11_gram8_run8_eq : (box34449_11_gram8_run0.bind (run row34449Orientation.signs 8 0x9672927396817180327096a88610a398857390738073)) = box34449_11_gram8_run8 := by decide +kernel

private def box34449_11_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram8_run8.bind (run row34449Orientation.signs 3 0x967292739681))).map Grid.toRows)
private def box34449_11_gram8_run16 : Option (Grid 11) := box34449_11_gram8_run16Rows.map Grid.ofRows
private theorem box34449_11_gram8_run16_eq : (box34449_11_gram8_run8.bind (run row34449Orientation.signs 3 0x967292739681)) = box34449_11_gram8_run16 := by decide +kernel

private theorem box34449_11_gram8_run : box34449_11_gram7_left.bind (run row34449Orientation.signs 19 0x9672927396817180327096a88610a398857390738073a9536072768187937143704373987593) = box34449_11_gram8_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x9672927396817180327096a88610a398857390738073a9536072768187937143704373987593 box34449_11_gram8_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x9672927396817180327096a88610a398857390738073 box34449_11_gram8_run8_eq (box34449_11_gram8_run16_eq))

private def box34449_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram8_run16 0 0 1 9 (37184014893587) false).map Grid.toRows)
private def box34449_11_gram8_left : Option (Grid 11) := box34449_11_gram8_leftRows.map Grid.ofRows
private theorem box34449_11_gram8_left_eq : splitChild? row34449Orientation.signs box34449_11_gram8_run16 0 0 1 9 (37184014893587) false = box34449_11_gram8_left := by decide +kernel

private def box34449_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram8_run16 0 0 1 9 (37184014893587) true).map Grid.toRows)
private def box34449_11_gram8_right : Option (Grid 11) := box34449_11_gram8_rightRows.map Grid.ofRows
private theorem box34449_11_gram8_right_eq : splitChild? row34449Orientation.signs box34449_11_gram8_run16 0 0 1 9 (37184014893587) true = box34449_11_gram8_right := by decide +kernel

private def box34449_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram8_left.bind (run row34449Orientation.signs 8 0x706460727062769196816081967171949431))).map Grid.toRows)
private def box34449_11_gram9_run0 : Option (Grid 11) := box34449_11_gram9_run0Rows.map Grid.ofRows
private theorem box34449_11_gram9_run0_eq : (box34449_11_gram8_left.bind (run row34449Orientation.signs 8 0x706460727062769196816081967171949431)) = box34449_11_gram9_run0 := by decide +kernel

private def box34449_11_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram9_run0.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_11_gram9_run8 : Option (Grid 11) := box34449_11_gram9_run8Rows.map Grid.ofRows
private theorem box34449_11_gram9_run8_eq : (box34449_11_gram9_run0.bind (run row34449Orientation.signs 1 0x7064)) = box34449_11_gram9_run8 := by decide +kernel

private theorem box34449_11_gram9_run : box34449_11_gram8_left.bind (run row34449Orientation.signs 9 0x706460727062769196816081967171949431) = box34449_11_gram9_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x706460727062769196816081967171949431 box34449_11_gram9_run0_eq (box34449_11_gram9_run8_eq)

def box34449_11_gram9 : Tree 11 := .close 9 0x706460727062769196816081967171949431
private theorem box34449_11_gram9_checked : box34449_11_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram9_run (by decide +kernel)

private def box34449_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram8_right.bind (run row34449Orientation.signs 8 0x7086807686a560a57064a0738073a75360727062869176915391a06153415041964076406540714065a8a7987598609496747064a083504360727691859154915091904194319031))).map Grid.toRows)
private def box34449_11_gram10_run0 : Option (Grid 11) := box34449_11_gram10_run0Rows.map Grid.ofRows
private theorem box34449_11_gram10_run0_eq : (box34449_11_gram8_right.bind (run row34449Orientation.signs 8 0x7086807686a560a57064a0738073a75360727062869176915391a06153415041964076406540714065a8a7987598609496747064a083504360727691859154915091904194319031)) = box34449_11_gram10_run0 := by decide +kernel

private def box34449_11_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram10_run0.bind (run row34449Orientation.signs 8 0x7086807686a560a57064a0738073a75360727062869176915391a06153415041964076406540714065a8a7987598609496747064a0835043))).map Grid.toRows)
private def box34449_11_gram10_run8 : Option (Grid 11) := box34449_11_gram10_run8Rows.map Grid.ofRows
private theorem box34449_11_gram10_run8_eq : (box34449_11_gram10_run0.bind (run row34449Orientation.signs 8 0x7086807686a560a57064a0738073a75360727062869176915391a06153415041964076406540714065a8a7987598609496747064a0835043)) = box34449_11_gram10_run8 := by decide +kernel

private def box34449_11_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram10_run8.bind (run row34449Orientation.signs 8 0x7086807686a560a57064a0738073a75360727062869176915391a061534150419640764065407140))).map Grid.toRows)
private def box34449_11_gram10_run16 : Option (Grid 11) := box34449_11_gram10_run16Rows.map Grid.ofRows
private theorem box34449_11_gram10_run16_eq : (box34449_11_gram10_run8.bind (run row34449Orientation.signs 8 0x7086807686a560a57064a0738073a75360727062869176915391a061534150419640764065407140)) = box34449_11_gram10_run16 := by decide +kernel

private def box34449_11_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram10_run16.bind (run row34449Orientation.signs 8 0x7086807686a560a57064a0738073a7536072706286917691))).map Grid.toRows)
private def box34449_11_gram10_run24 : Option (Grid 11) := box34449_11_gram10_run24Rows.map Grid.ofRows
private theorem box34449_11_gram10_run24_eq : (box34449_11_gram10_run16.bind (run row34449Orientation.signs 8 0x7086807686a560a57064a0738073a7536072706286917691)) = box34449_11_gram10_run24 := by decide +kernel

private def box34449_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram10_run24.bind (run row34449Orientation.signs 4 0x7086807686a560a5))).map Grid.toRows)
private def box34449_11_gram10_run32 : Option (Grid 11) := box34449_11_gram10_run32Rows.map Grid.ofRows
private theorem box34449_11_gram10_run32_eq : (box34449_11_gram10_run24.bind (run row34449Orientation.signs 4 0x7086807686a560a5)) = box34449_11_gram10_run32 := by decide +kernel

private theorem box34449_11_gram10_run : box34449_11_gram8_right.bind (run row34449Orientation.signs 36 0x7086807686a560a57064a0738073a75360727062869176915391a06153415041964076406540714065a8a7987598609496747064a083504360727691859154915091904194319031) = box34449_11_gram10_run32 :=
  run_from_eq row34449Orientation.signs 8 28 0x7086807686a560a57064a0738073a75360727062869176915391a06153415041964076406540714065a8a7987598609496747064a083504360727691859154915091904194319031 box34449_11_gram10_run0_eq (run_from_eq row34449Orientation.signs 8 20 0x7086807686a560a57064a0738073a75360727062869176915391a06153415041964076406540714065a8a7987598609496747064a0835043 box34449_11_gram10_run8_eq (run_from_eq row34449Orientation.signs 8 12 0x7086807686a560a57064a0738073a75360727062869176915391a061534150419640764065407140 box34449_11_gram10_run16_eq (run_from_eq row34449Orientation.signs 8 4 0x7086807686a560a57064a0738073a7536072706286917691 box34449_11_gram10_run24_eq (box34449_11_gram10_run32_eq))))

def box34449_11_gram10 : Tree 11 := .close 36 0x7086807686a560a57064a0738073a75360727062869176915391a06153415041964076406540714065a8a7987598609496747064a083504360727691859154915091904194319031
private theorem box34449_11_gram10_checked : box34449_11_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram10_run (by decide +kernel)

def box34449_11_gram8 : Tree 11 := .split 19 0x9672927396817180327096a88610a398857390738073a9536072768187937143704373987593 1 9 (37184014893587) box34449_11_gram9 box34449_11_gram10
private theorem box34449_11_gram8_checked : box34449_11_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram8_run box34449_11_gram8_left_eq box34449_11_gram8_right_eq box34449_11_gram9_checked box34449_11_gram10_checked

private def box34449_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram7_right.bind (run row34449Orientation.signs 8 0x607470646072703276919681967186717031964071949674879381939431))).map Grid.toRows)
private def box34449_11_gram11_run0 : Option (Grid 11) := box34449_11_gram11_run0Rows.map Grid.ofRows
private theorem box34449_11_gram11_run0_eq : (box34449_11_gram7_right.bind (run row34449Orientation.signs 8 0x607470646072703276919681967186717031964071949674879381939431)) = box34449_11_gram11_run0 := by decide +kernel

private def box34449_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram11_run0.bind (run row34449Orientation.signs 7 0x6074706460727032769196819671))).map Grid.toRows)
private def box34449_11_gram11_run8 : Option (Grid 11) := box34449_11_gram11_run8Rows.map Grid.ofRows
private theorem box34449_11_gram11_run8_eq : (box34449_11_gram11_run0.bind (run row34449Orientation.signs 7 0x6074706460727032769196819671)) = box34449_11_gram11_run8 := by decide +kernel

private theorem box34449_11_gram11_run : box34449_11_gram7_right.bind (run row34449Orientation.signs 15 0x607470646072703276919681967186717031964071949674879381939431) = box34449_11_gram11_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x607470646072703276919681967186717031964071949674879381939431 box34449_11_gram11_run0_eq (box34449_11_gram11_run8_eq)

def box34449_11_gram11 : Tree 11 := .close 15 0x607470646072703276919681967186717031964071949674879381939431
private theorem box34449_11_gram11_checked : box34449_11_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram11_run (by decide +kernel)

def box34449_11_gram7 : Tree 11 := .split 4 0x7681879171949431 3 9 (-124032755395290) box34449_11_gram8 box34449_11_gram11
private theorem box34449_11_gram7_checked : box34449_11_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram7_run box34449_11_gram7_left_eq box34449_11_gram7_right_eq box34449_11_gram8_checked box34449_11_gram11_checked

def box34449_11_gram5 : Tree 11 := .split 1 0x8793 1 9 (24707699522148) box34449_11_gram6 box34449_11_gram7
private theorem box34449_11_gram5_checked : box34449_11_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram5_run box34449_11_gram5_left_eq box34449_11_gram5_right_eq box34449_11_gram6_checked box34449_11_gram7_checked

def box34449_11_gram3 : Tree 11 := .split 0 0x0 3 9 (-148499919039796) box34449_11_gram4 box34449_11_gram5
private theorem box34449_11_gram3_checked : box34449_11_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram3_run box34449_11_gram3_left_eq box34449_11_gram3_right_eq box34449_11_gram4_checked box34449_11_gram5_checked

private def box34449_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_11_gram12_run0 : Option (Grid 11) := box34449_11_gram12_run0Rows.map Grid.ofRows
private theorem box34449_11_gram12_run0_eq : (box34449_11_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_11_gram12_run0 := by decide +kernel

private theorem box34449_11_gram12_run : box34449_11_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_11_gram12_run0 :=
  box34449_11_gram12_run0_eq

private def box34449_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram12_run0 0 0 3 9 (-136837565883775) false).map Grid.toRows)
private def box34449_11_gram12_left : Option (Grid 11) := box34449_11_gram12_leftRows.map Grid.ofRows
private theorem box34449_11_gram12_left_eq : splitChild? row34449Orientation.signs box34449_11_gram12_run0 0 0 3 9 (-136837565883775) false = box34449_11_gram12_left := by decide +kernel

private def box34449_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram12_run0 0 0 3 9 (-136837565883775) true).map Grid.toRows)
private def box34449_11_gram12_right : Option (Grid 11) := box34449_11_gram12_rightRows.map Grid.ofRows
private theorem box34449_11_gram12_right_eq : splitChild? row34449Orientation.signs box34449_11_gram12_run0 0 0 3 9 (-136837565883775) true = box34449_11_gram12_right := by decide +kernel

private def box34449_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram12_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681327093878793947384739173714370437398))).map Grid.toRows)
private def box34449_11_gram13_run0 : Option (Grid 11) := box34449_11_gram13_run0Rows.map Grid.ofRows
private theorem box34449_11_gram13_run0_eq : (box34449_11_gram12_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681327093878793947384739173714370437398)) = box34449_11_gram13_run0 := by decide +kernel

private def box34449_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram13_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176813270))).map Grid.toRows)
private def box34449_11_gram13_run8 : Option (Grid 11) := box34449_11_gram13_run8Rows.map Grid.ofRows
private theorem box34449_11_gram13_run8_eq : (box34449_11_gram13_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176813270)) = box34449_11_gram13_run8 := by decide +kernel

private def box34449_11_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram13_run8.bind (run row34449Orientation.signs 1 0x8064))).map Grid.toRows)
private def box34449_11_gram13_run16 : Option (Grid 11) := box34449_11_gram13_run16Rows.map Grid.ofRows
private theorem box34449_11_gram13_run16_eq : (box34449_11_gram13_run8.bind (run row34449Orientation.signs 1 0x8064)) = box34449_11_gram13_run16 := by decide +kernel

private theorem box34449_11_gram13_run : box34449_11_gram12_left.bind (run row34449Orientation.signs 17 0x80648093907386436372607284917681327093878793947384739173714370437398) = box34449_11_gram13_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x80648093907386436372607284917681327093878793947384739173714370437398 box34449_11_gram13_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x806480939073864363726072849176813270 box34449_11_gram13_run8_eq (box34449_11_gram13_run16_eq))

def box34449_11_gram13 : Tree 11 := .close 17 0x80648093907386436372607284917681327093878793947384739173714370437398
private theorem box34449_11_gram13_checked : box34449_11_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram13_run (by decide +kernel)

private def box34449_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram12_right.bind (run row34449Orientation.signs 3 0x8573a9538793))).map Grid.toRows)
private def box34449_11_gram14_run0 : Option (Grid 11) := box34449_11_gram14_run0Rows.map Grid.ofRows
private theorem box34449_11_gram14_run0_eq : (box34449_11_gram12_right.bind (run row34449Orientation.signs 3 0x8573a9538793)) = box34449_11_gram14_run0 := by decide +kernel

private theorem box34449_11_gram14_run : box34449_11_gram12_right.bind (run row34449Orientation.signs 3 0x8573a9538793) = box34449_11_gram14_run0 :=
  box34449_11_gram14_run0_eq

private def box34449_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram14_run0 0 0 1 9 (74612961007904) false).map Grid.toRows)
private def box34449_11_gram14_left : Option (Grid 11) := box34449_11_gram14_leftRows.map Grid.ofRows
private theorem box34449_11_gram14_left_eq : splitChild? row34449Orientation.signs box34449_11_gram14_run0 0 0 1 9 (74612961007904) false = box34449_11_gram14_left := by decide +kernel

private def box34449_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram14_run0 0 0 1 9 (74612961007904) true).map Grid.toRows)
private def box34449_11_gram14_right : Option (Grid 11) := box34449_11_gram14_rightRows.map Grid.ofRows
private theorem box34449_11_gram14_right_eq : splitChild? row34449Orientation.signs box34449_11_gram14_run0 0 0 1 9 (74612961007904) true = box34449_11_gram14_right := by decide +kernel

private theorem box34449_11_gram15_run : box34449_11_gram14_left.bind (run row34449Orientation.signs 0 0x0) = box34449_11_gram14_left :=
  run_from_zero row34449Orientation.signs 0 box34449_11_gram14_left

private def box34449_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram14_left 0 0 3 9 (-118201578817279) false).map Grid.toRows)
private def box34449_11_gram15_left : Option (Grid 11) := box34449_11_gram15_leftRows.map Grid.ofRows
private theorem box34449_11_gram15_left_eq : splitChild? row34449Orientation.signs box34449_11_gram14_left 0 0 3 9 (-118201578817279) false = box34449_11_gram15_left := by decide +kernel

private def box34449_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram14_left 0 0 3 9 (-118201578817279) true).map Grid.toRows)
private def box34449_11_gram15_right : Option (Grid 11) := box34449_11_gram15_rightRows.map Grid.ofRows
private theorem box34449_11_gram15_right_eq : splitChild? row34449Orientation.signs box34449_11_gram14_left 0 0 3 9 (-118201578817279) true = box34449_11_gram15_right := by decide +kernel

private def box34449_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram15_left.bind (run row34449Orientation.signs 8 0x96a8869196a896729273867032706072a9817681a9858793714370438591a798a398739885938093904194319031))).map Grid.toRows)
private def box34449_11_gram16_run0 : Option (Grid 11) := box34449_11_gram16_run0Rows.map Grid.ofRows
private theorem box34449_11_gram16_run0_eq : (box34449_11_gram15_left.bind (run row34449Orientation.signs 8 0x96a8869196a896729273867032706072a9817681a9858793714370438591a798a398739885938093904194319031)) = box34449_11_gram16_run0 := by decide +kernel

private def box34449_11_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram16_run0.bind (run row34449Orientation.signs 8 0x96a8869196a896729273867032706072a9817681a9858793714370438591))).map Grid.toRows)
private def box34449_11_gram16_run8 : Option (Grid 11) := box34449_11_gram16_run8Rows.map Grid.ofRows
private theorem box34449_11_gram16_run8_eq : (box34449_11_gram16_run0.bind (run row34449Orientation.signs 8 0x96a8869196a896729273867032706072a9817681a9858793714370438591)) = box34449_11_gram16_run8 := by decide +kernel

private def box34449_11_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram16_run8.bind (run row34449Orientation.signs 7 0x96a8869196a89672927386703270))).map Grid.toRows)
private def box34449_11_gram16_run16 : Option (Grid 11) := box34449_11_gram16_run16Rows.map Grid.ofRows
private theorem box34449_11_gram16_run16_eq : (box34449_11_gram16_run8.bind (run row34449Orientation.signs 7 0x96a8869196a89672927386703270)) = box34449_11_gram16_run16 := by decide +kernel

private theorem box34449_11_gram16_run : box34449_11_gram15_left.bind (run row34449Orientation.signs 23 0x96a8869196a896729273867032706072a9817681a9858793714370438591a798a398739885938093904194319031) = box34449_11_gram16_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x96a8869196a896729273867032706072a9817681a9858793714370438591a798a398739885938093904194319031 box34449_11_gram16_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x96a8869196a896729273867032706072a9817681a9858793714370438591 box34449_11_gram16_run8_eq (box34449_11_gram16_run16_eq))

private def box34449_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram16_run16 0 0 1 9 (62136645636465) false).map Grid.toRows)
private def box34449_11_gram16_left : Option (Grid 11) := box34449_11_gram16_leftRows.map Grid.ofRows
private theorem box34449_11_gram16_left_eq : splitChild? row34449Orientation.signs box34449_11_gram16_run16 0 0 1 9 (62136645636465) false = box34449_11_gram16_left := by decide +kernel

private def box34449_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram16_run16 0 0 1 9 (62136645636465) true).map Grid.toRows)
private def box34449_11_gram16_right : Option (Grid 11) := box34449_11_gram16_rightRows.map Grid.ofRows
private theorem box34449_11_gram16_right_eq : splitChild? row34449Orientation.signs box34449_11_gram16_run16 0 0 1 9 (62136645636465) true = box34449_11_gram16_right := by decide +kernel

private def box34449_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram16_left.bind (run row34449Orientation.signs 8 0x7064607270627691968160818671719496748193709394319031))).map Grid.toRows)
private def box34449_11_gram17_run0 : Option (Grid 11) := box34449_11_gram17_run0Rows.map Grid.ofRows
private theorem box34449_11_gram17_run0_eq : (box34449_11_gram16_left.bind (run row34449Orientation.signs 8 0x7064607270627691968160818671719496748193709394319031)) = box34449_11_gram17_run0 := by decide +kernel

private def box34449_11_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram17_run0.bind (run row34449Orientation.signs 5 0x70646072706276919681))).map Grid.toRows)
private def box34449_11_gram17_run8 : Option (Grid 11) := box34449_11_gram17_run8Rows.map Grid.ofRows
private theorem box34449_11_gram17_run8_eq : (box34449_11_gram17_run0.bind (run row34449Orientation.signs 5 0x70646072706276919681)) = box34449_11_gram17_run8 := by decide +kernel

private theorem box34449_11_gram17_run : box34449_11_gram16_left.bind (run row34449Orientation.signs 13 0x7064607270627691968160818671719496748193709394319031) = box34449_11_gram17_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x7064607270627691968160818671719496748193709394319031 box34449_11_gram17_run0_eq (box34449_11_gram17_run8_eq)

def box34449_11_gram17 : Tree 11 := .close 13 0x7064607270627691968160818671719496748193709394319031
private theorem box34449_11_gram17_checked : box34449_11_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram17_run (by decide +kernel)

private def box34449_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram16_right.bind (run row34449Orientation.signs 8 0x82733270706265919681608196a8a98580938691859190419431))).map Grid.toRows)
private def box34449_11_gram18_run0 : Option (Grid 11) := box34449_11_gram18_run0Rows.map Grid.ofRows
private theorem box34449_11_gram18_run0_eq : (box34449_11_gram16_right.bind (run row34449Orientation.signs 8 0x82733270706265919681608196a8a98580938691859190419431)) = box34449_11_gram18_run0 := by decide +kernel

private def box34449_11_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram18_run0.bind (run row34449Orientation.signs 5 0x82733270706265919681))).map Grid.toRows)
private def box34449_11_gram18_run8 : Option (Grid 11) := box34449_11_gram18_run8Rows.map Grid.ofRows
private theorem box34449_11_gram18_run8_eq : (box34449_11_gram18_run0.bind (run row34449Orientation.signs 5 0x82733270706265919681)) = box34449_11_gram18_run8 := by decide +kernel

private theorem box34449_11_gram18_run : box34449_11_gram16_right.bind (run row34449Orientation.signs 13 0x82733270706265919681608196a8a98580938691859190419431) = box34449_11_gram18_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x82733270706265919681608196a8a98580938691859190419431 box34449_11_gram18_run0_eq (box34449_11_gram18_run8_eq)

private def box34449_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram18_run8 0 0 3 9 (-127519572350527) false).map Grid.toRows)
private def box34449_11_gram18_left : Option (Grid 11) := box34449_11_gram18_leftRows.map Grid.ofRows
private theorem box34449_11_gram18_left_eq : splitChild? row34449Orientation.signs box34449_11_gram18_run8 0 0 3 9 (-127519572350527) false = box34449_11_gram18_left := by decide +kernel

private def box34449_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram18_run8 0 0 3 9 (-127519572350527) true).map Grid.toRows)
private def box34449_11_gram18_right : Option (Grid 11) := box34449_11_gram18_rightRows.map Grid.ofRows
private theorem box34449_11_gram18_right_eq : splitChild? row34449Orientation.signs box34449_11_gram18_run8 0 0 3 9 (-127519572350527) true = box34449_11_gram18_right := by decide +kernel

private def box34449_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram18_left.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a4537062a398739860949674a7647593a953a453549190419431))).map Grid.toRows)
private def box34449_11_gram19_run0 : Option (Grid 11) := box34449_11_gram19_run0Rows.map Grid.ofRows
private theorem box34449_11_gram19_run0_eq : (box34449_11_gram18_left.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a4537062a398739860949674a7647593a953a453549190419431)) = box34449_11_gram19_run0 := by decide +kernel

private def box34449_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram19_run0.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a4537062a39873986094))).map Grid.toRows)
private def box34449_11_gram19_run8 : Option (Grid 11) := box34449_11_gram19_run8Rows.map Grid.ofRows
private theorem box34449_11_gram19_run8_eq : (box34449_11_gram19_run0.bind (run row34449Orientation.signs 8 0x942042a6a27392739073a753a4537062a39873986094)) = box34449_11_gram19_run8 := by decide +kernel

private def box34449_11_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram19_run8.bind (run row34449Orientation.signs 3 0x942042a6a273))).map Grid.toRows)
private def box34449_11_gram19_run16 : Option (Grid 11) := box34449_11_gram19_run16Rows.map Grid.ofRows
private theorem box34449_11_gram19_run16_eq : (box34449_11_gram19_run8.bind (run row34449Orientation.signs 3 0x942042a6a273)) = box34449_11_gram19_run16 := by decide +kernel

private theorem box34449_11_gram19_run : box34449_11_gram18_left.bind (run row34449Orientation.signs 19 0x942042a6a27392739073a753a4537062a398739860949674a7647593a953a453549190419431) = box34449_11_gram19_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x942042a6a27392739073a753a4537062a398739860949674a7647593a953a453549190419431 box34449_11_gram19_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x942042a6a27392739073a753a4537062a39873986094 box34449_11_gram19_run8_eq (box34449_11_gram19_run16_eq))

def box34449_11_gram19 : Tree 11 := .close 19 0x942042a6a27392739073a753a4537062a398739860949674a7647593a953a453549190419431
private theorem box34449_11_gram19_checked : box34449_11_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram19_run (by decide +kernel)

private def box34449_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram18_right.bind (run row34449Orientation.signs 8 0x826186708270876021607620608786a56574879385937593809370935491539194319031))).map Grid.toRows)
private def box34449_11_gram20_run0 : Option (Grid 11) := box34449_11_gram20_run0Rows.map Grid.ofRows
private theorem box34449_11_gram20_run0_eq : (box34449_11_gram18_right.bind (run row34449Orientation.signs 8 0x826186708270876021607620608786a56574879385937593809370935491539194319031)) = box34449_11_gram20_run0 := by decide +kernel

private def box34449_11_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram20_run0.bind (run row34449Orientation.signs 8 0x826186708270876021607620608786a565748793))).map Grid.toRows)
private def box34449_11_gram20_run8 : Option (Grid 11) := box34449_11_gram20_run8Rows.map Grid.ofRows
private theorem box34449_11_gram20_run8_eq : (box34449_11_gram20_run0.bind (run row34449Orientation.signs 8 0x826186708270876021607620608786a565748793)) = box34449_11_gram20_run8 := by decide +kernel

private def box34449_11_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram20_run8.bind (run row34449Orientation.signs 2 0x82618670))).map Grid.toRows)
private def box34449_11_gram20_run16 : Option (Grid 11) := box34449_11_gram20_run16Rows.map Grid.ofRows
private theorem box34449_11_gram20_run16_eq : (box34449_11_gram20_run8.bind (run row34449Orientation.signs 2 0x82618670)) = box34449_11_gram20_run16 := by decide +kernel

private theorem box34449_11_gram20_run : box34449_11_gram18_right.bind (run row34449Orientation.signs 18 0x826186708270876021607620608786a56574879385937593809370935491539194319031) = box34449_11_gram20_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x826186708270876021607620608786a56574879385937593809370935491539194319031 box34449_11_gram20_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x826186708270876021607620608786a565748793 box34449_11_gram20_run8_eq (box34449_11_gram20_run16_eq))

def box34449_11_gram20 : Tree 11 := .close 18 0x826186708270876021607620608786a56574879385937593809370935491539194319031
private theorem box34449_11_gram20_checked : box34449_11_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram20_run (by decide +kernel)

def box34449_11_gram18 : Tree 11 := .split 13 0x82733270706265919681608196a8a98580938691859190419431 3 9 (-127519572350527) box34449_11_gram19 box34449_11_gram20
private theorem box34449_11_gram18_checked : box34449_11_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram18_run box34449_11_gram18_left_eq box34449_11_gram18_right_eq box34449_11_gram19_checked box34449_11_gram20_checked

def box34449_11_gram16 : Tree 11 := .split 23 0x96a8869196a896729273867032706072a9817681a9858793714370438591a798a398739885938093904194319031 1 9 (62136645636465) box34449_11_gram17 box34449_11_gram18
private theorem box34449_11_gram16_checked : box34449_11_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram16_run box34449_11_gram16_left_eq box34449_11_gram16_right_eq box34449_11_gram17_checked box34449_11_gram18_checked

private def box34449_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram15_right.bind (run row34449Orientation.signs 8 0x4086847686a56072869176916591968196717640861096a865a8967470646072859176818671843071948793859381938093709394319031))).map Grid.toRows)
private def box34449_11_gram21_run0 : Option (Grid 11) := box34449_11_gram21_run0Rows.map Grid.ofRows
private theorem box34449_11_gram21_run0_eq : (box34449_11_gram15_right.bind (run row34449Orientation.signs 8 0x4086847686a56072869176916591968196717640861096a865a8967470646072859176818671843071948793859381938093709394319031)) = box34449_11_gram21_run0 := by decide +kernel

private def box34449_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram21_run0.bind (run row34449Orientation.signs 8 0x4086847686a56072869176916591968196717640861096a865a89674706460728591768186718430))).map Grid.toRows)
private def box34449_11_gram21_run8 : Option (Grid 11) := box34449_11_gram21_run8Rows.map Grid.ofRows
private theorem box34449_11_gram21_run8_eq : (box34449_11_gram21_run0.bind (run row34449Orientation.signs 8 0x4086847686a56072869176916591968196717640861096a865a89674706460728591768186718430)) = box34449_11_gram21_run8 := by decide +kernel

private def box34449_11_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram21_run8.bind (run row34449Orientation.signs 8 0x4086847686a56072869176916591968196717640861096a8))).map Grid.toRows)
private def box34449_11_gram21_run16 : Option (Grid 11) := box34449_11_gram21_run16Rows.map Grid.ofRows
private theorem box34449_11_gram21_run16_eq : (box34449_11_gram21_run8.bind (run row34449Orientation.signs 8 0x4086847686a56072869176916591968196717640861096a8)) = box34449_11_gram21_run16 := by decide +kernel

private def box34449_11_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram21_run16.bind (run row34449Orientation.signs 4 0x4086847686a56072))).map Grid.toRows)
private def box34449_11_gram21_run24 : Option (Grid 11) := box34449_11_gram21_run24Rows.map Grid.ofRows
private theorem box34449_11_gram21_run24_eq : (box34449_11_gram21_run16.bind (run row34449Orientation.signs 4 0x4086847686a56072)) = box34449_11_gram21_run24 := by decide +kernel

private theorem box34449_11_gram21_run : box34449_11_gram15_right.bind (run row34449Orientation.signs 28 0x4086847686a56072869176916591968196717640861096a865a8967470646072859176818671843071948793859381938093709394319031) = box34449_11_gram21_run24 :=
  run_from_eq row34449Orientation.signs 8 20 0x4086847686a56072869176916591968196717640861096a865a8967470646072859176818671843071948793859381938093709394319031 box34449_11_gram21_run0_eq (run_from_eq row34449Orientation.signs 8 12 0x4086847686a56072869176916591968196717640861096a865a89674706460728591768186718430 box34449_11_gram21_run8_eq (run_from_eq row34449Orientation.signs 8 4 0x4086847686a56072869176916591968196717640861096a8 box34449_11_gram21_run16_eq (box34449_11_gram21_run24_eq)))

def box34449_11_gram21 : Tree 11 := .close 28 0x4086847686a56072869176916591968196717640861096a865a8967470646072859176818671843071948793859381938093709394319031
private theorem box34449_11_gram21_checked : box34449_11_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram21_run (by decide +kernel)

def box34449_11_gram15 : Tree 11 := .split 0 0x0 3 9 (-118201578817279) box34449_11_gram16 box34449_11_gram21
private theorem box34449_11_gram15_checked : box34449_11_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram15_run box34449_11_gram15_left_eq box34449_11_gram15_right_eq box34449_11_gram16_checked box34449_11_gram21_checked

private def box34449_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram14_right.bind (run row34449Orientation.signs 6 0xa098a9858093859190419431))).map Grid.toRows)
private def box34449_11_gram22_run0 : Option (Grid 11) := box34449_11_gram22_run0Rows.map Grid.ofRows
private theorem box34449_11_gram22_run0_eq : (box34449_11_gram14_right.bind (run row34449Orientation.signs 6 0xa098a9858093859190419431)) = box34449_11_gram22_run0 := by decide +kernel

private theorem box34449_11_gram22_run : box34449_11_gram14_right.bind (run row34449Orientation.signs 6 0xa098a9858093859190419431) = box34449_11_gram22_run0 :=
  box34449_11_gram22_run0_eq

private def box34449_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram22_run0 0 0 3 9 (-118201578817279) false).map Grid.toRows)
private def box34449_11_gram22_left : Option (Grid 11) := box34449_11_gram22_leftRows.map Grid.ofRows
private theorem box34449_11_gram22_left_eq : splitChild? row34449Orientation.signs box34449_11_gram22_run0 0 0 3 9 (-118201578817279) false = box34449_11_gram22_left := by decide +kernel

private def box34449_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram22_run0 0 0 3 9 (-118201578817279) true).map Grid.toRows)
private def box34449_11_gram22_right : Option (Grid 11) := box34449_11_gram22_rightRows.map Grid.ofRows
private theorem box34449_11_gram22_right_eq : splitChild? row34449Orientation.signs box34449_11_gram22_run0 0 0 3 9 (-118201578817279) true = box34449_11_gram22_right := by decide +kernel

private def box34449_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram22_left.bind (run row34449Orientation.signs 8 0x96a8867032707140a398a1958273a9536072706276818793714370436081a798a398739871938093a953904390419431))).map Grid.toRows)
private def box34449_11_gram23_run0 : Option (Grid 11) := box34449_11_gram23_run0Rows.map Grid.ofRows
private theorem box34449_11_gram23_run0_eq : (box34449_11_gram22_left.bind (run row34449Orientation.signs 8 0x96a8867032707140a398a1958273a9536072706276818793714370436081a798a398739871938093a953904390419431)) = box34449_11_gram23_run0 := by decide +kernel

private def box34449_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram23_run0.bind (run row34449Orientation.signs 8 0x96a8867032707140a398a1958273a9536072706276818793714370436081a798))).map Grid.toRows)
private def box34449_11_gram23_run8 : Option (Grid 11) := box34449_11_gram23_run8Rows.map Grid.ofRows
private theorem box34449_11_gram23_run8_eq : (box34449_11_gram23_run0.bind (run row34449Orientation.signs 8 0x96a8867032707140a398a1958273a9536072706276818793714370436081a798)) = box34449_11_gram23_run8 := by decide +kernel

private def box34449_11_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram23_run8.bind (run row34449Orientation.signs 8 0x96a8867032707140a398a1958273a953))).map Grid.toRows)
private def box34449_11_gram23_run16 : Option (Grid 11) := box34449_11_gram23_run16Rows.map Grid.ofRows
private theorem box34449_11_gram23_run16_eq : (box34449_11_gram23_run8.bind (run row34449Orientation.signs 8 0x96a8867032707140a398a1958273a953)) = box34449_11_gram23_run16 := by decide +kernel

private theorem box34449_11_gram23_run : box34449_11_gram22_left.bind (run row34449Orientation.signs 24 0x96a8867032707140a398a1958273a9536072706276818793714370436081a798a398739871938093a953904390419431) = box34449_11_gram23_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0x96a8867032707140a398a1958273a9536072706276818793714370436081a798a398739871938093a953904390419431 box34449_11_gram23_run0_eq (run_from_eq row34449Orientation.signs 8 8 0x96a8867032707140a398a1958273a9536072706276818793714370436081a798 box34449_11_gram23_run8_eq (box34449_11_gram23_run16_eq))

private def box34449_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram23_run16 0 0 1 9 (87089276379343) false).map Grid.toRows)
private def box34449_11_gram23_left : Option (Grid 11) := box34449_11_gram23_leftRows.map Grid.ofRows
private theorem box34449_11_gram23_left_eq : splitChild? row34449Orientation.signs box34449_11_gram23_run16 0 0 1 9 (87089276379343) false = box34449_11_gram23_left := by decide +kernel

private def box34449_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram23_run16 0 0 1 9 (87089276379343) true).map Grid.toRows)
private def box34449_11_gram23_right : Option (Grid 11) := box34449_11_gram23_rightRows.map Grid.ofRows
private theorem box34449_11_gram23_right_eq : splitChild? row34449Orientation.signs box34449_11_gram23_run16 0 0 1 9 (87089276379343) true = box34449_11_gram23_right := by decide +kernel

private def box34449_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram23_left.bind (run row34449Orientation.signs 8 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081a2618670216060949674a7648093a753a45396a175915491a981968190419431))).map Grid.toRows)
private def box34449_11_gram24_run0 : Option (Grid 11) := box34449_11_gram24_run0Rows.map Grid.ofRows
private theorem box34449_11_gram24_run0_eq : (box34449_11_gram23_left.bind (run row34449Orientation.signs 8 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081a2618670216060949674a7648093a753a45396a175915491a981968190419431)) = box34449_11_gram24_run0 := by decide +kernel

private def box34449_11_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram24_run0.bind (run row34449Orientation.signs 8 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081a2618670216060949674a7648093a753))).map Grid.toRows)
private def box34449_11_gram24_run8 : Option (Grid 11) := box34449_11_gram24_run8Rows.map Grid.ofRows
private theorem box34449_11_gram24_run8_eq : (box34449_11_gram24_run0.bind (run row34449Orientation.signs 8 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081a2618670216060949674a7648093a753)) = box34449_11_gram24_run8 := by decide +kernel

private def box34449_11_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram24_run8.bind (run row34449Orientation.signs 8 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081))).map Grid.toRows)
private def box34449_11_gram24_run16 : Option (Grid 11) := box34449_11_gram24_run16Rows.map Grid.ofRows
private theorem box34449_11_gram24_run16_eq : (box34449_11_gram24_run8.bind (run row34449Orientation.signs 8 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081)) = box34449_11_gram24_run16 := by decide +kernel

private def box34449_11_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram24_run16.bind (run row34449Orientation.signs 8 0x321032a7a38721a6a1956174a973a273a753a7627591a2612180))).map Grid.toRows)
private def box34449_11_gram24_run24 : Option (Grid 11) := box34449_11_gram24_run24Rows.map Grid.ofRows
private theorem box34449_11_gram24_run24_eq : (box34449_11_gram24_run16.bind (run row34449Orientation.signs 8 0x321032a7a38721a6a1956174a973a273a753a7627591a2612180)) = box34449_11_gram24_run24 := by decide +kernel

private def box34449_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram24_run24.bind (run row34449Orientation.signs 5 0x321032a7a38721a6a195))).map Grid.toRows)
private def box34449_11_gram24_run32 : Option (Grid 11) := box34449_11_gram24_run32Rows.map Grid.ofRows
private theorem box34449_11_gram24_run32_eq : (box34449_11_gram24_run24.bind (run row34449Orientation.signs 5 0x321032a7a38721a6a195)) = box34449_11_gram24_run32 := by decide +kernel

private theorem box34449_11_gram24_run : box34449_11_gram23_left.bind (run row34449Orientation.signs 37 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081a2618670216060949674a7648093a753a45396a175915491a981968190419431) = box34449_11_gram24_run32 :=
  run_from_eq row34449Orientation.signs 8 29 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081a2618670216060949674a7648093a753a45396a175915491a981968190419431 box34449_11_gram24_run0_eq (run_from_eq row34449Orientation.signs 8 21 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081a2618670216060949674a7648093a753 box34449_11_gram24_run8_eq (run_from_eq row34449Orientation.signs 8 13 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081 box34449_11_gram24_run16_eq (run_from_eq row34449Orientation.signs 8 5 0x321032a7a38721a6a1956174a973a273a753a7627591a2612180 box34449_11_gram24_run24_eq (box34449_11_gram24_run32_eq))))

def box34449_11_gram24 : Tree 11 := .close 37 0x321032a7a38721a6a1956174a973a273a753a7627591a261218032707640714082a6a273706276916081a2618670216060949674a7648093a753a45396a175915491a981968190419431
private theorem box34449_11_gram24_checked : box34449_11_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram24_run (by decide +kernel)

private def box34449_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram23_right.bind (run row34449Orientation.signs 8 0x42303210328782a642a621a661747683a273a753a45386a1759163919681a26121808610a387a195a76471938093a453549190419431))).map Grid.toRows)
private def box34449_11_gram25_run0 : Option (Grid 11) := box34449_11_gram25_run0Rows.map Grid.ofRows
private theorem box34449_11_gram25_run0_eq : (box34449_11_gram23_right.bind (run row34449Orientation.signs 8 0x42303210328782a642a621a661747683a273a753a45386a1759163919681a26121808610a387a195a76471938093a453549190419431)) = box34449_11_gram25_run0 := by decide +kernel

private def box34449_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram25_run0.bind (run row34449Orientation.signs 8 0x42303210328782a642a621a661747683a273a753a45386a1759163919681a26121808610a387))).map Grid.toRows)
private def box34449_11_gram25_run8 : Option (Grid 11) := box34449_11_gram25_run8Rows.map Grid.ofRows
private theorem box34449_11_gram25_run8_eq : (box34449_11_gram25_run0.bind (run row34449Orientation.signs 8 0x42303210328782a642a621a661747683a273a753a45386a1759163919681a26121808610a387)) = box34449_11_gram25_run8 := by decide +kernel

private def box34449_11_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram25_run8.bind (run row34449Orientation.signs 8 0x42303210328782a642a621a661747683a273a753a453))).map Grid.toRows)
private def box34449_11_gram25_run16 : Option (Grid 11) := box34449_11_gram25_run16Rows.map Grid.ofRows
private theorem box34449_11_gram25_run16_eq : (box34449_11_gram25_run8.bind (run row34449Orientation.signs 8 0x42303210328782a642a621a661747683a273a753a453)) = box34449_11_gram25_run16 := by decide +kernel

private def box34449_11_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram25_run16.bind (run row34449Orientation.signs 3 0x423032103287))).map Grid.toRows)
private def box34449_11_gram25_run24 : Option (Grid 11) := box34449_11_gram25_run24Rows.map Grid.ofRows
private theorem box34449_11_gram25_run24_eq : (box34449_11_gram25_run16.bind (run row34449Orientation.signs 3 0x423032103287)) = box34449_11_gram25_run24 := by decide +kernel

private theorem box34449_11_gram25_run : box34449_11_gram23_right.bind (run row34449Orientation.signs 27 0x42303210328782a642a621a661747683a273a753a45386a1759163919681a26121808610a387a195a76471938093a453549190419431) = box34449_11_gram25_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x42303210328782a642a621a661747683a273a753a45386a1759163919681a26121808610a387a195a76471938093a453549190419431 box34449_11_gram25_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x42303210328782a642a621a661747683a273a753a45386a1759163919681a26121808610a387 box34449_11_gram25_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x42303210328782a642a621a661747683a273a753a453 box34449_11_gram25_run16_eq (box34449_11_gram25_run24_eq)))

def box34449_11_gram25 : Tree 11 := .close 27 0x42303210328782a642a621a661747683a273a753a45386a1759163919681a26121808610a387a195a76471938093a453549190419431
private theorem box34449_11_gram25_checked : box34449_11_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram25_run (by decide +kernel)

def box34449_11_gram23 : Tree 11 := .split 24 0x96a8867032707140a398a1958273a9536072706276818793714370436081a798a398739871938093a953904390419431 1 9 (87089276379343) box34449_11_gram24 box34449_11_gram25
private theorem box34449_11_gram23_checked : box34449_11_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram23_run box34449_11_gram23_left_eq box34449_11_gram23_right_eq box34449_11_gram24_checked box34449_11_gram25_checked

private def box34449_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram22_right.bind (run row34449Orientation.signs 3 0x7681a7988793))).map Grid.toRows)
private def box34449_11_gram26_run0 : Option (Grid 11) := box34449_11_gram26_run0Rows.map Grid.ofRows
private theorem box34449_11_gram26_run0_eq : (box34449_11_gram22_right.bind (run row34449Orientation.signs 3 0x7681a7988793)) = box34449_11_gram26_run0 := by decide +kernel

private theorem box34449_11_gram26_run : box34449_11_gram22_right.bind (run row34449Orientation.signs 3 0x7681a7988793) = box34449_11_gram26_run0 :=
  box34449_11_gram26_run0_eq

private def box34449_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram26_run0 0 0 1 9 (87089276379343) false).map Grid.toRows)
private def box34449_11_gram26_left : Option (Grid 11) := box34449_11_gram26_leftRows.map Grid.ofRows
private theorem box34449_11_gram26_left_eq : splitChild? row34449Orientation.signs box34449_11_gram26_run0 0 0 1 9 (87089276379343) false = box34449_11_gram26_left := by decide +kernel

private def box34449_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram26_run0 0 0 1 9 (87089276379343) true).map Grid.toRows)
private def box34449_11_gram26_right : Option (Grid 11) := box34449_11_gram26_rightRows.map Grid.ofRows
private theorem box34449_11_gram26_right_eq : splitChild? row34449Orientation.signs box34449_11_gram26_run0 0 0 1 9 (87089276379343) true = box34449_11_gram26_right := by decide +kernel

private def box34449_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram26_left.bind (run row34449Orientation.signs 8 0x706460727062769196817041718086709640764096a8a95360727062768160818671a39871949674819380937093904194319031))).map Grid.toRows)
private def box34449_11_gram27_run0 : Option (Grid 11) := box34449_11_gram27_run0Rows.map Grid.ofRows
private theorem box34449_11_gram27_run0_eq : (box34449_11_gram26_left.bind (run row34449Orientation.signs 8 0x706460727062769196817041718086709640764096a8a95360727062768160818671a39871949674819380937093904194319031)) = box34449_11_gram27_run0 := by decide +kernel

private def box34449_11_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram27_run0.bind (run row34449Orientation.signs 8 0x706460727062769196817041718086709640764096a8a95360727062768160818671a398))).map Grid.toRows)
private def box34449_11_gram27_run8 : Option (Grid 11) := box34449_11_gram27_run8Rows.map Grid.ofRows
private theorem box34449_11_gram27_run8_eq : (box34449_11_gram27_run0.bind (run row34449Orientation.signs 8 0x706460727062769196817041718086709640764096a8a95360727062768160818671a398)) = box34449_11_gram27_run8 := by decide +kernel

private def box34449_11_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram27_run8.bind (run row34449Orientation.signs 8 0x7064607270627691968170417180867096407640))).map Grid.toRows)
private def box34449_11_gram27_run16 : Option (Grid 11) := box34449_11_gram27_run16Rows.map Grid.ofRows
private theorem box34449_11_gram27_run16_eq : (box34449_11_gram27_run8.bind (run row34449Orientation.signs 8 0x7064607270627691968170417180867096407640)) = box34449_11_gram27_run16 := by decide +kernel

private def box34449_11_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram27_run16.bind (run row34449Orientation.signs 2 0x70646072))).map Grid.toRows)
private def box34449_11_gram27_run24 : Option (Grid 11) := box34449_11_gram27_run24Rows.map Grid.ofRows
private theorem box34449_11_gram27_run24_eq : (box34449_11_gram27_run16.bind (run row34449Orientation.signs 2 0x70646072)) = box34449_11_gram27_run24 := by decide +kernel

private theorem box34449_11_gram27_run : box34449_11_gram26_left.bind (run row34449Orientation.signs 26 0x706460727062769196817041718086709640764096a8a95360727062768160818671a39871949674819380937093904194319031) = box34449_11_gram27_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x706460727062769196817041718086709640764096a8a95360727062768160818671a39871949674819380937093904194319031 box34449_11_gram27_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x706460727062769196817041718086709640764096a8a95360727062768160818671a398 box34449_11_gram27_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x7064607270627691968170417180867096407640 box34449_11_gram27_run16_eq (box34449_11_gram27_run24_eq)))

def box34449_11_gram27 : Tree 11 := .close 26 0x706460727062769196817041718086709640764096a8a95360727062768160818671a39871949674819380937093904194319031
private theorem box34449_11_gram27_checked : box34449_11_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram27_run (by decide +kernel)

private theorem box34449_11_gram28_run : box34449_11_gram26_right.bind (run row34449Orientation.signs 0 0x0) = box34449_11_gram26_right :=
  run_from_zero row34449Orientation.signs 0 box34449_11_gram26_right

private def box34449_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram26_right 0 0 3 9 (-108883585284031) false).map Grid.toRows)
private def box34449_11_gram28_left : Option (Grid 11) := box34449_11_gram28_leftRows.map Grid.ofRows
private theorem box34449_11_gram28_left_eq : splitChild? row34449Orientation.signs box34449_11_gram26_right 0 0 3 9 (-108883585284031) false = box34449_11_gram28_left := by decide +kernel

private def box34449_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram26_right 0 0 3 9 (-108883585284031) true).map Grid.toRows)
private def box34449_11_gram28_right : Option (Grid 11) := box34449_11_gram28_rightRows.map Grid.ofRows
private theorem box34449_11_gram28_right_eq : splitChild? row34449Orientation.signs box34449_11_gram26_right 0 0 3 9 (-108883585284031) true = box34449_11_gram28_right := by decide +kernel

private def box34449_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram28_left.bind (run row34449Orientation.signs 8 0x927382733210a398706276812180879375938273a9536081739880939031))).map Grid.toRows)
private def box34449_11_gram29_run0 : Option (Grid 11) := box34449_11_gram29_run0Rows.map Grid.ofRows
private theorem box34449_11_gram29_run0_eq : (box34449_11_gram28_left.bind (run row34449Orientation.signs 8 0x927382733210a398706276812180879375938273a9536081739880939031)) = box34449_11_gram29_run0 := by decide +kernel

private def box34449_11_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram29_run0.bind (run row34449Orientation.signs 7 0x927382733210a398706276812180))).map Grid.toRows)
private def box34449_11_gram29_run8 : Option (Grid 11) := box34449_11_gram29_run8Rows.map Grid.ofRows
private theorem box34449_11_gram29_run8_eq : (box34449_11_gram29_run0.bind (run row34449Orientation.signs 7 0x927382733210a398706276812180)) = box34449_11_gram29_run8 := by decide +kernel

private theorem box34449_11_gram29_run : box34449_11_gram28_left.bind (run row34449Orientation.signs 15 0x927382733210a398706276812180879375938273a9536081739880939031) = box34449_11_gram29_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x927382733210a398706276812180879375938273a9536081739880939031 box34449_11_gram29_run0_eq (box34449_11_gram29_run8_eq)

private def box34449_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram29_run8 0 0 1 9 (93327434065063) false).map Grid.toRows)
private def box34449_11_gram29_left : Option (Grid 11) := box34449_11_gram29_leftRows.map Grid.ofRows
private theorem box34449_11_gram29_left_eq : splitChild? row34449Orientation.signs box34449_11_gram29_run8 0 0 1 9 (93327434065063) false = box34449_11_gram29_left := by decide +kernel

private def box34449_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram29_run8 0 0 1 9 (93327434065063) true).map Grid.toRows)
private def box34449_11_gram29_right : Option (Grid 11) := box34449_11_gram29_rightRows.map Grid.ofRows
private theorem box34449_11_gram29_right_eq : splitChild? row34449Orientation.signs box34449_11_gram29_run8 0 0 1 9 (93327434065063) true = box34449_11_gram29_right := by decide +kernel

private def box34449_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram29_left.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a571947094967465748593759381937093a9535491539190419431))).map Grid.toRows)
private def box34449_11_gram30_run0 : Option (Grid 11) := box34449_11_gram30_run0Rows.map Grid.ofRows
private theorem box34449_11_gram30_run0_eq : (box34449_11_gram29_left.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a571947094967465748593759381937093a9535491539190419431)) = box34449_11_gram30_run0 := by decide +kernel

private def box34449_11_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram30_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a571947094967465748593))).map Grid.toRows)
private def box34449_11_gram30_run8 : Option (Grid 11) := box34449_11_gram30_run8Rows.map Grid.ofRows
private theorem box34449_11_gram30_run8_eq : (box34449_11_gram30_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681608196a586a571947094967465748593)) = box34449_11_gram30_run8 := by decide +kernel

private def box34449_11_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram30_run8.bind (run row34449Orientation.signs 5 0x70646072706276919681))).map Grid.toRows)
private def box34449_11_gram30_run16 : Option (Grid 11) := box34449_11_gram30_run16Rows.map Grid.ofRows
private theorem box34449_11_gram30_run16_eq : (box34449_11_gram30_run8.bind (run row34449Orientation.signs 5 0x70646072706276919681)) = box34449_11_gram30_run16 := by decide +kernel

private theorem box34449_11_gram30_run : box34449_11_gram29_left.bind (run row34449Orientation.signs 21 0x70646072706276919681608196a586a571947094967465748593759381937093a9535491539190419431) = box34449_11_gram30_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x70646072706276919681608196a586a571947094967465748593759381937093a9535491539190419431 box34449_11_gram30_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x70646072706276919681608196a586a571947094967465748593 box34449_11_gram30_run8_eq (box34449_11_gram30_run16_eq))

def box34449_11_gram30 : Tree 11 := .close 21 0x70646072706276919681608196a586a571947094967465748593759381937093a9535491539190419431
private theorem box34449_11_gram30_checked : box34449_11_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram30_run (by decide +kernel)

private def box34449_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram29_right.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a08796a5a195a98596746574a76481938093a953a753a45385915491539190419431))).map Grid.toRows)
private def box34449_11_gram31_run0 : Option (Grid 11) := box34449_11_gram31_run0Rows.map Grid.ofRows
private theorem box34449_11_gram31_run0_eq : (box34449_11_gram29_right.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a08796a5a195a98596746574a76481938093a953a753a45385915491539190419431)) = box34449_11_gram31_run0 := by decide +kernel

private def box34449_11_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram31_run0.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a08796a5a195a98596746574a76481938093))).map Grid.toRows)
private def box34449_11_gram31_run8 : Option (Grid 11) := box34449_11_gram31_run8Rows.map Grid.ofRows
private theorem box34449_11_gram31_run8_eq : (box34449_11_gram31_run0.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a08796a5a195a98596746574a76481938093)) = box34449_11_gram31_run8 := by decide +kernel

private def box34449_11_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram31_run8.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a087))).map Grid.toRows)
private def box34449_11_gram31_run16 : Option (Grid 11) := box34449_11_gram31_run16Rows.map Grid.ofRows
private theorem box34449_11_gram31_run16_eq : (box34449_11_gram31_run8.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a087)) = box34449_11_gram31_run16 := by decide +kernel

private def box34449_11_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram31_run16.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398))).map Grid.toRows)
private def box34449_11_gram31_run24 : Option (Grid 11) := box34449_11_gram31_run24Rows.map Grid.ofRows
private theorem box34449_11_gram31_run24_eq : (box34449_11_gram31_run16.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398)) = box34449_11_gram31_run24 := by decide +kernel

private def box34449_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram31_run24.bind (run row34449Orientation.signs 8 0x208686a565946074765465a382938093927390739672867280727062769185916591639132919681))).map Grid.toRows)
private def box34449_11_gram31_run32 : Option (Grid 11) := box34449_11_gram31_run32Rows.map Grid.ofRows
private theorem box34449_11_gram31_run32_eq : (box34449_11_gram31_run24.bind (run row34449Orientation.signs 8 0x208686a565946074765465a382938093927390739672867280727062769185916591639132919681)) = box34449_11_gram31_run32 := by decide +kernel

private def box34449_11_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram31_run32.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672))).map Grid.toRows)
private def box34449_11_gram31_run40 : Option (Grid 11) := box34449_11_gram31_run40Rows.map Grid.ofRows
private theorem box34449_11_gram31_run40_eq : (box34449_11_gram31_run32.bind (run row34449Orientation.signs 8 0x208686a565946074765465a3829380939273907396728672)) = box34449_11_gram31_run40 := by decide +kernel

private def box34449_11_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram31_run40.bind (run row34449Orientation.signs 4 0x208686a565946074))).map Grid.toRows)
private def box34449_11_gram31_run48 : Option (Grid 11) := box34449_11_gram31_run48Rows.map Grid.ofRows
private theorem box34449_11_gram31_run48_eq : (box34449_11_gram31_run40.bind (run row34449Orientation.signs 4 0x208686a565946074)) = box34449_11_gram31_run48 := by decide +kernel

private theorem box34449_11_gram31_run : box34449_11_gram29_right.bind (run row34449Orientation.signs 52 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a08796a5a195a98596746574a76481938093a953a753a45385915491539190419431) = box34449_11_gram31_run48 :=
  run_from_eq row34449Orientation.signs 8 44 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a08796a5a195a98596746574a76481938093a953a753a45385915491539190419431 box34449_11_gram31_run0_eq (run_from_eq row34449Orientation.signs 8 36 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a08796a5a195a98596746574a76481938093 box34449_11_gram31_run8_eq (run_from_eq row34449Orientation.signs 8 28 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a087 box34449_11_gram31_run16_eq (run_from_eq row34449Orientation.signs 8 20 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398 box34449_11_gram31_run24_eq (run_from_eq row34449Orientation.signs 8 12 0x208686a565946074765465a382938093927390739672867280727062769185916591639132919681 box34449_11_gram31_run32_eq (run_from_eq row34449Orientation.signs 8 4 0x208686a565946074765465a3829380939273907396728672 box34449_11_gram31_run40_eq (box34449_11_gram31_run48_eq))))))

def box34449_11_gram31 : Tree 11 := .close 52 0x208686a565946074765465a3829380939273907396728672807270627691859165916391329196819281608182618621602121803210a398a38782a686a18691a2612180a210a08796a5a195a98596746574a76481938093a953a753a45385915491539190419431
private theorem box34449_11_gram31_checked : box34449_11_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram31_run (by decide +kernel)

def box34449_11_gram29 : Tree 11 := .split 15 0x927382733210a398706276812180879375938273a9536081739880939031 1 9 (93327434065063) box34449_11_gram30 box34449_11_gram31
private theorem box34449_11_gram29_checked : box34449_11_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram29_run box34449_11_gram29_left_eq box34449_11_gram29_right_eq box34449_11_gram30_checked box34449_11_gram31_checked

private def box34449_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram28_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a571947094657487938593759380935491539194319031))).map Grid.toRows)
private def box34449_11_gram32_run0 : Option (Grid 11) := box34449_11_gram32_run0Rows.map Grid.ofRows
private theorem box34449_11_gram32_run0_eq : (box34449_11_gram28_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a571947094657487938593759380935491539194319031)) = box34449_11_gram32_run0 := by decide +kernel

private def box34449_11_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram32_run0.bind (run row34449Orientation.signs 8 0x7064607270627681608186a5719470946574))).map Grid.toRows)
private def box34449_11_gram32_run8 : Option (Grid 11) := box34449_11_gram32_run8Rows.map Grid.ofRows
private theorem box34449_11_gram32_run8_eq : (box34449_11_gram32_run0.bind (run row34449Orientation.signs 8 0x7064607270627681608186a5719470946574)) = box34449_11_gram32_run8 := by decide +kernel

private def box34449_11_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram32_run8.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_11_gram32_run16 : Option (Grid 11) := box34449_11_gram32_run16Rows.map Grid.ofRows
private theorem box34449_11_gram32_run16_eq : (box34449_11_gram32_run8.bind (run row34449Orientation.signs 1 0x7064)) = box34449_11_gram32_run16 := by decide +kernel

private theorem box34449_11_gram32_run : box34449_11_gram28_right.bind (run row34449Orientation.signs 17 0x7064607270627681608186a571947094657487938593759380935491539194319031) = box34449_11_gram32_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x7064607270627681608186a571947094657487938593759380935491539194319031 box34449_11_gram32_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x7064607270627681608186a5719470946574 box34449_11_gram32_run8_eq (box34449_11_gram32_run16_eq))

def box34449_11_gram32 : Tree 11 := .close 17 0x7064607270627681608186a571947094657487938593759380935491539194319031
private theorem box34449_11_gram32_checked : box34449_11_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram32_run (by decide +kernel)

def box34449_11_gram28 : Tree 11 := .split 0 0x0 3 9 (-108883585284031) box34449_11_gram29 box34449_11_gram32
private theorem box34449_11_gram28_checked : box34449_11_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram28_run box34449_11_gram28_left_eq box34449_11_gram28_right_eq box34449_11_gram29_checked box34449_11_gram32_checked

def box34449_11_gram26 : Tree 11 := .split 3 0x7681a7988793 1 9 (87089276379343) box34449_11_gram27 box34449_11_gram28
private theorem box34449_11_gram26_checked : box34449_11_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram26_run box34449_11_gram26_left_eq box34449_11_gram26_right_eq box34449_11_gram27_checked box34449_11_gram28_checked

def box34449_11_gram22 : Tree 11 := .split 6 0xa098a9858093859190419431 3 9 (-118201578817279) box34449_11_gram23 box34449_11_gram26
private theorem box34449_11_gram22_checked : box34449_11_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram22_run box34449_11_gram22_left_eq box34449_11_gram22_right_eq box34449_11_gram23_checked box34449_11_gram26_checked

def box34449_11_gram14 : Tree 11 := .split 3 0x8573a9538793 1 9 (74612961007904) box34449_11_gram15 box34449_11_gram22
private theorem box34449_11_gram14_checked : box34449_11_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram14_run box34449_11_gram14_left_eq box34449_11_gram14_right_eq box34449_11_gram15_checked box34449_11_gram22_checked

def box34449_11_gram12 : Tree 11 := .split 1 0x9341 3 9 (-136837565883775) box34449_11_gram13 box34449_11_gram14
private theorem box34449_11_gram12_checked : box34449_11_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram12_run box34449_11_gram12_left_eq box34449_11_gram12_right_eq box34449_11_gram13_checked box34449_11_gram14_checked

def box34449_11_gram2 : Tree 11 := .split 1 0x9043 1 9 (49660330265026) box34449_11_gram3 box34449_11_gram12
private theorem box34449_11_gram2_checked : box34449_11_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram2_run box34449_11_gram2_left_eq box34449_11_gram2_right_eq box34449_11_gram3_checked box34449_11_gram12_checked

private def box34449_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram1_right.bind (run row34449Orientation.signs 3 0x719575939073))).map Grid.toRows)
private def box34449_11_gram33_run0 : Option (Grid 11) := box34449_11_gram33_run0Rows.map Grid.ofRows
private theorem box34449_11_gram33_run0_eq : (box34449_11_gram1_right.bind (run row34449Orientation.signs 3 0x719575939073)) = box34449_11_gram33_run0 := by decide +kernel

private theorem box34449_11_gram33_run : box34449_11_gram1_right.bind (run row34449Orientation.signs 3 0x719575939073) = box34449_11_gram33_run0 :=
  box34449_11_gram33_run0_eq

private def box34449_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram33_run0 0 0 1 9 (49660330265026) false).map Grid.toRows)
private def box34449_11_gram33_left : Option (Grid 11) := box34449_11_gram33_leftRows.map Grid.ofRows
private theorem box34449_11_gram33_left_eq : splitChild? row34449Orientation.signs box34449_11_gram33_run0 0 0 1 9 (49660330265026) false = box34449_11_gram33_left := by decide +kernel

private def box34449_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram33_run0 0 0 1 9 (49660330265026) true).map Grid.toRows)
private def box34449_11_gram33_right : Option (Grid 11) := box34449_11_gram33_rightRows.map Grid.ofRows
private theorem box34449_11_gram33_right_eq : splitChild? row34449Orientation.signs box34449_11_gram33_run0 0 0 1 9 (49660330265026) true = box34449_11_gram33_right := by decide +kernel

private def box34449_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram33_left.bind (run row34449Orientation.signs 8 0x70646072703276919671764070536072769196817641504170317195504386915491965196419431))).map Grid.toRows)
private def box34449_11_gram34_run0 : Option (Grid 11) := box34449_11_gram34_run0Rows.map Grid.ofRows
private theorem box34449_11_gram34_run0_eq : (box34449_11_gram33_left.bind (run row34449Orientation.signs 8 0x70646072703276919671764070536072769196817641504170317195504386915491965196419431)) = box34449_11_gram34_run0 := by decide +kernel

private def box34449_11_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram34_run0.bind (run row34449Orientation.signs 8 0x706460727032769196717640705360727691968176415041))).map Grid.toRows)
private def box34449_11_gram34_run8 : Option (Grid 11) := box34449_11_gram34_run8Rows.map Grid.ofRows
private theorem box34449_11_gram34_run8_eq : (box34449_11_gram34_run0.bind (run row34449Orientation.signs 8 0x706460727032769196717640705360727691968176415041)) = box34449_11_gram34_run8 := by decide +kernel

private def box34449_11_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram34_run8.bind (run row34449Orientation.signs 4 0x7064607270327691))).map Grid.toRows)
private def box34449_11_gram34_run16 : Option (Grid 11) := box34449_11_gram34_run16Rows.map Grid.ofRows
private theorem box34449_11_gram34_run16_eq : (box34449_11_gram34_run8.bind (run row34449Orientation.signs 4 0x7064607270327691)) = box34449_11_gram34_run16 := by decide +kernel

private theorem box34449_11_gram34_run : box34449_11_gram33_left.bind (run row34449Orientation.signs 20 0x70646072703276919671764070536072769196817641504170317195504386915491965196419431) = box34449_11_gram34_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x70646072703276919671764070536072769196817641504170317195504386915491965196419431 box34449_11_gram34_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x706460727032769196717640705360727691968176415041 box34449_11_gram34_run8_eq (box34449_11_gram34_run16_eq))

def box34449_11_gram34 : Tree 11 := .close 20 0x70646072703276919671764070536072769196817641504170317195504386915491965196419431
private theorem box34449_11_gram34_checked : box34449_11_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram34_run (by decide +kernel)

private def box34449_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram33_right.bind (run row34449Orientation.signs 1 0x9051))).map Grid.toRows)
private def box34449_11_gram35_run0 : Option (Grid 11) := box34449_11_gram35_run0Rows.map Grid.ofRows
private theorem box34449_11_gram35_run0_eq : (box34449_11_gram33_right.bind (run row34449Orientation.signs 1 0x9051)) = box34449_11_gram35_run0 := by decide +kernel

private theorem box34449_11_gram35_run : box34449_11_gram33_right.bind (run row34449Orientation.signs 1 0x9051) = box34449_11_gram35_run0 :=
  box34449_11_gram35_run0_eq

private def box34449_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram35_run0 0 0 3 9 (-49660330265027) false).map Grid.toRows)
private def box34449_11_gram35_left : Option (Grid 11) := box34449_11_gram35_leftRows.map Grid.ofRows
private theorem box34449_11_gram35_left_eq : splitChild? row34449Orientation.signs box34449_11_gram35_run0 0 0 3 9 (-49660330265027) false = box34449_11_gram35_left := by decide +kernel

private def box34449_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram35_run0 0 0 3 9 (-49660330265027) true).map Grid.toRows)
private def box34449_11_gram35_right : Option (Grid 11) := box34449_11_gram35_rightRows.map Grid.ofRows
private theorem box34449_11_gram35_right_eq : splitChild? row34449Orientation.signs box34449_11_gram35_run0 0 0 3 9 (-49660330265027) true = box34449_11_gram35_right := by decide +kernel

private def box34449_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram35_left.bind (run row34449Orientation.signs 5 0x85737681879390439431))).map Grid.toRows)
private def box34449_11_gram36_run0 : Option (Grid 11) := box34449_11_gram36_run0Rows.map Grid.ofRows
private theorem box34449_11_gram36_run0_eq : (box34449_11_gram35_left.bind (run row34449Orientation.signs 5 0x85737681879390439431)) = box34449_11_gram36_run0 := by decide +kernel

private theorem box34449_11_gram36_run : box34449_11_gram35_left.bind (run row34449Orientation.signs 5 0x85737681879390439431) = box34449_11_gram36_run0 :=
  box34449_11_gram36_run0_eq

private def box34449_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram36_run0 0 0 1 9 (74612961007904) false).map Grid.toRows)
private def box34449_11_gram36_left : Option (Grid 11) := box34449_11_gram36_leftRows.map Grid.ofRows
private theorem box34449_11_gram36_left_eq : splitChild? row34449Orientation.signs box34449_11_gram36_run0 0 0 1 9 (74612961007904) false = box34449_11_gram36_left := by decide +kernel

private def box34449_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram36_run0 0 0 1 9 (74612961007904) true).map Grid.toRows)
private def box34449_11_gram36_right : Option (Grid 11) := box34449_11_gram36_rightRows.map Grid.ofRows
private theorem box34449_11_gram36_right_eq : splitChild? row34449Orientation.signs box34449_11_gram36_run0 0 0 1 9 (74612961007904) true = box34449_11_gram36_right := by decide +kernel

private def box34449_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram36_left.bind (run row34449Orientation.signs 8 0x7086807686a5607480736072869176916591967176407064607287917691968186719640719496747093859194319031))).map Grid.toRows)
private def box34449_11_gram37_run0 : Option (Grid 11) := box34449_11_gram37_run0Rows.map Grid.ofRows
private theorem box34449_11_gram37_run0_eq : (box34449_11_gram36_left.bind (run row34449Orientation.signs 8 0x7086807686a5607480736072869176916591967176407064607287917691968186719640719496747093859194319031)) = box34449_11_gram37_run0 := by decide +kernel

private def box34449_11_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram37_run0.bind (run row34449Orientation.signs 8 0x7086807686a56074807360728691769165919671764070646072879176919681))).map Grid.toRows)
private def box34449_11_gram37_run8 : Option (Grid 11) := box34449_11_gram37_run8Rows.map Grid.ofRows
private theorem box34449_11_gram37_run8_eq : (box34449_11_gram37_run0.bind (run row34449Orientation.signs 8 0x7086807686a56074807360728691769165919671764070646072879176919681)) = box34449_11_gram37_run8 := by decide +kernel

private def box34449_11_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram37_run8.bind (run row34449Orientation.signs 8 0x7086807686a560748073607286917691))).map Grid.toRows)
private def box34449_11_gram37_run16 : Option (Grid 11) := box34449_11_gram37_run16Rows.map Grid.ofRows
private theorem box34449_11_gram37_run16_eq : (box34449_11_gram37_run8.bind (run row34449Orientation.signs 8 0x7086807686a560748073607286917691)) = box34449_11_gram37_run16 := by decide +kernel

private theorem box34449_11_gram37_run : box34449_11_gram36_left.bind (run row34449Orientation.signs 24 0x7086807686a5607480736072869176916591967176407064607287917691968186719640719496747093859194319031) = box34449_11_gram37_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0x7086807686a5607480736072869176916591967176407064607287917691968186719640719496747093859194319031 box34449_11_gram37_run0_eq (run_from_eq row34449Orientation.signs 8 8 0x7086807686a56074807360728691769165919671764070646072879176919681 box34449_11_gram37_run8_eq (box34449_11_gram37_run16_eq))

def box34449_11_gram37 : Tree 11 := .close 24 0x7086807686a5607480736072869176916591967176407064607287917691968186719640719496747093859194319031
private theorem box34449_11_gram37_checked : box34449_11_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram37_run (by decide +kernel)

private def box34449_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram36_right.bind (run row34449Orientation.signs 2 0x90419431))).map Grid.toRows)
private def box34449_11_gram38_run0 : Option (Grid 11) := box34449_11_gram38_run0Rows.map Grid.ofRows
private theorem box34449_11_gram38_run0_eq : (box34449_11_gram36_right.bind (run row34449Orientation.signs 2 0x90419431)) = box34449_11_gram38_run0 := by decide +kernel

private theorem box34449_11_gram38_run : box34449_11_gram36_right.bind (run row34449Orientation.signs 2 0x90419431) = box34449_11_gram38_run0 :=
  box34449_11_gram38_run0_eq

private def box34449_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram38_run0 0 0 3 9 (-74612961007905) false).map Grid.toRows)
private def box34449_11_gram38_left : Option (Grid 11) := box34449_11_gram38_leftRows.map Grid.ofRows
private theorem box34449_11_gram38_left_eq : splitChild? row34449Orientation.signs box34449_11_gram38_run0 0 0 3 9 (-74612961007905) false = box34449_11_gram38_left := by decide +kernel

private def box34449_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram38_run0 0 0 3 9 (-74612961007905) true).map Grid.toRows)
private def box34449_11_gram38_right : Option (Grid 11) := box34449_11_gram38_rightRows.map Grid.ofRows
private theorem box34449_11_gram38_right_eq : splitChild? row34449Orientation.signs box34449_11_gram38_run0 0 0 3 9 (-74612961007905) true = box34449_11_gram38_right := by decide +kernel

private def box34449_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram38_left.bind (run row34449Orientation.signs 8 0x329092733290927382733290927332909674927376813270a9857194879385938193709394319031))).map Grid.toRows)
private def box34449_11_gram39_run0 : Option (Grid 11) := box34449_11_gram39_run0Rows.map Grid.ofRows
private theorem box34449_11_gram39_run0_eq : (box34449_11_gram38_left.bind (run row34449Orientation.signs 8 0x329092733290927382733290927332909674927376813270a9857194879385938193709394319031)) = box34449_11_gram39_run0 := by decide +kernel

private def box34449_11_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram39_run0.bind (run row34449Orientation.signs 8 0x329092733290927382733290927332909674927376813270))).map Grid.toRows)
private def box34449_11_gram39_run8 : Option (Grid 11) := box34449_11_gram39_run8Rows.map Grid.ofRows
private theorem box34449_11_gram39_run8_eq : (box34449_11_gram39_run0.bind (run row34449Orientation.signs 8 0x329092733290927382733290927332909674927376813270)) = box34449_11_gram39_run8 := by decide +kernel

private def box34449_11_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram39_run8.bind (run row34449Orientation.signs 4 0x3290927332909273))).map Grid.toRows)
private def box34449_11_gram39_run16 : Option (Grid 11) := box34449_11_gram39_run16Rows.map Grid.ofRows
private theorem box34449_11_gram39_run16_eq : (box34449_11_gram39_run8.bind (run row34449Orientation.signs 4 0x3290927332909273)) = box34449_11_gram39_run16 := by decide +kernel

private theorem box34449_11_gram39_run : box34449_11_gram38_left.bind (run row34449Orientation.signs 20 0x329092733290927382733290927332909674927376813270a9857194879385938193709394319031) = box34449_11_gram39_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x329092733290927382733290927332909674927376813270a9857194879385938193709394319031 box34449_11_gram39_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x329092733290927382733290927332909674927376813270 box34449_11_gram39_run8_eq (box34449_11_gram39_run16_eq))

private def box34449_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram39_run16 0 0 1 9 (87089276379343) false).map Grid.toRows)
private def box34449_11_gram39_left : Option (Grid 11) := box34449_11_gram39_leftRows.map Grid.ofRows
private theorem box34449_11_gram39_left_eq : splitChild? row34449Orientation.signs box34449_11_gram39_run16 0 0 1 9 (87089276379343) false = box34449_11_gram39_left := by decide +kernel

private def box34449_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram39_run16 0 0 1 9 (87089276379343) true).map Grid.toRows)
private def box34449_11_gram39_right : Option (Grid 11) := box34449_11_gram39_rightRows.map Grid.ofRows
private theorem box34449_11_gram39_right_eq : splitChild? row34449Orientation.signs box34449_11_gram39_run16 0 0 1 9 (87089276379343) true = box34449_11_gram39_right := by decide +kernel

private def box34449_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram39_left.bind (run row34449Orientation.signs 8 0x704373827062879176816081826132902130321082a686a571946574705485937593829381932193809392736543869154915391a2915091a98196419431903196212130))).map Grid.toRows)
private def box34449_11_gram40_run0 : Option (Grid 11) := box34449_11_gram40_run0Rows.map Grid.ofRows
private theorem box34449_11_gram40_run0_eq : (box34449_11_gram39_left.bind (run row34449Orientation.signs 8 0x704373827062879176816081826132902130321082a686a571946574705485937593829381932193809392736543869154915391a2915091a98196419431903196212130)) = box34449_11_gram40_run0 := by decide +kernel

private def box34449_11_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram40_run0.bind (run row34449Orientation.signs 8 0x704373827062879176816081826132902130321082a686a571946574705485937593829381932193809392736543869154915391))).map Grid.toRows)
private def box34449_11_gram40_run8 : Option (Grid 11) := box34449_11_gram40_run8Rows.map Grid.ofRows
private theorem box34449_11_gram40_run8_eq : (box34449_11_gram40_run0.bind (run row34449Orientation.signs 8 0x704373827062879176816081826132902130321082a686a571946574705485937593829381932193809392736543869154915391)) = box34449_11_gram40_run8 := by decide +kernel

private def box34449_11_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram40_run8.bind (run row34449Orientation.signs 8 0x704373827062879176816081826132902130321082a686a5719465747054859375938293))).map Grid.toRows)
private def box34449_11_gram40_run16 : Option (Grid 11) := box34449_11_gram40_run16Rows.map Grid.ofRows
private theorem box34449_11_gram40_run16_eq : (box34449_11_gram40_run8.bind (run row34449Orientation.signs 8 0x704373827062879176816081826132902130321082a686a5719465747054859375938293)) = box34449_11_gram40_run16 := by decide +kernel

private def box34449_11_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram40_run16.bind (run row34449Orientation.signs 8 0x7043738270628791768160818261329021303210))).map Grid.toRows)
private def box34449_11_gram40_run24 : Option (Grid 11) := box34449_11_gram40_run24Rows.map Grid.ofRows
private theorem box34449_11_gram40_run24_eq : (box34449_11_gram40_run16.bind (run row34449Orientation.signs 8 0x7043738270628791768160818261329021303210)) = box34449_11_gram40_run24 := by decide +kernel

private def box34449_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram40_run24.bind (run row34449Orientation.signs 2 0x70437382))).map Grid.toRows)
private def box34449_11_gram40_run32 : Option (Grid 11) := box34449_11_gram40_run32Rows.map Grid.ofRows
private theorem box34449_11_gram40_run32_eq : (box34449_11_gram40_run24.bind (run row34449Orientation.signs 2 0x70437382)) = box34449_11_gram40_run32 := by decide +kernel

private theorem box34449_11_gram40_run : box34449_11_gram39_left.bind (run row34449Orientation.signs 34 0x704373827062879176816081826132902130321082a686a571946574705485937593829381932193809392736543869154915391a2915091a98196419431903196212130) = box34449_11_gram40_run32 :=
  run_from_eq row34449Orientation.signs 8 26 0x704373827062879176816081826132902130321082a686a571946574705485937593829381932193809392736543869154915391a2915091a98196419431903196212130 box34449_11_gram40_run0_eq (run_from_eq row34449Orientation.signs 8 18 0x704373827062879176816081826132902130321082a686a571946574705485937593829381932193809392736543869154915391 box34449_11_gram40_run8_eq (run_from_eq row34449Orientation.signs 8 10 0x704373827062879176816081826132902130321082a686a5719465747054859375938293 box34449_11_gram40_run16_eq (run_from_eq row34449Orientation.signs 8 2 0x7043738270628791768160818261329021303210 box34449_11_gram40_run24_eq (box34449_11_gram40_run32_eq))))

def box34449_11_gram40 : Tree 11 := .close 34 0x704373827062879176816081826132902130321082a686a571946574705485937593829381932193809392736543869154915391a2915091a98196419431903196212130
private theorem box34449_11_gram40_checked : box34449_11_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram40_run (by decide +kernel)

private def box34449_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram39_right.bind (run row34449Orientation.signs 8 0x706460727062769196816081867196a586a5a98571949674657485937593809354915391a98194319031))).map Grid.toRows)
private def box34449_11_gram41_run0 : Option (Grid 11) := box34449_11_gram41_run0Rows.map Grid.ofRows
private theorem box34449_11_gram41_run0_eq : (box34449_11_gram39_right.bind (run row34449Orientation.signs 8 0x706460727062769196816081867196a586a5a98571949674657485937593809354915391a98194319031)) = box34449_11_gram41_run0 := by decide +kernel

private def box34449_11_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram41_run0.bind (run row34449Orientation.signs 8 0x706460727062769196816081867196a586a5a985719496746574))).map Grid.toRows)
private def box34449_11_gram41_run8 : Option (Grid 11) := box34449_11_gram41_run8Rows.map Grid.ofRows
private theorem box34449_11_gram41_run8_eq : (box34449_11_gram41_run0.bind (run row34449Orientation.signs 8 0x706460727062769196816081867196a586a5a985719496746574)) = box34449_11_gram41_run8 := by decide +kernel

private def box34449_11_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram41_run8.bind (run row34449Orientation.signs 5 0x70646072706276919681))).map Grid.toRows)
private def box34449_11_gram41_run16 : Option (Grid 11) := box34449_11_gram41_run16Rows.map Grid.ofRows
private theorem box34449_11_gram41_run16_eq : (box34449_11_gram41_run8.bind (run row34449Orientation.signs 5 0x70646072706276919681)) = box34449_11_gram41_run16 := by decide +kernel

private theorem box34449_11_gram41_run : box34449_11_gram39_right.bind (run row34449Orientation.signs 21 0x706460727062769196816081867196a586a5a98571949674657485937593809354915391a98194319031) = box34449_11_gram41_run16 :=
  run_from_eq row34449Orientation.signs 8 13 0x706460727062769196816081867196a586a5a98571949674657485937593809354915391a98194319031 box34449_11_gram41_run0_eq (run_from_eq row34449Orientation.signs 8 5 0x706460727062769196816081867196a586a5a985719496746574 box34449_11_gram41_run8_eq (box34449_11_gram41_run16_eq))

def box34449_11_gram41 : Tree 11 := .close 21 0x706460727062769196816081867196a586a5a98571949674657485937593809354915391a98194319031
private theorem box34449_11_gram41_checked : box34449_11_gram41.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram41_run (by decide +kernel)

def box34449_11_gram39 : Tree 11 := .split 20 0x329092733290927382733290927332909674927376813270a9857194879385938193709394319031 1 9 (87089276379343) box34449_11_gram40 box34449_11_gram41
private theorem box34449_11_gram39_checked : box34449_11_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram39_run box34449_11_gram39_left_eq box34449_11_gram39_right_eq box34449_11_gram40_checked box34449_11_gram41_checked

private def box34449_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram38_right.bind (run row34449Orientation.signs 8 0x937232909270923090747093907394319031))).map Grid.toRows)
private def box34449_11_gram42_run0 : Option (Grid 11) := box34449_11_gram42_run0Rows.map Grid.ofRows
private theorem box34449_11_gram42_run0_eq : (box34449_11_gram38_right.bind (run row34449Orientation.signs 8 0x937232909270923090747093907394319031)) = box34449_11_gram42_run0 := by decide +kernel

private def box34449_11_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram42_run0.bind (run row34449Orientation.signs 1 0x9372))).map Grid.toRows)
private def box34449_11_gram42_run8 : Option (Grid 11) := box34449_11_gram42_run8Rows.map Grid.ofRows
private theorem box34449_11_gram42_run8_eq : (box34449_11_gram42_run0.bind (run row34449Orientation.signs 1 0x9372)) = box34449_11_gram42_run8 := by decide +kernel

private theorem box34449_11_gram42_run : box34449_11_gram38_right.bind (run row34449Orientation.signs 9 0x937232909270923090747093907394319031) = box34449_11_gram42_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x937232909270923090747093907394319031 box34449_11_gram42_run0_eq (box34449_11_gram42_run8_eq)

def box34449_11_gram42 : Tree 11 := .close 9 0x937232909270923090747093907394319031
private theorem box34449_11_gram42_checked : box34449_11_gram42.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram42_run (by decide +kernel)

def box34449_11_gram38 : Tree 11 := .split 2 0x90419431 3 9 (-74612961007905) box34449_11_gram39 box34449_11_gram42
private theorem box34449_11_gram38_checked : box34449_11_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram38_run box34449_11_gram38_left_eq box34449_11_gram38_right_eq box34449_11_gram39_checked box34449_11_gram42_checked

def box34449_11_gram36 : Tree 11 := .split 5 0x85737681879390439431 1 9 (74612961007904) box34449_11_gram37 box34449_11_gram38
private theorem box34449_11_gram36_checked : box34449_11_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram36_run box34449_11_gram36_left_eq box34449_11_gram36_right_eq box34449_11_gram37_checked box34449_11_gram38_checked

private def box34449_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram35_right.bind (run row34449Orientation.signs 8 0x9732329092707340923090747093907394319031))).map Grid.toRows)
private def box34449_11_gram43_run0 : Option (Grid 11) := box34449_11_gram43_run0Rows.map Grid.ofRows
private theorem box34449_11_gram43_run0_eq : (box34449_11_gram35_right.bind (run row34449Orientation.signs 8 0x9732329092707340923090747093907394319031)) = box34449_11_gram43_run0 := by decide +kernel

private def box34449_11_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram43_run0.bind (run row34449Orientation.signs 2 0x97323290))).map Grid.toRows)
private def box34449_11_gram43_run8 : Option (Grid 11) := box34449_11_gram43_run8Rows.map Grid.ofRows
private theorem box34449_11_gram43_run8_eq : (box34449_11_gram43_run0.bind (run row34449Orientation.signs 2 0x97323290)) = box34449_11_gram43_run8 := by decide +kernel

private theorem box34449_11_gram43_run : box34449_11_gram35_right.bind (run row34449Orientation.signs 10 0x9732329092707340923090747093907394319031) = box34449_11_gram43_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x9732329092707340923090747093907394319031 box34449_11_gram43_run0_eq (box34449_11_gram43_run8_eq)

def box34449_11_gram43 : Tree 11 := .close 10 0x9732329092707340923090747093907394319031
private theorem box34449_11_gram43_checked : box34449_11_gram43.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram43_run (by decide +kernel)

def box34449_11_gram35 : Tree 11 := .split 1 0x9051 3 9 (-49660330265027) box34449_11_gram36 box34449_11_gram43
private theorem box34449_11_gram35_checked : box34449_11_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram35_run box34449_11_gram35_left_eq box34449_11_gram35_right_eq box34449_11_gram36_checked box34449_11_gram43_checked

def box34449_11_gram33 : Tree 11 := .split 3 0x719575939073 1 9 (49660330265026) box34449_11_gram34 box34449_11_gram35
private theorem box34449_11_gram33_checked : box34449_11_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram33_run box34449_11_gram33_left_eq box34449_11_gram33_right_eq box34449_11_gram34_checked box34449_11_gram35_checked

def box34449_11_gram1 : Tree 11 := .split 0 0x0 3 9 (-99565591750783) box34449_11_gram2 box34449_11_gram33
private theorem box34449_11_gram1_checked : box34449_11_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram1_run box34449_11_gram1_left_eq box34449_11_gram1_right_eq box34449_11_gram2_checked box34449_11_gram33_checked

private theorem box34449_11_gram44_run : box34449_11_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_11_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_11_gram0_right

private def box34449_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram0_right 0 0 3 9 (-79639912543273) false).map Grid.toRows)
private def box34449_11_gram44_left : Option (Grid 11) := box34449_11_gram44_leftRows.map Grid.ofRows
private theorem box34449_11_gram44_left_eq : splitChild? row34449Orientation.signs box34449_11_gram0_right 0 0 3 9 (-79639912543273) false = box34449_11_gram44_left := by decide +kernel

private def box34449_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram0_right 0 0 3 9 (-79639912543273) true).map Grid.toRows)
private def box34449_11_gram44_right : Option (Grid 11) := box34449_11_gram44_rightRows.map Grid.ofRows
private theorem box34449_11_gram44_right_eq : splitChild? row34449Orientation.signs box34449_11_gram0_right 0 0 3 9 (-79639912543273) true = box34449_11_gram44_right := by decide +kernel

private theorem box34449_11_gram45_run : box34449_11_gram44_left.bind (run row34449Orientation.signs 0 0x0) = box34449_11_gram44_left :=
  run_from_zero row34449Orientation.signs 0 box34449_11_gram44_left

private def box34449_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram44_left 0 0 1 9 (142186321173771) false).map Grid.toRows)
private def box34449_11_gram45_left : Option (Grid 11) := box34449_11_gram45_leftRows.map Grid.ofRows
private theorem box34449_11_gram45_left_eq : splitChild? row34449Orientation.signs box34449_11_gram44_left 0 0 1 9 (142186321173771) false = box34449_11_gram45_left := by decide +kernel

private def box34449_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram44_left 0 0 1 9 (142186321173771) true).map Grid.toRows)
private def box34449_11_gram45_right : Option (Grid 11) := box34449_11_gram45_rightRows.map Grid.ofRows
private theorem box34449_11_gram45_right_eq : splitChild? row34449Orientation.signs box34449_11_gram44_left 0 0 1 9 (142186321173771) true = box34449_11_gram45_right := by decide +kernel

private def box34449_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram45_left.bind (run row34449Orientation.signs 2 0xa195a981))).map Grid.toRows)
private def box34449_11_gram46_run0 : Option (Grid 11) := box34449_11_gram46_run0Rows.map Grid.ofRows
private theorem box34449_11_gram46_run0_eq : (box34449_11_gram45_left.bind (run row34449Orientation.signs 2 0xa195a981)) = box34449_11_gram46_run0 := by decide +kernel

private theorem box34449_11_gram46_run : box34449_11_gram45_left.bind (run row34449Orientation.signs 2 0xa195a981) = box34449_11_gram46_run0 :=
  box34449_11_gram46_run0_eq

private def box34449_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram46_run0 0 0 3 9 (-111096319794953) false).map Grid.toRows)
private def box34449_11_gram46_left : Option (Grid 11) := box34449_11_gram46_leftRows.map Grid.ofRows
private theorem box34449_11_gram46_left_eq : splitChild? row34449Orientation.signs box34449_11_gram46_run0 0 0 3 9 (-111096319794953) false = box34449_11_gram46_left := by decide +kernel

private def box34449_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram46_run0 0 0 3 9 (-111096319794953) true).map Grid.toRows)
private def box34449_11_gram46_right : Option (Grid 11) := box34449_11_gram46_rightRows.map Grid.ofRows
private theorem box34449_11_gram46_right_eq : splitChild? row34449Orientation.signs box34449_11_gram46_run0 0 0 3 9 (-111096319794953) true = box34449_11_gram46_right := by decide +kernel

private def box34449_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram46_left.bind (run row34449Orientation.signs 8 0x8043807282618790849021808670947082708273807360727062768160818790704386a170417398a19571938093a9539043934190419431))).map Grid.toRows)
private def box34449_11_gram47_run0 : Option (Grid 11) := box34449_11_gram47_run0Rows.map Grid.ofRows
private theorem box34449_11_gram47_run0_eq : (box34449_11_gram46_left.bind (run row34449Orientation.signs 8 0x8043807282618790849021808670947082708273807360727062768160818790704386a170417398a19571938093a9539043934190419431)) = box34449_11_gram47_run0 := by decide +kernel

private def box34449_11_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram47_run0.bind (run row34449Orientation.signs 8 0x8043807282618790849021808670947082708273807360727062768160818790704386a170417398))).map Grid.toRows)
private def box34449_11_gram47_run8 : Option (Grid 11) := box34449_11_gram47_run8Rows.map Grid.ofRows
private theorem box34449_11_gram47_run8_eq : (box34449_11_gram47_run0.bind (run row34449Orientation.signs 8 0x8043807282618790849021808670947082708273807360727062768160818790704386a170417398)) = box34449_11_gram47_run8 := by decide +kernel

private def box34449_11_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram47_run8.bind (run row34449Orientation.signs 8 0x804380728261879084902180867094708270827380736072))).map Grid.toRows)
private def box34449_11_gram47_run16 : Option (Grid 11) := box34449_11_gram47_run16Rows.map Grid.ofRows
private theorem box34449_11_gram47_run16_eq : (box34449_11_gram47_run8.bind (run row34449Orientation.signs 8 0x804380728261879084902180867094708270827380736072)) = box34449_11_gram47_run16 := by decide +kernel

private def box34449_11_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram47_run16.bind (run row34449Orientation.signs 4 0x8043807282618790))).map Grid.toRows)
private def box34449_11_gram47_run24 : Option (Grid 11) := box34449_11_gram47_run24Rows.map Grid.ofRows
private theorem box34449_11_gram47_run24_eq : (box34449_11_gram47_run16.bind (run row34449Orientation.signs 4 0x8043807282618790)) = box34449_11_gram47_run24 := by decide +kernel

private theorem box34449_11_gram47_run : box34449_11_gram46_left.bind (run row34449Orientation.signs 28 0x8043807282618790849021808670947082708273807360727062768160818790704386a170417398a19571938093a9539043934190419431) = box34449_11_gram47_run24 :=
  run_from_eq row34449Orientation.signs 8 20 0x8043807282618790849021808670947082708273807360727062768160818790704386a170417398a19571938093a9539043934190419431 box34449_11_gram47_run0_eq (run_from_eq row34449Orientation.signs 8 12 0x8043807282618790849021808670947082708273807360727062768160818790704386a170417398 box34449_11_gram47_run8_eq (run_from_eq row34449Orientation.signs 8 4 0x804380728261879084902180867094708270827380736072 box34449_11_gram47_run16_eq (box34449_11_gram47_run24_eq)))

def box34449_11_gram47 : Tree 11 := .close 28 0x8043807282618790849021808670947082708273807360727062768160818790704386a170417398a19571938093a9539043934190419431
private theorem box34449_11_gram47_checked : box34449_11_gram47.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram47_run (by decide +kernel)

private def box34449_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram46_right.bind (run row34449Orientation.signs 3 0x857382738793))).map Grid.toRows)
private def box34449_11_gram48_run0 : Option (Grid 11) := box34449_11_gram48_run0Rows.map Grid.ofRows
private theorem box34449_11_gram48_run0_eq : (box34449_11_gram46_right.bind (run row34449Orientation.signs 3 0x857382738793)) = box34449_11_gram48_run0 := by decide +kernel

private theorem box34449_11_gram48_run : box34449_11_gram46_right.bind (run row34449Orientation.signs 3 0x857382738793) = box34449_11_gram48_run0 :=
  box34449_11_gram48_run0_eq

private def box34449_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram48_run0 0 0 1 9 (120875956462277) false).map Grid.toRows)
private def box34449_11_gram48_left : Option (Grid 11) := box34449_11_gram48_leftRows.map Grid.ofRows
private theorem box34449_11_gram48_left_eq : splitChild? row34449Orientation.signs box34449_11_gram48_run0 0 0 1 9 (120875956462277) false = box34449_11_gram48_left := by decide +kernel

private def box34449_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram48_run0 0 0 1 9 (120875956462277) true).map Grid.toRows)
private def box34449_11_gram48_right : Option (Grid 11) := box34449_11_gram48_rightRows.map Grid.ofRows
private theorem box34449_11_gram48_right_eq : splitChild? row34449Orientation.signs box34449_11_gram48_run0 0 0 1 9 (120875956462277) true = box34449_11_gram48_right := by decide +kernel

private def box34449_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram48_left.bind (run row34449Orientation.signs 2 0x65a19431))).map Grid.toRows)
private def box34449_11_gram49_run0 : Option (Grid 11) := box34449_11_gram49_run0Rows.map Grid.ofRows
private theorem box34449_11_gram49_run0_eq : (box34449_11_gram48_left.bind (run row34449Orientation.signs 2 0x65a19431)) = box34449_11_gram49_run0 := by decide +kernel

private theorem box34449_11_gram49_run : box34449_11_gram48_left.bind (run row34449Orientation.signs 2 0x65a19431) = box34449_11_gram49_run0 :=
  box34449_11_gram49_run0_eq

private def box34449_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram49_run0 0 0 3 9 (-95368116169113) false).map Grid.toRows)
private def box34449_11_gram49_left : Option (Grid 11) := box34449_11_gram49_leftRows.map Grid.ofRows
private theorem box34449_11_gram49_left_eq : splitChild? row34449Orientation.signs box34449_11_gram49_run0 0 0 3 9 (-95368116169113) false = box34449_11_gram49_left := by decide +kernel

private def box34449_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram49_run0 0 0 3 9 (-95368116169113) true).map Grid.toRows)
private def box34449_11_gram49_right : Option (Grid 11) := box34449_11_gram49_rightRows.map Grid.ofRows
private theorem box34449_11_gram49_right_eq : splitChild? row34449Orientation.signs box34449_11_gram49_run0 0 0 3 9 (-95368116169113) true = box34449_11_gram49_right := by decide +kernel

private def box34449_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram49_left.bind (run row34449Orientation.signs 8 0x768150418430a098a795a9858793859375938093904354919041))).map Grid.toRows)
private def box34449_11_gram50_run0 : Option (Grid 11) := box34449_11_gram50_run0Rows.map Grid.ofRows
private theorem box34449_11_gram50_run0_eq : (box34449_11_gram49_left.bind (run row34449Orientation.signs 8 0x768150418430a098a795a9858793859375938093904354919041)) = box34449_11_gram50_run0 := by decide +kernel

private def box34449_11_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram50_run0.bind (run row34449Orientation.signs 5 0x768150418430a098a795))).map Grid.toRows)
private def box34449_11_gram50_run8 : Option (Grid 11) := box34449_11_gram50_run8Rows.map Grid.ofRows
private theorem box34449_11_gram50_run8_eq : (box34449_11_gram50_run0.bind (run row34449Orientation.signs 5 0x768150418430a098a795)) = box34449_11_gram50_run8 := by decide +kernel

private theorem box34449_11_gram50_run : box34449_11_gram49_left.bind (run row34449Orientation.signs 13 0x768150418430a098a795a9858793859375938093904354919041) = box34449_11_gram50_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x768150418430a098a795a9858793859375938093904354919041 box34449_11_gram50_run0_eq (box34449_11_gram50_run8_eq)

private def box34449_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram50_run8 0 0 1 9 (110220774106530) false).map Grid.toRows)
private def box34449_11_gram50_left : Option (Grid 11) := box34449_11_gram50_leftRows.map Grid.ofRows
private theorem box34449_11_gram50_left_eq : splitChild? row34449Orientation.signs box34449_11_gram50_run8 0 0 1 9 (110220774106530) false = box34449_11_gram50_left := by decide +kernel

private def box34449_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram50_run8 0 0 1 9 (110220774106530) true).map Grid.toRows)
private def box34449_11_gram50_right : Option (Grid 11) := box34449_11_gram50_rightRows.map Grid.ofRows
private theorem box34449_11_gram50_right_eq : splitChild? row34449Orientation.signs box34449_11_gram50_run8 0 0 1 9 (110220774106530) true = box34449_11_gram50_right := by decide +kernel

private def box34449_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram50_left.bind (run row34449Orientation.signs 1 0x9041))).map Grid.toRows)
private def box34449_11_gram51_run0 : Option (Grid 11) := box34449_11_gram51_run0Rows.map Grid.ofRows
private theorem box34449_11_gram51_run0_eq : (box34449_11_gram50_left.bind (run row34449Orientation.signs 1 0x9041)) = box34449_11_gram51_run0 := by decide +kernel

private theorem box34449_11_gram51_run : box34449_11_gram50_left.bind (run row34449Orientation.signs 1 0x9041) = box34449_11_gram51_run0 :=
  box34449_11_gram51_run0_eq

private def box34449_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram51_run0 0 0 3 9 (-103232217982033) false).map Grid.toRows)
private def box34449_11_gram51_left : Option (Grid 11) := box34449_11_gram51_leftRows.map Grid.ofRows
private theorem box34449_11_gram51_left_eq : splitChild? row34449Orientation.signs box34449_11_gram51_run0 0 0 3 9 (-103232217982033) false = box34449_11_gram51_left := by decide +kernel

private def box34449_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram51_run0 0 0 3 9 (-103232217982033) true).map Grid.toRows)
private def box34449_11_gram51_right : Option (Grid 11) := box34449_11_gram51_rightRows.map Grid.ofRows
private theorem box34449_11_gram51_right_eq : splitChild? row34449Orientation.signs box34449_11_gram51_run0 0 0 3 9 (-103232217982033) true = box34449_11_gram51_right := by decide +kernel

private def box34449_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram51_left.bind (run row34449Orientation.signs 8 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953a753a453864386a1a2612180a398a195879384938093a953a491549194319031))).map Grid.toRows)
private def box34449_11_gram52_run0 : Option (Grid 11) := box34449_11_gram52_run0Rows.map Grid.ofRows
private theorem box34449_11_gram52_run0_eq : (box34449_11_gram51_left.bind (run row34449Orientation.signs 8 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953a753a453864386a1a2612180a398a195879384938093a953a491549194319031)) = box34449_11_gram52_run0 := by decide +kernel

private def box34449_11_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram52_run0.bind (run row34449Orientation.signs 8 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953a753a453864386a1a2612180a398a195))).map Grid.toRows)
private def box34449_11_gram52_run8 : Option (Grid 11) := box34449_11_gram52_run8Rows.map Grid.ofRows
private theorem box34449_11_gram52_run8_eq : (box34449_11_gram52_run0.bind (run row34449Orientation.signs 8 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953a753a453864386a1a2612180a398a195)) = box34449_11_gram52_run8 := by decide +kernel

private def box34449_11_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram52_run8.bind (run row34449Orientation.signs 8 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953))).map Grid.toRows)
private def box34449_11_gram52_run16 : Option (Grid 11) := box34449_11_gram52_run16Rows.map Grid.ofRows
private theorem box34449_11_gram52_run16_eq : (box34449_11_gram52_run8.bind (run row34449Orientation.signs 8 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953)) = box34449_11_gram52_run16 := by decide +kernel

private def box34449_11_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram52_run16.bind (run row34449Orientation.signs 8 0xa26121806120a210a08782a6a1956074a9738673a27382738073a7637062))).map Grid.toRows)
private def box34449_11_gram52_run24 : Option (Grid 11) := box34449_11_gram52_run24Rows.map Grid.ofRows
private theorem box34449_11_gram52_run24_eq : (box34449_11_gram52_run16.bind (run row34449Orientation.signs 8 0xa26121806120a210a08782a6a1956074a9738673a27382738073a7637062)) = box34449_11_gram52_run24 := by decide +kernel

private def box34449_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram52_run24.bind (run row34449Orientation.signs 7 0xa26121806120a210a08782a6a195))).map Grid.toRows)
private def box34449_11_gram52_run32 : Option (Grid 11) := box34449_11_gram52_run32Rows.map Grid.ofRows
private theorem box34449_11_gram52_run32_eq : (box34449_11_gram52_run24.bind (run row34449Orientation.signs 7 0xa26121806120a210a08782a6a195)) = box34449_11_gram52_run32 := by decide +kernel

private theorem box34449_11_gram52_run : box34449_11_gram51_left.bind (run row34449Orientation.signs 39 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953a753a453864386a1a2612180a398a195879384938093a953a491549194319031) = box34449_11_gram52_run32 :=
  run_from_eq row34449Orientation.signs 8 31 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953a753a453864386a1a2612180a398a195879384938093a953a491549194319031 box34449_11_gram52_run0_eq (run_from_eq row34449Orientation.signs 8 23 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953a753a453864386a1a2612180a398a195 box34449_11_gram52_run8_eq (run_from_eq row34449Orientation.signs 8 15 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953 box34449_11_gram52_run16_eq (run_from_eq row34449Orientation.signs 8 7 0xa26121806120a210a08782a6a1956074a9738673a27382738073a7637062 box34449_11_gram52_run24_eq (box34449_11_gram52_run32_eq))))

def box34449_11_gram52 : Tree 11 := .close 39 0xa26121806120a210a08782a6a1956074a9738673a27382738073a76370626391968176816081321096a8a764a953a753a453864386a1a2612180a398a195879384938093a953a491549194319031
private theorem box34449_11_gram52_checked : box34449_11_gram52.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram52_run (by decide +kernel)

private def box34449_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram51_right.bind (run row34449Orientation.signs 8 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681608186a5a1957195a98565748793859375938193809370935491539194319031))).map Grid.toRows)
private def box34449_11_gram53_run0 : Option (Grid 11) := box34449_11_gram53_run0Rows.map Grid.ofRows
private theorem box34449_11_gram53_run0_eq : (box34449_11_gram51_right.bind (run row34449Orientation.signs 8 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681608186a5a1957195a98565748793859375938193809370935491539194319031)) = box34449_11_gram53_run0 := by decide +kernel

private def box34449_11_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram53_run0.bind (run row34449Orientation.signs 8 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681608186a5a1957195a985657487938593))).map Grid.toRows)
private def box34449_11_gram53_run8 : Option (Grid 11) := box34449_11_gram53_run8Rows.map Grid.ofRows
private theorem box34449_11_gram53_run8_eq : (box34449_11_gram53_run0.bind (run row34449Orientation.signs 8 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681608186a5a1957195a985657487938593)) = box34449_11_gram53_run8 := by decide +kernel

private def box34449_11_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram53_run8.bind (run row34449Orientation.signs 8 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681))).map Grid.toRows)
private def box34449_11_gram53_run16 : Option (Grid 11) := box34449_11_gram53_run16Rows.map Grid.ofRows
private theorem box34449_11_gram53_run16_eq : (box34449_11_gram53_run8.bind (run row34449Orientation.signs 8 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681)) = box34449_11_gram53_run16 := by decide +kernel

private def box34449_11_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram53_run16.bind (run row34449Orientation.signs 8 0x876286a18261879076908290219096802180967086709270876076407620a19596749074))).map Grid.toRows)
private def box34449_11_gram53_run24 : Option (Grid 11) := box34449_11_gram53_run24Rows.map Grid.ofRows
private theorem box34449_11_gram53_run24_eq : (box34449_11_gram53_run16.bind (run row34449Orientation.signs 8 0x876286a18261879076908290219096802180967086709270876076407620a19596749074)) = box34449_11_gram53_run24 := by decide +kernel

private def box34449_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram53_run24.bind (run row34449Orientation.signs 8 0x876286a182618790769082902190968021809670))).map Grid.toRows)
private def box34449_11_gram53_run32 : Option (Grid 11) := box34449_11_gram53_run32Rows.map Grid.ofRows
private theorem box34449_11_gram53_run32_eq : (box34449_11_gram53_run24.bind (run row34449Orientation.signs 8 0x876286a182618790769082902190968021809670)) = box34449_11_gram53_run32 := by decide +kernel

private def box34449_11_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram53_run32.bind (run row34449Orientation.signs 2 0x876286a1))).map Grid.toRows)
private def box34449_11_gram53_run40 : Option (Grid 11) := box34449_11_gram53_run40Rows.map Grid.ofRows
private theorem box34449_11_gram53_run40_eq : (box34449_11_gram53_run32.bind (run row34449Orientation.signs 2 0x876286a1)) = box34449_11_gram53_run40 := by decide +kernel

private theorem box34449_11_gram53_run : box34449_11_gram51_right.bind (run row34449Orientation.signs 42 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681608186a5a1957195a98565748793859375938193809370935491539194319031) = box34449_11_gram53_run40 :=
  run_from_eq row34449Orientation.signs 8 34 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681608186a5a1957195a98565748793859375938193809370935491539194319031 box34449_11_gram53_run0_eq (run_from_eq row34449Orientation.signs 8 26 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681608186a5a1957195a985657487938593 box34449_11_gram53_run8_eq (run_from_eq row34449Orientation.signs 8 18 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681 box34449_11_gram53_run16_eq (run_from_eq row34449Orientation.signs 8 10 0x876286a18261879076908290219096802180967086709270876076407620a19596749074 box34449_11_gram53_run24_eq (run_from_eq row34449Orientation.signs 8 2 0x876286a182618790769082902190968021809670 box34449_11_gram53_run32_eq (box34449_11_gram53_run40_eq)))))

def box34449_11_gram53 : Tree 11 := .close 42 0x876286a18261879076908290219096802180967086709270876076407620a195967490746074809390736072706286a1a9817681608186a5a1957195a98565748793859375938193809370935491539194319031
private theorem box34449_11_gram53_checked : box34449_11_gram53.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram53_run (by decide +kernel)

def box34449_11_gram51 : Tree 11 := .split 1 0x9041 3 9 (-103232217982033) box34449_11_gram52 box34449_11_gram53
private theorem box34449_11_gram51_checked : box34449_11_gram51.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram51_run box34449_11_gram51_left_eq box34449_11_gram51_right_eq box34449_11_gram52_checked box34449_11_gram53_checked

private def box34449_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram50_right.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431))).map Grid.toRows)
private def box34449_11_gram54_run0 : Option (Grid 11) := box34449_11_gram54_run0Rows.map Grid.ofRows
private theorem box34449_11_gram54_run0_eq : (box34449_11_gram50_right.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431)) = box34449_11_gram54_run0 := by decide +kernel

private def box34449_11_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram54_run0.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a686a1))).map Grid.toRows)
private def box34449_11_gram54_run8 : Option (Grid 11) := box34449_11_gram54_run8Rows.map Grid.ofRows
private theorem box34449_11_gram54_run8_eq : (box34449_11_gram54_run0.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a686a1)) = box34449_11_gram54_run8 := by decide +kernel

private def box34449_11_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram54_run8.bind (run row34449Orientation.signs 3 0x908390738072))).map Grid.toRows)
private def box34449_11_gram54_run16 : Option (Grid 11) := box34449_11_gram54_run16Rows.map Grid.ofRows
private theorem box34449_11_gram54_run16_eq : (box34449_11_gram54_run8.bind (run row34449Orientation.signs 3 0x908390738072)) = box34449_11_gram54_run16 := by decide +kernel

private theorem box34449_11_gram54_run : box34449_11_gram50_right.bind (run row34449Orientation.signs 19 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431) = box34449_11_gram54_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431 box34449_11_gram54_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x90839073807270627681608182616021218082a686a1 box34449_11_gram54_run8_eq (box34449_11_gram54_run16_eq))

def box34449_11_gram54 : Tree 11 := .close 19 0x90839073807270627681608182616021218082a686a1a2612180a1958093a981905190419431
private theorem box34449_11_gram54_checked : box34449_11_gram54.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram54_run (by decide +kernel)

def box34449_11_gram50 : Tree 11 := .split 13 0x768150418430a098a795a9858793859375938093904354919041 1 9 (110220774106530) box34449_11_gram51 box34449_11_gram54
private theorem box34449_11_gram50_checked : box34449_11_gram50.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram50_run box34449_11_gram50_left_eq box34449_11_gram50_right_eq box34449_11_gram51_checked box34449_11_gram54_checked

private def box34449_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram49_right.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072706276816081809386a19051504186a565745491768171958793859375939031))).map Grid.toRows)
private def box34449_11_gram55_run0 : Option (Grid 11) := box34449_11_gram55_run0Rows.map Grid.ofRows
private theorem box34449_11_gram55_run0_eq : (box34449_11_gram49_right.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072706276816081809386a19051504186a565745491768171958793859375939031)) = box34449_11_gram55_run0 := by decide +kernel

private def box34449_11_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram55_run0.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072706276816081809386a19051504186a5))).map Grid.toRows)
private def box34449_11_gram55_run8 : Option (Grid 11) := box34449_11_gram55_run8Rows.map Grid.ofRows
private theorem box34449_11_gram55_run8_eq : (box34449_11_gram55_run0.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072706276816081809386a19051504186a5)) = box34449_11_gram55_run8 := by decide +kernel

private def box34449_11_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram55_run8.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072))).map Grid.toRows)
private def box34449_11_gram55_run16 : Option (Grid 11) := box34449_11_gram55_run16Rows.map Grid.ofRows
private theorem box34449_11_gram55_run16_eq : (box34449_11_gram55_run8.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072)) = box34449_11_gram55_run16 := by decide +kernel

private def box34449_11_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram55_run16.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a565747054549382739073807381437062))).map Grid.toRows)
private def box34449_11_gram55_run24 : Option (Grid 11) := box34449_11_gram55_run24Rows.map Grid.ofRows
private theorem box34449_11_gram55_run24_eq : (box34449_11_gram55_run16.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a565747054549382739073807381437062)) = box34449_11_gram55_run24 := by decide +kernel

private def box34449_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram55_run24.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a5))).map Grid.toRows)
private def box34449_11_gram55_run32 : Option (Grid 11) := box34449_11_gram55_run32Rows.map Grid.ofRows
private theorem box34449_11_gram55_run32_eq : (box34449_11_gram55_run24.bind (run row34449Orientation.signs 8 0x8043807270626081826160218790849021809470827086a5)) = box34449_11_gram55_run32 := by decide +kernel

private def box34449_11_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram55_run32.bind (run row34449Orientation.signs 4 0x8043807270626081))).map Grid.toRows)
private def box34449_11_gram55_run40 : Option (Grid 11) := box34449_11_gram55_run40Rows.map Grid.ofRows
private theorem box34449_11_gram55_run40_eq : (box34449_11_gram55_run32.bind (run row34449Orientation.signs 4 0x8043807270626081)) = box34449_11_gram55_run40 := by decide +kernel

private theorem box34449_11_gram55_run : box34449_11_gram49_right.bind (run row34449Orientation.signs 44 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072706276816081809386a19051504186a565745491768171958793859375939031) = box34449_11_gram55_run40 :=
  run_from_eq row34449Orientation.signs 8 36 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072706276816081809386a19051504186a565745491768171958793859375939031 box34449_11_gram55_run0_eq (run_from_eq row34449Orientation.signs 8 28 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072706276816081809386a19051504186a5 box34449_11_gram55_run8_eq (run_from_eq row34449Orientation.signs 8 20 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072 box34449_11_gram55_run16_eq (run_from_eq row34449Orientation.signs 8 12 0x8043807270626081826160218790849021809470827086a565747054549382739073807381437062 box34449_11_gram55_run24_eq (run_from_eq row34449Orientation.signs 8 4 0x8043807270626081826160218790849021809470827086a5 box34449_11_gram55_run32_eq (box34449_11_gram55_run40_eq)))))

def box34449_11_gram55 : Tree 11 := .close 44 0x8043807270626081826160218790849021809470827086a56574705454938273907380738143706287908490947060745074809390736072706276816081809386a19051504186a565745491768171958793859375939031
private theorem box34449_11_gram55_checked : box34449_11_gram55.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram55_run (by decide +kernel)

def box34449_11_gram49 : Tree 11 := .split 2 0x65a19431 3 9 (-95368116169113) box34449_11_gram50 box34449_11_gram55
private theorem box34449_11_gram49_checked : box34449_11_gram49.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram49_run box34449_11_gram49_left_eq box34449_11_gram49_right_eq box34449_11_gram50_checked box34449_11_gram55_checked

private def box34449_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram48_right.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431))).map Grid.toRows)
private def box34449_11_gram56_run0 : Option (Grid 11) := box34449_11_gram56_run0Rows.map Grid.ofRows
private theorem box34449_11_gram56_run0_eq : (box34449_11_gram48_right.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431)) = box34449_11_gram56_run0 := by decide +kernel

private def box34449_11_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram56_run0.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a6809386a1))).map Grid.toRows)
private def box34449_11_gram56_run8 : Option (Grid 11) := box34449_11_gram56_run8Rows.map Grid.ofRows
private theorem box34449_11_gram56_run8_eq : (box34449_11_gram56_run0.bind (run row34449Orientation.signs 8 0x90839073807270627681608182616021218082a6809386a1)) = box34449_11_gram56_run8 := by decide +kernel

private def box34449_11_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram56_run8.bind (run row34449Orientation.signs 4 0x9083907380727062))).map Grid.toRows)
private def box34449_11_gram56_run16 : Option (Grid 11) := box34449_11_gram56_run16Rows.map Grid.ofRows
private theorem box34449_11_gram56_run16_eq : (box34449_11_gram56_run8.bind (run row34449Orientation.signs 4 0x9083907380727062)) = box34449_11_gram56_run16 := by decide +kernel

private theorem box34449_11_gram56_run : box34449_11_gram48_right.bind (run row34449Orientation.signs 20 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431) = box34449_11_gram56_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431 box34449_11_gram56_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x90839073807270627681608182616021218082a6809386a1 box34449_11_gram56_run8_eq (box34449_11_gram56_run16_eq))

def box34449_11_gram56 : Tree 11 := .close 20 0x90839073807270627681608182616021218082a6809386a1a2619051a19550435491a98190419431
private theorem box34449_11_gram56_checked : box34449_11_gram56.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram56_run (by decide +kernel)

def box34449_11_gram48 : Tree 11 := .split 3 0x857382738793 1 9 (120875956462277) box34449_11_gram49 box34449_11_gram56
private theorem box34449_11_gram48_checked : box34449_11_gram48.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram48_run box34449_11_gram48_left_eq box34449_11_gram48_right_eq box34449_11_gram49_checked box34449_11_gram56_checked

def box34449_11_gram46 : Tree 11 := .split 2 0xa195a981 3 9 (-111096319794953) box34449_11_gram47 box34449_11_gram48
private theorem box34449_11_gram46_checked : box34449_11_gram46.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram46_run box34449_11_gram46_left_eq box34449_11_gram46_right_eq box34449_11_gram47_checked box34449_11_gram48_checked

private def box34449_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram45_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_11_gram57_run0 : Option (Grid 11) := box34449_11_gram57_run0Rows.map Grid.ofRows
private theorem box34449_11_gram57_run0_eq : (box34449_11_gram45_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_11_gram57_run0 := by decide +kernel

private theorem box34449_11_gram57_run : box34449_11_gram45_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_11_gram57_run0 :=
  box34449_11_gram57_run0_eq

def box34449_11_gram57 : Tree 11 := .close 1 0x9031
private theorem box34449_11_gram57_checked : box34449_11_gram57.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram57_run (by decide +kernel)

def box34449_11_gram45 : Tree 11 := .split 0 0x0 1 9 (142186321173771) box34449_11_gram46 box34449_11_gram57
private theorem box34449_11_gram45_checked : box34449_11_gram45.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram45_run box34449_11_gram45_left_eq box34449_11_gram45_right_eq box34449_11_gram46_checked box34449_11_gram57_checked

private def box34449_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram44_right.bind (run row34449Orientation.signs 2 0x50737593))).map Grid.toRows)
private def box34449_11_gram58_run0 : Option (Grid 11) := box34449_11_gram58_run0Rows.map Grid.ofRows
private theorem box34449_11_gram58_run0_eq : (box34449_11_gram44_right.bind (run row34449Orientation.signs 2 0x50737593)) = box34449_11_gram58_run0 := by decide +kernel

private theorem box34449_11_gram58_run : box34449_11_gram44_right.bind (run row34449Orientation.signs 2 0x50737593) = box34449_11_gram58_run0 :=
  box34449_11_gram58_run0_eq

private def box34449_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram58_run0 0 0 1 9 (149470853236539) false).map Grid.toRows)
private def box34449_11_gram58_left : Option (Grid 11) := box34449_11_gram58_leftRows.map Grid.ofRows
private theorem box34449_11_gram58_left_eq : splitChild? row34449Orientation.signs box34449_11_gram58_run0 0 0 1 9 (149470853236539) false = box34449_11_gram58_left := by decide +kernel

private def box34449_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram58_run0 0 0 1 9 (149470853236539) true).map Grid.toRows)
private def box34449_11_gram58_right : Option (Grid 11) := box34449_11_gram58_rightRows.map Grid.ofRows
private theorem box34449_11_gram58_right_eq : splitChild? row34449Orientation.signs box34449_11_gram58_run0 0 0 1 9 (149470853236539) true = box34449_11_gram58_right := by decide +kernel

private def box34449_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram58_left.bind (run row34449Orientation.signs 3 0xa195a9819051))).map Grid.toRows)
private def box34449_11_gram59_run0 : Option (Grid 11) := box34449_11_gram59_run0Rows.map Grid.ofRows
private theorem box34449_11_gram59_run0_eq : (box34449_11_gram58_left.bind (run row34449Orientation.signs 3 0xa195a9819051)) = box34449_11_gram59_run0 := by decide +kernel

private theorem box34449_11_gram59_run : box34449_11_gram58_left.bind (run row34449Orientation.signs 3 0xa195a9819051) = box34449_11_gram59_run0 :=
  box34449_11_gram59_run0_eq

private def box34449_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram59_run0 0 0 3 9 (-39697490661272) false).map Grid.toRows)
private def box34449_11_gram59_left : Option (Grid 11) := box34449_11_gram59_leftRows.map Grid.ofRows
private theorem box34449_11_gram59_left_eq : splitChild? row34449Orientation.signs box34449_11_gram59_run0 0 0 3 9 (-39697490661272) false = box34449_11_gram59_left := by decide +kernel

private def box34449_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram59_run0 0 0 3 9 (-39697490661272) true).map Grid.toRows)
private def box34449_11_gram59_right : Option (Grid 11) := box34449_11_gram59_rightRows.map Grid.ofRows
private theorem box34449_11_gram59_right_eq : splitChild? row34449Orientation.signs box34449_11_gram59_run0 0 0 3 9 (-39697490661272) true = box34449_11_gram59_right := by decide +kernel

private def box34449_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram59_left.bind (run row34449Orientation.signs 2 0x85738793))).map Grid.toRows)
private def box34449_11_gram60_run0 : Option (Grid 11) := box34449_11_gram60_run0Rows.map Grid.ofRows
private theorem box34449_11_gram60_run0_eq : (box34449_11_gram59_left.bind (run row34449Orientation.signs 2 0x85738793)) = box34449_11_gram60_run0 := by decide +kernel

private theorem box34449_11_gram60_run : box34449_11_gram59_left.bind (run row34449Orientation.signs 2 0x85738793) = box34449_11_gram60_run0 :=
  box34449_11_gram60_run0_eq

private def box34449_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram60_run0 0 0 1 9 (124518222493661) false).map Grid.toRows)
private def box34449_11_gram60_left : Option (Grid 11) := box34449_11_gram60_leftRows.map Grid.ofRows
private theorem box34449_11_gram60_left_eq : splitChild? row34449Orientation.signs box34449_11_gram60_run0 0 0 1 9 (124518222493661) false = box34449_11_gram60_left := by decide +kernel

private def box34449_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram60_run0 0 0 1 9 (124518222493661) true).map Grid.toRows)
private def box34449_11_gram60_right : Option (Grid 11) := box34449_11_gram60_rightRows.map Grid.ofRows
private theorem box34449_11_gram60_right_eq : splitChild? row34449Orientation.signs box34449_11_gram60_run0 0 0 1 9 (124518222493661) true = box34449_11_gram60_right := by decide +kernel

private def box34449_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram60_left.bind (run row34449Orientation.signs 8 0x9273329092733290927332909273329092733290927332909273329092733290529792739031327071957093904194319031))).map Grid.toRows)
private def box34449_11_gram61_run0 : Option (Grid 11) := box34449_11_gram61_run0Rows.map Grid.ofRows
private theorem box34449_11_gram61_run0_eq : (box34449_11_gram60_left.bind (run row34449Orientation.signs 8 0x9273329092733290927332909273329092733290927332909273329092733290529792739031327071957093904194319031)) = box34449_11_gram61_run0 := by decide +kernel

private def box34449_11_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram61_run0.bind (run row34449Orientation.signs 8 0x92733290927332909273329092733290927332909273329092733290927332905297))).map Grid.toRows)
private def box34449_11_gram61_run8 : Option (Grid 11) := box34449_11_gram61_run8Rows.map Grid.ofRows
private theorem box34449_11_gram61_run8_eq : (box34449_11_gram61_run0.bind (run row34449Orientation.signs 8 0x92733290927332909273329092733290927332909273329092733290927332905297)) = box34449_11_gram61_run8 := by decide +kernel

private def box34449_11_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram61_run8.bind (run row34449Orientation.signs 8 0x927332909273329092733290927332909273))).map Grid.toRows)
private def box34449_11_gram61_run16 : Option (Grid 11) := box34449_11_gram61_run16Rows.map Grid.ofRows
private theorem box34449_11_gram61_run16_eq : (box34449_11_gram61_run8.bind (run row34449Orientation.signs 8 0x927332909273329092733290927332909273)) = box34449_11_gram61_run16 := by decide +kernel

private def box34449_11_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram61_run16.bind (run row34449Orientation.signs 1 0x9273))).map Grid.toRows)
private def box34449_11_gram61_run24 : Option (Grid 11) := box34449_11_gram61_run24Rows.map Grid.ofRows
private theorem box34449_11_gram61_run24_eq : (box34449_11_gram61_run16.bind (run row34449Orientation.signs 1 0x9273)) = box34449_11_gram61_run24 := by decide +kernel

private theorem box34449_11_gram61_run : box34449_11_gram60_left.bind (run row34449Orientation.signs 25 0x9273329092733290927332909273329092733290927332909273329092733290529792739031327071957093904194319031) = box34449_11_gram61_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x9273329092733290927332909273329092733290927332909273329092733290529792739031327071957093904194319031 box34449_11_gram61_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x92733290927332909273329092733290927332909273329092733290927332905297 box34449_11_gram61_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x927332909273329092733290927332909273 box34449_11_gram61_run16_eq (box34449_11_gram61_run24_eq)))

private def box34449_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram61_run24 0 0 3 9 (-59668701602273) false).map Grid.toRows)
private def box34449_11_gram61_left : Option (Grid 11) := box34449_11_gram61_leftRows.map Grid.ofRows
private theorem box34449_11_gram61_left_eq : splitChild? row34449Orientation.signs box34449_11_gram61_run24 0 0 3 9 (-59668701602273) false = box34449_11_gram61_left := by decide +kernel

private def box34449_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram61_run24 0 0 3 9 (-59668701602273) true).map Grid.toRows)
private def box34449_11_gram61_right : Option (Grid 11) := box34449_11_gram61_rightRows.map Grid.ofRows
private theorem box34449_11_gram61_right_eq : splitChild? row34449Orientation.signs box34449_11_gram61_run24 0 0 3 9 (-59668701602273) true = box34449_11_gram61_right := by decide +kernel

private def box34449_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram61_left.bind (run row34449Orientation.signs 8 0x8261862121308610321082a6218682a5a293829382735273607286a176818671a26132902130a398a98587938593819380937093927390313290))).map Grid.toRows)
private def box34449_11_gram62_run0 : Option (Grid 11) := box34449_11_gram62_run0Rows.map Grid.ofRows
private theorem box34449_11_gram62_run0_eq : (box34449_11_gram61_left.bind (run row34449Orientation.signs 8 0x8261862121308610321082a6218682a5a293829382735273607286a176818671a26132902130a398a98587938593819380937093927390313290)) = box34449_11_gram62_run0 := by decide +kernel

private def box34449_11_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram62_run0.bind (run row34449Orientation.signs 8 0x8261862121308610321082a6218682a5a293829382735273607286a176818671a26132902130a398a985))).map Grid.toRows)
private def box34449_11_gram62_run8 : Option (Grid 11) := box34449_11_gram62_run8Rows.map Grid.ofRows
private theorem box34449_11_gram62_run8_eq : (box34449_11_gram62_run0.bind (run row34449Orientation.signs 8 0x8261862121308610321082a6218682a5a293829382735273607286a176818671a26132902130a398a985)) = box34449_11_gram62_run8 := by decide +kernel

private def box34449_11_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram62_run8.bind (run row34449Orientation.signs 8 0x8261862121308610321082a6218682a5a2938293827352736072))).map Grid.toRows)
private def box34449_11_gram62_run16 : Option (Grid 11) := box34449_11_gram62_run16Rows.map Grid.ofRows
private theorem box34449_11_gram62_run16_eq : (box34449_11_gram62_run8.bind (run row34449Orientation.signs 8 0x8261862121308610321082a6218682a5a2938293827352736072)) = box34449_11_gram62_run16 := by decide +kernel

private def box34449_11_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram62_run16.bind (run row34449Orientation.signs 5 0x82618621213086103210))).map Grid.toRows)
private def box34449_11_gram62_run24 : Option (Grid 11) := box34449_11_gram62_run24Rows.map Grid.ofRows
private theorem box34449_11_gram62_run24_eq : (box34449_11_gram62_run16.bind (run row34449Orientation.signs 5 0x82618621213086103210)) = box34449_11_gram62_run24 := by decide +kernel

private theorem box34449_11_gram62_run : box34449_11_gram61_left.bind (run row34449Orientation.signs 29 0x8261862121308610321082a6218682a5a293829382735273607286a176818671a26132902130a398a98587938593819380937093927390313290) = box34449_11_gram62_run24 :=
  run_from_eq row34449Orientation.signs 8 21 0x8261862121308610321082a6218682a5a293829382735273607286a176818671a26132902130a398a98587938593819380937093927390313290 box34449_11_gram62_run0_eq (run_from_eq row34449Orientation.signs 8 13 0x8261862121308610321082a6218682a5a293829382735273607286a176818671a26132902130a398a985 box34449_11_gram62_run8_eq (run_from_eq row34449Orientation.signs 8 5 0x8261862121308610321082a6218682a5a2938293827352736072 box34449_11_gram62_run16_eq (box34449_11_gram62_run24_eq)))

def box34449_11_gram62 : Tree 11 := .close 29 0x8261862121308610321082a6218682a5a293829382735273607286a176818671a26132902130a398a98587938593819380937093927390313290
private theorem box34449_11_gram62_checked : box34449_11_gram62.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram62_run (by decide +kernel)

private def box34449_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram61_right.bind (run row34449Orientation.signs 8 0x816286a18621823021303210829381932193809392738273903132902130))).map Grid.toRows)
private def box34449_11_gram63_run0 : Option (Grid 11) := box34449_11_gram63_run0Rows.map Grid.ofRows
private theorem box34449_11_gram63_run0_eq : (box34449_11_gram61_right.bind (run row34449Orientation.signs 8 0x816286a18621823021303210829381932193809392738273903132902130)) = box34449_11_gram63_run0 := by decide +kernel

private def box34449_11_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram63_run0.bind (run row34449Orientation.signs 7 0x816286a186218230213032108293))).map Grid.toRows)
private def box34449_11_gram63_run8 : Option (Grid 11) := box34449_11_gram63_run8Rows.map Grid.ofRows
private theorem box34449_11_gram63_run8_eq : (box34449_11_gram63_run0.bind (run row34449Orientation.signs 7 0x816286a186218230213032108293)) = box34449_11_gram63_run8 := by decide +kernel

private theorem box34449_11_gram63_run : box34449_11_gram61_right.bind (run row34449Orientation.signs 15 0x816286a18621823021303210829381932193809392738273903132902130) = box34449_11_gram63_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x816286a18621823021303210829381932193809392738273903132902130 box34449_11_gram63_run0_eq (box34449_11_gram63_run8_eq)

def box34449_11_gram63 : Tree 11 := .close 15 0x816286a18621823021303210829381932193809392738273903132902130
private theorem box34449_11_gram63_checked : box34449_11_gram63.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram63_run (by decide +kernel)

def box34449_11_gram61 : Tree 11 := .split 25 0x9273329092733290927332909273329092733290927332909273329092733290529792739031327071957093904194319031 3 9 (-59668701602273) box34449_11_gram62 box34449_11_gram63
private theorem box34449_11_gram61_checked : box34449_11_gram61.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram61_run box34449_11_gram61_left_eq box34449_11_gram61_right_eq box34449_11_gram62_checked box34449_11_gram63_checked

private def box34449_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram60_right.bind (run row34449Orientation.signs 8 0x7620708660747064807360727062768160817054809386a190519041a19550435491a98194519431))).map Grid.toRows)
private def box34449_11_gram64_run0 : Option (Grid 11) := box34449_11_gram64_run0Rows.map Grid.ofRows
private theorem box34449_11_gram64_run0_eq : (box34449_11_gram60_right.bind (run row34449Orientation.signs 8 0x7620708660747064807360727062768160817054809386a190519041a19550435491a98194519431)) = box34449_11_gram64_run0 := by decide +kernel

private def box34449_11_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram64_run0.bind (run row34449Orientation.signs 8 0x7620708660747064807360727062768160817054809386a1))).map Grid.toRows)
private def box34449_11_gram64_run8 : Option (Grid 11) := box34449_11_gram64_run8Rows.map Grid.ofRows
private theorem box34449_11_gram64_run8_eq : (box34449_11_gram64_run0.bind (run row34449Orientation.signs 8 0x7620708660747064807360727062768160817054809386a1)) = box34449_11_gram64_run8 := by decide +kernel

private def box34449_11_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram64_run8.bind (run row34449Orientation.signs 4 0x7620708660747064))).map Grid.toRows)
private def box34449_11_gram64_run16 : Option (Grid 11) := box34449_11_gram64_run16Rows.map Grid.ofRows
private theorem box34449_11_gram64_run16_eq : (box34449_11_gram64_run8.bind (run row34449Orientation.signs 4 0x7620708660747064)) = box34449_11_gram64_run16 := by decide +kernel

private theorem box34449_11_gram64_run : box34449_11_gram60_right.bind (run row34449Orientation.signs 20 0x7620708660747064807360727062768160817054809386a190519041a19550435491a98194519431) = box34449_11_gram64_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x7620708660747064807360727062768160817054809386a190519041a19550435491a98194519431 box34449_11_gram64_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x7620708660747064807360727062768160817054809386a1 box34449_11_gram64_run8_eq (box34449_11_gram64_run16_eq))

def box34449_11_gram64 : Tree 11 := .close 20 0x7620708660747064807360727062768160817054809386a190519041a19550435491a98194519431
private theorem box34449_11_gram64_checked : box34449_11_gram64.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram64_run (by decide +kernel)

def box34449_11_gram60 : Tree 11 := .split 2 0x85738793 1 9 (124518222493661) box34449_11_gram61 box34449_11_gram64
private theorem box34449_11_gram60_checked : box34449_11_gram60.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram60_run box34449_11_gram60_left_eq box34449_11_gram60_right_eq box34449_11_gram61_checked box34449_11_gram64_checked

private def box34449_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram59_right.bind (run row34449Orientation.signs 8 0xa261a251a19552939273a9212130321021939273a2612130321021939273329090319043943152979475759392739073))).map Grid.toRows)
private def box34449_11_gram65_run0 : Option (Grid 11) := box34449_11_gram65_run0Rows.map Grid.ofRows
private theorem box34449_11_gram65_run0_eq : (box34449_11_gram59_right.bind (run row34449Orientation.signs 8 0xa261a251a19552939273a9212130321021939273a2612130321021939273329090319043943152979475759392739073)) = box34449_11_gram65_run0 := by decide +kernel

private def box34449_11_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram65_run0.bind (run row34449Orientation.signs 8 0xa261a251a19552939273a9212130321021939273a26121303210219392733290))).map Grid.toRows)
private def box34449_11_gram65_run8 : Option (Grid 11) := box34449_11_gram65_run8Rows.map Grid.ofRows
private theorem box34449_11_gram65_run8_eq : (box34449_11_gram65_run0.bind (run row34449Orientation.signs 8 0xa261a251a19552939273a9212130321021939273a26121303210219392733290)) = box34449_11_gram65_run8 := by decide +kernel

private def box34449_11_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram65_run8.bind (run row34449Orientation.signs 8 0xa261a251a19552939273a92121303210))).map Grid.toRows)
private def box34449_11_gram65_run16 : Option (Grid 11) := box34449_11_gram65_run16Rows.map Grid.ofRows
private theorem box34449_11_gram65_run16_eq : (box34449_11_gram65_run8.bind (run row34449Orientation.signs 8 0xa261a251a19552939273a92121303210)) = box34449_11_gram65_run16 := by decide +kernel

private theorem box34449_11_gram65_run : box34449_11_gram59_right.bind (run row34449Orientation.signs 24 0xa261a251a19552939273a9212130321021939273a2612130321021939273329090319043943152979475759392739073) = box34449_11_gram65_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0xa261a251a19552939273a9212130321021939273a2612130321021939273329090319043943152979475759392739073 box34449_11_gram65_run0_eq (run_from_eq row34449Orientation.signs 8 8 0xa261a251a19552939273a9212130321021939273a26121303210219392733290 box34449_11_gram65_run8_eq (box34449_11_gram65_run16_eq))

def box34449_11_gram65 : Tree 11 := .close 24 0xa261a251a19552939273a9212130321021939273a2612130321021939273329090319043943152979475759392739073
private theorem box34449_11_gram65_checked : box34449_11_gram65.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram65_run (by decide +kernel)

def box34449_11_gram59 : Tree 11 := .split 3 0xa195a9819051 3 9 (-39697490661272) box34449_11_gram60 box34449_11_gram65
private theorem box34449_11_gram59_checked : box34449_11_gram59.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box34449_11_gram59_run box34449_11_gram59_left_eq box34449_11_gram59_right_eq box34449_11_gram60_checked box34449_11_gram65_checked

private def box34449_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram58_right.bind (run row34449Orientation.signs 8 0xa195a951a195a951a1955491a9819451))).map Grid.toRows)
private def box34449_11_gram66_run0 : Option (Grid 11) := box34449_11_gram66_run0Rows.map Grid.ofRows
private theorem box34449_11_gram66_run0_eq : (box34449_11_gram58_right.bind (run row34449Orientation.signs 8 0xa195a951a195a951a1955491a9819451)) = box34449_11_gram66_run0 := by decide +kernel

private theorem box34449_11_gram66_run : box34449_11_gram58_right.bind (run row34449Orientation.signs 8 0xa195a951a195a951a1955491a9819451) = box34449_11_gram66_run0 :=
  box34449_11_gram66_run0_eq

private def box34449_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram66_run0 0 0 3 9 (-39697490661272) false).map Grid.toRows)
private def box34449_11_gram66_left : Option (Grid 11) := box34449_11_gram66_leftRows.map Grid.ofRows
private theorem box34449_11_gram66_left_eq : splitChild? row34449Orientation.signs box34449_11_gram66_run0 0 0 3 9 (-39697490661272) false = box34449_11_gram66_left := by decide +kernel

private def box34449_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram66_run0 0 0 3 9 (-39697490661272) true).map Grid.toRows)
private def box34449_11_gram66_right : Option (Grid 11) := box34449_11_gram66_rightRows.map Grid.ofRows
private theorem box34449_11_gram66_right_eq : splitChild? row34449Orientation.signs box34449_11_gram66_run0 0 0 3 9 (-39697490661272) true = box34449_11_gram66_right := by decide +kernel

private def box34449_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram66_left.bind (run row34449Orientation.signs 8 0x7620607470646072706276816081705487938093904386a1549190419431))).map Grid.toRows)
private def box34449_11_gram67_run0 : Option (Grid 11) := box34449_11_gram67_run0Rows.map Grid.ofRows
private theorem box34449_11_gram67_run0_eq : (box34449_11_gram66_left.bind (run row34449Orientation.signs 8 0x7620607470646072706276816081705487938093904386a1549190419431)) = box34449_11_gram67_run0 := by decide +kernel

private def box34449_11_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram67_run0.bind (run row34449Orientation.signs 7 0x7620607470646072706276816081))).map Grid.toRows)
private def box34449_11_gram67_run8 : Option (Grid 11) := box34449_11_gram67_run8Rows.map Grid.ofRows
private theorem box34449_11_gram67_run8_eq : (box34449_11_gram67_run0.bind (run row34449Orientation.signs 7 0x7620607470646072706276816081)) = box34449_11_gram67_run8 := by decide +kernel

private theorem box34449_11_gram67_run : box34449_11_gram66_left.bind (run row34449Orientation.signs 15 0x7620607470646072706276816081705487938093904386a1549190419431) = box34449_11_gram67_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x7620607470646072706276816081705487938093904386a1549190419431 box34449_11_gram67_run0_eq (box34449_11_gram67_run8_eq)

def box34449_11_gram67 : Tree 11 := .close 15 0x7620607470646072706276816081705487938093904386a1549190419431
private theorem box34449_11_gram67_checked : box34449_11_gram67.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram67_run (by decide +kernel)

private def box34449_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram66_right.bind (run row34449Orientation.signs 8 0x80616072768182a6715470548793759386a1a261))).map Grid.toRows)
private def box34449_11_gram68_run0 : Option (Grid 11) := box34449_11_gram68_run0Rows.map Grid.ofRows
private theorem box34449_11_gram68_run0_eq : (box34449_11_gram66_right.bind (run row34449Orientation.signs 8 0x80616072768182a6715470548793759386a1a261)) = box34449_11_gram68_run0 := by decide +kernel

private def box34449_11_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram68_run0.bind (run row34449Orientation.signs 2 0x80616072))).map Grid.toRows)
private def box34449_11_gram68_run8 : Option (Grid 11) := box34449_11_gram68_run8Rows.map Grid.ofRows
private theorem box34449_11_gram68_run8_eq : (box34449_11_gram68_run0.bind (run row34449Orientation.signs 2 0x80616072)) = box34449_11_gram68_run8 := by decide +kernel

private theorem box34449_11_gram68_run : box34449_11_gram66_right.bind (run row34449Orientation.signs 10 0x80616072768182a6715470548793759386a1a261) = box34449_11_gram68_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x80616072768182a6715470548793759386a1a261 box34449_11_gram68_run0_eq (box34449_11_gram68_run8_eq)

private def box34449_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram68_run8 0 0 1 9 (174423483979417) false).map Grid.toRows)
private def box34449_11_gram68_left : Option (Grid 11) := box34449_11_gram68_leftRows.map Grid.ofRows
private theorem box34449_11_gram68_left_eq : splitChild? row34449Orientation.signs box34449_11_gram68_run8 0 0 1 9 (174423483979417) false = box34449_11_gram68_left := by decide +kernel

private def box34449_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_11_gram68_run8 0 0 1 9 (174423483979417) true).map Grid.toRows)
private def box34449_11_gram68_right : Option (Grid 11) := box34449_11_gram68_rightRows.map Grid.ofRows
private theorem box34449_11_gram68_right_eq : splitChild? row34449Orientation.signs box34449_11_gram68_run8 0 0 1 9 (174423483979417) true = box34449_11_gram68_right := by decide +kernel

private def box34449_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram68_left.bind (run row34449Orientation.signs 8 0x31203298219661849674948392738261329084608430213090839273607296a176818061a951965132909273607286a165a17681905150413270a19571547054849394535491a9519031))).map Grid.toRows)
private def box34449_11_gram69_run0 : Option (Grid 11) := box34449_11_gram69_run0Rows.map Grid.ofRows
private theorem box34449_11_gram69_run0_eq : (box34449_11_gram68_left.bind (run row34449Orientation.signs 8 0x31203298219661849674948392738261329084608430213090839273607296a176818061a951965132909273607286a165a17681905150413270a19571547054849394535491a9519031)) = box34449_11_gram69_run0 := by decide +kernel

private def box34449_11_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram69_run0.bind (run row34449Orientation.signs 8 0x31203298219661849674948392738261329084608430213090839273607296a176818061a951965132909273607286a165a17681905150413270))).map Grid.toRows)
private def box34449_11_gram69_run8 : Option (Grid 11) := box34449_11_gram69_run8Rows.map Grid.ofRows
private theorem box34449_11_gram69_run8_eq : (box34449_11_gram69_run0.bind (run row34449Orientation.signs 8 0x31203298219661849674948392738261329084608430213090839273607296a176818061a951965132909273607286a165a17681905150413270)) = box34449_11_gram69_run8 := by decide +kernel

private def box34449_11_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram69_run8.bind (run row34449Orientation.signs 8 0x31203298219661849674948392738261329084608430213090839273607296a176818061a95196513290))).map Grid.toRows)
private def box34449_11_gram69_run16 : Option (Grid 11) := box34449_11_gram69_run16Rows.map Grid.ofRows
private theorem box34449_11_gram69_run16_eq : (box34449_11_gram69_run8.bind (run row34449Orientation.signs 8 0x31203298219661849674948392738261329084608430213090839273607296a176818061a95196513290)) = box34449_11_gram69_run16 := by decide +kernel

private def box34449_11_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram69_run16.bind (run row34449Orientation.signs 8 0x3120329821966184967494839273826132908460843021309083))).map Grid.toRows)
private def box34449_11_gram69_run24 : Option (Grid 11) := box34449_11_gram69_run24Rows.map Grid.ofRows
private theorem box34449_11_gram69_run24_eq : (box34449_11_gram69_run16.bind (run row34449Orientation.signs 8 0x3120329821966184967494839273826132908460843021309083)) = box34449_11_gram69_run24 := by decide +kernel

private def box34449_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram69_run24.bind (run row34449Orientation.signs 5 0x31203298219661849674))).map Grid.toRows)
private def box34449_11_gram69_run32 : Option (Grid 11) := box34449_11_gram69_run32Rows.map Grid.ofRows
private theorem box34449_11_gram69_run32_eq : (box34449_11_gram69_run24.bind (run row34449Orientation.signs 5 0x31203298219661849674)) = box34449_11_gram69_run32 := by decide +kernel

private theorem box34449_11_gram69_run : box34449_11_gram68_left.bind (run row34449Orientation.signs 37 0x31203298219661849674948392738261329084608430213090839273607296a176818061a951965132909273607286a165a17681905150413270a19571547054849394535491a9519031) = box34449_11_gram69_run32 :=
  run_from_eq row34449Orientation.signs 8 29 0x31203298219661849674948392738261329084608430213090839273607296a176818061a951965132909273607286a165a17681905150413270a19571547054849394535491a9519031 box34449_11_gram69_run0_eq (run_from_eq row34449Orientation.signs 8 21 0x31203298219661849674948392738261329084608430213090839273607296a176818061a951965132909273607286a165a17681905150413270 box34449_11_gram69_run8_eq (run_from_eq row34449Orientation.signs 8 13 0x31203298219661849674948392738261329084608430213090839273607296a176818061a95196513290 box34449_11_gram69_run16_eq (run_from_eq row34449Orientation.signs 8 5 0x3120329821966184967494839273826132908460843021309083 box34449_11_gram69_run24_eq (box34449_11_gram69_run32_eq))))

def box34449_11_gram69 : Tree 11 := .close 37 0x31203298219661849674948392738261329084608430213090839273607296a176818061a951965132909273607286a165a17681905150413270a19571547054849394535491a9519031
private theorem box34449_11_gram69_checked : box34449_11_gram69.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box34449_11_gram69_run (by decide +kernel)

private def box34449_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram68_right.bind (run row34449Orientation.signs 8 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a4517140843096a5a1959674657473547054849380935491a981a951945190419431))).map Grid.toRows)
private def box34449_11_gram70_run0 : Option (Grid 11) := box34449_11_gram70_run0Rows.map Grid.ofRows
private theorem box34449_11_gram70_run0_eq : (box34449_11_gram68_right.bind (run row34449Orientation.signs 8 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a4517140843096a5a1959674657473547054849380935491a981a951945190419431)) = box34449_11_gram70_run0 := by decide +kernel

private def box34449_11_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram70_run0.bind (run row34449Orientation.signs 8 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a4517140843096a5a1959674657473547054))).map Grid.toRows)
private def box34449_11_gram70_run8 : Option (Grid 11) := box34449_11_gram70_run8Rows.map Grid.ofRows
private theorem box34449_11_gram70_run8_eq : (box34449_11_gram70_run0.bind (run row34449Orientation.signs 8 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a4517140843096a5a1959674657473547054)) = box34449_11_gram70_run8 := by decide +kernel

private def box34449_11_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram70_run8.bind (run row34449Orientation.signs 8 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a451))).map Grid.toRows)
private def box34449_11_gram70_run16 : Option (Grid 11) := box34449_11_gram70_run16Rows.map Grid.ofRows
private theorem box34449_11_gram70_run16_eq : (box34449_11_gram70_run8.bind (run row34449Orientation.signs 8 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a451)) = box34449_11_gram70_run16 := by decide +kernel

private def box34449_11_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram70_run16.bind (run row34449Orientation.signs 8 0x762076a560846574a7647064a7937693759360727062))).map Grid.toRows)
private def box34449_11_gram70_run24 : Option (Grid 11) := box34449_11_gram70_run24Rows.map Grid.ofRows
private theorem box34449_11_gram70_run24_eq : (box34449_11_gram70_run16.bind (run row34449Orientation.signs 8 0x762076a560846574a7647064a7937693759360727062)) = box34449_11_gram70_run24 := by decide +kernel

private def box34449_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_11_gram70_run24.bind (run row34449Orientation.signs 3 0x762076a56084))).map Grid.toRows)
private def box34449_11_gram70_run32 : Option (Grid 11) := box34449_11_gram70_run32Rows.map Grid.ofRows
private theorem box34449_11_gram70_run32_eq : (box34449_11_gram70_run24.bind (run row34449Orientation.signs 3 0x762076a56084)) = box34449_11_gram70_run32 := by decide +kernel

private theorem box34449_11_gram70_run : box34449_11_gram68_right.bind (run row34449Orientation.signs 35 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a4517140843096a5a1959674657473547054849380935491a981a951945190419431) = box34449_11_gram70_run32 :=
  run_from_eq row34449Orientation.signs 8 27 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a4517140843096a5a1959674657473547054849380935491a981a951945190419431 box34449_11_gram70_run0_eq (run_from_eq row34449Orientation.signs 8 19 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a4517140843096a5a1959674657473547054 box34449_11_gram70_run8_eq (run_from_eq row34449Orientation.signs 8 11 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a451 box34449_11_gram70_run16_eq (run_from_eq row34449Orientation.signs 8 3 0x762076a560846574a7647064a7937693759360727062 box34449_11_gram70_run24_eq (box34449_11_gram70_run32_eq))))

def box34449_11_gram70 : Tree 11 := .close 35 0x762076a560846574a7647064a793769375936072706296a186a165a176816081a951a751a4517140843096a5a1959674657473547054849380935491a981a951945190419431
private theorem box34449_11_gram70_checked : box34449_11_gram70.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box34449_11_gram70_run (by decide +kernel)

def box34449_11_gram68 : Tree 11 := .split 10 0x80616072768182a6715470548793759386a1a261 1 9 (174423483979417) box34449_11_gram69 box34449_11_gram70
private theorem box34449_11_gram68_checked : box34449_11_gram68.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram68_run box34449_11_gram68_left_eq box34449_11_gram68_right_eq box34449_11_gram69_checked box34449_11_gram70_checked

def box34449_11_gram66 : Tree 11 := .split 8 0xa195a951a195a951a1955491a9819451 3 9 (-39697490661272) box34449_11_gram67 box34449_11_gram68
private theorem box34449_11_gram66_checked : box34449_11_gram66.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram66_run box34449_11_gram66_left_eq box34449_11_gram66_right_eq box34449_11_gram67_checked box34449_11_gram68_checked

def box34449_11_gram58 : Tree 11 := .split 2 0x50737593 1 9 (149470853236539) box34449_11_gram59 box34449_11_gram66
private theorem box34449_11_gram58_checked : box34449_11_gram58.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram58_run box34449_11_gram58_left_eq box34449_11_gram58_right_eq box34449_11_gram59_checked box34449_11_gram66_checked

def box34449_11_gram44 : Tree 11 := .split 0 0x0 3 9 (-79639912543273) box34449_11_gram45 box34449_11_gram58
private theorem box34449_11_gram44_checked : box34449_11_gram44.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_11_gram44_run box34449_11_gram44_left_eq box34449_11_gram44_right_eq box34449_11_gram45_checked box34449_11_gram58_checked

def box34449_11_gram0 : Tree 11 := .split 5 0x21303270a16570326031 1 9 (99565591750783) box34449_11_gram1 box34449_11_gram44
private theorem box34449_11_gram0_checked : box34449_11_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_11_start = true :=
  Tree.checkToFrom_split_eq box34449_11_gram0_run box34449_11_gram0_left_eq box34449_11_gram0_right_eq box34449_11_gram1_checked box34449_11_gram44_checked

def box34449_11 : CoherenceTree 11 := .box box34449_11_gram0

theorem box34449_11_checked : box34449_11.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (198946249656300, 199376114722296) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (198946249656300, 199376114722296)) (t := box34449_11_gram0)
    box34449_11_start_eq box34449_11_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
