module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
private def box34449_0_start : Option (Grid 11) := box34449_0_startRows.map Grid.ofRows
private theorem box34449_0_start_eq : (some (angleStart row34449Pattern row34449Cuts (194217733930352, 194647598996347))) = box34449_0_start := by decide +kernel

private def box34449_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_start.bind (run row34449Orientation.signs 8 0x7032321021303210a165704360412130))).map Grid.toRows)
private def box34449_0_gram0_run0 : Option (Grid 11) := box34449_0_gram0_run0Rows.map Grid.ofRows
private theorem box34449_0_gram0_run0_eq : (box34449_0_start.bind (run row34449Orientation.signs 8 0x7032321021303210a165704360412130)) = box34449_0_gram0_run0 := by decide +kernel

private theorem box34449_0_gram0_run : box34449_0_start.bind (run row34449Orientation.signs 8 0x7032321021303210a165704360412130) = box34449_0_gram0_run0 :=
  box34449_0_gram0_run0_eq

private def box34449_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram0_run0 0 0 1 9 (90596547554787) false).map Grid.toRows)
private def box34449_0_gram0_left : Option (Grid 11) := box34449_0_gram0_leftRows.map Grid.ofRows
private theorem box34449_0_gram0_left_eq : splitChild? row34449Orientation.signs box34449_0_gram0_run0 0 0 1 9 (90596547554787) false = box34449_0_gram0_left := by decide +kernel

private def box34449_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram0_run0 0 0 1 9 (90596547554787) true).map Grid.toRows)
private def box34449_0_gram0_right : Option (Grid 11) := box34449_0_gram0_rightRows.map Grid.ofRows
private theorem box34449_0_gram0_right_eq : splitChild? row34449Orientation.signs box34449_0_gram0_run0 0 0 1 9 (90596547554787) true = box34449_0_gram0_right := by decide +kernel

private theorem box34449_0_gram1_run : box34449_0_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_0_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_0_gram0_left

private def box34449_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram0_left 0 0 3 9 (-90596547554788) false).map Grid.toRows)
private def box34449_0_gram1_left : Option (Grid 11) := box34449_0_gram1_leftRows.map Grid.ofRows
private theorem box34449_0_gram1_left_eq : splitChild? row34449Orientation.signs box34449_0_gram0_left 0 0 3 9 (-90596547554788) false = box34449_0_gram1_left := by decide +kernel

private def box34449_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram0_left 0 0 3 9 (-90596547554788) true).map Grid.toRows)
private def box34449_0_gram1_right : Option (Grid 11) := box34449_0_gram1_rightRows.map Grid.ofRows
private theorem box34449_0_gram1_right_eq : splitChild? row34449Orientation.signs box34449_0_gram0_left 0 0 3 9 (-90596547554788) true = box34449_0_gram1_right := by decide +kernel

private def box34449_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram1_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_0_gram2_run0 : Option (Grid 11) := box34449_0_gram2_run0Rows.map Grid.ofRows
private theorem box34449_0_gram2_run0_eq : (box34449_0_gram1_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_0_gram2_run0 := by decide +kernel

private theorem box34449_0_gram2_run : box34449_0_gram1_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_0_gram2_run0 :=
  box34449_0_gram2_run0_eq

private def box34449_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram2_run0 0 0 1 9 (38571021834007) false).map Grid.toRows)
private def box34449_0_gram2_left : Option (Grid 11) := box34449_0_gram2_leftRows.map Grid.ofRows
private theorem box34449_0_gram2_left_eq : splitChild? row34449Orientation.signs box34449_0_gram2_run0 0 0 1 9 (38571021834007) false = box34449_0_gram2_left := by decide +kernel

private def box34449_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram2_run0 0 0 1 9 (38571021834007) true).map Grid.toRows)
private def box34449_0_gram2_right : Option (Grid 11) := box34449_0_gram2_rightRows.map Grid.ofRows
private theorem box34449_0_gram2_right_eq : splitChild? row34449Orientation.signs box34449_0_gram2_run0 0 0 1 9 (38571021834007) true = box34449_0_gram2_right := by decide +kernel

private theorem box34449_0_gram3_run : box34449_0_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_0_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_0_gram2_left

private def box34449_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram2_left 0 0 3 9 (-142622073275568) false).map Grid.toRows)
private def box34449_0_gram3_left : Option (Grid 11) := box34449_0_gram3_leftRows.map Grid.ofRows
private theorem box34449_0_gram3_left_eq : splitChild? row34449Orientation.signs box34449_0_gram2_left 0 0 3 9 (-142622073275568) false = box34449_0_gram3_left := by decide +kernel

private def box34449_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram2_left 0 0 3 9 (-142622073275568) true).map Grid.toRows)
private def box34449_0_gram3_right : Option (Grid 11) := box34449_0_gram3_rightRows.map Grid.ofRows
private theorem box34449_0_gram3_right_eq : splitChild? row34449Orientation.signs box34449_0_gram2_left 0 0 3 9 (-142622073275568) true = box34449_0_gram3_right := by decide +kernel

private def box34449_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram3_left.bind (run row34449Orientation.signs 8 0x96819621816061402130962086109273807360727032879176819041327073989387879394737143704373988793))).map Grid.toRows)
private def box34449_0_gram4_run0 : Option (Grid 11) := box34449_0_gram4_run0Rows.map Grid.ofRows
private theorem box34449_0_gram4_run0_eq : (box34449_0_gram3_left.bind (run row34449Orientation.signs 8 0x96819621816061402130962086109273807360727032879176819041327073989387879394737143704373988793)) = box34449_0_gram4_run0 := by decide +kernel

private def box34449_0_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram4_run0.bind (run row34449Orientation.signs 8 0x968196218160614021309620861092738073607270328791768190413270))).map Grid.toRows)
private def box34449_0_gram4_run8 : Option (Grid 11) := box34449_0_gram4_run8Rows.map Grid.ofRows
private theorem box34449_0_gram4_run8_eq : (box34449_0_gram4_run0.bind (run row34449Orientation.signs 8 0x968196218160614021309620861092738073607270328791768190413270)) = box34449_0_gram4_run8 := by decide +kernel

private def box34449_0_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram4_run8.bind (run row34449Orientation.signs 7 0x9681962181606140213096208610))).map Grid.toRows)
private def box34449_0_gram4_run16 : Option (Grid 11) := box34449_0_gram4_run16Rows.map Grid.ofRows
private theorem box34449_0_gram4_run16_eq : (box34449_0_gram4_run8.bind (run row34449Orientation.signs 7 0x9681962181606140213096208610)) = box34449_0_gram4_run16 := by decide +kernel

private theorem box34449_0_gram4_run : box34449_0_gram3_left.bind (run row34449Orientation.signs 23 0x96819621816061402130962086109273807360727032879176819041327073989387879394737143704373988793) = box34449_0_gram4_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x96819621816061402130962086109273807360727032879176819041327073989387879394737143704373988793 box34449_0_gram4_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x968196218160614021309620861092738073607270328791768190413270 box34449_0_gram4_run8_eq (box34449_0_gram4_run16_eq))

def box34449_0_gram4 : Tree 11 := .close 23 0x96819621816061402130962086109273807360727032879176819041327073989387879394737143704373988793
private theorem box34449_0_gram4_checked : box34449_0_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_0_gram4_run (by decide +kernel)

private def box34449_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram3_right.bind (run row34449Orientation.signs 8 0x70627691968196718671764071406074706460727062768196747093907370628791768190317194879390439431))).map Grid.toRows)
private def box34449_0_gram5_run0 : Option (Grid 11) := box34449_0_gram5_run0Rows.map Grid.ofRows
private theorem box34449_0_gram5_run0_eq : (box34449_0_gram3_right.bind (run row34449Orientation.signs 8 0x70627691968196718671764071406074706460727062768196747093907370628791768190317194879390439431)) = box34449_0_gram5_run0 := by decide +kernel

private def box34449_0_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram5_run0.bind (run row34449Orientation.signs 8 0x706276919681967186717640714060747064607270627681967470939073))).map Grid.toRows)
private def box34449_0_gram5_run8 : Option (Grid 11) := box34449_0_gram5_run8Rows.map Grid.ofRows
private theorem box34449_0_gram5_run8_eq : (box34449_0_gram5_run0.bind (run row34449Orientation.signs 8 0x706276919681967186717640714060747064607270627681967470939073)) = box34449_0_gram5_run8 := by decide +kernel

private def box34449_0_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram5_run8.bind (run row34449Orientation.signs 7 0x7062769196819671867176407140))).map Grid.toRows)
private def box34449_0_gram5_run16 : Option (Grid 11) := box34449_0_gram5_run16Rows.map Grid.ofRows
private theorem box34449_0_gram5_run16_eq : (box34449_0_gram5_run8.bind (run row34449Orientation.signs 7 0x7062769196819671867176407140)) = box34449_0_gram5_run16 := by decide +kernel

private theorem box34449_0_gram5_run : box34449_0_gram3_right.bind (run row34449Orientation.signs 23 0x70627691968196718671764071406074706460727062768196747093907370628791768190317194879390439431) = box34449_0_gram5_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x70627691968196718671764071406074706460727062768196747093907370628791768190317194879390439431 box34449_0_gram5_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x706276919681967186717640714060747064607270627681967470939073 box34449_0_gram5_run8_eq (box34449_0_gram5_run16_eq))

def box34449_0_gram5 : Tree 11 := .close 23 0x70627691968196718671764071406074706460727062768196747093907370628791768190317194879390439431
private theorem box34449_0_gram5_checked : box34449_0_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box34449_0_gram5_run (by decide +kernel)

def box34449_0_gram3 : Tree 11 := .split 0 0x0 3 9 (-142622073275568) box34449_0_gram4 box34449_0_gram5
private theorem box34449_0_gram3_checked : box34449_0_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_0_gram3_run box34449_0_gram3_left_eq box34449_0_gram3_right_eq box34449_0_gram4_checked box34449_0_gram5_checked

private def box34449_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_0_gram6_run0 : Option (Grid 11) := box34449_0_gram6_run0Rows.map Grid.ofRows
private theorem box34449_0_gram6_run0_eq : (box34449_0_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_0_gram6_run0 := by decide +kernel

private theorem box34449_0_gram6_run : box34449_0_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_0_gram6_run0 :=
  box34449_0_gram6_run0_eq

private def box34449_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram6_run0 0 0 3 9 (-140368142742261) false).map Grid.toRows)
private def box34449_0_gram6_left : Option (Grid 11) := box34449_0_gram6_leftRows.map Grid.ofRows
private theorem box34449_0_gram6_left_eq : splitChild? row34449Orientation.signs box34449_0_gram6_run0 0 0 3 9 (-140368142742261) false = box34449_0_gram6_left := by decide +kernel

private def box34449_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram6_run0 0 0 3 9 (-140368142742261) true).map Grid.toRows)
private def box34449_0_gram6_right : Option (Grid 11) := box34449_0_gram6_rightRows.map Grid.ofRows
private theorem box34449_0_gram6_right_eq : splitChild? row34449Orientation.signs box34449_0_gram6_run0 0 0 3 9 (-140368142742261) true = box34449_0_gram6_right := by decide +kernel

private def box34449_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram6_left.bind (run row34449Orientation.signs 8 0x846084308610807360727062879176818793714370436081739887938093908390419431))).map Grid.toRows)
private def box34449_0_gram7_run0 : Option (Grid 11) := box34449_0_gram7_run0Rows.map Grid.ofRows
private theorem box34449_0_gram7_run0_eq : (box34449_0_gram6_left.bind (run row34449Orientation.signs 8 0x846084308610807360727062879176818793714370436081739887938093908390419431)) = box34449_0_gram7_run0 := by decide +kernel

private def box34449_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram7_run0.bind (run row34449Orientation.signs 8 0x8460843086108073607270628791768187937143))).map Grid.toRows)
private def box34449_0_gram7_run8 : Option (Grid 11) := box34449_0_gram7_run8Rows.map Grid.ofRows
private theorem box34449_0_gram7_run8_eq : (box34449_0_gram7_run0.bind (run row34449Orientation.signs 8 0x8460843086108073607270628791768187937143)) = box34449_0_gram7_run8 := by decide +kernel

private def box34449_0_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram7_run8.bind (run row34449Orientation.signs 2 0x84608430))).map Grid.toRows)
private def box34449_0_gram7_run16 : Option (Grid 11) := box34449_0_gram7_run16Rows.map Grid.ofRows
private theorem box34449_0_gram7_run16_eq : (box34449_0_gram7_run8.bind (run row34449Orientation.signs 2 0x84608430)) = box34449_0_gram7_run16 := by decide +kernel

private theorem box34449_0_gram7_run : box34449_0_gram6_left.bind (run row34449Orientation.signs 18 0x846084308610807360727062879176818793714370436081739887938093908390419431) = box34449_0_gram7_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x846084308610807360727062879176818793714370436081739887938093908390419431 box34449_0_gram7_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x8460843086108073607270628791768187937143 box34449_0_gram7_run8_eq (box34449_0_gram7_run16_eq))

def box34449_0_gram7 : Tree 11 := .close 18 0x846084308610807360727062879176818793714370436081739887938093908390419431
private theorem box34449_0_gram7_checked : box34449_0_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box34449_0_gram7_run (by decide +kernel)

private def box34449_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram6_right.bind (run row34449Orientation.signs 3 0x857376818793))).map Grid.toRows)
private def box34449_0_gram8_run0 : Option (Grid 11) := box34449_0_gram8_run0Rows.map Grid.ofRows
private theorem box34449_0_gram8_run0_eq : (box34449_0_gram6_right.bind (run row34449Orientation.signs 3 0x857376818793)) = box34449_0_gram8_run0 := by decide +kernel

private theorem box34449_0_gram8_run : box34449_0_gram6_right.bind (run row34449Orientation.signs 3 0x857376818793) = box34449_0_gram8_run0 :=
  box34449_0_gram8_run0_eq

private def box34449_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram8_run0 0 0 1 9 (64583784694397) false).map Grid.toRows)
private def box34449_0_gram8_left : Option (Grid 11) := box34449_0_gram8_leftRows.map Grid.ofRows
private theorem box34449_0_gram8_left_eq : splitChild? row34449Orientation.signs box34449_0_gram8_run0 0 0 1 9 (64583784694397) false = box34449_0_gram8_left := by decide +kernel

private def box34449_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram8_run0 0 0 1 9 (64583784694397) true).map Grid.toRows)
private def box34449_0_gram8_right : Option (Grid 11) := box34449_0_gram8_rightRows.map Grid.ofRows
private theorem box34449_0_gram8_right_eq : splitChild? row34449Orientation.signs box34449_0_gram8_run0 0 0 1 9 (64583784694397) true = box34449_0_gram8_right := by decide +kernel

private def box34449_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram8_left.bind (run row34449Orientation.signs 8 0x7062769196817640714086a5607470646072706276916591968165a896748691768196a58195a9857194967485919431))).map Grid.toRows)
private def box34449_0_gram9_run0 : Option (Grid 11) := box34449_0_gram9_run0Rows.map Grid.ofRows
private theorem box34449_0_gram9_run0_eq : (box34449_0_gram8_left.bind (run row34449Orientation.signs 8 0x7062769196817640714086a5607470646072706276916591968165a896748691768196a58195a9857194967485919431)) = box34449_0_gram9_run0 := by decide +kernel

private def box34449_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram9_run0.bind (run row34449Orientation.signs 8 0x7062769196817640714086a5607470646072706276916591968165a896748691))).map Grid.toRows)
private def box34449_0_gram9_run8 : Option (Grid 11) := box34449_0_gram9_run8Rows.map Grid.ofRows
private theorem box34449_0_gram9_run8_eq : (box34449_0_gram9_run0.bind (run row34449Orientation.signs 8 0x7062769196817640714086a5607470646072706276916591968165a896748691)) = box34449_0_gram9_run8 := by decide +kernel

private def box34449_0_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram9_run8.bind (run row34449Orientation.signs 8 0x7062769196817640714086a560747064))).map Grid.toRows)
private def box34449_0_gram9_run16 : Option (Grid 11) := box34449_0_gram9_run16Rows.map Grid.ofRows
private theorem box34449_0_gram9_run16_eq : (box34449_0_gram9_run8.bind (run row34449Orientation.signs 8 0x7062769196817640714086a560747064)) = box34449_0_gram9_run16 := by decide +kernel

private theorem box34449_0_gram9_run : box34449_0_gram8_left.bind (run row34449Orientation.signs 24 0x7062769196817640714086a5607470646072706276916591968165a896748691768196a58195a9857194967485919431) = box34449_0_gram9_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0x7062769196817640714086a5607470646072706276916591968165a896748691768196a58195a9857194967485919431 box34449_0_gram9_run0_eq (run_from_eq row34449Orientation.signs 8 8 0x7062769196817640714086a5607470646072706276916591968165a896748691 box34449_0_gram9_run8_eq (box34449_0_gram9_run16_eq))

def box34449_0_gram9 : Tree 11 := .close 24 0x7062769196817640714086a5607470646072706276916591968165a896748691768196a58195a9857194967485919431
private theorem box34449_0_gram9_checked : box34449_0_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_0_gram9_run (by decide +kernel)

private def box34449_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram8_right.bind (run row34449Orientation.signs 1 0x8195))).map Grid.toRows)
private def box34449_0_gram10_run0 : Option (Grid 11) := box34449_0_gram10_run0Rows.map Grid.ofRows
private theorem box34449_0_gram10_run0_eq : (box34449_0_gram8_right.bind (run row34449Orientation.signs 1 0x8195)) = box34449_0_gram10_run0 := by decide +kernel

private theorem box34449_0_gram10_run : box34449_0_gram8_right.bind (run row34449Orientation.signs 1 0x8195) = box34449_0_gram10_run0 :=
  box34449_0_gram10_run0_eq

private def box34449_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram10_run0 0 0 3 9 (-115482345148525) false).map Grid.toRows)
private def box34449_0_gram10_left : Option (Grid 11) := box34449_0_gram10_leftRows.map Grid.ofRows
private theorem box34449_0_gram10_left_eq : splitChild? row34449Orientation.signs box34449_0_gram10_run0 0 0 3 9 (-115482345148525) false = box34449_0_gram10_left := by decide +kernel

private def box34449_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram10_run0 0 0 3 9 (-115482345148525) true).map Grid.toRows)
private def box34449_0_gram10_right : Option (Grid 11) := box34449_0_gram10_rightRows.map Grid.ofRows
private theorem box34449_0_gram10_right_eq : splitChild? row34449Orientation.signs box34449_0_gram10_run0 0 0 3 9 (-115482345148525) true = box34449_0_gram10_right := by decide +kernel

private def box34449_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram10_left.bind (run row34449Orientation.signs 8 0x8470846086408610841060748793807360727062768160818031739887938093))).map Grid.toRows)
private def box34449_0_gram11_run0 : Option (Grid 11) := box34449_0_gram11_run0Rows.map Grid.ofRows
private theorem box34449_0_gram11_run0_eq : (box34449_0_gram10_left.bind (run row34449Orientation.signs 8 0x8470846086408610841060748793807360727062768160818031739887938093)) = box34449_0_gram11_run0 := by decide +kernel

private def box34449_0_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram11_run0.bind (run row34449Orientation.signs 8 0x84708460864086108410607487938073))).map Grid.toRows)
private def box34449_0_gram11_run8 : Option (Grid 11) := box34449_0_gram11_run8Rows.map Grid.ofRows
private theorem box34449_0_gram11_run8_eq : (box34449_0_gram11_run0.bind (run row34449Orientation.signs 8 0x84708460864086108410607487938073)) = box34449_0_gram11_run8 := by decide +kernel

private theorem box34449_0_gram11_run : box34449_0_gram10_left.bind (run row34449Orientation.signs 16 0x8470846086408610841060748793807360727062768160818031739887938093) = box34449_0_gram11_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x8470846086408610841060748793807360727062768160818031739887938093 box34449_0_gram11_run0_eq (box34449_0_gram11_run8_eq)

def box34449_0_gram11 : Tree 11 := .close 16 0x8470846086408610841060748793807360727062768160818031739887938093
private theorem box34449_0_gram11_checked : box34449_0_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box34449_0_gram11_run (by decide +kernel)

private def box34449_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram10_right.bind (run row34449Orientation.signs 8 0x7062768170816081803171948793809394319031))).map Grid.toRows)
private def box34449_0_gram12_run0 : Option (Grid 11) := box34449_0_gram12_run0Rows.map Grid.ofRows
private theorem box34449_0_gram12_run0_eq : (box34449_0_gram10_right.bind (run row34449Orientation.signs 8 0x7062768170816081803171948793809394319031)) = box34449_0_gram12_run0 := by decide +kernel

private def box34449_0_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram12_run0.bind (run row34449Orientation.signs 2 0x70627681))).map Grid.toRows)
private def box34449_0_gram12_run8 : Option (Grid 11) := box34449_0_gram12_run8Rows.map Grid.ofRows
private theorem box34449_0_gram12_run8_eq : (box34449_0_gram12_run0.bind (run row34449Orientation.signs 2 0x70627681)) = box34449_0_gram12_run8 := by decide +kernel

private theorem box34449_0_gram12_run : box34449_0_gram10_right.bind (run row34449Orientation.signs 10 0x7062768170816081803171948793809394319031) = box34449_0_gram12_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x7062768170816081803171948793809394319031 box34449_0_gram12_run0_eq (box34449_0_gram12_run8_eq)

def box34449_0_gram12 : Tree 11 := .close 10 0x7062768170816081803171948793809394319031
private theorem box34449_0_gram12_checked : box34449_0_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box34449_0_gram12_run (by decide +kernel)

def box34449_0_gram10 : Tree 11 := .split 1 0x8195 3 9 (-115482345148525) box34449_0_gram11 box34449_0_gram12
private theorem box34449_0_gram10_checked : box34449_0_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box34449_0_gram10_run box34449_0_gram10_left_eq box34449_0_gram10_right_eq box34449_0_gram11_checked box34449_0_gram12_checked

def box34449_0_gram8 : Tree 11 := .split 3 0x857376818793 1 9 (64583784694397) box34449_0_gram9 box34449_0_gram10
private theorem box34449_0_gram8_checked : box34449_0_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box34449_0_gram8_run box34449_0_gram8_left_eq box34449_0_gram8_right_eq box34449_0_gram9_checked box34449_0_gram10_checked

def box34449_0_gram6 : Tree 11 := .split 1 0x9341 3 9 (-140368142742261) box34449_0_gram7 box34449_0_gram8
private theorem box34449_0_gram6_checked : box34449_0_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_0_gram6_run box34449_0_gram6_left_eq box34449_0_gram6_right_eq box34449_0_gram7_checked box34449_0_gram8_checked

def box34449_0_gram2 : Tree 11 := .split 1 0x9083 1 9 (38571021834007) box34449_0_gram3 box34449_0_gram6
private theorem box34449_0_gram2_checked : box34449_0_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_0_gram2_run box34449_0_gram2_left_eq box34449_0_gram2_right_eq box34449_0_gram3_checked box34449_0_gram6_checked

private def box34449_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram1_right.bind (run row34449Orientation.signs 5 0x21303270703171957593))).map Grid.toRows)
private def box34449_0_gram13_run0 : Option (Grid 11) := box34449_0_gram13_run0Rows.map Grid.ofRows
private theorem box34449_0_gram13_run0_eq : (box34449_0_gram1_right.bind (run row34449Orientation.signs 5 0x21303270703171957593)) = box34449_0_gram13_run0 := by decide +kernel

private theorem box34449_0_gram13_run : box34449_0_gram1_right.bind (run row34449Orientation.signs 5 0x21303270703171957593) = box34449_0_gram13_run0 :=
  box34449_0_gram13_run0_eq

private def box34449_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram13_run0 0 0 3 9 (-38571021834008) false).map Grid.toRows)
private def box34449_0_gram13_left : Option (Grid 11) := box34449_0_gram13_leftRows.map Grid.ofRows
private theorem box34449_0_gram13_left_eq : splitChild? row34449Orientation.signs box34449_0_gram13_run0 0 0 3 9 (-38571021834008) false = box34449_0_gram13_left := by decide +kernel

private def box34449_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram13_run0 0 0 3 9 (-38571021834008) true).map Grid.toRows)
private def box34449_0_gram13_right : Option (Grid 11) := box34449_0_gram13_rightRows.map Grid.ofRows
private theorem box34449_0_gram13_right_eq : splitChild? row34449Orientation.signs box34449_0_gram13_run0 0 0 3 9 (-38571021834008) true = box34449_0_gram13_right := by decide +kernel

private def box34449_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram13_left.bind (run row34449Orientation.signs 7 0x7620607470646072706276818793))).map Grid.toRows)
private def box34449_0_gram14_run0 : Option (Grid 11) := box34449_0_gram14_run0Rows.map Grid.ofRows
private theorem box34449_0_gram14_run0_eq : (box34449_0_gram13_left.bind (run row34449Orientation.signs 7 0x7620607470646072706276818793)) = box34449_0_gram14_run0 := by decide +kernel

private theorem box34449_0_gram14_run : box34449_0_gram13_left.bind (run row34449Orientation.signs 7 0x7620607470646072706276818793) = box34449_0_gram14_run0 :=
  box34449_0_gram14_run0_eq

def box34449_0_gram14 : Tree 11 := .close 7 0x7620607470646072706276818793
private theorem box34449_0_gram14_checked : box34449_0_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box34449_0_gram14_run (by decide +kernel)

private def box34449_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram13_right.bind (run row34449Orientation.signs 5 0x32103297219392739231))).map Grid.toRows)
private def box34449_0_gram15_run0 : Option (Grid 11) := box34449_0_gram15_run0Rows.map Grid.ofRows
private theorem box34449_0_gram15_run0_eq : (box34449_0_gram13_right.bind (run row34449Orientation.signs 5 0x32103297219392739231)) = box34449_0_gram15_run0 := by decide +kernel

private theorem box34449_0_gram15_run : box34449_0_gram13_right.bind (run row34449Orientation.signs 5 0x32103297219392739231) = box34449_0_gram15_run0 :=
  box34449_0_gram15_run0_eq

def box34449_0_gram15 : Tree 11 := .close 5 0x32103297219392739231
private theorem box34449_0_gram15_checked : box34449_0_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box34449_0_gram15_run (by decide +kernel)

def box34449_0_gram13 : Tree 11 := .split 5 0x21303270703171957593 3 9 (-38571021834008) box34449_0_gram14 box34449_0_gram15
private theorem box34449_0_gram13_checked : box34449_0_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_0_gram13_run box34449_0_gram13_left_eq box34449_0_gram13_right_eq box34449_0_gram14_checked box34449_0_gram15_checked

def box34449_0_gram1 : Tree 11 := .split 0 0x0 3 9 (-90596547554788) box34449_0_gram2 box34449_0_gram13
private theorem box34449_0_gram1_checked : box34449_0_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_0_gram1_run box34449_0_gram1_left_eq box34449_0_gram1_right_eq box34449_0_gram2_checked box34449_0_gram13_checked

private theorem box34449_0_gram16_run : box34449_0_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_0_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_0_gram0_right

private def box34449_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram0_right 0 0 3 9 (-81151731568646) false).map Grid.toRows)
private def box34449_0_gram16_left : Option (Grid 11) := box34449_0_gram16_leftRows.map Grid.ofRows
private theorem box34449_0_gram16_left_eq : splitChild? row34449Orientation.signs box34449_0_gram0_right 0 0 3 9 (-81151731568646) false = box34449_0_gram16_left := by decide +kernel

private def box34449_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram0_right 0 0 3 9 (-81151731568646) true).map Grid.toRows)
private def box34449_0_gram16_right : Option (Grid 11) := box34449_0_gram16_rightRows.map Grid.ofRows
private theorem box34449_0_gram16_right_eq : splitChild? row34449Orientation.signs box34449_0_gram0_right 0 0 3 9 (-81151731568646) true = box34449_0_gram16_right := by decide +kernel

private theorem box34449_0_gram17_run : box34449_0_gram16_left.bind (run row34449Orientation.signs 0 0x0) = box34449_0_gram16_left :=
  run_from_zero row34449Orientation.signs 0 box34449_0_gram16_left

private def box34449_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram16_left 0 0 1 9 (136692456269289) false).map Grid.toRows)
private def box34449_0_gram17_left : Option (Grid 11) := box34449_0_gram17_leftRows.map Grid.ofRows
private theorem box34449_0_gram17_left_eq : splitChild? row34449Orientation.signs box34449_0_gram16_left 0 0 1 9 (136692456269289) false = box34449_0_gram17_left := by decide +kernel

private def box34449_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram16_left 0 0 1 9 (136692456269289) true).map Grid.toRows)
private def box34449_0_gram17_right : Option (Grid 11) := box34449_0_gram17_rightRows.map Grid.ofRows
private theorem box34449_0_gram17_right_eq : splitChild? row34449Orientation.signs box34449_0_gram16_left 0 0 1 9 (136692456269289) true = box34449_0_gram17_right := by decide +kernel

private def box34449_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram17_left.bind (run row34449Orientation.signs 3 0x549193419431))).map Grid.toRows)
private def box34449_0_gram18_run0 : Option (Grid 11) := box34449_0_gram18_run0Rows.map Grid.ofRows
private theorem box34449_0_gram18_run0_eq : (box34449_0_gram17_left.bind (run row34449Orientation.signs 3 0x549193419431)) = box34449_0_gram18_run0 := by decide +kernel

private theorem box34449_0_gram18_run : box34449_0_gram17_left.bind (run row34449Orientation.signs 3 0x549193419431) = box34449_0_gram18_run0 :=
  box34449_0_gram18_run0_eq

private def box34449_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram18_run0 0 0 3 9 (-120181604418383) false).map Grid.toRows)
private def box34449_0_gram18_left : Option (Grid 11) := box34449_0_gram18_leftRows.map Grid.ofRows
private theorem box34449_0_gram18_left_eq : splitChild? row34449Orientation.signs box34449_0_gram18_run0 0 0 3 9 (-120181604418383) false = box34449_0_gram18_left := by decide +kernel

private def box34449_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram18_run0 0 0 3 9 (-120181604418383) true).map Grid.toRows)
private def box34449_0_gram18_right : Option (Grid 11) := box34449_0_gram18_rightRows.map Grid.ofRows
private theorem box34449_0_gram18_right_eq : splitChild? row34449Orientation.signs box34449_0_gram18_run0 0 0 3 9 (-120181604418383) true = box34449_0_gram18_right := by decide +kernel

private def box34449_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram18_left.bind (run row34449Orientation.signs 8 0x7620607470646072706276818790819570437062768160819041943085107398509487938093908390419431))).map Grid.toRows)
private def box34449_0_gram19_run0 : Option (Grid 11) := box34449_0_gram19_run0Rows.map Grid.ofRows
private theorem box34449_0_gram19_run0_eq : (box34449_0_gram18_left.bind (run row34449Orientation.signs 8 0x7620607470646072706276818790819570437062768160819041943085107398509487938093908390419431)) = box34449_0_gram19_run0 := by decide +kernel

private def box34449_0_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram19_run0.bind (run row34449Orientation.signs 8 0x76206074706460727062768187908195704370627681608190419430))).map Grid.toRows)
private def box34449_0_gram19_run8 : Option (Grid 11) := box34449_0_gram19_run8Rows.map Grid.ofRows
private theorem box34449_0_gram19_run8_eq : (box34449_0_gram19_run0.bind (run row34449Orientation.signs 8 0x76206074706460727062768187908195704370627681608190419430)) = box34449_0_gram19_run8 := by decide +kernel

private def box34449_0_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram19_run8.bind (run row34449Orientation.signs 6 0x762060747064607270627681))).map Grid.toRows)
private def box34449_0_gram19_run16 : Option (Grid 11) := box34449_0_gram19_run16Rows.map Grid.ofRows
private theorem box34449_0_gram19_run16_eq : (box34449_0_gram19_run8.bind (run row34449Orientation.signs 6 0x762060747064607270627681)) = box34449_0_gram19_run16 := by decide +kernel

private theorem box34449_0_gram19_run : box34449_0_gram18_left.bind (run row34449Orientation.signs 22 0x7620607470646072706276818790819570437062768160819041943085107398509487938093908390419431) = box34449_0_gram19_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x7620607470646072706276818790819570437062768160819041943085107398509487938093908390419431 box34449_0_gram19_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x76206074706460727062768187908195704370627681608190419430 box34449_0_gram19_run8_eq (box34449_0_gram19_run16_eq))

def box34449_0_gram19 : Tree 11 := .close 22 0x7620607470646072706276818790819570437062768160819041943085107398509487938093908390419431
private theorem box34449_0_gram19_checked : box34449_0_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_0_gram19_run (by decide +kernel)

private def box34449_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram18_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a56574809390515041543153988573768187937593))).map Grid.toRows)
private def box34449_0_gram20_run0 : Option (Grid 11) := box34449_0_gram20_run0Rows.map Grid.ofRows
private theorem box34449_0_gram20_run0_eq : (box34449_0_gram18_right.bind (run row34449Orientation.signs 8 0x7064607270627681608186a56574809390515041543153988573768187937593)) = box34449_0_gram20_run0 := by decide +kernel

private def box34449_0_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram20_run0.bind (run row34449Orientation.signs 8 0x7064607270627681608186a565748093))).map Grid.toRows)
private def box34449_0_gram20_run8 : Option (Grid 11) := box34449_0_gram20_run8Rows.map Grid.ofRows
private theorem box34449_0_gram20_run8_eq : (box34449_0_gram20_run0.bind (run row34449Orientation.signs 8 0x7064607270627681608186a565748093)) = box34449_0_gram20_run8 := by decide +kernel

private theorem box34449_0_gram20_run : box34449_0_gram18_right.bind (run row34449Orientation.signs 16 0x7064607270627681608186a56574809390515041543153988573768187937593) = box34449_0_gram20_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x7064607270627681608186a56574809390515041543153988573768187937593 box34449_0_gram20_run0_eq (box34449_0_gram20_run8_eq)

def box34449_0_gram20 : Tree 11 := .close 16 0x7064607270627681608186a56574809390515041543153988573768187937593
private theorem box34449_0_gram20_checked : box34449_0_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box34449_0_gram20_run (by decide +kernel)

def box34449_0_gram18 : Tree 11 := .split 3 0x549193419431 3 9 (-120181604418383) box34449_0_gram19 box34449_0_gram20
private theorem box34449_0_gram18_checked : box34449_0_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box34449_0_gram18_run box34449_0_gram18_left_eq box34449_0_gram18_right_eq box34449_0_gram19_checked box34449_0_gram20_checked

private def box34449_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram17_right.bind (run row34449Orientation.signs 8 0x706276816081714070948793809390439451935190419431))).map Grid.toRows)
private def box34449_0_gram21_run0 : Option (Grid 11) := box34449_0_gram21_run0Rows.map Grid.ofRows
private theorem box34449_0_gram21_run0_eq : (box34449_0_gram17_right.bind (run row34449Orientation.signs 8 0x706276816081714070948793809390439451935190419431)) = box34449_0_gram21_run0 := by decide +kernel

private def box34449_0_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram21_run0.bind (run row34449Orientation.signs 4 0x7062768160817140))).map Grid.toRows)
private def box34449_0_gram21_run8 : Option (Grid 11) := box34449_0_gram21_run8Rows.map Grid.ofRows
private theorem box34449_0_gram21_run8_eq : (box34449_0_gram21_run0.bind (run row34449Orientation.signs 4 0x7062768160817140)) = box34449_0_gram21_run8 := by decide +kernel

private theorem box34449_0_gram21_run : box34449_0_gram17_right.bind (run row34449Orientation.signs 12 0x706276816081714070948793809390439451935190419431) = box34449_0_gram21_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x706276816081714070948793809390439451935190419431 box34449_0_gram21_run0_eq (box34449_0_gram21_run8_eq)

def box34449_0_gram21 : Tree 11 := .close 12 0x706276816081714070948793809390439451935190419431
private theorem box34449_0_gram21_checked : box34449_0_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box34449_0_gram21_run (by decide +kernel)

def box34449_0_gram17 : Tree 11 := .split 0 0x0 1 9 (136692456269289) box34449_0_gram18 box34449_0_gram21
private theorem box34449_0_gram17_checked : box34449_0_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box34449_0_gram17_run box34449_0_gram17_left_eq box34449_0_gram17_right_eq box34449_0_gram18_checked box34449_0_gram21_checked

private def box34449_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram16_right.bind (run row34449Orientation.signs 2 0x50737593))).map Grid.toRows)
private def box34449_0_gram22_run0 : Option (Grid 11) := box34449_0_gram22_run0Rows.map Grid.ofRows
private theorem box34449_0_gram22_run0_eq : (box34449_0_gram16_right.bind (run row34449Orientation.signs 2 0x50737593)) = box34449_0_gram22_run0 := by decide +kernel

private theorem box34449_0_gram22_run : box34449_0_gram16_right.bind (run row34449Orientation.signs 2 0x50737593) = box34449_0_gram22_run0 :=
  box34449_0_gram22_run0_eq

private def box34449_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram22_run0 0 0 1 9 (142622073275567) false).map Grid.toRows)
private def box34449_0_gram22_left : Option (Grid 11) := box34449_0_gram22_leftRows.map Grid.ofRows
private theorem box34449_0_gram22_left_eq : splitChild? row34449Orientation.signs box34449_0_gram22_run0 0 0 1 9 (142622073275567) false = box34449_0_gram22_left := by decide +kernel

private def box34449_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram22_run0 0 0 1 9 (142622073275567) true).map Grid.toRows)
private def box34449_0_gram22_right : Option (Grid 11) := box34449_0_gram22_rightRows.map Grid.ofRows
private theorem box34449_0_gram22_right_eq : splitChild? row34449Orientation.signs box34449_0_gram22_run0 0 0 1 9 (142622073275567) true = box34449_0_gram22_right := by decide +kernel

private def box34449_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram22_left.bind (run row34449Orientation.signs 2 0x71959051))).map Grid.toRows)
private def box34449_0_gram23_run0 : Option (Grid 11) := box34449_0_gram23_run0Rows.map Grid.ofRows
private theorem box34449_0_gram23_run0_eq : (box34449_0_gram22_left.bind (run row34449Orientation.signs 2 0x71959051)) = box34449_0_gram23_run0 := by decide +kernel

private theorem box34449_0_gram23_run : box34449_0_gram22_left.bind (run row34449Orientation.signs 2 0x71959051) = box34449_0_gram23_run0 :=
  box34449_0_gram23_run0_eq

private def box34449_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram23_run0 0 0 3 9 (-33848613840937) false).map Grid.toRows)
private def box34449_0_gram23_left : Option (Grid 11) := box34449_0_gram23_leftRows.map Grid.ofRows
private theorem box34449_0_gram23_left_eq : splitChild? row34449Orientation.signs box34449_0_gram23_run0 0 0 3 9 (-33848613840937) false = box34449_0_gram23_left := by decide +kernel

private def box34449_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram23_run0 0 0 3 9 (-33848613840937) true).map Grid.toRows)
private def box34449_0_gram23_right : Option (Grid 11) := box34449_0_gram23_rightRows.map Grid.ofRows
private theorem box34449_0_gram23_right_eq : splitChild? row34449Orientation.signs box34449_0_gram23_run0 0 0 3 9 (-33848613840937) true = box34449_0_gram23_right := by decide +kernel

private def box34449_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram23_left.bind (run row34449Orientation.signs 2 0x85738793))).map Grid.toRows)
private def box34449_0_gram24_run0 : Option (Grid 11) := box34449_0_gram24_run0Rows.map Grid.ofRows
private theorem box34449_0_gram24_run0_eq : (box34449_0_gram23_left.bind (run row34449Orientation.signs 2 0x85738793)) = box34449_0_gram24_run0 := by decide +kernel

private theorem box34449_0_gram24_run : box34449_0_gram23_left.bind (run row34449Orientation.signs 2 0x85738793) = box34449_0_gram24_run0 :=
  box34449_0_gram24_run0_eq

private def box34449_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram24_run0 0 0 1 9 (116609310415177) false).map Grid.toRows)
private def box34449_0_gram24_left : Option (Grid 11) := box34449_0_gram24_leftRows.map Grid.ofRows
private theorem box34449_0_gram24_left_eq : splitChild? row34449Orientation.signs box34449_0_gram24_run0 0 0 1 9 (116609310415177) false = box34449_0_gram24_left := by decide +kernel

private def box34449_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram24_run0 0 0 1 9 (116609310415177) true).map Grid.toRows)
private def box34449_0_gram24_right : Option (Grid 11) := box34449_0_gram24_rightRows.map Grid.ofRows
private theorem box34449_0_gram24_right_eq : splitChild? row34449Orientation.signs box34449_0_gram24_run0 0 0 1 9 (116609310415177) true = box34449_0_gram24_right := by decide +kernel

private def box34449_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram24_left.bind (run row34449Orientation.signs 7 0x9074907370627681719594319031))).map Grid.toRows)
private def box34449_0_gram25_run0 : Option (Grid 11) := box34449_0_gram25_run0Rows.map Grid.ofRows
private theorem box34449_0_gram25_run0_eq : (box34449_0_gram24_left.bind (run row34449Orientation.signs 7 0x9074907370627681719594319031)) = box34449_0_gram25_run0 := by decide +kernel

private theorem box34449_0_gram25_run : box34449_0_gram24_left.bind (run row34449Orientation.signs 7 0x9074907370627681719594319031) = box34449_0_gram25_run0 :=
  box34449_0_gram25_run0_eq

def box34449_0_gram25 : Tree 11 := .close 7 0x9074907370627681719594319031
private theorem box34449_0_gram25_checked : box34449_0_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box34449_0_gram25_run (by decide +kernel)

private def box34449_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram24_right.bind (run row34449Orientation.signs 8 0x876286a17681826186212130861082a6a1958273607286a1a9817681a2613270a1958195705480935491a98194319031))).map Grid.toRows)
private def box34449_0_gram26_run0 : Option (Grid 11) := box34449_0_gram26_run0Rows.map Grid.ofRows
private theorem box34449_0_gram26_run0_eq : (box34449_0_gram24_right.bind (run row34449Orientation.signs 8 0x876286a17681826186212130861082a6a1958273607286a1a9817681a2613270a1958195705480935491a98194319031)) = box34449_0_gram26_run0 := by decide +kernel

private def box34449_0_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram26_run0.bind (run row34449Orientation.signs 8 0x876286a17681826186212130861082a6a1958273607286a1a9817681a2613270))).map Grid.toRows)
private def box34449_0_gram26_run8 : Option (Grid 11) := box34449_0_gram26_run8Rows.map Grid.ofRows
private theorem box34449_0_gram26_run8_eq : (box34449_0_gram26_run0.bind (run row34449Orientation.signs 8 0x876286a17681826186212130861082a6a1958273607286a1a9817681a2613270)) = box34449_0_gram26_run8 := by decide +kernel

private def box34449_0_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram26_run8.bind (run row34449Orientation.signs 8 0x876286a17681826186212130861082a6))).map Grid.toRows)
private def box34449_0_gram26_run16 : Option (Grid 11) := box34449_0_gram26_run16Rows.map Grid.ofRows
private theorem box34449_0_gram26_run16_eq : (box34449_0_gram26_run8.bind (run row34449Orientation.signs 8 0x876286a17681826186212130861082a6)) = box34449_0_gram26_run16 := by decide +kernel

private theorem box34449_0_gram26_run : box34449_0_gram24_right.bind (run row34449Orientation.signs 24 0x876286a17681826186212130861082a6a1958273607286a1a9817681a2613270a1958195705480935491a98194319031) = box34449_0_gram26_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0x876286a17681826186212130861082a6a1958273607286a1a9817681a2613270a1958195705480935491a98194319031 box34449_0_gram26_run0_eq (run_from_eq row34449Orientation.signs 8 8 0x876286a17681826186212130861082a6a1958273607286a1a9817681a2613270 box34449_0_gram26_run8_eq (box34449_0_gram26_run16_eq))

def box34449_0_gram26 : Tree 11 := .close 24 0x876286a17681826186212130861082a6a1958273607286a1a9817681a2613270a1958195705480935491a98194319031
private theorem box34449_0_gram26_checked : box34449_0_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box34449_0_gram26_run (by decide +kernel)

def box34449_0_gram24 : Tree 11 := .split 2 0x85738793 1 9 (116609310415177) box34449_0_gram25 box34449_0_gram26
private theorem box34449_0_gram24_checked : box34449_0_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box34449_0_gram24_run box34449_0_gram24_left_eq box34449_0_gram24_right_eq box34449_0_gram25_checked box34449_0_gram26_checked

private def box34449_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram23_right.bind (run row34449Orientation.signs 8 0x90319130931090747093907394319031))).map Grid.toRows)
private def box34449_0_gram27_run0 : Option (Grid 11) := box34449_0_gram27_run0Rows.map Grid.ofRows
private theorem box34449_0_gram27_run0_eq : (box34449_0_gram23_right.bind (run row34449Orientation.signs 8 0x90319130931090747093907394319031)) = box34449_0_gram27_run0 := by decide +kernel

private theorem box34449_0_gram27_run : box34449_0_gram23_right.bind (run row34449Orientation.signs 8 0x90319130931090747093907394319031) = box34449_0_gram27_run0 :=
  box34449_0_gram27_run0_eq

def box34449_0_gram27 : Tree 11 := .close 8 0x90319130931090747093907394319031
private theorem box34449_0_gram27_checked : box34449_0_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box34449_0_gram27_run (by decide +kernel)

def box34449_0_gram23 : Tree 11 := .split 2 0x71959051 3 9 (-33848613840937) box34449_0_gram24 box34449_0_gram27
private theorem box34449_0_gram23_checked : box34449_0_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box34449_0_gram23_run box34449_0_gram23_left_eq box34449_0_gram23_right_eq box34449_0_gram24_checked box34449_0_gram27_checked

private def box34449_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram22_right.bind (run row34449Orientation.signs 8 0x826186a1213082a6a195927386a1a981a2613270a19570545491a9819451))).map Grid.toRows)
private def box34449_0_gram28_run0 : Option (Grid 11) := box34449_0_gram28_run0Rows.map Grid.ofRows
private theorem box34449_0_gram28_run0_eq : (box34449_0_gram22_right.bind (run row34449Orientation.signs 8 0x826186a1213082a6a195927386a1a981a2613270a19570545491a9819451)) = box34449_0_gram28_run0 := by decide +kernel

private def box34449_0_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram28_run0.bind (run row34449Orientation.signs 7 0x826186a1213082a6a195927386a1))).map Grid.toRows)
private def box34449_0_gram28_run8 : Option (Grid 11) := box34449_0_gram28_run8Rows.map Grid.ofRows
private theorem box34449_0_gram28_run8_eq : (box34449_0_gram28_run0.bind (run row34449Orientation.signs 7 0x826186a1213082a6a195927386a1)) = box34449_0_gram28_run8 := by decide +kernel

private theorem box34449_0_gram28_run : box34449_0_gram22_right.bind (run row34449Orientation.signs 15 0x826186a1213082a6a195927386a1a981a2613270a19570545491a9819451) = box34449_0_gram28_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x826186a1213082a6a195927386a1a981a2613270a19570545491a9819451 box34449_0_gram28_run0_eq (box34449_0_gram28_run8_eq)

private def box34449_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram28_run8 0 0 3 9 (-33848613840937) false).map Grid.toRows)
private def box34449_0_gram28_left : Option (Grid 11) := box34449_0_gram28_leftRows.map Grid.ofRows
private theorem box34449_0_gram28_left_eq : splitChild? row34449Orientation.signs box34449_0_gram28_run8 0 0 3 9 (-33848613840937) false = box34449_0_gram28_left := by decide +kernel

private def box34449_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_0_gram28_run8 0 0 3 9 (-33848613840937) true).map Grid.toRows)
private def box34449_0_gram28_right : Option (Grid 11) := box34449_0_gram28_rightRows.map Grid.ofRows
private theorem box34449_0_gram28_right_eq : splitChild? row34449Orientation.signs box34449_0_gram28_run8 0 0 3 9 (-33848613840937) true = box34449_0_gram28_right := by decide +kernel

private def box34449_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram28_left.bind (run row34449Orientation.signs 8 0x73203298829792877054879354919431))).map Grid.toRows)
private def box34449_0_gram29_run0 : Option (Grid 11) := box34449_0_gram29_run0Rows.map Grid.ofRows
private theorem box34449_0_gram29_run0_eq : (box34449_0_gram28_left.bind (run row34449Orientation.signs 8 0x73203298829792877054879354919431)) = box34449_0_gram29_run0 := by decide +kernel

private theorem box34449_0_gram29_run : box34449_0_gram28_left.bind (run row34449Orientation.signs 8 0x73203298829792877054879354919431) = box34449_0_gram29_run0 :=
  box34449_0_gram29_run0_eq

def box34449_0_gram29 : Tree 11 := .close 8 0x73203298829792877054879354919431
private theorem box34449_0_gram29_checked : box34449_0_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box34449_0_gram29_run (by decide +kernel)

private def box34449_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_0_gram28_right.bind (run row34449Orientation.signs 8 0x70646072706276817154705487937593))).map Grid.toRows)
private def box34449_0_gram30_run0 : Option (Grid 11) := box34449_0_gram30_run0Rows.map Grid.ofRows
private theorem box34449_0_gram30_run0_eq : (box34449_0_gram28_right.bind (run row34449Orientation.signs 8 0x70646072706276817154705487937593)) = box34449_0_gram30_run0 := by decide +kernel

private theorem box34449_0_gram30_run : box34449_0_gram28_right.bind (run row34449Orientation.signs 8 0x70646072706276817154705487937593) = box34449_0_gram30_run0 :=
  box34449_0_gram30_run0_eq

def box34449_0_gram30 : Tree 11 := .close 8 0x70646072706276817154705487937593
private theorem box34449_0_gram30_checked : box34449_0_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box34449_0_gram30_run (by decide +kernel)

def box34449_0_gram28 : Tree 11 := .split 15 0x826186a1213082a6a195927386a1a981a2613270a19570545491a9819451 3 9 (-33848613840937) box34449_0_gram29 box34449_0_gram30
private theorem box34449_0_gram28_checked : box34449_0_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box34449_0_gram28_run box34449_0_gram28_left_eq box34449_0_gram28_right_eq box34449_0_gram29_checked box34449_0_gram30_checked

def box34449_0_gram22 : Tree 11 := .split 2 0x50737593 1 9 (142622073275567) box34449_0_gram23 box34449_0_gram28
private theorem box34449_0_gram22_checked : box34449_0_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box34449_0_gram22_run box34449_0_gram22_left_eq box34449_0_gram22_right_eq box34449_0_gram23_checked box34449_0_gram28_checked

def box34449_0_gram16 : Tree 11 := .split 0 0x0 3 9 (-81151731568646) box34449_0_gram17 box34449_0_gram22
private theorem box34449_0_gram16_checked : box34449_0_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_0_gram16_run box34449_0_gram16_left_eq box34449_0_gram16_right_eq box34449_0_gram17_checked box34449_0_gram22_checked

def box34449_0_gram0 : Tree 11 := .split 8 0x7032321021303210a165704360412130 1 9 (90596547554787) box34449_0_gram1 box34449_0_gram16
private theorem box34449_0_gram0_checked : box34449_0_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_0_start = true :=
  Tree.checkToFrom_split_eq box34449_0_gram0_run box34449_0_gram0_left_eq box34449_0_gram0_right_eq box34449_0_gram1_checked box34449_0_gram16_checked

def box34449_0 : CoherenceTree 11 := .box box34449_0_gram0

theorem box34449_0_checked : box34449_0.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box34449_0_gram0)
    box34449_0_start_eq box34449_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
