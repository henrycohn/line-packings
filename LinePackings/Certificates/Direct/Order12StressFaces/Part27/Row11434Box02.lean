module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11434_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11434_2_start : Option (Grid 12) := box11434_2_startRows.map Grid.ofRows
private theorem box11434_2_start_eq : (some (angleStart row11434Pattern row11434Cuts (204526754952379, 204896190859312))) = box11434_2_start := by decide +kernel

private def box11434_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_start.bind (run row11434Orientation.signs 3 0x213086ba3270))).map Grid.toRows)
private def box11434_2_gram0_run0 : Option (Grid 12) := box11434_2_gram0_run0Rows.map Grid.ofRows
private theorem box11434_2_gram0_run0_eq : (box11434_2_start.bind (run row11434Orientation.signs 3 0x213086ba3270)) = box11434_2_gram0_run0 := by decide +kernel

private theorem box11434_2_gram0_run : box11434_2_start.bind (run row11434Orientation.signs 3 0x213086ba3270) = box11434_2_gram0_run0 :=
  box11434_2_gram0_run0_eq

private def box11434_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram0_run0 0 0 5 6 (110324860391599) false).map Grid.toRows)
private def box11434_2_gram0_left : Option (Grid 12) := box11434_2_gram0_leftRows.map Grid.ofRows
private theorem box11434_2_gram0_left_eq : splitChild? row11434Orientation.signs box11434_2_gram0_run0 0 0 5 6 (110324860391599) false = box11434_2_gram0_left := by decide +kernel

private def box11434_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram0_run0 0 0 5 6 (110324860391599) true).map Grid.toRows)
private def box11434_2_gram0_right : Option (Grid 12) := box11434_2_gram0_rightRows.map Grid.ofRows
private theorem box11434_2_gram0_right_eq : splitChild? row11434Orientation.signs box11434_2_gram0_run0 0 0 5 6 (110324860391599) true = box11434_2_gram0_right := by decide +kernel

private def box11434_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265))).map Grid.toRows)
private def box11434_2_gram1_run0 : Option (Grid 12) := box11434_2_gram1_run0Rows.map Grid.ofRows
private theorem box11434_2_gram1_run0_eq : (box11434_2_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265)) = box11434_2_gram1_run0 := by decide +kernel

private theorem box11434_2_gram1_run : box11434_2_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265) = box11434_2_gram1_run0 :=
  box11434_2_gram1_run0_eq

private def box11434_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram1_run0 0 0 5 9 (103629267156896) false).map Grid.toRows)
private def box11434_2_gram1_left : Option (Grid 12) := box11434_2_gram1_leftRows.map Grid.ofRows
private theorem box11434_2_gram1_left_eq : splitChild? row11434Orientation.signs box11434_2_gram1_run0 0 0 5 9 (103629267156896) false = box11434_2_gram1_left := by decide +kernel

private def box11434_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram1_run0 0 0 5 9 (103629267156896) true).map Grid.toRows)
private def box11434_2_gram1_right : Option (Grid 12) := box11434_2_gram1_rightRows.map Grid.ofRows
private theorem box11434_2_gram1_right_eq : splitChild? row11434Orientation.signs box11434_2_gram1_run0 0 0 5 9 (103629267156896) true = box11434_2_gram1_right := by decide +kernel

private def box11434_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram1_left.bind (run row11434Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11434_2_gram2_run0 : Option (Grid 12) := box11434_2_gram2_run0Rows.map Grid.ofRows
private theorem box11434_2_gram2_run0_eq : (box11434_2_gram1_left.bind (run row11434Orientation.signs 1 0x4031)) = box11434_2_gram2_run0 := by decide +kernel

private theorem box11434_2_gram2_run : box11434_2_gram1_left.bind (run row11434Orientation.signs 1 0x4031) = box11434_2_gram2_run0 :=
  box11434_2_gram2_run0_eq

private def box11434_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram2_run0 0 0 5 6 (63039195157742) false).map Grid.toRows)
private def box11434_2_gram2_left : Option (Grid 12) := box11434_2_gram2_leftRows.map Grid.ofRows
private theorem box11434_2_gram2_left_eq : splitChild? row11434Orientation.signs box11434_2_gram2_run0 0 0 5 6 (63039195157742) false = box11434_2_gram2_left := by decide +kernel

private def box11434_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram2_run0 0 0 5 6 (63039195157742) true).map Grid.toRows)
private def box11434_2_gram2_right : Option (Grid 12) := box11434_2_gram2_rightRows.map Grid.ofRows
private theorem box11434_2_gram2_right_eq : splitChild? row11434Orientation.signs box11434_2_gram2_run0 0 0 5 6 (63039195157742) true = box11434_2_gram2_right := by decide +kernel

private def box11434_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram2_left.bind (run row11434Orientation.signs 32 0x82312130321082ba218381723241b2802130432082bab0a8b276426576a265a2b072a062605250423241403121304320a265426565a232414031432042a6a26540314320))).map Grid.toRows)
private def box11434_2_gram3_run0 : Option (Grid 12) := box11434_2_gram3_run0Rows.map Grid.ofRows
private theorem box11434_2_gram3_run0_eq : (box11434_2_gram2_left.bind (run row11434Orientation.signs 32 0x82312130321082ba218381723241b2802130432082bab0a8b276426576a265a2b072a062605250423241403121304320a265426565a232414031432042a6a26540314320)) = box11434_2_gram3_run0 := by decide +kernel

private def box11434_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram3_run0.bind (run row11434Orientation.signs 2 0x82312130))).map Grid.toRows)
private def box11434_2_gram3_run32 : Option (Grid 12) := box11434_2_gram3_run32Rows.map Grid.ofRows
private theorem box11434_2_gram3_run32_eq : (box11434_2_gram3_run0.bind (run row11434Orientation.signs 2 0x82312130)) = box11434_2_gram3_run32 := by decide +kernel

private theorem box11434_2_gram3_run : box11434_2_gram2_left.bind (run row11434Orientation.signs 34 0x82312130321082ba218381723241b2802130432082bab0a8b276426576a265a2b072a062605250423241403121304320a265426565a232414031432042a6a26540314320) = box11434_2_gram3_run32 :=
  run_from_eq row11434Orientation.signs 32 2 0x82312130321082ba218381723241b2802130432082bab0a8b276426576a265a2b072a062605250423241403121304320a265426565a232414031432042a6a26540314320 box11434_2_gram3_run0_eq (box11434_2_gram3_run32_eq)

def box11434_2_gram3 : Tree 12 := .close 34 0x82312130321082ba218381723241b2802130432082bab0a8b276426576a265a2b072a062605250423241403121304320a265426565a232414031432042a6a26540314320
private theorem box11434_2_gram3_checked : box11434_2_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_2_gram3_run (by decide +kernel)

private def box11434_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654))).map Grid.toRows)
private def box11434_2_gram4_run0 : Option (Grid 12) := box11434_2_gram4_run0Rows.map Grid.ofRows
private theorem box11434_2_gram4_run0_eq : (box11434_2_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654)) = box11434_2_gram4_run0 := by decide +kernel

private theorem box11434_2_gram4_run : box11434_2_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654) = box11434_2_gram4_run0 :=
  box11434_2_gram4_run0_eq

private def box11434_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram4_run0 0 0 5 9 (59691398540391) false).map Grid.toRows)
private def box11434_2_gram4_left : Option (Grid 12) := box11434_2_gram4_leftRows.map Grid.ofRows
private theorem box11434_2_gram4_left_eq : splitChild? row11434Orientation.signs box11434_2_gram4_run0 0 0 5 9 (59691398540391) false = box11434_2_gram4_left := by decide +kernel

private def box11434_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram4_run0 0 0 5 9 (59691398540391) true).map Grid.toRows)
private def box11434_2_gram4_right : Option (Grid 12) := box11434_2_gram4_rightRows.map Grid.ofRows
private theorem box11434_2_gram4_right_eq : splitChild? row11434Orientation.signs box11434_2_gram4_run0 0 0 5 9 (59691398540391) true = box11434_2_gram4_right := by decide +kernel

private def box11434_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram4_left.bind (run row11434Orientation.signs 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432040314320))).map Grid.toRows)
private def box11434_2_gram5_run0 : Option (Grid 12) := box11434_2_gram5_run0Rows.map Grid.ofRows
private theorem box11434_2_gram5_run0_eq : (box11434_2_gram4_left.bind (run row11434Orientation.signs 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432040314320)) = box11434_2_gram5_run0 := by decide +kernel

private theorem box11434_2_gram5_run : box11434_2_gram4_left.bind (run row11434Orientation.signs 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432040314320) = box11434_2_gram5_run0 :=
  box11434_2_gram5_run0_eq

private def box11434_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram5_run0 0 0 5 6 (86682027774670) false).map Grid.toRows)
private def box11434_2_gram5_left : Option (Grid 12) := box11434_2_gram5_leftRows.map Grid.ofRows
private theorem box11434_2_gram5_left_eq : splitChild? row11434Orientation.signs box11434_2_gram5_run0 0 0 5 6 (86682027774670) false = box11434_2_gram5_left := by decide +kernel

private def box11434_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram5_run0 0 0 5 6 (86682027774670) true).map Grid.toRows)
private def box11434_2_gram5_right : Option (Grid 12) := box11434_2_gram5_rightRows.map Grid.ofRows
private theorem box11434_2_gram5_right_eq : splitChild? row11434Orientation.signs box11434_2_gram5_run0 0 0 5 6 (86682027774670) true = box11434_2_gram5_right := by decide +kernel

private def box11434_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram5_left.bind (run row11434Orientation.signs 32 0x82b7b2a6ba96a9828732823121303210218381728732324182312140213043208172324140314021214021304320a965a952324140312130432082baa26542653241403121304320))).map Grid.toRows)
private def box11434_2_gram6_run0 : Option (Grid 12) := box11434_2_gram6_run0Rows.map Grid.ofRows
private theorem box11434_2_gram6_run0_eq : (box11434_2_gram5_left.bind (run row11434Orientation.signs 32 0x82b7b2a6ba96a9828732823121303210218381728732324182312140213043208172324140314021214021304320a965a952324140312130432082baa26542653241403121304320)) = box11434_2_gram6_run0 := by decide +kernel

private def box11434_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram6_run0.bind (run row11434Orientation.signs 4 0x82b7b2a6ba96a982))).map Grid.toRows)
private def box11434_2_gram6_run32 : Option (Grid 12) := box11434_2_gram6_run32Rows.map Grid.ofRows
private theorem box11434_2_gram6_run32_eq : (box11434_2_gram6_run0.bind (run row11434Orientation.signs 4 0x82b7b2a6ba96a982)) = box11434_2_gram6_run32 := by decide +kernel

private theorem box11434_2_gram6_run : box11434_2_gram5_left.bind (run row11434Orientation.signs 36 0x82b7b2a6ba96a9828732823121303210218381728732324182312140213043208172324140314021214021304320a965a952324140312130432082baa26542653241403121304320) = box11434_2_gram6_run32 :=
  run_from_eq row11434Orientation.signs 32 4 0x82b7b2a6ba96a9828732823121303210218381728732324182312140213043208172324140314021214021304320a965a952324140312130432082baa26542653241403121304320 box11434_2_gram6_run0_eq (box11434_2_gram6_run32_eq)

def box11434_2_gram6 : Tree 12 := .close 36 0x82b7b2a6ba96a9828732823121303210218381728732324182312140213043208172324140314021214021304320a965a952324140312130432082baa26542653241403121304320
private theorem box11434_2_gram6_checked : box11434_2_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box11434_2_gram6_run (by decide +kernel)

private def box11434_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram5_right.bind (run row11434Orientation.signs 22 0x82312130321021838172324121408230213043208792324140312130432082bab276a2654265765432412130))).map Grid.toRows)
private def box11434_2_gram7_run0 : Option (Grid 12) := box11434_2_gram7_run0Rows.map Grid.ofRows
private theorem box11434_2_gram7_run0_eq : (box11434_2_gram5_right.bind (run row11434Orientation.signs 22 0x82312130321021838172324121408230213043208792324140312130432082bab276a2654265765432412130)) = box11434_2_gram7_run0 := by decide +kernel

private theorem box11434_2_gram7_run : box11434_2_gram5_right.bind (run row11434Orientation.signs 22 0x82312130321021838172324121408230213043208792324140312130432082bab276a2654265765432412130) = box11434_2_gram7_run0 :=
  box11434_2_gram7_run0_eq

def box11434_2_gram7 : Tree 12 := .close 22 0x82312130321021838172324121408230213043208792324140312130432082bab276a2654265765432412130
private theorem box11434_2_gram7_checked : box11434_2_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box11434_2_gram7_run (by decide +kernel)

def box11434_2_gram5 : Tree 12 := .split 25 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432040314320 5 6 (86682027774670) box11434_2_gram6 box11434_2_gram7
private theorem box11434_2_gram5_checked : box11434_2_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_2_gram5_run box11434_2_gram5_left_eq box11434_2_gram5_right_eq box11434_2_gram6_checked box11434_2_gram7_checked

private def box11434_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram4_right.bind (run row11434Orientation.signs 7 0x3241403121303241432040314320))).map Grid.toRows)
private def box11434_2_gram8_run0 : Option (Grid 12) := box11434_2_gram8_run0Rows.map Grid.ofRows
private theorem box11434_2_gram8_run0_eq : (box11434_2_gram4_right.bind (run row11434Orientation.signs 7 0x3241403121303241432040314320)) = box11434_2_gram8_run0 := by decide +kernel

private theorem box11434_2_gram8_run : box11434_2_gram4_right.bind (run row11434Orientation.signs 7 0x3241403121303241432040314320) = box11434_2_gram8_run0 :=
  box11434_2_gram8_run0_eq

private def box11434_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram8_run0 0 0 5 6 (86682027774670) false).map Grid.toRows)
private def box11434_2_gram8_left : Option (Grid 12) := box11434_2_gram8_leftRows.map Grid.ofRows
private theorem box11434_2_gram8_left_eq : splitChild? row11434Orientation.signs box11434_2_gram8_run0 0 0 5 6 (86682027774670) false = box11434_2_gram8_left := by decide +kernel

private def box11434_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram8_run0 0 0 5 6 (86682027774670) true).map Grid.toRows)
private def box11434_2_gram8_right : Option (Grid 12) := box11434_2_gram8_rightRows.map Grid.ofRows
private theorem box11434_2_gram8_right_eq : splitChild? row11434Orientation.signs box11434_2_gram8_run0 0 0 5 6 (86682027774670) true = box11434_2_gram8_right := by decide +kernel

private def box11434_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram8_left.bind (run row11434Orientation.signs 30 0x8321213032102183813282312130321021838172324182312130432081723241403121304320324140312130432082baa26542653241403121304320))).map Grid.toRows)
private def box11434_2_gram9_run0 : Option (Grid 12) := box11434_2_gram9_run0Rows.map Grid.ofRows
private theorem box11434_2_gram9_run0_eq : (box11434_2_gram8_left.bind (run row11434Orientation.signs 30 0x8321213032102183813282312130321021838172324182312130432081723241403121304320324140312130432082baa26542653241403121304320)) = box11434_2_gram9_run0 := by decide +kernel

private theorem box11434_2_gram9_run : box11434_2_gram8_left.bind (run row11434Orientation.signs 30 0x8321213032102183813282312130321021838172324182312130432081723241403121304320324140312130432082baa26542653241403121304320) = box11434_2_gram9_run0 :=
  box11434_2_gram9_run0_eq

def box11434_2_gram9 : Tree 12 := .close 30 0x8321213032102183813282312130321021838172324182312130432081723241403121304320324140312130432082baa26542653241403121304320
private theorem box11434_2_gram9_checked : box11434_2_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box11434_2_gram9_run (by decide +kernel)

private def box11434_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram8_right.bind (run row11434Orientation.signs 16 0x823121303210218381723241213087923241432082ba82a686959765a2654265))).map Grid.toRows)
private def box11434_2_gram10_run0 : Option (Grid 12) := box11434_2_gram10_run0Rows.map Grid.ofRows
private theorem box11434_2_gram10_run0_eq : (box11434_2_gram8_right.bind (run row11434Orientation.signs 16 0x823121303210218381723241213087923241432082ba82a686959765a2654265)) = box11434_2_gram10_run0 := by decide +kernel

private theorem box11434_2_gram10_run : box11434_2_gram8_right.bind (run row11434Orientation.signs 16 0x823121303210218381723241213087923241432082ba82a686959765a2654265) = box11434_2_gram10_run0 :=
  box11434_2_gram10_run0_eq

def box11434_2_gram10 : Tree 12 := .close 16 0x823121303210218381723241213087923241432082ba82a686959765a2654265
private theorem box11434_2_gram10_checked : box11434_2_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box11434_2_gram10_run (by decide +kernel)

def box11434_2_gram8 : Tree 12 := .split 7 0x3241403121303241432040314320 5 6 (86682027774670) box11434_2_gram9 box11434_2_gram10
private theorem box11434_2_gram8_checked : box11434_2_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_2_gram8_run box11434_2_gram8_left_eq box11434_2_gram8_right_eq box11434_2_gram9_checked box11434_2_gram10_checked

def box11434_2_gram4 : Tree 12 := .split 4 0x42a6b276a2657654 5 9 (59691398540391) box11434_2_gram5 box11434_2_gram8
private theorem box11434_2_gram4_checked : box11434_2_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_2_gram4_run box11434_2_gram4_left_eq box11434_2_gram4_right_eq box11434_2_gram5_checked box11434_2_gram8_checked

def box11434_2_gram2 : Tree 12 := .split 1 0x4031 5 6 (63039195157742) box11434_2_gram3 box11434_2_gram4
private theorem box11434_2_gram2_checked : box11434_2_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_2_gram2_run box11434_2_gram2_left_eq box11434_2_gram2_right_eq box11434_2_gram3_checked box11434_2_gram4_checked

private theorem box11434_2_gram11_run : box11434_2_gram1_right.bind (run row11434Orientation.signs 0 0x0) = box11434_2_gram1_right :=
  run_from_zero row11434Orientation.signs 0 box11434_2_gram1_right

private def box11434_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram1_right 0 0 5 6 (63039195157742) false).map Grid.toRows)
private def box11434_2_gram11_left : Option (Grid 12) := box11434_2_gram11_leftRows.map Grid.ofRows
private theorem box11434_2_gram11_left_eq : splitChild? row11434Orientation.signs box11434_2_gram1_right 0 0 5 6 (63039195157742) false = box11434_2_gram11_left := by decide +kernel

private def box11434_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram1_right 0 0 5 6 (63039195157742) true).map Grid.toRows)
private def box11434_2_gram11_right : Option (Grid 12) := box11434_2_gram11_rightRows.map Grid.ofRows
private theorem box11434_2_gram11_right_eq : splitChild? row11434Orientation.signs box11434_2_gram1_right 0 0 5 6 (63039195157742) true = box11434_2_gram11_right := by decide +kernel

private def box11434_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram11_left.bind (run row11434Orientation.signs 32 0x82312130321082ba218381723241b2802130432082bab0a8b276a265426565a2b062a06260525042324140312130432076b99765a265426565a232414031432042a6a2654031))).map Grid.toRows)
private def box11434_2_gram12_run0 : Option (Grid 12) := box11434_2_gram12_run0Rows.map Grid.ofRows
private theorem box11434_2_gram12_run0_eq : (box11434_2_gram11_left.bind (run row11434Orientation.signs 32 0x82312130321082ba218381723241b2802130432082bab0a8b276a265426565a2b062a06260525042324140312130432076b99765a265426565a232414031432042a6a2654031)) = box11434_2_gram12_run0 := by decide +kernel

private def box11434_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram12_run0.bind (run row11434Orientation.signs 3 0x823121303210))).map Grid.toRows)
private def box11434_2_gram12_run32 : Option (Grid 12) := box11434_2_gram12_run32Rows.map Grid.ofRows
private theorem box11434_2_gram12_run32_eq : (box11434_2_gram12_run0.bind (run row11434Orientation.signs 3 0x823121303210)) = box11434_2_gram12_run32 := by decide +kernel

private theorem box11434_2_gram12_run : box11434_2_gram11_left.bind (run row11434Orientation.signs 35 0x82312130321082ba218381723241b2802130432082bab0a8b276a265426565a2b062a06260525042324140312130432076b99765a265426565a232414031432042a6a2654031) = box11434_2_gram12_run32 :=
  run_from_eq row11434Orientation.signs 32 3 0x82312130321082ba218381723241b2802130432082bab0a8b276a265426565a2b062a06260525042324140312130432076b99765a265426565a232414031432042a6a2654031 box11434_2_gram12_run0_eq (box11434_2_gram12_run32_eq)

def box11434_2_gram12 : Tree 12 := .close 35 0x82312130321082ba218381723241b2802130432082bab0a8b276a265426565a2b062a06260525042324140312130432076b99765a265426565a232414031432042a6a2654031
private theorem box11434_2_gram12_checked : box11434_2_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box11434_2_gram12_run (by decide +kernel)

private def box11434_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram11_right.bind (run row11434Orientation.signs 12 0xb07297b6879276b997b676b982a642a6869582959765a265))).map Grid.toRows)
private def box11434_2_gram13_run0 : Option (Grid 12) := box11434_2_gram13_run0Rows.map Grid.ofRows
private theorem box11434_2_gram13_run0_eq : (box11434_2_gram11_right.bind (run row11434Orientation.signs 12 0xb07297b6879276b997b676b982a642a6869582959765a265)) = box11434_2_gram13_run0 := by decide +kernel

private theorem box11434_2_gram13_run : box11434_2_gram11_right.bind (run row11434Orientation.signs 12 0xb07297b6879276b997b676b982a642a6869582959765a265) = box11434_2_gram13_run0 :=
  box11434_2_gram13_run0_eq

private def box11434_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram13_run0 0 0 5 9 (138672280134677) false).map Grid.toRows)
private def box11434_2_gram13_left : Option (Grid 12) := box11434_2_gram13_leftRows.map Grid.ofRows
private theorem box11434_2_gram13_left_eq : splitChild? row11434Orientation.signs box11434_2_gram13_run0 0 0 5 9 (138672280134677) false = box11434_2_gram13_left := by decide +kernel

private def box11434_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram13_run0 0 0 5 9 (138672280134677) true).map Grid.toRows)
private def box11434_2_gram13_right : Option (Grid 12) := box11434_2_gram13_rightRows.map Grid.ofRows
private theorem box11434_2_gram13_right_eq : splitChild? row11434Orientation.signs box11434_2_gram13_run0 0 0 5 9 (138672280134677) true = box11434_2_gram13_right := by decide +kernel

private def box11434_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram13_left.bind (run row11434Orientation.signs 23 0x76b98592324140312130432082ba97b6b27632414031213076b997b63241432076b997b64031432076b982954031))).map Grid.toRows)
private def box11434_2_gram14_run0 : Option (Grid 12) := box11434_2_gram14_run0Rows.map Grid.ofRows
private theorem box11434_2_gram14_run0_eq : (box11434_2_gram13_left.bind (run row11434Orientation.signs 23 0x76b98592324140312130432082ba97b6b27632414031213076b997b63241432076b997b64031432076b982954031)) = box11434_2_gram14_run0 := by decide +kernel

private theorem box11434_2_gram14_run : box11434_2_gram13_left.bind (run row11434Orientation.signs 23 0x76b98592324140312130432082ba97b6b27632414031213076b997b63241432076b997b64031432076b982954031) = box11434_2_gram14_run0 :=
  box11434_2_gram14_run0_eq

private def box11434_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram14_run0 0 0 5 6 (86682027774670) false).map Grid.toRows)
private def box11434_2_gram14_left : Option (Grid 12) := box11434_2_gram14_leftRows.map Grid.ofRows
private theorem box11434_2_gram14_left_eq : splitChild? row11434Orientation.signs box11434_2_gram14_run0 0 0 5 6 (86682027774670) false = box11434_2_gram14_left := by decide +kernel

private def box11434_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram14_run0 0 0 5 6 (86682027774670) true).map Grid.toRows)
private def box11434_2_gram14_right : Option (Grid 12) := box11434_2_gram14_rightRows.map Grid.ofRows
private theorem box11434_2_gram14_right_eq : splitChild? row11434Orientation.signs box11434_2_gram14_run0 0 0 5 6 (86682027774670) true = box11434_2_gram14_right := by decide +kernel

private def box11434_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram14_left.bind (run row11434Orientation.signs 32 0x83212130321082ba218381328231b2802130321082bab0a8b27621838172a06232412130432082ba76b997b6b27660855082324150414031432082ba76b9b2769765a265426551949172403121304320))).map Grid.toRows)
private def box11434_2_gram15_run0 : Option (Grid 12) := box11434_2_gram15_run0Rows.map Grid.ofRows
private theorem box11434_2_gram15_run0_eq : (box11434_2_gram14_left.bind (run row11434Orientation.signs 32 0x83212130321082ba218381328231b2802130321082bab0a8b27621838172a06232412130432082ba76b997b6b27660855082324150414031432082ba76b9b2769765a265426551949172403121304320)) = box11434_2_gram15_run0 := by decide +kernel

private def box11434_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram15_run0.bind (run row11434Orientation.signs 8 0x83212130321082ba218381328231b280))).map Grid.toRows)
private def box11434_2_gram15_run32 : Option (Grid 12) := box11434_2_gram15_run32Rows.map Grid.ofRows
private theorem box11434_2_gram15_run32_eq : (box11434_2_gram15_run0.bind (run row11434Orientation.signs 8 0x83212130321082ba218381328231b280)) = box11434_2_gram15_run32 := by decide +kernel

private theorem box11434_2_gram15_run : box11434_2_gram14_left.bind (run row11434Orientation.signs 40 0x83212130321082ba218381328231b2802130321082bab0a8b27621838172a06232412130432082ba76b997b6b27660855082324150414031432082ba76b9b2769765a265426551949172403121304320) = box11434_2_gram15_run32 :=
  run_from_eq row11434Orientation.signs 32 8 0x83212130321082ba218381328231b2802130321082bab0a8b27621838172a06232412130432082ba76b997b6b27660855082324150414031432082ba76b9b2769765a265426551949172403121304320 box11434_2_gram15_run0_eq (box11434_2_gram15_run32_eq)

def box11434_2_gram15 : Tree 12 := .close 40 0x83212130321082ba218381328231b2802130321082bab0a8b27621838172a06232412130432082ba76b997b6b27660855082324150414031432082ba76b9b2769765a265426551949172403121304320
private theorem box11434_2_gram15_checked : box11434_2_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box11434_2_gram15_run (by decide +kernel)

private def box11434_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram14_right.bind (run row11434Orientation.signs 20 0x8321823021303210218381728732324121304320321082ba218782a68796869576959765a2654265))).map Grid.toRows)
private def box11434_2_gram16_run0 : Option (Grid 12) := box11434_2_gram16_run0Rows.map Grid.ofRows
private theorem box11434_2_gram16_run0_eq : (box11434_2_gram14_right.bind (run row11434Orientation.signs 20 0x8321823021303210218381728732324121304320321082ba218782a68796869576959765a2654265)) = box11434_2_gram16_run0 := by decide +kernel

private theorem box11434_2_gram16_run : box11434_2_gram14_right.bind (run row11434Orientation.signs 20 0x8321823021303210218381728732324121304320321082ba218782a68796869576959765a2654265) = box11434_2_gram16_run0 :=
  box11434_2_gram16_run0_eq

def box11434_2_gram16 : Tree 12 := .close 20 0x8321823021303210218381728732324121304320321082ba218782a68796869576959765a2654265
private theorem box11434_2_gram16_checked : box11434_2_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box11434_2_gram16_run (by decide +kernel)

def box11434_2_gram14 : Tree 12 := .split 23 0x76b98592324140312130432082ba97b6b27632414031213076b997b63241432076b997b64031432076b982954031 5 6 (86682027774670) box11434_2_gram15 box11434_2_gram16
private theorem box11434_2_gram14_checked : box11434_2_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box11434_2_gram14_run box11434_2_gram14_left_eq box11434_2_gram14_right_eq box11434_2_gram15_checked box11434_2_gram16_checked

private def box11434_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram13_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172))).map Grid.toRows)
private def box11434_2_gram17_run0 : Option (Grid 12) := box11434_2_gram17_run0Rows.map Grid.ofRows
private theorem box11434_2_gram17_run0_eq : (box11434_2_gram13_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172)) = box11434_2_gram17_run0 := by decide +kernel

private theorem box11434_2_gram17_run : box11434_2_gram13_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172) = box11434_2_gram17_run0 :=
  box11434_2_gram17_run0_eq

def box11434_2_gram17 : Tree 12 := .close 9 0x917551949154518385925392958291728172
private theorem box11434_2_gram17_checked : box11434_2_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box11434_2_gram17_run (by decide +kernel)

def box11434_2_gram13 : Tree 12 := .split 12 0xb07297b6879276b997b676b982a642a6869582959765a265 5 9 (138672280134677) box11434_2_gram14 box11434_2_gram17
private theorem box11434_2_gram13_checked : box11434_2_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box11434_2_gram13_run box11434_2_gram13_left_eq box11434_2_gram13_right_eq box11434_2_gram14_checked box11434_2_gram17_checked

def box11434_2_gram11 : Tree 12 := .split 0 0x0 5 6 (63039195157742) box11434_2_gram12 box11434_2_gram13
private theorem box11434_2_gram11_checked : box11434_2_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_2_gram11_run box11434_2_gram11_left_eq box11434_2_gram11_right_eq box11434_2_gram12_checked box11434_2_gram13_checked

def box11434_2_gram1 : Tree 12 := .split 3 0x82a642a6a265 5 9 (103629267156896) box11434_2_gram2 box11434_2_gram11
private theorem box11434_2_gram1_checked : box11434_2_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_2_gram1_run box11434_2_gram1_left_eq box11434_2_gram1_right_eq box11434_2_gram2_checked box11434_2_gram11_checked

private def box11434_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram0_right.bind (run row11434Orientation.signs 3 0xb27695647654))).map Grid.toRows)
private def box11434_2_gram18_run0 : Option (Grid 12) := box11434_2_gram18_run0Rows.map Grid.ofRows
private theorem box11434_2_gram18_run0_eq : (box11434_2_gram0_right.bind (run row11434Orientation.signs 3 0xb27695647654)) = box11434_2_gram18_run0 := by decide +kernel

private theorem box11434_2_gram18_run : box11434_2_gram0_right.bind (run row11434Orientation.signs 3 0xb27695647654) = box11434_2_gram18_run0 :=
  box11434_2_gram18_run0_eq

private def box11434_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram18_run0 0 0 5 9 (77747045627367) false).map Grid.toRows)
private def box11434_2_gram18_left : Option (Grid 12) := box11434_2_gram18_leftRows.map Grid.ofRows
private theorem box11434_2_gram18_left_eq : splitChild? row11434Orientation.signs box11434_2_gram18_run0 0 0 5 9 (77747045627367) false = box11434_2_gram18_left := by decide +kernel

private def box11434_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram18_run0 0 0 5 9 (77747045627367) true).map Grid.toRows)
private def box11434_2_gram18_right : Option (Grid 12) := box11434_2_gram18_rightRows.map Grid.ofRows
private theorem box11434_2_gram18_right_eq : splitChild? row11434Orientation.signs box11434_2_gram18_run0 0 0 5 9 (77747045627367) true = box11434_2_gram18_right := by decide +kernel

private def box11434_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram18_left.bind (run row11434Orientation.signs 2 0x65b98295))).map Grid.toRows)
private def box11434_2_gram19_run0 : Option (Grid 12) := box11434_2_gram19_run0Rows.map Grid.ofRows
private theorem box11434_2_gram19_run0_eq : (box11434_2_gram18_left.bind (run row11434Orientation.signs 2 0x65b98295)) = box11434_2_gram19_run0 := by decide +kernel

private theorem box11434_2_gram19_run : box11434_2_gram18_left.bind (run row11434Orientation.signs 2 0x65b98295) = box11434_2_gram19_run0 :=
  box11434_2_gram19_run0_eq

private def box11434_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram19_run0 0 0 5 6 (146236053148046) false).map Grid.toRows)
private def box11434_2_gram19_left : Option (Grid 12) := box11434_2_gram19_leftRows.map Grid.ofRows
private theorem box11434_2_gram19_left_eq : splitChild? row11434Orientation.signs box11434_2_gram19_run0 0 0 5 6 (146236053148046) false = box11434_2_gram19_left := by decide +kernel

private def box11434_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram19_run0 0 0 5 6 (146236053148046) true).map Grid.toRows)
private def box11434_2_gram19_right : Option (Grid 12) := box11434_2_gram19_rightRows.map Grid.ofRows
private theorem box11434_2_gram19_right_eq : splitChild? row11434Orientation.signs box11434_2_gram19_run0 0 0 5 6 (146236053148046) true = box11434_2_gram19_right := by decide +kernel

private def box11434_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram19_left.bind (run row11434Orientation.signs 4 0xb07282ba82a6a265))).map Grid.toRows)
private def box11434_2_gram20_run0 : Option (Grid 12) := box11434_2_gram20_run0Rows.map Grid.ofRows
private theorem box11434_2_gram20_run0_eq : (box11434_2_gram19_left.bind (run row11434Orientation.signs 4 0xb07282ba82a6a265)) = box11434_2_gram20_run0 := by decide +kernel

private theorem box11434_2_gram20_run : box11434_2_gram19_left.bind (run row11434Orientation.signs 4 0xb07282ba82a6a265) = box11434_2_gram20_run0 :=
  box11434_2_gram20_run0_eq

private def box11434_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram20_run0 0 0 5 9 (46750287775626) false).map Grid.toRows)
private def box11434_2_gram20_left : Option (Grid 12) := box11434_2_gram20_leftRows.map Grid.ofRows
private theorem box11434_2_gram20_left_eq : splitChild? row11434Orientation.signs box11434_2_gram20_run0 0 0 5 9 (46750287775626) false = box11434_2_gram20_left := by decide +kernel

private def box11434_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram20_run0 0 0 5 9 (46750287775626) true).map Grid.toRows)
private def box11434_2_gram20_right : Option (Grid 12) := box11434_2_gram20_rightRows.map Grid.ofRows
private theorem box11434_2_gram20_right_eq : splitChild? row11434Orientation.signs box11434_2_gram20_run0 0 0 5 9 (46750287775626) true = box11434_2_gram20_right := by decide +kernel

private theorem box11434_2_gram21_run : box11434_2_gram20_left.bind (run row11434Orientation.signs 0 0x0) = box11434_2_gram20_left :=
  run_from_zero row11434Orientation.signs 0 box11434_2_gram20_left

private def box11434_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram20_left 0 0 5 6 (128280456769822) false).map Grid.toRows)
private def box11434_2_gram21_left : Option (Grid 12) := box11434_2_gram21_leftRows.map Grid.ofRows
private theorem box11434_2_gram21_left_eq : splitChild? row11434Orientation.signs box11434_2_gram20_left 0 0 5 6 (128280456769822) false = box11434_2_gram21_left := by decide +kernel

private def box11434_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_2_gram20_left 0 0 5 6 (128280456769822) true).map Grid.toRows)
private def box11434_2_gram21_right : Option (Grid 12) := box11434_2_gram21_rightRows.map Grid.ofRows
private theorem box11434_2_gram21_right_eq : splitChild? row11434Orientation.signs box11434_2_gram20_left 0 0 5 6 (128280456769822) true = box11434_2_gram21_right := by decide +kernel

private def box11434_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram21_left.bind (run row11434Orientation.signs 12 0x21838172324121304320426587924031328082ba42a6a265))).map Grid.toRows)
private def box11434_2_gram22_run0 : Option (Grid 12) := box11434_2_gram22_run0Rows.map Grid.ofRows
private theorem box11434_2_gram22_run0_eq : (box11434_2_gram21_left.bind (run row11434Orientation.signs 12 0x21838172324121304320426587924031328082ba42a6a265)) = box11434_2_gram22_run0 := by decide +kernel

private theorem box11434_2_gram22_run : box11434_2_gram21_left.bind (run row11434Orientation.signs 12 0x21838172324121304320426587924031328082ba42a6a265) = box11434_2_gram22_run0 :=
  box11434_2_gram22_run0_eq

def box11434_2_gram22 : Tree 12 := .close 12 0x21838172324121304320426587924031328082ba42a6a265
private theorem box11434_2_gram22_checked : box11434_2_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box11434_2_gram22_run (by decide +kernel)

private def box11434_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram21_right.bind (run row11434Orientation.signs 11 0x873232418721213087924371328082ba42a67465a265))).map Grid.toRows)
private def box11434_2_gram23_run0 : Option (Grid 12) := box11434_2_gram23_run0Rows.map Grid.ofRows
private theorem box11434_2_gram23_run0_eq : (box11434_2_gram21_right.bind (run row11434Orientation.signs 11 0x873232418721213087924371328082ba42a67465a265)) = box11434_2_gram23_run0 := by decide +kernel

private theorem box11434_2_gram23_run : box11434_2_gram21_right.bind (run row11434Orientation.signs 11 0x873232418721213087924371328082ba42a67465a265) = box11434_2_gram23_run0 :=
  box11434_2_gram23_run0_eq

def box11434_2_gram23 : Tree 12 := .close 11 0x873232418721213087924371328082ba42a67465a265
private theorem box11434_2_gram23_checked : box11434_2_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box11434_2_gram23_run (by decide +kernel)

def box11434_2_gram21 : Tree 12 := .split 0 0x0 5 6 (128280456769822) box11434_2_gram22 box11434_2_gram23
private theorem box11434_2_gram21_checked : box11434_2_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_2_gram21_run box11434_2_gram21_left_eq box11434_2_gram21_right_eq box11434_2_gram22_checked box11434_2_gram23_checked

private def box11434_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram20_right.bind (run row11434Orientation.signs 24 0x823132802130321082ba219792767695729597b2b28097b6b082b0855062817260727082879285bab596829597658592))).map Grid.toRows)
private def box11434_2_gram24_run0 : Option (Grid 12) := box11434_2_gram24_run0Rows.map Grid.ofRows
private theorem box11434_2_gram24_run0_eq : (box11434_2_gram20_right.bind (run row11434Orientation.signs 24 0x823132802130321082ba219792767695729597b2b28097b6b082b0855062817260727082879285bab596829597658592)) = box11434_2_gram24_run0 := by decide +kernel

private theorem box11434_2_gram24_run : box11434_2_gram20_right.bind (run row11434Orientation.signs 24 0x823132802130321082ba219792767695729597b2b28097b6b082b0855062817260727082879285bab596829597658592) = box11434_2_gram24_run0 :=
  box11434_2_gram24_run0_eq

def box11434_2_gram24 : Tree 12 := .close 24 0x823132802130321082ba219792767695729597b2b28097b6b082b0855062817260727082879285bab596829597658592
private theorem box11434_2_gram24_checked : box11434_2_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box11434_2_gram24_run (by decide +kernel)

def box11434_2_gram20 : Tree 12 := .split 4 0xb07282ba82a6a265 5 9 (46750287775626) box11434_2_gram21 box11434_2_gram24
private theorem box11434_2_gram20_checked : box11434_2_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box11434_2_gram20_run box11434_2_gram20_left_eq box11434_2_gram20_right_eq box11434_2_gram21_checked box11434_2_gram24_checked

private def box11434_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram19_right.bind (run row11434Orientation.signs 8 0x312021878792328082ba82a69765a265))).map Grid.toRows)
private def box11434_2_gram25_run0 : Option (Grid 12) := box11434_2_gram25_run0Rows.map Grid.ofRows
private theorem box11434_2_gram25_run0_eq : (box11434_2_gram19_right.bind (run row11434Orientation.signs 8 0x312021878792328082ba82a69765a265)) = box11434_2_gram25_run0 := by decide +kernel

private theorem box11434_2_gram25_run : box11434_2_gram19_right.bind (run row11434Orientation.signs 8 0x312021878792328082ba82a69765a265) = box11434_2_gram25_run0 :=
  box11434_2_gram25_run0_eq

def box11434_2_gram25 : Tree 12 := .close 8 0x312021878792328082ba82a69765a265
private theorem box11434_2_gram25_checked : box11434_2_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box11434_2_gram25_run (by decide +kernel)

def box11434_2_gram19 : Tree 12 := .split 2 0x65b98295 5 6 (146236053148046) box11434_2_gram20 box11434_2_gram25
private theorem box11434_2_gram19_checked : box11434_2_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box11434_2_gram19_run box11434_2_gram19_left_eq box11434_2_gram19_right_eq box11434_2_gram20_checked box11434_2_gram25_checked

private def box11434_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_2_gram18_right.bind (run row11434Orientation.signs 16 0x82312130321082ba2187a2658792817282ba65b982a6869582959765a2656592))).map Grid.toRows)
private def box11434_2_gram26_run0 : Option (Grid 12) := box11434_2_gram26_run0Rows.map Grid.ofRows
private theorem box11434_2_gram26_run0_eq : (box11434_2_gram18_right.bind (run row11434Orientation.signs 16 0x82312130321082ba2187a2658792817282ba65b982a6869582959765a2656592)) = box11434_2_gram26_run0 := by decide +kernel

private theorem box11434_2_gram26_run : box11434_2_gram18_right.bind (run row11434Orientation.signs 16 0x82312130321082ba2187a2658792817282ba65b982a6869582959765a2656592) = box11434_2_gram26_run0 :=
  box11434_2_gram26_run0_eq

def box11434_2_gram26 : Tree 12 := .close 16 0x82312130321082ba2187a2658792817282ba65b982a6869582959765a2656592
private theorem box11434_2_gram26_checked : box11434_2_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box11434_2_gram26_run (by decide +kernel)

def box11434_2_gram18 : Tree 12 := .split 3 0xb27695647654 5 9 (77747045627367) box11434_2_gram19 box11434_2_gram26
private theorem box11434_2_gram18_checked : box11434_2_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_2_gram18_run box11434_2_gram18_left_eq box11434_2_gram18_right_eq box11434_2_gram19_checked box11434_2_gram26_checked

def box11434_2_gram0 : Tree 12 := .split 3 0x213086ba3270 5 6 (110324860391599) box11434_2_gram1 box11434_2_gram18
private theorem box11434_2_gram0_checked : box11434_2_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_2_start = true :=
  Tree.checkToFrom_split_eq box11434_2_gram0_run box11434_2_gram0_left_eq box11434_2_gram0_right_eq box11434_2_gram1_checked box11434_2_gram18_checked

def box11434_2 : CoherenceTree 12 := .box box11434_2_gram0

theorem box11434_2_checked : box11434_2.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11434_2_gram0)
    box11434_2_start_eq box11434_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
