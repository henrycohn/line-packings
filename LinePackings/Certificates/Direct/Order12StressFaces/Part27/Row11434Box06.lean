module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11434_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11434_6_start : Option (Grid 12) := box11434_6_startRows.map Grid.ofRows
private theorem box11434_6_start_eq : (some (angleStart row11434Pattern row11434Cuts (206004498580110, 206373934487043))) = box11434_6_start := by decide +kernel

private def box11434_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_start.bind (run row11434Orientation.signs 4 0x213086ba60723270))).map Grid.toRows)
private def box11434_6_gram0_run0 : Option (Grid 12) := box11434_6_gram0_run0Rows.map Grid.ofRows
private theorem box11434_6_gram0_run0_eq : (box11434_6_start.bind (run row11434Orientation.signs 4 0x213086ba60723270)) = box11434_6_gram0_run0 := by decide +kernel

private theorem box11434_6_gram0_run : box11434_6_start.bind (run row11434Orientation.signs 4 0x213086ba60723270) = box11434_6_gram0_run0 :=
  box11434_6_gram0_run0_eq

private def box11434_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram0_run0 0 0 5 6 (113219021286510) false).map Grid.toRows)
private def box11434_6_gram0_left : Option (Grid 12) := box11434_6_gram0_leftRows.map Grid.ofRows
private theorem box11434_6_gram0_left_eq : splitChild? row11434Orientation.signs box11434_6_gram0_run0 0 0 5 6 (113219021286510) false = box11434_6_gram0_left := by decide +kernel

private def box11434_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram0_run0 0 0 5 6 (113219021286510) true).map Grid.toRows)
private def box11434_6_gram0_right : Option (Grid 12) := box11434_6_gram0_rightRows.map Grid.ofRows
private theorem box11434_6_gram0_right_eq : splitChild? row11434Orientation.signs box11434_6_gram0_run0 0 0 5 6 (113219021286510) true = box11434_6_gram0_right := by decide +kernel

private def box11434_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265))).map Grid.toRows)
private def box11434_6_gram1_run0 : Option (Grid 12) := box11434_6_gram1_run0Rows.map Grid.ofRows
private theorem box11434_6_gram1_run0_eq : (box11434_6_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265)) = box11434_6_gram1_run0 := by decide +kernel

private theorem box11434_6_gram1_run : box11434_6_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265) = box11434_6_gram1_run0 :=
  box11434_6_gram1_run0_eq

private def box11434_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram1_run0 0 0 5 9 (103180680434523) false).map Grid.toRows)
private def box11434_6_gram1_left : Option (Grid 12) := box11434_6_gram1_leftRows.map Grid.ofRows
private theorem box11434_6_gram1_left_eq : splitChild? row11434Orientation.signs box11434_6_gram1_run0 0 0 5 9 (103180680434523) false = box11434_6_gram1_left := by decide +kernel

private def box11434_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram1_run0 0 0 5 9 (103180680434523) true).map Grid.toRows)
private def box11434_6_gram1_right : Option (Grid 12) := box11434_6_gram1_rightRows.map Grid.ofRows
private theorem box11434_6_gram1_right_eq : splitChild? row11434Orientation.signs box11434_6_gram1_run0 0 0 5 9 (103180680434523) true = box11434_6_gram1_right := by decide +kernel

private theorem box11434_6_gram2_run : box11434_6_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_6_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_6_gram1_left

private def box11434_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram1_left 0 0 5 6 (66641564686244) false).map Grid.toRows)
private def box11434_6_gram2_left : Option (Grid 12) := box11434_6_gram2_leftRows.map Grid.ofRows
private theorem box11434_6_gram2_left_eq : splitChild? row11434Orientation.signs box11434_6_gram1_left 0 0 5 6 (66641564686244) false = box11434_6_gram2_left := by decide +kernel

private def box11434_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram1_left 0 0 5 6 (66641564686244) true).map Grid.toRows)
private def box11434_6_gram2_right : Option (Grid 12) := box11434_6_gram2_rightRows.map Grid.ofRows
private theorem box11434_6_gram2_right_eq : splitChild? row11434Orientation.signs box11434_6_gram1_left 0 0 5 6 (66641564686244) true = box11434_6_gram2_right := by decide +kernel

private def box11434_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram2_left.bind (run row11434Orientation.signs 32 0x31828132324182312130432032102183817287323241403121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031))).map Grid.toRows)
private def box11434_6_gram3_run0 : Option (Grid 12) := box11434_6_gram3_run0Rows.map Grid.ofRows
private theorem box11434_6_gram3_run0_eq : (box11434_6_gram2_left.bind (run row11434Orientation.signs 32 0x31828132324182312130432032102183817287323241403121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031)) = box11434_6_gram3_run0 := by decide +kernel

private def box11434_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram3_run0.bind (run row11434Orientation.signs 7 0x3182813232418231213043203210))).map Grid.toRows)
private def box11434_6_gram3_run32 : Option (Grid 12) := box11434_6_gram3_run32Rows.map Grid.ofRows
private theorem box11434_6_gram3_run32_eq : (box11434_6_gram3_run0.bind (run row11434Orientation.signs 7 0x3182813232418231213043203210)) = box11434_6_gram3_run32 := by decide +kernel

private theorem box11434_6_gram3_run : box11434_6_gram2_left.bind (run row11434Orientation.signs 39 0x31828132324182312130432032102183817287323241403121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031) = box11434_6_gram3_run32 :=
  run_from_eq row11434Orientation.signs 32 7 0x31828132324182312130432032102183817287323241403121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031 box11434_6_gram3_run0_eq (box11434_6_gram3_run32_eq)

def box11434_6_gram3 : Tree 12 := .close 39 0x31828132324182312130432032102183817287323241403121304320426565a2324140312130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031
private theorem box11434_6_gram3_checked : box11434_6_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_6_gram3_run (by decide +kernel)

private def box11434_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654))).map Grid.toRows)
private def box11434_6_gram4_run0 : Option (Grid 12) := box11434_6_gram4_run0Rows.map Grid.ofRows
private theorem box11434_6_gram4_run0_eq : (box11434_6_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654)) = box11434_6_gram4_run0 := by decide +kernel

private theorem box11434_6_gram4_run : box11434_6_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654) = box11434_6_gram4_run0 :=
  box11434_6_gram4_run0_eq

private def box11434_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram4_run0 0 0 5 9 (61622394260250) false).map Grid.toRows)
private def box11434_6_gram4_left : Option (Grid 12) := box11434_6_gram4_leftRows.map Grid.ofRows
private theorem box11434_6_gram4_left_eq : splitChild? row11434Orientation.signs box11434_6_gram4_run0 0 0 5 9 (61622394260250) false = box11434_6_gram4_left := by decide +kernel

private def box11434_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram4_run0 0 0 5 9 (61622394260250) true).map Grid.toRows)
private def box11434_6_gram4_right : Option (Grid 12) := box11434_6_gram4_rightRows.map Grid.ofRows
private theorem box11434_6_gram4_right_eq : splitChild? row11434Orientation.signs box11434_6_gram4_run0 0 0 5 9 (61622394260250) true = box11434_6_gram4_right := by decide +kernel

private def box11434_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram4_left.bind (run row11434Orientation.signs 11 0x40314320403143204031432040314320403143204031))).map Grid.toRows)
private def box11434_6_gram5_run0 : Option (Grid 12) := box11434_6_gram5_run0Rows.map Grid.ofRows
private theorem box11434_6_gram5_run0_eq : (box11434_6_gram4_left.bind (run row11434Orientation.signs 11 0x40314320403143204031432040314320403143204031)) = box11434_6_gram5_run0 := by decide +kernel

private theorem box11434_6_gram5_run : box11434_6_gram4_left.bind (run row11434Orientation.signs 11 0x40314320403143204031432040314320403143204031) = box11434_6_gram5_run0 :=
  box11434_6_gram5_run0_eq

private def box11434_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram5_run0 0 0 5 6 (89930292986377) false).map Grid.toRows)
private def box11434_6_gram5_left : Option (Grid 12) := box11434_6_gram5_leftRows.map Grid.ofRows
private theorem box11434_6_gram5_left_eq : splitChild? row11434Orientation.signs box11434_6_gram5_run0 0 0 5 6 (89930292986377) false = box11434_6_gram5_left := by decide +kernel

private def box11434_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram5_run0 0 0 5 6 (89930292986377) true).map Grid.toRows)
private def box11434_6_gram5_right : Option (Grid 12) := box11434_6_gram5_rightRows.map Grid.ofRows
private theorem box11434_6_gram5_right_eq : splitChild? row11434Orientation.signs box11434_6_gram5_run0 0 0 5 6 (89930292986377) true = box11434_6_gram5_right := by decide +kernel

private def box11434_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram5_left.bind (run row11434Orientation.signs 32 0xa8628652853282312130321082baa2b8b2a853b786a5218385925392b3829382823121303210218381728732823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6b596a26540314320))).map Grid.toRows)
private def box11434_6_gram6_run0 : Option (Grid 12) := box11434_6_gram6_run0Rows.map Grid.ofRows
private theorem box11434_6_gram6_run0_eq : (box11434_6_gram5_left.bind (run row11434Orientation.signs 32 0xa8628652853282312130321082baa2b8b2a853b786a5218385925392b3829382823121303210218381728732823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6b596a26540314320)) = box11434_6_gram6_run0 := by decide +kernel

private def box11434_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram6_run0.bind (run row11434Orientation.signs 27 0xa8628652853282312130321082baa2b8b2a853b786a5218385925392b382938282312130321021838172873282312130321021838172))).map Grid.toRows)
private def box11434_6_gram6_run32 : Option (Grid 12) := box11434_6_gram6_run32Rows.map Grid.ofRows
private theorem box11434_6_gram6_run32_eq : (box11434_6_gram6_run0.bind (run row11434Orientation.signs 27 0xa8628652853282312130321082baa2b8b2a853b786a5218385925392b382938282312130321021838172873282312130321021838172)) = box11434_6_gram6_run32 := by decide +kernel

private theorem box11434_6_gram6_run : box11434_6_gram5_left.bind (run row11434Orientation.signs 59 0xa8628652853282312130321082baa2b8b2a853b786a5218385925392b3829382823121303210218381728732823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6b596a26540314320) = box11434_6_gram6_run32 :=
  run_from_eq row11434Orientation.signs 32 27 0xa8628652853282312130321082baa2b8b2a853b786a5218385925392b3829382823121303210218381728732823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6b596a26540314320 box11434_6_gram6_run0_eq (box11434_6_gram6_run32_eq)

def box11434_6_gram6 : Tree 12 := .close 59 0xa8628652853282312130321082baa2b8b2a853b786a5218385925392b3829382823121303210218381728732823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6b596a26540314320
private theorem box11434_6_gram6_checked : box11434_6_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11434_6_gram6_run (by decide +kernel)

private def box11434_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram5_right.bind (run row11434Orientation.signs 28 0x8231213081203210218381723241823021304320324140312130432032414031213043203241403143204265879282ba42a6b276a2657654))).map Grid.toRows)
private def box11434_6_gram7_run0 : Option (Grid 12) := box11434_6_gram7_run0Rows.map Grid.ofRows
private theorem box11434_6_gram7_run0_eq : (box11434_6_gram5_right.bind (run row11434Orientation.signs 28 0x8231213081203210218381723241823021304320324140312130432032414031213043203241403143204265879282ba42a6b276a2657654)) = box11434_6_gram7_run0 := by decide +kernel

private theorem box11434_6_gram7_run : box11434_6_gram5_right.bind (run row11434Orientation.signs 28 0x8231213081203210218381723241823021304320324140312130432032414031213043203241403143204265879282ba42a6b276a2657654) = box11434_6_gram7_run0 :=
  box11434_6_gram7_run0_eq

def box11434_6_gram7 : Tree 12 := .close 28 0x8231213081203210218381723241823021304320324140312130432032414031213043203241403143204265879282ba42a6b276a2657654
private theorem box11434_6_gram7_checked : box11434_6_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box11434_6_gram7_run (by decide +kernel)

def box11434_6_gram5 : Tree 12 := .split 11 0x40314320403143204031432040314320403143204031 5 6 (89930292986377) box11434_6_gram6 box11434_6_gram7
private theorem box11434_6_gram5_checked : box11434_6_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_6_gram5_run box11434_6_gram5_left_eq box11434_6_gram5_right_eq box11434_6_gram6_checked box11434_6_gram7_checked

private def box11434_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram4_right.bind (run row11434Orientation.signs 1 0x8295))).map Grid.toRows)
private def box11434_6_gram8_run0 : Option (Grid 12) := box11434_6_gram8_run0Rows.map Grid.ofRows
private theorem box11434_6_gram8_run0_eq : (box11434_6_gram4_right.bind (run row11434Orientation.signs 1 0x8295)) = box11434_6_gram8_run0 := by decide +kernel

private theorem box11434_6_gram8_run : box11434_6_gram4_right.bind (run row11434Orientation.signs 1 0x8295) = box11434_6_gram8_run0 :=
  box11434_6_gram8_run0_eq

private def box11434_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram8_run0 0 0 5 6 (89930292986377) false).map Grid.toRows)
private def box11434_6_gram8_left : Option (Grid 12) := box11434_6_gram8_leftRows.map Grid.ofRows
private theorem box11434_6_gram8_left_eq : splitChild? row11434Orientation.signs box11434_6_gram8_run0 0 0 5 6 (89930292986377) false = box11434_6_gram8_left := by decide +kernel

private def box11434_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram8_run0 0 0 5 6 (89930292986377) true).map Grid.toRows)
private def box11434_6_gram8_right : Option (Grid 12) := box11434_6_gram8_rightRows.map Grid.ofRows
private theorem box11434_6_gram8_right_eq : splitChild? row11434Orientation.signs box11434_6_gram8_run0 0 0 5 6 (89930292986377) true = box11434_6_gram8_right := by decide +kernel

private def box11434_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram8_left.bind (run row11434Orientation.signs 32 0x31828132823121303210218321303210218321303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403143204265403182ba42a6a265))).map Grid.toRows)
private def box11434_6_gram9_run0 : Option (Grid 12) := box11434_6_gram9_run0Rows.map Grid.ofRows
private theorem box11434_6_gram9_run0_eq : (box11434_6_gram8_left.bind (run row11434Orientation.signs 32 0x31828132823121303210218321303210218321303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403143204265403182ba42a6a265)) = box11434_6_gram9_run0 := by decide +kernel

private def box11434_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram9_run0.bind (run row11434Orientation.signs 7 0x3182813282312130321021832130))).map Grid.toRows)
private def box11434_6_gram9_run32 : Option (Grid 12) := box11434_6_gram9_run32Rows.map Grid.ofRows
private theorem box11434_6_gram9_run32_eq : (box11434_6_gram9_run0.bind (run row11434Orientation.signs 7 0x3182813282312130321021832130)) = box11434_6_gram9_run32 := by decide +kernel

private theorem box11434_6_gram9_run : box11434_6_gram8_left.bind (run row11434Orientation.signs 39 0x31828132823121303210218321303210218321303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403143204265403182ba42a6a265) = box11434_6_gram9_run32 :=
  run_from_eq row11434Orientation.signs 32 7 0x31828132823121303210218321303210218321303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403143204265403182ba42a6a265 box11434_6_gram9_run0_eq (box11434_6_gram9_run32_eq)

def box11434_6_gram9 : Tree 12 := .close 39 0x31828132823121303210218321303210218321303210218381723241823121402130432081723241403121304320324140312130432032414031213043203241403143204265403182ba42a6a265
private theorem box11434_6_gram9_checked : box11434_6_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box11434_6_gram9_run (by decide +kernel)

private def box11434_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram8_right.bind (run row11434Orientation.signs 24 0x318281328231213032102183817232412130432082bab27632414031432076b9426587929782403182ba42a69765a265))).map Grid.toRows)
private def box11434_6_gram10_run0 : Option (Grid 12) := box11434_6_gram10_run0Rows.map Grid.ofRows
private theorem box11434_6_gram10_run0_eq : (box11434_6_gram8_right.bind (run row11434Orientation.signs 24 0x318281328231213032102183817232412130432082bab27632414031432076b9426587929782403182ba42a69765a265)) = box11434_6_gram10_run0 := by decide +kernel

private theorem box11434_6_gram10_run : box11434_6_gram8_right.bind (run row11434Orientation.signs 24 0x318281328231213032102183817232412130432082bab27632414031432076b9426587929782403182ba42a69765a265) = box11434_6_gram10_run0 :=
  box11434_6_gram10_run0_eq

def box11434_6_gram10 : Tree 12 := .close 24 0x318281328231213032102183817232412130432082bab27632414031432076b9426587929782403182ba42a69765a265
private theorem box11434_6_gram10_checked : box11434_6_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box11434_6_gram10_run (by decide +kernel)

def box11434_6_gram8 : Tree 12 := .split 1 0x8295 5 6 (89930292986377) box11434_6_gram9 box11434_6_gram10
private theorem box11434_6_gram8_checked : box11434_6_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_6_gram8_run box11434_6_gram8_left_eq box11434_6_gram8_right_eq box11434_6_gram9_checked box11434_6_gram10_checked

def box11434_6_gram4 : Tree 12 := .split 4 0x42a6b276a2657654 5 9 (61622394260250) box11434_6_gram5 box11434_6_gram8
private theorem box11434_6_gram4_checked : box11434_6_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_6_gram4_run box11434_6_gram4_left_eq box11434_6_gram4_right_eq box11434_6_gram5_checked box11434_6_gram8_checked

def box11434_6_gram2 : Tree 12 := .split 0 0x0 5 6 (66641564686244) box11434_6_gram3 box11434_6_gram4
private theorem box11434_6_gram2_checked : box11434_6_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_6_gram2_run box11434_6_gram2_left_eq box11434_6_gram2_right_eq box11434_6_gram3_checked box11434_6_gram4_checked

private def box11434_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram1_right.bind (run row11434Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11434_6_gram11_run0 : Option (Grid 12) := box11434_6_gram11_run0Rows.map Grid.ofRows
private theorem box11434_6_gram11_run0_eq : (box11434_6_gram1_right.bind (run row11434Orientation.signs 1 0x4031)) = box11434_6_gram11_run0 := by decide +kernel

private theorem box11434_6_gram11_run : box11434_6_gram1_right.bind (run row11434Orientation.signs 1 0x4031) = box11434_6_gram11_run0 :=
  box11434_6_gram11_run0_eq

private def box11434_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram11_run0 0 0 5 6 (66641564686244) false).map Grid.toRows)
private def box11434_6_gram11_left : Option (Grid 12) := box11434_6_gram11_leftRows.map Grid.ofRows
private theorem box11434_6_gram11_left_eq : splitChild? row11434Orientation.signs box11434_6_gram11_run0 0 0 5 6 (66641564686244) false = box11434_6_gram11_left := by decide +kernel

private def box11434_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram11_run0 0 0 5 6 (66641564686244) true).map Grid.toRows)
private def box11434_6_gram11_right : Option (Grid 12) := box11434_6_gram11_rightRows.map Grid.ofRows
private theorem box11434_6_gram11_right_eq : splitChild? row11434Orientation.signs box11434_6_gram11_run0 0 0 5 6 (66641564686244) true = box11434_6_gram11_right := by decide +kernel

private def box11434_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram11_left.bind (run row11434Orientation.signs 32 0x82312130321082bab2762183324121304320321082ba76b9b2764265218365a281729732324140312130432082ba76b9b2769765a265426565a28792324140312130432082ba76b9b2769765a265426565a232414031432042a6a26540314320))).map Grid.toRows)
private def box11434_6_gram12_run0 : Option (Grid 12) := box11434_6_gram12_run0Rows.map Grid.ofRows
private theorem box11434_6_gram12_run0_eq : (box11434_6_gram11_left.bind (run row11434Orientation.signs 32 0x82312130321082bab2762183324121304320321082ba76b9b2764265218365a281729732324140312130432082ba76b9b2769765a265426565a28792324140312130432082ba76b9b2769765a265426565a232414031432042a6a26540314320)) = box11434_6_gram12_run0 := by decide +kernel

private def box11434_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram12_run0.bind (run row11434Orientation.signs 16 0x82312130321082bab2762183324121304320321082ba76b9b2764265218365a2))).map Grid.toRows)
private def box11434_6_gram12_run32 : Option (Grid 12) := box11434_6_gram12_run32Rows.map Grid.ofRows
private theorem box11434_6_gram12_run32_eq : (box11434_6_gram12_run0.bind (run row11434Orientation.signs 16 0x82312130321082bab2762183324121304320321082ba76b9b2764265218365a2)) = box11434_6_gram12_run32 := by decide +kernel

private theorem box11434_6_gram12_run : box11434_6_gram11_left.bind (run row11434Orientation.signs 48 0x82312130321082bab2762183324121304320321082ba76b9b2764265218365a281729732324140312130432082ba76b9b2769765a265426565a28792324140312130432082ba76b9b2769765a265426565a232414031432042a6a26540314320) = box11434_6_gram12_run32 :=
  run_from_eq row11434Orientation.signs 32 16 0x82312130321082bab2762183324121304320321082ba76b9b2764265218365a281729732324140312130432082ba76b9b2769765a265426565a28792324140312130432082ba76b9b2769765a265426565a232414031432042a6a26540314320 box11434_6_gram12_run0_eq (box11434_6_gram12_run32_eq)

def box11434_6_gram12 : Tree 12 := .close 48 0x82312130321082bab2762183324121304320321082ba76b9b2764265218365a281729732324140312130432082ba76b9b2769765a265426565a28792324140312130432082ba76b9b2769765a265426565a232414031432042a6a26540314320
private theorem box11434_6_gram12_checked : box11434_6_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box11434_6_gram12_run (by decide +kernel)

private def box11434_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram11_right.bind (run row11434Orientation.signs 8 0x97b676b997b6879276b982a686959765))).map Grid.toRows)
private def box11434_6_gram13_run0 : Option (Grid 12) := box11434_6_gram13_run0Rows.map Grid.ofRows
private theorem box11434_6_gram13_run0_eq : (box11434_6_gram11_right.bind (run row11434Orientation.signs 8 0x97b676b997b6879276b982a686959765)) = box11434_6_gram13_run0 := by decide +kernel

private theorem box11434_6_gram13_run : box11434_6_gram11_right.bind (run row11434Orientation.signs 8 0x97b676b997b6879276b982a686959765) = box11434_6_gram13_run0 :=
  box11434_6_gram13_run0_eq

private def box11434_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram13_run0 0 0 5 9 (134332521046515) false).map Grid.toRows)
private def box11434_6_gram13_left : Option (Grid 12) := box11434_6_gram13_leftRows.map Grid.ofRows
private theorem box11434_6_gram13_left_eq : splitChild? row11434Orientation.signs box11434_6_gram13_run0 0 0 5 9 (134332521046515) false = box11434_6_gram13_left := by decide +kernel

private def box11434_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram13_run0 0 0 5 9 (134332521046515) true).map Grid.toRows)
private def box11434_6_gram13_right : Option (Grid 12) := box11434_6_gram13_rightRows.map Grid.ofRows
private theorem box11434_6_gram13_right_eq : splitChild? row11434Orientation.signs box11434_6_gram13_run0 0 0 5 9 (134332521046515) true = box11434_6_gram13_right := by decide +kernel

private def box11434_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram13_left.bind (run row11434Orientation.signs 13 0x76b997b642754031432076b97495427597b674954031432076b9))).map Grid.toRows)
private def box11434_6_gram14_run0 : Option (Grid 12) := box11434_6_gram14_run0Rows.map Grid.ofRows
private theorem box11434_6_gram14_run0_eq : (box11434_6_gram13_left.bind (run row11434Orientation.signs 13 0x76b997b642754031432076b97495427597b674954031432076b9)) = box11434_6_gram14_run0 := by decide +kernel

private theorem box11434_6_gram14_run : box11434_6_gram13_left.bind (run row11434Orientation.signs 13 0x76b997b642754031432076b97495427597b674954031432076b9) = box11434_6_gram14_run0 :=
  box11434_6_gram14_run0_eq

private def box11434_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram14_run0 0 0 5 6 (89930292986377) false).map Grid.toRows)
private def box11434_6_gram14_left : Option (Grid 12) := box11434_6_gram14_leftRows.map Grid.ofRows
private theorem box11434_6_gram14_left_eq : splitChild? row11434Orientation.signs box11434_6_gram14_run0 0 0 5 6 (89930292986377) false = box11434_6_gram14_left := by decide +kernel

private def box11434_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram14_run0 0 0 5 6 (89930292986377) true).map Grid.toRows)
private def box11434_6_gram14_right : Option (Grid 12) := box11434_6_gram14_rightRows.map Grid.ofRows
private theorem box11434_6_gram14_right_eq : splitChild? row11434Orientation.signs box11434_6_gram14_run0 0 0 5 6 (89930292986377) true = box11434_6_gram14_right := by decide +kernel

private def box11434_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram14_left.bind (run row11434Orientation.signs 32 0x82312130321082bab27621832130321082ba76b997b6b2762183324121304320321076b997b621838172324140312130432082bab2768792324140312130432082ba76b997b6b276426532414031432076b997b642a69765a26540314320))).map Grid.toRows)
private def box11434_6_gram15_run0 : Option (Grid 12) := box11434_6_gram15_run0Rows.map Grid.ofRows
private theorem box11434_6_gram15_run0_eq : (box11434_6_gram14_left.bind (run row11434Orientation.signs 32 0x82312130321082bab27621832130321082ba76b997b6b2762183324121304320321076b997b621838172324140312130432082bab2768792324140312130432082ba76b997b6b276426532414031432076b997b642a69765a26540314320)) = box11434_6_gram15_run0 := by decide +kernel

private def box11434_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram15_run0.bind (run row11434Orientation.signs 15 0x82312130321082bab27621832130321082ba76b997b6b276218332412130))).map Grid.toRows)
private def box11434_6_gram15_run32 : Option (Grid 12) := box11434_6_gram15_run32Rows.map Grid.ofRows
private theorem box11434_6_gram15_run32_eq : (box11434_6_gram15_run0.bind (run row11434Orientation.signs 15 0x82312130321082bab27621832130321082ba76b997b6b276218332412130)) = box11434_6_gram15_run32 := by decide +kernel

private theorem box11434_6_gram15_run : box11434_6_gram14_left.bind (run row11434Orientation.signs 47 0x82312130321082bab27621832130321082ba76b997b6b2762183324121304320321076b997b621838172324140312130432082bab2768792324140312130432082ba76b997b6b276426532414031432076b997b642a69765a26540314320) = box11434_6_gram15_run32 :=
  run_from_eq row11434Orientation.signs 32 15 0x82312130321082bab27621832130321082ba76b997b6b2762183324121304320321076b997b621838172324140312130432082bab2768792324140312130432082ba76b997b6b276426532414031432076b997b642a69765a26540314320 box11434_6_gram15_run0_eq (box11434_6_gram15_run32_eq)

def box11434_6_gram15 : Tree 12 := .close 47 0x82312130321082bab27621832130321082ba76b997b6b2762183324121304320321076b997b621838172324140312130432082bab2768792324140312130432082ba76b997b6b276426532414031432076b997b642a69765a26540314320
private theorem box11434_6_gram15_checked : box11434_6_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box11434_6_gram15_run (by decide +kernel)

private def box11434_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram14_right.bind (run row11434Orientation.signs 18 0x76527281872121308120321082ba87b976b9218782a6b8968796b276869576959765a265))).map Grid.toRows)
private def box11434_6_gram16_run0 : Option (Grid 12) := box11434_6_gram16_run0Rows.map Grid.ofRows
private theorem box11434_6_gram16_run0_eq : (box11434_6_gram14_right.bind (run row11434Orientation.signs 18 0x76527281872121308120321082ba87b976b9218782a6b8968796b276869576959765a265)) = box11434_6_gram16_run0 := by decide +kernel

private theorem box11434_6_gram16_run : box11434_6_gram14_right.bind (run row11434Orientation.signs 18 0x76527281872121308120321082ba87b976b9218782a6b8968796b276869576959765a265) = box11434_6_gram16_run0 :=
  box11434_6_gram16_run0_eq

def box11434_6_gram16 : Tree 12 := .close 18 0x76527281872121308120321082ba87b976b9218782a6b8968796b276869576959765a265
private theorem box11434_6_gram16_checked : box11434_6_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box11434_6_gram16_run (by decide +kernel)

def box11434_6_gram14 : Tree 12 := .split 13 0x76b997b642754031432076b97495427597b674954031432076b9 5 6 (89930292986377) box11434_6_gram15 box11434_6_gram16
private theorem box11434_6_gram14_checked : box11434_6_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box11434_6_gram14_run box11434_6_gram14_left_eq box11434_6_gram14_right_eq box11434_6_gram15_checked box11434_6_gram16_checked

private def box11434_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram13_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172))).map Grid.toRows)
private def box11434_6_gram17_run0 : Option (Grid 12) := box11434_6_gram17_run0Rows.map Grid.ofRows
private theorem box11434_6_gram17_run0_eq : (box11434_6_gram13_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172)) = box11434_6_gram17_run0 := by decide +kernel

private theorem box11434_6_gram17_run : box11434_6_gram13_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172) = box11434_6_gram17_run0 :=
  box11434_6_gram17_run0_eq

def box11434_6_gram17 : Tree 12 := .close 9 0x917551949154518385925392958291728172
private theorem box11434_6_gram17_checked : box11434_6_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11434_6_gram17_run (by decide +kernel)

def box11434_6_gram13 : Tree 12 := .split 8 0x97b676b997b6879276b982a686959765 5 9 (134332521046515) box11434_6_gram14 box11434_6_gram17
private theorem box11434_6_gram13_checked : box11434_6_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box11434_6_gram13_run box11434_6_gram13_left_eq box11434_6_gram13_right_eq box11434_6_gram14_checked box11434_6_gram17_checked

def box11434_6_gram11 : Tree 12 := .split 1 0x4031 5 6 (66641564686244) box11434_6_gram12 box11434_6_gram13
private theorem box11434_6_gram11_checked : box11434_6_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_6_gram11_run box11434_6_gram11_left_eq box11434_6_gram11_right_eq box11434_6_gram12_checked box11434_6_gram13_checked

def box11434_6_gram1 : Tree 12 := .split 3 0x82a642a6a265 5 9 (103180680434523) box11434_6_gram2 box11434_6_gram11
private theorem box11434_6_gram1_checked : box11434_6_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_6_gram1_run box11434_6_gram1_left_eq box11434_6_gram1_right_eq box11434_6_gram2_checked box11434_6_gram11_checked

private def box11434_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869595647654))).map Grid.toRows)
private def box11434_6_gram18_run0 : Option (Grid 12) := box11434_6_gram18_run0Rows.map Grid.ofRows
private theorem box11434_6_gram18_run0_eq : (box11434_6_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869595647654)) = box11434_6_gram18_run0 := by decide +kernel

private theorem box11434_6_gram18_run : box11434_6_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869595647654) = box11434_6_gram18_run0 :=
  box11434_6_gram18_run0_eq

private def box11434_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram18_run0 0 0 5 9 (77997531248709) false).map Grid.toRows)
private def box11434_6_gram18_left : Option (Grid 12) := box11434_6_gram18_leftRows.map Grid.ofRows
private theorem box11434_6_gram18_left_eq : splitChild? row11434Orientation.signs box11434_6_gram18_run0 0 0 5 9 (77997531248709) false = box11434_6_gram18_left := by decide +kernel

private def box11434_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram18_run0 0 0 5 9 (77997531248709) true).map Grid.toRows)
private def box11434_6_gram18_right : Option (Grid 12) := box11434_6_gram18_rightRows.map Grid.ofRows
private theorem box11434_6_gram18_right_eq : splitChild? row11434Orientation.signs box11434_6_gram18_run0 0 0 5 9 (77997531248709) true = box11434_6_gram18_right := by decide +kernel

private def box11434_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram18_left.bind (run row11434Orientation.signs 3 0x506265b98295))).map Grid.toRows)
private def box11434_6_gram19_run0 : Option (Grid 12) := box11434_6_gram19_run0Rows.map Grid.ofRows
private theorem box11434_6_gram19_run0_eq : (box11434_6_gram18_left.bind (run row11434Orientation.signs 3 0x506265b98295)) = box11434_6_gram19_run0 := by decide +kernel

private theorem box11434_6_gram19_run : box11434_6_gram18_left.bind (run row11434Orientation.signs 3 0x506265b98295) = box11434_6_gram19_run0 :=
  box11434_6_gram19_run0_eq

private def box11434_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram19_run0 0 0 5 6 (144439986085920) false).map Grid.toRows)
private def box11434_6_gram19_left : Option (Grid 12) := box11434_6_gram19_leftRows.map Grid.ofRows
private theorem box11434_6_gram19_left_eq : splitChild? row11434Orientation.signs box11434_6_gram19_run0 0 0 5 6 (144439986085920) false = box11434_6_gram19_left := by decide +kernel

private def box11434_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram19_run0 0 0 5 6 (144439986085920) true).map Grid.toRows)
private def box11434_6_gram19_right : Option (Grid 12) := box11434_6_gram19_rightRows.map Grid.ofRows
private theorem box11434_6_gram19_right_eq : splitChild? row11434Orientation.signs box11434_6_gram19_run0 0 0 5 6 (144439986085920) true = box11434_6_gram19_right := by decide +kernel

private def box11434_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram19_left.bind (run row11434Orientation.signs 5 0xb07282ba85a682a6a265))).map Grid.toRows)
private def box11434_6_gram20_run0 : Option (Grid 12) := box11434_6_gram20_run0Rows.map Grid.ofRows
private theorem box11434_6_gram20_run0_eq : (box11434_6_gram19_left.bind (run row11434Orientation.signs 5 0xb07282ba85a682a6a265)) = box11434_6_gram20_run0 := by decide +kernel

private theorem box11434_6_gram20_run : box11434_6_gram19_left.bind (run row11434Orientation.signs 5 0xb07282ba85a682a6a265) = box11434_6_gram20_run0 :=
  box11434_6_gram20_run0_eq

private def box11434_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram20_run0 0 0 5 9 (49030819667343) false).map Grid.toRows)
private def box11434_6_gram20_left : Option (Grid 12) := box11434_6_gram20_leftRows.map Grid.ofRows
private theorem box11434_6_gram20_left_eq : splitChild? row11434Orientation.signs box11434_6_gram20_run0 0 0 5 9 (49030819667343) false = box11434_6_gram20_left := by decide +kernel

private def box11434_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram20_run0 0 0 5 9 (49030819667343) true).map Grid.toRows)
private def box11434_6_gram20_right : Option (Grid 12) := box11434_6_gram20_rightRows.map Grid.ofRows
private theorem box11434_6_gram20_right_eq : splitChild? row11434Orientation.signs box11434_6_gram20_run0 0 0 5 9 (49030819667343) true = box11434_6_gram20_right := by decide +kernel

private def box11434_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram20_left.bind (run row11434Orientation.signs 1 0x8295))).map Grid.toRows)
private def box11434_6_gram21_run0 : Option (Grid 12) := box11434_6_gram21_run0Rows.map Grid.ofRows
private theorem box11434_6_gram21_run0_eq : (box11434_6_gram20_left.bind (run row11434Orientation.signs 1 0x8295)) = box11434_6_gram21_run0 := by decide +kernel

private theorem box11434_6_gram21_run : box11434_6_gram20_left.bind (run row11434Orientation.signs 1 0x8295) = box11434_6_gram21_run0 :=
  box11434_6_gram21_run0_eq

private def box11434_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram21_run0 0 0 5 6 (128829503686215) false).map Grid.toRows)
private def box11434_6_gram21_left : Option (Grid 12) := box11434_6_gram21_leftRows.map Grid.ofRows
private theorem box11434_6_gram21_left_eq : splitChild? row11434Orientation.signs box11434_6_gram21_run0 0 0 5 6 (128829503686215) false = box11434_6_gram21_left := by decide +kernel

private def box11434_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_6_gram21_run0 0 0 5 6 (128829503686215) true).map Grid.toRows)
private def box11434_6_gram21_right : Option (Grid 12) := box11434_6_gram21_rightRows.map Grid.ofRows
private theorem box11434_6_gram21_right_eq : splitChild? row11434Orientation.signs box11434_6_gram21_run0 0 0 5 6 (128829503686215) true = box11434_6_gram21_right := by decide +kernel

private def box11434_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram21_left.bind (run row11434Orientation.signs 31 0x82312130321082ba219792a6ba967295a9b297b28172a9528721b280328082bab2a692a6ba968792b082a95282bab2a692a6b085a965a95285bab596a265))).map Grid.toRows)
private def box11434_6_gram22_run0 : Option (Grid 12) := box11434_6_gram22_run0Rows.map Grid.ofRows
private theorem box11434_6_gram22_run0_eq : (box11434_6_gram21_left.bind (run row11434Orientation.signs 31 0x82312130321082ba219792a6ba967295a9b297b28172a9528721b280328082bab2a692a6ba968792b082a95282bab2a692a6b085a965a95285bab596a265)) = box11434_6_gram22_run0 := by decide +kernel

private theorem box11434_6_gram22_run : box11434_6_gram21_left.bind (run row11434Orientation.signs 31 0x82312130321082ba219792a6ba967295a9b297b28172a9528721b280328082bab2a692a6ba968792b082a95282bab2a692a6b085a965a95285bab596a265) = box11434_6_gram22_run0 :=
  box11434_6_gram22_run0_eq

def box11434_6_gram22 : Tree 12 := .close 31 0x82312130321082ba219792a6ba967295a9b297b28172a9528721b280328082bab2a692a6ba968792b082a95282bab2a692a6b085a965a95285bab596a265
private theorem box11434_6_gram22_checked : box11434_6_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11434_6_gram22_run (by decide +kernel)

private def box11434_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram21_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265))).map Grid.toRows)
private def box11434_6_gram23_run0 : Option (Grid 12) := box11434_6_gram23_run0Rows.map Grid.ofRows
private theorem box11434_6_gram23_run0_eq : (box11434_6_gram21_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265)) = box11434_6_gram23_run0 := by decide +kernel

private theorem box11434_6_gram23_run : box11434_6_gram21_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265) = box11434_6_gram23_run0 :=
  box11434_6_gram23_run0_eq

def box11434_6_gram23 : Tree 12 := .close 7 0x312021878792328082ba9765a265
private theorem box11434_6_gram23_checked : box11434_6_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11434_6_gram23_run (by decide +kernel)

def box11434_6_gram21 : Tree 12 := .split 1 0x8295 5 6 (128829503686215) box11434_6_gram22 box11434_6_gram23
private theorem box11434_6_gram21_checked : box11434_6_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_6_gram21_run box11434_6_gram21_left_eq box11434_6_gram21_right_eq box11434_6_gram22_checked box11434_6_gram23_checked

private def box11434_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram20_right.bind (run row11434Orientation.signs 11 0x31828172873282312130321021878792817282959765))).map Grid.toRows)
private def box11434_6_gram24_run0 : Option (Grid 12) := box11434_6_gram24_run0Rows.map Grid.ofRows
private theorem box11434_6_gram24_run0_eq : (box11434_6_gram20_right.bind (run row11434Orientation.signs 11 0x31828172873282312130321021878792817282959765)) = box11434_6_gram24_run0 := by decide +kernel

private theorem box11434_6_gram24_run : box11434_6_gram20_right.bind (run row11434Orientation.signs 11 0x31828172873282312130321021878792817282959765) = box11434_6_gram24_run0 :=
  box11434_6_gram24_run0_eq

def box11434_6_gram24 : Tree 12 := .close 11 0x31828172873282312130321021878792817282959765
private theorem box11434_6_gram24_checked : box11434_6_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box11434_6_gram24_run (by decide +kernel)

def box11434_6_gram20 : Tree 12 := .split 5 0xb07282ba85a682a6a265 5 9 (49030819667343) box11434_6_gram21 box11434_6_gram24
private theorem box11434_6_gram20_checked : box11434_6_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box11434_6_gram20_run box11434_6_gram20_left_eq box11434_6_gram20_right_eq box11434_6_gram21_checked box11434_6_gram24_checked

private def box11434_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram19_right.bind (run row11434Orientation.signs 7 0x31202187879282ba82a69765a265))).map Grid.toRows)
private def box11434_6_gram25_run0 : Option (Grid 12) := box11434_6_gram25_run0Rows.map Grid.ofRows
private theorem box11434_6_gram25_run0_eq : (box11434_6_gram19_right.bind (run row11434Orientation.signs 7 0x31202187879282ba82a69765a265)) = box11434_6_gram25_run0 := by decide +kernel

private theorem box11434_6_gram25_run : box11434_6_gram19_right.bind (run row11434Orientation.signs 7 0x31202187879282ba82a69765a265) = box11434_6_gram25_run0 :=
  box11434_6_gram25_run0_eq

def box11434_6_gram25 : Tree 12 := .close 7 0x31202187879282ba82a69765a265
private theorem box11434_6_gram25_checked : box11434_6_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box11434_6_gram25_run (by decide +kernel)

def box11434_6_gram19 : Tree 12 := .split 3 0x506265b98295 5 6 (144439986085920) box11434_6_gram20 box11434_6_gram25
private theorem box11434_6_gram19_checked : box11434_6_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box11434_6_gram19_run box11434_6_gram19_left_eq box11434_6_gram19_right_eq box11434_6_gram20_checked box11434_6_gram25_checked

private def box11434_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_6_gram18_right.bind (run row11434Orientation.signs 25 0x8321823021308120321082baa2b8218782a6b276a26587928172827182ba87b976b965b9a2b882b682a686959765a2656592))).map Grid.toRows)
private def box11434_6_gram26_run0 : Option (Grid 12) := box11434_6_gram26_run0Rows.map Grid.ofRows
private theorem box11434_6_gram26_run0_eq : (box11434_6_gram18_right.bind (run row11434Orientation.signs 25 0x8321823021308120321082baa2b8218782a6b276a26587928172827182ba87b976b965b9a2b882b682a686959765a2656592)) = box11434_6_gram26_run0 := by decide +kernel

private theorem box11434_6_gram26_run : box11434_6_gram18_right.bind (run row11434Orientation.signs 25 0x8321823021308120321082baa2b8218782a6b276a26587928172827182ba87b976b965b9a2b882b682a686959765a2656592) = box11434_6_gram26_run0 :=
  box11434_6_gram26_run0_eq

def box11434_6_gram26 : Tree 12 := .close 25 0x8321823021308120321082baa2b8218782a6b276a26587928172827182ba87b976b965b9a2b882b682a686959765a2656592
private theorem box11434_6_gram26_checked : box11434_6_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box11434_6_gram26_run (by decide +kernel)

def box11434_6_gram18 : Tree 12 := .split 5 0x97b6b276869595647654 5 9 (77997531248709) box11434_6_gram19 box11434_6_gram26
private theorem box11434_6_gram18_checked : box11434_6_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_6_gram18_run box11434_6_gram18_left_eq box11434_6_gram18_right_eq box11434_6_gram19_checked box11434_6_gram26_checked

def box11434_6_gram0 : Tree 12 := .split 4 0x213086ba60723270 5 6 (113219021286510) box11434_6_gram1 box11434_6_gram18
private theorem box11434_6_gram0_checked : box11434_6_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_6_start = true :=
  Tree.checkToFrom_split_eq box11434_6_gram0_run box11434_6_gram0_left_eq box11434_6_gram0_right_eq box11434_6_gram1_checked box11434_6_gram18_checked

def box11434_6 : CoherenceTree 12 := .box box11434_6_gram0

theorem box11434_6_checked : box11434_6.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11434_6_gram0)
    box11434_6_start_eq box11434_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
