module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11434_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11434_9_start : Option (Grid 12) := box11434_9_startRows.map Grid.ofRows
private theorem box11434_9_start_eq : (some (angleStart row11434Pattern row11434Cuts (207112806300908, 207482242207841))) = box11434_9_start := by decide +kernel

private def box11434_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_start.bind (run row11434Orientation.signs 5 0x213086ba937260723270))).map Grid.toRows)
private def box11434_9_gram0_run0 : Option (Grid 12) := box11434_9_gram0_run0Rows.map Grid.ofRows
private theorem box11434_9_gram0_run0_eq : (box11434_9_start.bind (run row11434Orientation.signs 5 0x213086ba937260723270)) = box11434_9_gram0_run0 := by decide +kernel

private theorem box11434_9_gram0_run : box11434_9_start.bind (run row11434Orientation.signs 5 0x213086ba937260723270) = box11434_9_gram0_run0 :=
  box11434_9_gram0_run0_eq

private def box11434_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram0_run0 0 0 5 6 (113967570639594) false).map Grid.toRows)
private def box11434_9_gram0_left : Option (Grid 12) := box11434_9_gram0_leftRows.map Grid.ofRows
private theorem box11434_9_gram0_left_eq : splitChild? row11434Orientation.signs box11434_9_gram0_run0 0 0 5 6 (113967570639594) false = box11434_9_gram0_left := by decide +kernel

private def box11434_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram0_run0 0 0 5 6 (113967570639594) true).map Grid.toRows)
private def box11434_9_gram0_right : Option (Grid 12) := box11434_9_gram0_rightRows.map Grid.ofRows
private theorem box11434_9_gram0_right_eq : splitChild? row11434Orientation.signs box11434_9_gram0_run0 0 0 5 6 (113967570639594) true = box11434_9_gram0_right := by decide +kernel

private def box11434_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box11434_9_gram1_run0 : Option (Grid 12) := box11434_9_gram1_run0Rows.map Grid.ofRows
private theorem box11434_9_gram1_run0_eq : (box11434_9_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265)) = box11434_9_gram1_run0 := by decide +kernel

private theorem box11434_9_gram1_run : box11434_9_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265) = box11434_9_gram1_run0 :=
  box11434_9_gram1_run0_eq

private def box11434_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram1_run0 0 0 5 9 (100620277256951) false).map Grid.toRows)
private def box11434_9_gram1_left : Option (Grid 12) := box11434_9_gram1_leftRows.map Grid.ofRows
private theorem box11434_9_gram1_left_eq : splitChild? row11434Orientation.signs box11434_9_gram1_run0 0 0 5 9 (100620277256951) false = box11434_9_gram1_left := by decide +kernel

private def box11434_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram1_run0 0 0 5 9 (100620277256951) true).map Grid.toRows)
private def box11434_9_gram1_right : Option (Grid 12) := box11434_9_gram1_rightRows.map Grid.ofRows
private theorem box11434_9_gram1_right_eq : splitChild? row11434Orientation.signs box11434_9_gram1_run0 0 0 5 9 (100620277256951) true = box11434_9_gram1_right := by decide +kernel

private theorem box11434_9_gram2_run : box11434_9_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_9_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_9_gram1_left

private def box11434_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram1_left 0 0 5 6 (68642488750754) false).map Grid.toRows)
private def box11434_9_gram2_left : Option (Grid 12) := box11434_9_gram2_leftRows.map Grid.ofRows
private theorem box11434_9_gram2_left_eq : splitChild? row11434Orientation.signs box11434_9_gram1_left 0 0 5 6 (68642488750754) false = box11434_9_gram2_left := by decide +kernel

private def box11434_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram1_left 0 0 5 6 (68642488750754) true).map Grid.toRows)
private def box11434_9_gram2_right : Option (Grid 12) := box11434_9_gram2_rightRows.map Grid.ofRows
private theorem box11434_9_gram2_right_eq : splitChild? row11434Orientation.signs box11434_9_gram1_left 0 0 5 6 (68642488750754) true = box11434_9_gram2_right := by decide +kernel

private def box11434_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram2_left.bind (run row11434Orientation.signs 7 0xa562a652a26565a2a26565a2a265))).map Grid.toRows)
private def box11434_9_gram3_run0 : Option (Grid 12) := box11434_9_gram3_run0Rows.map Grid.ofRows
private theorem box11434_9_gram3_run0_eq : (box11434_9_gram2_left.bind (run row11434Orientation.signs 7 0xa562a652a26565a2a26565a2a265)) = box11434_9_gram3_run0 := by decide +kernel

private theorem box11434_9_gram3_run : box11434_9_gram2_left.bind (run row11434Orientation.signs 7 0xa562a652a26565a2a26565a2a265) = box11434_9_gram3_run0 :=
  box11434_9_gram3_run0_eq

def box11434_9_gram3 : Tree 12 := .close 7 0xa562a652a26565a2a26565a2a265
private theorem box11434_9_gram3_checked : box11434_9_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_9_gram3_run (by decide +kernel)

private def box11434_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram2_right.bind (run row11434Orientation.signs 1 0xb276))).map Grid.toRows)
private def box11434_9_gram4_run0 : Option (Grid 12) := box11434_9_gram4_run0Rows.map Grid.ofRows
private theorem box11434_9_gram4_run0_eq : (box11434_9_gram2_right.bind (run row11434Orientation.signs 1 0xb276)) = box11434_9_gram4_run0 := by decide +kernel

private theorem box11434_9_gram4_run : box11434_9_gram2_right.bind (run row11434Orientation.signs 1 0xb276) = box11434_9_gram4_run0 :=
  box11434_9_gram4_run0_eq

private def box11434_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram4_run0 0 0 5 9 (61968842059432) false).map Grid.toRows)
private def box11434_9_gram4_left : Option (Grid 12) := box11434_9_gram4_leftRows.map Grid.ofRows
private theorem box11434_9_gram4_left_eq : splitChild? row11434Orientation.signs box11434_9_gram4_run0 0 0 5 9 (61968842059432) false = box11434_9_gram4_left := by decide +kernel

private def box11434_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram4_run0 0 0 5 9 (61968842059432) true).map Grid.toRows)
private def box11434_9_gram4_right : Option (Grid 12) := box11434_9_gram4_rightRows.map Grid.ofRows
private theorem box11434_9_gram4_right_eq : splitChild? row11434Orientation.signs box11434_9_gram4_run0 0 0 5 9 (61968842059432) true = box11434_9_gram4_right := by decide +kernel

private theorem box11434_9_gram5_run : box11434_9_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_9_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_9_gram4_left

private def box11434_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram4_left 0 0 5 6 (91305029695174) false).map Grid.toRows)
private def box11434_9_gram5_left : Option (Grid 12) := box11434_9_gram5_leftRows.map Grid.ofRows
private theorem box11434_9_gram5_left_eq : splitChild? row11434Orientation.signs box11434_9_gram4_left 0 0 5 6 (91305029695174) false = box11434_9_gram5_left := by decide +kernel

private def box11434_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram4_left 0 0 5 6 (91305029695174) true).map Grid.toRows)
private def box11434_9_gram5_right : Option (Grid 12) := box11434_9_gram5_rightRows.map Grid.ofRows
private theorem box11434_9_gram5_right_eq : splitChild? row11434Orientation.signs box11434_9_gram4_left 0 0 5 6 (91305029695174) true = box11434_9_gram5_right := by decide +kernel

private def box11434_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram5_left.bind (run row11434Orientation.signs 20 0x3241403121304320324140312130432032414031213043203241403143204265a952403142a6a265))).map Grid.toRows)
private def box11434_9_gram6_run0 : Option (Grid 12) := box11434_9_gram6_run0Rows.map Grid.ofRows
private theorem box11434_9_gram6_run0_eq : (box11434_9_gram5_left.bind (run row11434Orientation.signs 20 0x3241403121304320324140312130432032414031213043203241403143204265a952403142a6a265)) = box11434_9_gram6_run0 := by decide +kernel

private theorem box11434_9_gram6_run : box11434_9_gram5_left.bind (run row11434Orientation.signs 20 0x3241403121304320324140312130432032414031213043203241403143204265a952403142a6a265) = box11434_9_gram6_run0 :=
  box11434_9_gram6_run0_eq

private def box11434_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram6_run0 0 0 5 9 (42643124460673) false).map Grid.toRows)
private def box11434_9_gram6_left : Option (Grid 12) := box11434_9_gram6_leftRows.map Grid.ofRows
private theorem box11434_9_gram6_left_eq : splitChild? row11434Orientation.signs box11434_9_gram6_run0 0 0 5 9 (42643124460673) false = box11434_9_gram6_left := by decide +kernel

private def box11434_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram6_run0 0 0 5 9 (42643124460673) true).map Grid.toRows)
private def box11434_9_gram6_right : Option (Grid 12) := box11434_9_gram6_rightRows.map Grid.ofRows
private theorem box11434_9_gram6_right_eq : splitChild? row11434Orientation.signs box11434_9_gram6_run0 0 0 5 9 (42643124460673) true = box11434_9_gram6_right := by decide +kernel

private def box11434_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram6_left.bind (run row11434Orientation.signs 32 0x82312130321082baa29821838132823121303210218381723241823121402130432082bab29587928172324140314021213082ba92a6ba96b596a965324121304320))).map Grid.toRows)
private def box11434_9_gram7_run0 : Option (Grid 12) := box11434_9_gram7_run0Rows.map Grid.ofRows
private theorem box11434_9_gram7_run0_eq : (box11434_9_gram6_left.bind (run row11434Orientation.signs 32 0x82312130321082baa29821838132823121303210218381723241823121402130432082bab29587928172324140314021213082ba92a6ba96b596a965324121304320)) = box11434_9_gram7_run0 := by decide +kernel

private def box11434_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram7_run0.bind (run row11434Orientation.signs 1 0x8231))).map Grid.toRows)
private def box11434_9_gram7_run32 : Option (Grid 12) := box11434_9_gram7_run32Rows.map Grid.ofRows
private theorem box11434_9_gram7_run32_eq : (box11434_9_gram7_run0.bind (run row11434Orientation.signs 1 0x8231)) = box11434_9_gram7_run32 := by decide +kernel

private theorem box11434_9_gram7_run : box11434_9_gram6_left.bind (run row11434Orientation.signs 33 0x82312130321082baa29821838132823121303210218381723241823121402130432082bab29587928172324140314021213082ba92a6ba96b596a965324121304320) = box11434_9_gram7_run32 :=
  run_from_eq row11434Orientation.signs 32 1 0x82312130321082baa29821838132823121303210218381723241823121402130432082bab29587928172324140314021213082ba92a6ba96b596a965324121304320 box11434_9_gram7_run0_eq (box11434_9_gram7_run32_eq)

def box11434_9_gram7 : Tree 12 := .close 33 0x82312130321082baa29821838132823121303210218381723241823121402130432082bab29587928172324140314021213082ba92a6ba96b596a965324121304320
private theorem box11434_9_gram7_checked : box11434_9_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box11434_9_gram7_run (by decide +kernel)

private def box11434_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram6_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082baa2982183813282312130321021838172324182312130432082bab295429587928172324140312130432082ba92a6ba96b5964295a96592653241403121304320))).map Grid.toRows)
private def box11434_9_gram8_run0 : Option (Grid 12) := box11434_9_gram8_run0Rows.map Grid.ofRows
private theorem box11434_9_gram8_run0_eq : (box11434_9_gram6_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082baa2982183813282312130321021838172324182312130432082bab295429587928172324140312130432082ba92a6ba96b5964295a96592653241403121304320)) = box11434_9_gram8_run0 := by decide +kernel

private def box11434_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram8_run0.bind (run row11434Orientation.signs 6 0x3182813282312130321082ba))).map Grid.toRows)
private def box11434_9_gram8_run32 : Option (Grid 12) := box11434_9_gram8_run32Rows.map Grid.ofRows
private theorem box11434_9_gram8_run32_eq : (box11434_9_gram8_run0.bind (run row11434Orientation.signs 6 0x3182813282312130321082ba)) = box11434_9_gram8_run32 := by decide +kernel

private theorem box11434_9_gram8_run : box11434_9_gram6_right.bind (run row11434Orientation.signs 38 0x3182813282312130321082baa2982183813282312130321021838172324182312130432082bab295429587928172324140312130432082ba92a6ba96b5964295a96592653241403121304320) = box11434_9_gram8_run32 :=
  run_from_eq row11434Orientation.signs 32 6 0x3182813282312130321082baa2982183813282312130321021838172324182312130432082bab295429587928172324140312130432082ba92a6ba96b5964295a96592653241403121304320 box11434_9_gram8_run0_eq (box11434_9_gram8_run32_eq)

def box11434_9_gram8 : Tree 12 := .close 38 0x3182813282312130321082baa2982183813282312130321021838172324182312130432082bab295429587928172324140312130432082ba92a6ba96b5964295a96592653241403121304320
private theorem box11434_9_gram8_checked : box11434_9_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram8_run (by decide +kernel)

def box11434_9_gram6 : Tree 12 := .split 20 0x3241403121304320324140312130432032414031213043203241403143204265a952403142a6a265 5 9 (42643124460673) box11434_9_gram7 box11434_9_gram8
private theorem box11434_9_gram6_checked : box11434_9_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram6_run box11434_9_gram6_left_eq box11434_9_gram6_right_eq box11434_9_gram7_checked box11434_9_gram8_checked

private def box11434_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram5_right.bind (run row11434Orientation.signs 4 0x403182ba42a6a265))).map Grid.toRows)
private def box11434_9_gram9_run0 : Option (Grid 12) := box11434_9_gram9_run0Rows.map Grid.ofRows
private theorem box11434_9_gram9_run0_eq : (box11434_9_gram5_right.bind (run row11434Orientation.signs 4 0x403182ba42a6a265)) = box11434_9_gram9_run0 := by decide +kernel

private theorem box11434_9_gram9_run : box11434_9_gram5_right.bind (run row11434Orientation.signs 4 0x403182ba42a6a265) = box11434_9_gram9_run0 :=
  box11434_9_gram9_run0_eq

private def box11434_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram9_run0 0 0 5 9 (42643124460673) false).map Grid.toRows)
private def box11434_9_gram9_left : Option (Grid 12) := box11434_9_gram9_leftRows.map Grid.ofRows
private theorem box11434_9_gram9_left_eq : splitChild? row11434Orientation.signs box11434_9_gram9_run0 0 0 5 9 (42643124460673) false = box11434_9_gram9_left := by decide +kernel

private def box11434_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram9_run0 0 0 5 9 (42643124460673) true).map Grid.toRows)
private def box11434_9_gram9_right : Option (Grid 12) := box11434_9_gram9_rightRows.map Grid.ofRows
private theorem box11434_9_gram9_right_eq : splitChild? row11434Orientation.signs box11434_9_gram9_run0 0 0 5 9 (42643124460673) true = box11434_9_gram9_right := by decide +kernel

private def box11434_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram9_left.bind (run row11434Orientation.signs 2 0x8792a952))).map Grid.toRows)
private def box11434_9_gram10_run0 : Option (Grid 12) := box11434_9_gram10_run0Rows.map Grid.ofRows
private theorem box11434_9_gram10_run0_eq : (box11434_9_gram9_left.bind (run row11434Orientation.signs 2 0x8792a952)) = box11434_9_gram10_run0 := by decide +kernel

private theorem box11434_9_gram10_run : box11434_9_gram9_left.bind (run row11434Orientation.signs 2 0x8792a952) = box11434_9_gram10_run0 :=
  box11434_9_gram10_run0_eq

private def box11434_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram10_run0 0 0 5 6 (102636300167384) false).map Grid.toRows)
private def box11434_9_gram10_left : Option (Grid 12) := box11434_9_gram10_leftRows.map Grid.ofRows
private theorem box11434_9_gram10_left_eq : splitChild? row11434Orientation.signs box11434_9_gram10_run0 0 0 5 6 (102636300167384) false = box11434_9_gram10_left := by decide +kernel

private def box11434_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram10_run0 0 0 5 6 (102636300167384) true).map Grid.toRows)
private def box11434_9_gram10_right : Option (Grid 12) := box11434_9_gram10_rightRows.map Grid.ofRows
private theorem box11434_9_gram10_right_eq : splitChild? row11434Orientation.signs box11434_9_gram10_run0 0 0 5 6 (102636300167384) true = box11434_9_gram10_right := by decide +kernel

private def box11434_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram10_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265))).map Grid.toRows)
private def box11434_9_gram11_run0 : Option (Grid 12) := box11434_9_gram11_run0Rows.map Grid.ofRows
private theorem box11434_9_gram11_run0_eq : (box11434_9_gram10_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265)) = box11434_9_gram11_run0 := by decide +kernel

private theorem box11434_9_gram11_run : box11434_9_gram10_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265) = box11434_9_gram11_run0 :=
  box11434_9_gram11_run0_eq

def box11434_9_gram11 : Tree 12 := .close 13 0x823121303210218381723241432082bab2a6ba96a965a2654265
private theorem box11434_9_gram11_checked : box11434_9_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11434_9_gram11_run (by decide +kernel)

private def box11434_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram10_right.bind (run row11434Orientation.signs 17 0x31202183817232412130432082baba96b29532414031432092a6b596a965a2654265))).map Grid.toRows)
private def box11434_9_gram12_run0 : Option (Grid 12) := box11434_9_gram12_run0Rows.map Grid.ofRows
private theorem box11434_9_gram12_run0_eq : (box11434_9_gram10_right.bind (run row11434Orientation.signs 17 0x31202183817232412130432082baba96b29532414031432092a6b596a965a2654265)) = box11434_9_gram12_run0 := by decide +kernel

private theorem box11434_9_gram12_run : box11434_9_gram10_right.bind (run row11434Orientation.signs 17 0x31202183817232412130432082baba96b29532414031432092a6b596a965a2654265) = box11434_9_gram12_run0 :=
  box11434_9_gram12_run0_eq

def box11434_9_gram12 : Tree 12 := .close 17 0x31202183817232412130432082baba96b29532414031432092a6b596a965a2654265
private theorem box11434_9_gram12_checked : box11434_9_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram12_run (by decide +kernel)

def box11434_9_gram10 : Tree 12 := .split 2 0x8792a952 5 6 (102636300167384) box11434_9_gram11 box11434_9_gram12
private theorem box11434_9_gram10_checked : box11434_9_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram10_run box11434_9_gram10_left_eq box11434_9_gram10_right_eq box11434_9_gram11_checked box11434_9_gram12_checked

private def box11434_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram9_right.bind (run row11434Orientation.signs 3 0x87928592a952))).map Grid.toRows)
private def box11434_9_gram13_run0 : Option (Grid 12) := box11434_9_gram13_run0Rows.map Grid.ofRows
private theorem box11434_9_gram13_run0_eq : (box11434_9_gram9_right.bind (run row11434Orientation.signs 3 0x87928592a952)) = box11434_9_gram13_run0 := by decide +kernel

private theorem box11434_9_gram13_run : box11434_9_gram9_right.bind (run row11434Orientation.signs 3 0x87928592a952) = box11434_9_gram13_run0 :=
  box11434_9_gram13_run0_eq

private def box11434_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram13_run0 0 0 5 6 (102636300167384) false).map Grid.toRows)
private def box11434_9_gram13_left : Option (Grid 12) := box11434_9_gram13_leftRows.map Grid.ofRows
private theorem box11434_9_gram13_left_eq : splitChild? row11434Orientation.signs box11434_9_gram13_run0 0 0 5 6 (102636300167384) false = box11434_9_gram13_left := by decide +kernel

private def box11434_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram13_run0 0 0 5 6 (102636300167384) true).map Grid.toRows)
private def box11434_9_gram13_right : Option (Grid 12) := box11434_9_gram13_rightRows.map Grid.ofRows
private theorem box11434_9_gram13_right_eq : splitChild? row11434Orientation.signs box11434_9_gram13_run0 0 0 5 6 (102636300167384) true = box11434_9_gram13_right := by decide +kernel

private def box11434_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram13_left.bind (run row11434Orientation.signs 32 0x932121309120321090a821838172a06232412130432082bab29542956085908393825082504232414031432086ba85ba82ba86a992a6ba96b5964295a965a26592654265))).map Grid.toRows)
private def box11434_9_gram14_run0 : Option (Grid 12) := box11434_9_gram14_run0Rows.map Grid.ofRows
private theorem box11434_9_gram14_run0_eq : (box11434_9_gram13_left.bind (run row11434Orientation.signs 32 0x932121309120321090a821838172a06232412130432082bab29542956085908393825082504232414031432086ba85ba82ba86a992a6ba96b5964295a965a26592654265)) = box11434_9_gram14_run0 := by decide +kernel

private def box11434_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram14_run0.bind (run row11434Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box11434_9_gram14_run32 : Option (Grid 12) := box11434_9_gram14_run32Rows.map Grid.ofRows
private theorem box11434_9_gram14_run32_eq : (box11434_9_gram14_run0.bind (run row11434Orientation.signs 2 0x93212130)) = box11434_9_gram14_run32 := by decide +kernel

private theorem box11434_9_gram14_run : box11434_9_gram13_left.bind (run row11434Orientation.signs 34 0x932121309120321090a821838172a06232412130432082bab29542956085908393825082504232414031432086ba85ba82ba86a992a6ba96b5964295a965a26592654265) = box11434_9_gram14_run32 :=
  run_from_eq row11434Orientation.signs 32 2 0x932121309120321090a821838172a06232412130432082bab29542956085908393825082504232414031432086ba85ba82ba86a992a6ba96b5964295a965a26592654265 box11434_9_gram14_run0_eq (box11434_9_gram14_run32_eq)

def box11434_9_gram14 : Tree 12 := .close 34 0x932121309120321090a821838172a06232412130432082bab29542956085908393825082504232414031432086ba85ba82ba86a992a6ba96b5964295a965a26592654265
private theorem box11434_9_gram14_checked : box11434_9_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box11434_9_gram14_run (by decide +kernel)

private def box11434_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram13_right.bind (run row11434Orientation.signs 16 0x823121303210218381723241432082baba96b2764295a965a265926542657654))).map Grid.toRows)
private def box11434_9_gram15_run0 : Option (Grid 12) := box11434_9_gram15_run0Rows.map Grid.ofRows
private theorem box11434_9_gram15_run0_eq : (box11434_9_gram13_right.bind (run row11434Orientation.signs 16 0x823121303210218381723241432082baba96b2764295a965a265926542657654)) = box11434_9_gram15_run0 := by decide +kernel

private theorem box11434_9_gram15_run : box11434_9_gram13_right.bind (run row11434Orientation.signs 16 0x823121303210218381723241432082baba96b2764295a965a265926542657654) = box11434_9_gram15_run0 :=
  box11434_9_gram15_run0_eq

def box11434_9_gram15 : Tree 12 := .close 16 0x823121303210218381723241432082baba96b2764295a965a265926542657654
private theorem box11434_9_gram15_checked : box11434_9_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram15_run (by decide +kernel)

def box11434_9_gram13 : Tree 12 := .split 3 0x87928592a952 5 6 (102636300167384) box11434_9_gram14 box11434_9_gram15
private theorem box11434_9_gram13_checked : box11434_9_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box11434_9_gram13_run box11434_9_gram13_left_eq box11434_9_gram13_right_eq box11434_9_gram14_checked box11434_9_gram15_checked

def box11434_9_gram9 : Tree 12 := .split 4 0x403182ba42a6a265 5 9 (42643124460673) box11434_9_gram10 box11434_9_gram13
private theorem box11434_9_gram9_checked : box11434_9_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box11434_9_gram9_run box11434_9_gram9_left_eq box11434_9_gram9_right_eq box11434_9_gram10_checked box11434_9_gram13_checked

def box11434_9_gram5 : Tree 12 := .split 0 0x0 5 6 (91305029695174) box11434_9_gram6 box11434_9_gram9
private theorem box11434_9_gram5_checked : box11434_9_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram5_run box11434_9_gram5_left_eq box11434_9_gram5_right_eq box11434_9_gram6_checked box11434_9_gram9_checked

private theorem box11434_9_gram16_run : box11434_9_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_9_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_9_gram4_right

private def box11434_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram4_right 0 0 5 6 (91305029695174) false).map Grid.toRows)
private def box11434_9_gram16_left : Option (Grid 12) := box11434_9_gram16_leftRows.map Grid.ofRows
private theorem box11434_9_gram16_left_eq : splitChild? row11434Orientation.signs box11434_9_gram4_right 0 0 5 6 (91305029695174) false = box11434_9_gram16_left := by decide +kernel

private def box11434_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram4_right 0 0 5 6 (91305029695174) true).map Grid.toRows)
private def box11434_9_gram16_right : Option (Grid 12) := box11434_9_gram16_rightRows.map Grid.ofRows
private theorem box11434_9_gram16_right_eq : splitChild? row11434Orientation.signs box11434_9_gram4_right 0 0 5 6 (91305029695174) true = box11434_9_gram16_right := by decide +kernel

private def box11434_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram16_left.bind (run row11434Orientation.signs 27 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403143204265403142a6a265))).map Grid.toRows)
private def box11434_9_gram17_run0 : Option (Grid 12) := box11434_9_gram17_run0Rows.map Grid.ofRows
private theorem box11434_9_gram17_run0_eq : (box11434_9_gram16_left.bind (run row11434Orientation.signs 27 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403143204265403142a6a265)) = box11434_9_gram17_run0 := by decide +kernel

private theorem box11434_9_gram17_run : box11434_9_gram16_left.bind (run row11434Orientation.signs 27 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403143204265403142a6a265) = box11434_9_gram17_run0 :=
  box11434_9_gram17_run0_eq

private def box11434_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram17_run0 0 0 5 9 (81294559658191) false).map Grid.toRows)
private def box11434_9_gram17_left : Option (Grid 12) := box11434_9_gram17_leftRows.map Grid.ofRows
private theorem box11434_9_gram17_left_eq : splitChild? row11434Orientation.signs box11434_9_gram17_run0 0 0 5 9 (81294559658191) false = box11434_9_gram17_left := by decide +kernel

private def box11434_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram17_run0 0 0 5 9 (81294559658191) true).map Grid.toRows)
private def box11434_9_gram17_right : Option (Grid 12) := box11434_9_gram17_rightRows.map Grid.ofRows
private theorem box11434_9_gram17_right_eq : splitChild? row11434Orientation.signs box11434_9_gram17_run0 0 0 5 9 (81294559658191) true = box11434_9_gram17_right := by decide +kernel

private def box11434_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram17_left.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321051942183615291322130321082bab27676955194218393828172873291323241823121402130432082bab27697b576548792917281723241403140212130432082bab596b2767695749564954295926597323241403121304320))).map Grid.toRows)
private def box11434_9_gram18_run0 : Option (Grid 12) := box11434_9_gram18_run0Rows.map Grid.ofRows
private theorem box11434_9_gram18_run0_eq : (box11434_9_gram17_left.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321051942183615291322130321082bab27676955194218393828172873291323241823121402130432082bab27697b576548792917281723241403140212130432082bab596b2767695749564954295926597323241403121304320)) = box11434_9_gram18_run0 := by decide +kernel

private def box11434_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram18_run0.bind (run row11434Orientation.signs 24 0x3182813282312130321082bab276218376512130321051942183615291322130321082bab27676955194218393828172))).map Grid.toRows)
private def box11434_9_gram18_run32 : Option (Grid 12) := box11434_9_gram18_run32Rows.map Grid.ofRows
private theorem box11434_9_gram18_run32_eq : (box11434_9_gram18_run0.bind (run row11434Orientation.signs 24 0x3182813282312130321082bab276218376512130321051942183615291322130321082bab27676955194218393828172)) = box11434_9_gram18_run32 := by decide +kernel

private theorem box11434_9_gram18_run : box11434_9_gram17_left.bind (run row11434Orientation.signs 56 0x3182813282312130321082bab276218376512130321051942183615291322130321082bab27676955194218393828172873291323241823121402130432082bab27697b576548792917281723241403140212130432082bab596b2767695749564954295926597323241403121304320) = box11434_9_gram18_run32 :=
  run_from_eq row11434Orientation.signs 32 24 0x3182813282312130321082bab276218376512130321051942183615291322130321082bab27676955194218393828172873291323241823121402130432082bab27697b576548792917281723241403140212130432082bab596b2767695749564954295926597323241403121304320 box11434_9_gram18_run0_eq (box11434_9_gram18_run32_eq)

def box11434_9_gram18 : Tree 12 := .close 56 0x3182813282312130321082bab276218376512130321051942183615291322130321082bab27676955194218393828172873291323241823121402130432082bab27697b576548792917281723241403140212130432082bab596b2767695749564954295926597323241403121304320
private theorem box11434_9_gram18_checked : box11434_9_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box11434_9_gram18_run (by decide +kernel)

private def box11434_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram17_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321082bab27651942183938261529132765182312130321082bab276519421832130321082ba76b9b27621839382817261529732913232412130432082ba76b9b27651948792973291323241403121402130432076b94265938293729732324140312130432082bab2767695649582959765))).map Grid.toRows)
private def box11434_9_gram19_run0 : Option (Grid 12) := box11434_9_gram19_run0Rows.map Grid.ofRows
private theorem box11434_9_gram19_run0_eq : (box11434_9_gram17_right.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321082bab27651942183938261529132765182312130321082bab276519421832130321082ba76b9b27621839382817261529732913232412130432082ba76b9b27651948792973291323241403121402130432076b94265938293729732324140312130432082bab2767695649582959765)) = box11434_9_gram19_run0 := by decide +kernel

private def box11434_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram19_run0.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321082bab27651942183938261529132765182312130321082bab276519421832130321082ba76b9b2762183938281726152))).map Grid.toRows)
private def box11434_9_gram19_run32 : Option (Grid 12) := box11434_9_gram19_run32Rows.map Grid.ofRows
private theorem box11434_9_gram19_run32_eq : (box11434_9_gram19_run0.bind (run row11434Orientation.signs 32 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321082bab27651942183938261529132765182312130321082bab276519421832130321082ba76b9b2762183938281726152)) = box11434_9_gram19_run32 := by decide +kernel

private def box11434_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram19_run32.bind (run row11434Orientation.signs 12 0x3182813282312130321082bab276218376512130321082ba))).map Grid.toRows)
private def box11434_9_gram19_run64 : Option (Grid 12) := box11434_9_gram19_run64Rows.map Grid.ofRows
private theorem box11434_9_gram19_run64_eq : (box11434_9_gram19_run32.bind (run row11434Orientation.signs 12 0x3182813282312130321082bab276218376512130321082ba)) = box11434_9_gram19_run64 := by decide +kernel

private theorem box11434_9_gram19_run : box11434_9_gram17_right.bind (run row11434Orientation.signs 76 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321082bab27651942183938261529132765182312130321082bab276519421832130321082ba76b9b27621839382817261529732913232412130432082ba76b9b27651948792973291323241403121402130432076b94265938293729732324140312130432082bab2767695649582959765) = box11434_9_gram19_run64 :=
  run_from_eq row11434Orientation.signs 32 44 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321082bab27651942183938261529132765182312130321082bab276519421832130321082ba76b9b27621839382817261529732913232412130432082ba76b9b27651948792973291323241403121402130432076b94265938293729732324140312130432082bab2767695649582959765 box11434_9_gram19_run0_eq (run_from_eq row11434Orientation.signs 32 12 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321082bab27651942183938261529132765182312130321082bab276519421832130321082ba76b9b2762183938281726152 box11434_9_gram19_run32_eq (box11434_9_gram19_run64_eq))

def box11434_9_gram19 : Tree 12 := .close 76 0x3182813282312130321082bab276218376512130321082bab276519421836152913276512130321082bab27651942183938261529132765182312130321082bab276519421832130321082ba76b9b27621839382817261529732913232412130432082ba76b9b27651948792973291323241403121402130432076b94265938293729732324140312130432082bab2767695649582959765
private theorem box11434_9_gram19_checked : box11434_9_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram19_run (by decide +kernel)

def box11434_9_gram17 : Tree 12 := .split 27 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403143204265403142a6a265 5 9 (81294559658191) box11434_9_gram18 box11434_9_gram19
private theorem box11434_9_gram17_checked : box11434_9_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram17_run box11434_9_gram17_left_eq box11434_9_gram17_right_eq box11434_9_gram18_checked box11434_9_gram19_checked

private def box11434_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram16_right.bind (run row11434Orientation.signs 8 0x9782403182ba437142a697657465a265))).map Grid.toRows)
private def box11434_9_gram20_run0 : Option (Grid 12) := box11434_9_gram20_run0Rows.map Grid.ofRows
private theorem box11434_9_gram20_run0_eq : (box11434_9_gram16_right.bind (run row11434Orientation.signs 8 0x9782403182ba437142a697657465a265)) = box11434_9_gram20_run0 := by decide +kernel

private theorem box11434_9_gram20_run : box11434_9_gram16_right.bind (run row11434Orientation.signs 8 0x9782403182ba437142a697657465a265) = box11434_9_gram20_run0 :=
  box11434_9_gram20_run0_eq

private def box11434_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram20_run0 0 0 5 9 (81294559658191) false).map Grid.toRows)
private def box11434_9_gram20_left : Option (Grid 12) := box11434_9_gram20_leftRows.map Grid.ofRows
private theorem box11434_9_gram20_left_eq : splitChild? row11434Orientation.signs box11434_9_gram20_run0 0 0 5 9 (81294559658191) false = box11434_9_gram20_left := by decide +kernel

private def box11434_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram20_run0 0 0 5 9 (81294559658191) true).map Grid.toRows)
private def box11434_9_gram20_right : Option (Grid 12) := box11434_9_gram20_rightRows.map Grid.ofRows
private theorem box11434_9_gram20_right_eq : splitChild? row11434Orientation.signs box11434_9_gram20_run0 0 0 5 9 (81294559658191) true = box11434_9_gram20_right := by decide +kernel

private def box11434_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram20_left.bind (run row11434Orientation.signs 8 0xb276879282ba76b997b6b27676b98295))).map Grid.toRows)
private def box11434_9_gram21_run0 : Option (Grid 12) := box11434_9_gram21_run0Rows.map Grid.ofRows
private theorem box11434_9_gram21_run0_eq : (box11434_9_gram20_left.bind (run row11434Orientation.signs 8 0xb276879282ba76b997b6b27676b98295)) = box11434_9_gram21_run0 := by decide +kernel

private theorem box11434_9_gram21_run : box11434_9_gram20_left.bind (run row11434Orientation.signs 8 0xb276879282ba76b997b6b27676b98295) = box11434_9_gram21_run0 :=
  box11434_9_gram21_run0_eq

private def box11434_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram21_run0 0 0 5 6 (102636300167384) false).map Grid.toRows)
private def box11434_9_gram21_left : Option (Grid 12) := box11434_9_gram21_leftRows.map Grid.ofRows
private theorem box11434_9_gram21_left_eq : splitChild? row11434Orientation.signs box11434_9_gram21_run0 0 0 5 6 (102636300167384) false = box11434_9_gram21_left := by decide +kernel

private def box11434_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram21_run0 0 0 5 6 (102636300167384) true).map Grid.toRows)
private def box11434_9_gram21_right : Option (Grid 12) := box11434_9_gram21_rightRows.map Grid.ofRows
private theorem box11434_9_gram21_right_eq : splitChild? row11434Orientation.signs box11434_9_gram21_run0 0 0 5 6 (102636300167384) true = box11434_9_gram21_right := by decide +kernel

private def box11434_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram21_left.bind (run row11434Orientation.signs 23 0x318281323241823121304320321082baba96a965426521838172a95232414031432082ba64954295a26592654265))).map Grid.toRows)
private def box11434_9_gram22_run0 : Option (Grid 12) := box11434_9_gram22_run0Rows.map Grid.ofRows
private theorem box11434_9_gram22_run0_eq : (box11434_9_gram21_left.bind (run row11434Orientation.signs 23 0x318281323241823121304320321082baba96a965426521838172a95232414031432082ba64954295a26592654265)) = box11434_9_gram22_run0 := by decide +kernel

private theorem box11434_9_gram22_run : box11434_9_gram21_left.bind (run row11434Orientation.signs 23 0x318281323241823121304320321082baba96a965426521838172a95232414031432082ba64954295a26592654265) = box11434_9_gram22_run0 :=
  box11434_9_gram22_run0_eq

def box11434_9_gram22 : Tree 12 := .close 23 0x318281323241823121304320321082baba96a965426521838172a95232414031432082ba64954295a26592654265
private theorem box11434_9_gram22_checked : box11434_9_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box11434_9_gram22_run (by decide +kernel)

private def box11434_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram21_right.bind (run row11434Orientation.signs 10 0x823121303210218381723241432082baa2654265))).map Grid.toRows)
private def box11434_9_gram23_run0 : Option (Grid 12) := box11434_9_gram23_run0Rows.map Grid.ofRows
private theorem box11434_9_gram23_run0_eq : (box11434_9_gram21_right.bind (run row11434Orientation.signs 10 0x823121303210218381723241432082baa2654265)) = box11434_9_gram23_run0 := by decide +kernel

private theorem box11434_9_gram23_run : box11434_9_gram21_right.bind (run row11434Orientation.signs 10 0x823121303210218381723241432082baa2654265) = box11434_9_gram23_run0 :=
  box11434_9_gram23_run0_eq

def box11434_9_gram23 : Tree 12 := .close 10 0x823121303210218381723241432082baa2654265
private theorem box11434_9_gram23_checked : box11434_9_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram23_run (by decide +kernel)

def box11434_9_gram21 : Tree 12 := .split 8 0xb276879282ba76b997b6b27676b98295 5 6 (102636300167384) box11434_9_gram22 box11434_9_gram23
private theorem box11434_9_gram21_checked : box11434_9_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram21_run box11434_9_gram21_left_eq box11434_9_gram21_right_eq box11434_9_gram22_checked box11434_9_gram23_checked

private def box11434_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram20_right.bind (run row11434Orientation.signs 19 0x31828132823121303210218381722130321082ba2187b276879282ba76b9b276769582959765))).map Grid.toRows)
private def box11434_9_gram24_run0 : Option (Grid 12) := box11434_9_gram24_run0Rows.map Grid.ofRows
private theorem box11434_9_gram24_run0_eq : (box11434_9_gram20_right.bind (run row11434Orientation.signs 19 0x31828132823121303210218381722130321082ba2187b276879282ba76b9b276769582959765)) = box11434_9_gram24_run0 := by decide +kernel

private theorem box11434_9_gram24_run : box11434_9_gram20_right.bind (run row11434Orientation.signs 19 0x31828132823121303210218381722130321082ba2187b276879282ba76b9b276769582959765) = box11434_9_gram24_run0 :=
  box11434_9_gram24_run0_eq

def box11434_9_gram24 : Tree 12 := .close 19 0x31828132823121303210218381722130321082ba2187b276879282ba76b9b276769582959765
private theorem box11434_9_gram24_checked : box11434_9_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram24_run (by decide +kernel)

def box11434_9_gram20 : Tree 12 := .split 8 0x9782403182ba437142a697657465a265 5 9 (81294559658191) box11434_9_gram21 box11434_9_gram24
private theorem box11434_9_gram20_checked : box11434_9_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box11434_9_gram20_run box11434_9_gram20_left_eq box11434_9_gram20_right_eq box11434_9_gram21_checked box11434_9_gram24_checked

def box11434_9_gram16 : Tree 12 := .split 0 0x0 5 6 (91305029695174) box11434_9_gram17 box11434_9_gram20
private theorem box11434_9_gram16_checked : box11434_9_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_9_gram16_run box11434_9_gram16_left_eq box11434_9_gram16_right_eq box11434_9_gram17_checked box11434_9_gram20_checked

def box11434_9_gram4 : Tree 12 := .split 1 0xb276 5 9 (61968842059432) box11434_9_gram5 box11434_9_gram16
private theorem box11434_9_gram4_checked : box11434_9_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_9_gram4_run box11434_9_gram4_left_eq box11434_9_gram4_right_eq box11434_9_gram5_checked box11434_9_gram16_checked

def box11434_9_gram2 : Tree 12 := .split 0 0x0 5 6 (68642488750754) box11434_9_gram3 box11434_9_gram4
private theorem box11434_9_gram2_checked : box11434_9_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram2_run box11434_9_gram2_left_eq box11434_9_gram2_right_eq box11434_9_gram3_checked box11434_9_gram4_checked

private def box11434_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram1_right.bind (run row11434Orientation.signs 1 0x5392))).map Grid.toRows)
private def box11434_9_gram25_run0 : Option (Grid 12) := box11434_9_gram25_run0Rows.map Grid.ofRows
private theorem box11434_9_gram25_run0_eq : (box11434_9_gram1_right.bind (run row11434Orientation.signs 1 0x5392)) = box11434_9_gram25_run0 := by decide +kernel

private theorem box11434_9_gram25_run : box11434_9_gram1_right.bind (run row11434Orientation.signs 1 0x5392) = box11434_9_gram25_run0 :=
  box11434_9_gram25_run0_eq

private def box11434_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram25_run0 0 0 5 6 (68642488750754) false).map Grid.toRows)
private def box11434_9_gram25_left : Option (Grid 12) := box11434_9_gram25_leftRows.map Grid.ofRows
private theorem box11434_9_gram25_left_eq : splitChild? row11434Orientation.signs box11434_9_gram25_run0 0 0 5 6 (68642488750754) false = box11434_9_gram25_left := by decide +kernel

private def box11434_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram25_run0 0 0 5 6 (68642488750754) true).map Grid.toRows)
private def box11434_9_gram25_right : Option (Grid 12) := box11434_9_gram25_rightRows.map Grid.ofRows
private theorem box11434_9_gram25_right_eq : splitChild? row11434Orientation.signs box11434_9_gram25_run0 0 0 5 6 (68642488750754) true = box11434_9_gram25_right := by decide +kernel

private def box11434_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram25_left.bind (run row11434Orientation.signs 7 0xa562a652a26565a2a26565a2a265))).map Grid.toRows)
private def box11434_9_gram26_run0 : Option (Grid 12) := box11434_9_gram26_run0Rows.map Grid.ofRows
private theorem box11434_9_gram26_run0_eq : (box11434_9_gram25_left.bind (run row11434Orientation.signs 7 0xa562a652a26565a2a26565a2a265)) = box11434_9_gram26_run0 := by decide +kernel

private theorem box11434_9_gram26_run : box11434_9_gram25_left.bind (run row11434Orientation.signs 7 0xa562a652a26565a2a26565a2a265) = box11434_9_gram26_run0 :=
  box11434_9_gram26_run0_eq

def box11434_9_gram26 : Tree 12 := .close 7 0xa562a652a26565a2a26565a2a265
private theorem box11434_9_gram26_checked : box11434_9_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box11434_9_gram26_run (by decide +kernel)

private def box11434_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram25_right.bind (run row11434Orientation.signs 13 0x879297b682ba76b997b676b997b6b27676b997b6829576b99765))).map Grid.toRows)
private def box11434_9_gram27_run0 : Option (Grid 12) := box11434_9_gram27_run0Rows.map Grid.ofRows
private theorem box11434_9_gram27_run0_eq : (box11434_9_gram25_right.bind (run row11434Orientation.signs 13 0x879297b682ba76b997b676b997b6b27676b997b6829576b99765)) = box11434_9_gram27_run0 := by decide +kernel

private theorem box11434_9_gram27_run : box11434_9_gram25_right.bind (run row11434Orientation.signs 13 0x879297b682ba76b997b676b997b6b27676b997b6829576b99765) = box11434_9_gram27_run0 :=
  box11434_9_gram27_run0_eq

private def box11434_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram27_run0 0 0 5 9 (130276087543029) false).map Grid.toRows)
private def box11434_9_gram27_left : Option (Grid 12) := box11434_9_gram27_leftRows.map Grid.ofRows
private theorem box11434_9_gram27_left_eq : splitChild? row11434Orientation.signs box11434_9_gram27_run0 0 0 5 9 (130276087543029) false = box11434_9_gram27_left := by decide +kernel

private def box11434_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram27_run0 0 0 5 9 (130276087543029) true).map Grid.toRows)
private def box11434_9_gram27_right : Option (Grid 12) := box11434_9_gram27_rightRows.map Grid.ofRows
private theorem box11434_9_gram27_right_eq : splitChild? row11434Orientation.signs box11434_9_gram27_run0 0 0 5 9 (130276087543029) true = box11434_9_gram27_right := by decide +kernel

private def box11434_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram27_left.bind (run row11434Orientation.signs 32 0x40312130432076b997b6427540313270432076b997b67495427570838792703240313270432082ba76b9a2b897b6703240313270432076b997b6b27674954031432076b997b64275403176b98732749582957083))).map Grid.toRows)
private def box11434_9_gram28_run0 : Option (Grid 12) := box11434_9_gram28_run0Rows.map Grid.ofRows
private theorem box11434_9_gram28_run0_eq : (box11434_9_gram27_left.bind (run row11434Orientation.signs 32 0x40312130432076b997b6427540313270432076b997b67495427570838792703240313270432082ba76b9a2b897b6703240313270432076b997b6b27674954031432076b997b64275403176b98732749582957083)) = box11434_9_gram28_run0 := by decide +kernel

private def box11434_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram28_run0.bind (run row11434Orientation.signs 10 0x40312130432076b997b6427540313270432076b9))).map Grid.toRows)
private def box11434_9_gram28_run32 : Option (Grid 12) := box11434_9_gram28_run32Rows.map Grid.ofRows
private theorem box11434_9_gram28_run32_eq : (box11434_9_gram28_run0.bind (run row11434Orientation.signs 10 0x40312130432076b997b6427540313270432076b9)) = box11434_9_gram28_run32 := by decide +kernel

private theorem box11434_9_gram28_run : box11434_9_gram27_left.bind (run row11434Orientation.signs 42 0x40312130432076b997b6427540313270432076b997b67495427570838792703240313270432082ba76b9a2b897b6703240313270432076b997b6b27674954031432076b997b64275403176b98732749582957083) = box11434_9_gram28_run32 :=
  run_from_eq row11434Orientation.signs 32 10 0x40312130432076b997b6427540313270432076b997b67495427570838792703240313270432082ba76b9a2b897b6703240313270432076b997b6b27674954031432076b997b64275403176b98732749582957083 box11434_9_gram28_run0_eq (box11434_9_gram28_run32_eq)

private def box11434_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram28_run32 0 0 5 6 (91305029695174) false).map Grid.toRows)
private def box11434_9_gram28_left : Option (Grid 12) := box11434_9_gram28_leftRows.map Grid.ofRows
private theorem box11434_9_gram28_left_eq : splitChild? row11434Orientation.signs box11434_9_gram28_run32 0 0 5 6 (91305029695174) false = box11434_9_gram28_left := by decide +kernel

private def box11434_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram28_run32 0 0 5 6 (91305029695174) true).map Grid.toRows)
private def box11434_9_gram28_right : Option (Grid 12) := box11434_9_gram28_rightRows.map Grid.ofRows
private theorem box11434_9_gram28_right_eq : splitChild? row11434Orientation.signs box11434_9_gram28_run32 0 0 5 6 (91305029695174) true = box11434_9_gram28_right := by decide +kernel

private def box11434_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram28_left.bind (run row11434Orientation.signs 32 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba76b997b6b276917553945194218393828152913232414031b1302130432082ba76b997b6b27651949382b0829132324140312130432076b997b6324140312130432082ba76b997b6b276b0a432414031432076b997b6b49542658592b3729372b072a0624031432082ba76b9b2a997b642a6b596a96597657465a26540314320))).map Grid.toRows)
private def box11434_9_gram29_run0 : Option (Grid 12) := box11434_9_gram29_run0Rows.map Grid.ofRows
private theorem box11434_9_gram29_run0_eq : (box11434_9_gram28_left.bind (run row11434Orientation.signs 32 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba76b997b6b276917553945194218393828152913232414031b1302130432082ba76b997b6b27651949382b0829132324140312130432076b997b6324140312130432082ba76b997b6b276b0a432414031432076b997b6b49542658592b3729372b072a0624031432082ba76b9b2a997b642a6b596a96597657465a26540314320)) = box11434_9_gram29_run0 := by decide +kernel

private def box11434_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram29_run0.bind (run row11434Orientation.signs 32 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba76b997b6b276917553945194218393828152913232414031b1302130432082ba76b997b6b27651949382b0829132324140312130432076b997b6324140312130))).map Grid.toRows)
private def box11434_9_gram29_run32 : Option (Grid 12) := box11434_9_gram29_run32Rows.map Grid.ofRows
private theorem box11434_9_gram29_run32_eq : (box11434_9_gram29_run0.bind (run row11434Orientation.signs 32 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba76b997b6b276917553945194218393828152913232414031b1302130432082ba76b997b6b27651949382b0829132324140312130432076b997b6324140312130)) = box11434_9_gram29_run32 := by decide +kernel

private def box11434_9_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram29_run32.bind (run row11434Orientation.signs 32 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba))).map Grid.toRows)
private def box11434_9_gram29_run64 : Option (Grid 12) := box11434_9_gram29_run64Rows.map Grid.ofRows
private theorem box11434_9_gram29_run64_eq : (box11434_9_gram29_run32.bind (run row11434Orientation.signs 32 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba)) = box11434_9_gram29_run64 := by decide +kernel

private def box11434_9_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram29_run64.bind (run row11434Orientation.signs 22 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185))).map Grid.toRows)
private def box11434_9_gram29_run96 : Option (Grid 12) := box11434_9_gram29_run96Rows.map Grid.ofRows
private theorem box11434_9_gram29_run96_eq : (box11434_9_gram29_run64.bind (run row11434Orientation.signs 22 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185)) = box11434_9_gram29_run96 := by decide +kernel

private theorem box11434_9_gram29_run : box11434_9_gram28_left.bind (run row11434Orientation.signs 118 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba76b997b6b276917553945194218393828152913232414031b1302130432082ba76b997b6b27651949382b0829132324140312130432076b997b6324140312130432082ba76b997b6b276b0a432414031432076b997b6b49542658592b3729372b072a0624031432082ba76b9b2a997b642a6b596a96597657465a26540314320) = box11434_9_gram29_run96 :=
  run_from_eq row11434Orientation.signs 32 86 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba76b997b6b276917553945194218393828152913232414031b1302130432082ba76b997b6b27651949382b0829132324140312130432076b997b6324140312130432082ba76b997b6b276b0a432414031432076b997b6b49542658592b3729372b072a0624031432082ba76b9b2a997b642a6b596a96597657465a26540314320 box11434_9_gram29_run0_eq (run_from_eq row11434Orientation.signs 32 54 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba76b997b6b276917553945194218393828152913232414031b1302130432082ba76b997b6b27651949382b0829132324140312130432076b997b6324140312130 box11434_9_gram29_run32_eq (run_from_eq row11434Orientation.signs 32 22 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba box11434_9_gram29_run64_eq (box11434_9_gram29_run96_eq)))

def box11434_9_gram29 : Tree 12 := .close 118 0xb1a8b17571945194915451838592ba82b582a15291327132b571b2718231932121303210b1a8a198b195b185917553945194915451832183b5829382a15291328132823121304320321082bab276b195917553945194915451832183859293828132403121304320321082ba76b997b6b276917553945194218393828152913232414031b1302130432082ba76b997b6b27651949382b0829132324140312130432076b997b6324140312130432082ba76b997b6b276b0a432414031432076b997b6b49542658592b3729372b072a0624031432082ba76b9b2a997b642a6b596a96597657465a26540314320
private theorem box11434_9_gram29_checked : box11434_9_gram29.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box11434_9_gram29_run (by decide +kernel)

private def box11434_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram28_right.bind (run row11434Orientation.signs 16 0x76527281872121308120321082ba76b9218782a68796b276869576959765a265))).map Grid.toRows)
private def box11434_9_gram30_run0 : Option (Grid 12) := box11434_9_gram30_run0Rows.map Grid.ofRows
private theorem box11434_9_gram30_run0_eq : (box11434_9_gram28_right.bind (run row11434Orientation.signs 16 0x76527281872121308120321082ba76b9218782a68796b276869576959765a265)) = box11434_9_gram30_run0 := by decide +kernel

private theorem box11434_9_gram30_run : box11434_9_gram28_right.bind (run row11434Orientation.signs 16 0x76527281872121308120321082ba76b9218782a68796b276869576959765a265) = box11434_9_gram30_run0 :=
  box11434_9_gram30_run0_eq

def box11434_9_gram30 : Tree 12 := .close 16 0x76527281872121308120321082ba76b9218782a68796b276869576959765a265
private theorem box11434_9_gram30_checked : box11434_9_gram30.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram30_run (by decide +kernel)

def box11434_9_gram28 : Tree 12 := .split 42 0x40312130432076b997b6427540313270432076b997b67495427570838792703240313270432082ba76b9a2b897b6703240313270432076b997b6b27674954031432076b997b64275403176b98732749582957083 5 6 (91305029695174) box11434_9_gram29 box11434_9_gram30
private theorem box11434_9_gram28_checked : box11434_9_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram28_run box11434_9_gram28_left_eq box11434_9_gram28_right_eq box11434_9_gram29_checked box11434_9_gram30_checked

private def box11434_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram27_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172))).map Grid.toRows)
private def box11434_9_gram31_run0 : Option (Grid 12) := box11434_9_gram31_run0Rows.map Grid.ofRows
private theorem box11434_9_gram31_run0_eq : (box11434_9_gram27_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172)) = box11434_9_gram31_run0 := by decide +kernel

private theorem box11434_9_gram31_run : box11434_9_gram27_right.bind (run row11434Orientation.signs 9 0x917551949154518385925392958291728172) = box11434_9_gram31_run0 :=
  box11434_9_gram31_run0_eq

def box11434_9_gram31 : Tree 12 := .close 9 0x917551949154518385925392958291728172
private theorem box11434_9_gram31_checked : box11434_9_gram31.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram31_run (by decide +kernel)

def box11434_9_gram27 : Tree 12 := .split 13 0x879297b682ba76b997b676b997b6b27676b997b6829576b99765 5 9 (130276087543029) box11434_9_gram28 box11434_9_gram31
private theorem box11434_9_gram27_checked : box11434_9_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box11434_9_gram27_run box11434_9_gram27_left_eq box11434_9_gram27_right_eq box11434_9_gram28_checked box11434_9_gram31_checked

def box11434_9_gram25 : Tree 12 := .split 1 0x5392 5 6 (68642488750754) box11434_9_gram26 box11434_9_gram27
private theorem box11434_9_gram25_checked : box11434_9_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_9_gram25_run box11434_9_gram25_left_eq box11434_9_gram25_right_eq box11434_9_gram26_checked box11434_9_gram27_checked

def box11434_9_gram1 : Tree 12 := .split 2 0x82a6a265 5 9 (100620277256951) box11434_9_gram2 box11434_9_gram25
private theorem box11434_9_gram1_checked : box11434_9_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram1_run box11434_9_gram1_left_eq box11434_9_gram1_right_eq box11434_9_gram2_checked box11434_9_gram25_checked

private def box11434_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram0_right.bind (run row11434Orientation.signs 7 0x97b6b27686959765956476545062))).map Grid.toRows)
private def box11434_9_gram32_run0 : Option (Grid 12) := box11434_9_gram32_run0Rows.map Grid.ofRows
private theorem box11434_9_gram32_run0_eq : (box11434_9_gram0_right.bind (run row11434Orientation.signs 7 0x97b6b27686959765956476545062)) = box11434_9_gram32_run0 := by decide +kernel

private theorem box11434_9_gram32_run : box11434_9_gram0_right.bind (run row11434Orientation.signs 7 0x97b6b27686959765956476545062) = box11434_9_gram32_run0 :=
  box11434_9_gram32_run0_eq

private def box11434_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram32_run0 0 0 5 9 (78768784123912) false).map Grid.toRows)
private def box11434_9_gram32_left : Option (Grid 12) := box11434_9_gram32_leftRows.map Grid.ofRows
private theorem box11434_9_gram32_left_eq : splitChild? row11434Orientation.signs box11434_9_gram32_run0 0 0 5 9 (78768784123912) false = box11434_9_gram32_left := by decide +kernel

private def box11434_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram32_run0 0 0 5 9 (78768784123912) true).map Grid.toRows)
private def box11434_9_gram32_right : Option (Grid 12) := box11434_9_gram32_rightRows.map Grid.ofRows
private theorem box11434_9_gram32_right_eq : splitChild? row11434Orientation.signs box11434_9_gram32_run0 0 0 5 9 (78768784123912) true = box11434_9_gram32_right := by decide +kernel

private theorem box11434_9_gram33_run : box11434_9_gram32_left.bind (run row11434Orientation.signs 0 0x0) = box11434_9_gram32_left :=
  run_from_zero row11434Orientation.signs 0 box11434_9_gram32_left

private def box11434_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram32_left 0 0 5 6 (142423924622728) false).map Grid.toRows)
private def box11434_9_gram33_left : Option (Grid 12) := box11434_9_gram33_leftRows.map Grid.ofRows
private theorem box11434_9_gram33_left_eq : splitChild? row11434Orientation.signs box11434_9_gram32_left 0 0 5 6 (142423924622728) false = box11434_9_gram33_left := by decide +kernel

private def box11434_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram32_left 0 0 5 6 (142423924622728) true).map Grid.toRows)
private def box11434_9_gram33_right : Option (Grid 12) := box11434_9_gram33_rightRows.map Grid.ofRows
private theorem box11434_9_gram33_right_eq : splitChild? row11434Orientation.signs box11434_9_gram32_left 0 0 5 6 (142423924622728) true = box11434_9_gram33_right := by decide +kernel

private def box11434_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram33_left.bind (run row11434Orientation.signs 6 0x8792b07282ba85a682a6a265))).map Grid.toRows)
private def box11434_9_gram34_run0 : Option (Grid 12) := box11434_9_gram34_run0Rows.map Grid.ofRows
private theorem box11434_9_gram34_run0_eq : (box11434_9_gram33_left.bind (run row11434Orientation.signs 6 0x8792b07282ba85a682a6a265)) = box11434_9_gram34_run0 := by decide +kernel

private theorem box11434_9_gram34_run : box11434_9_gram33_left.bind (run row11434Orientation.signs 6 0x8792b07282ba85a682a6a265) = box11434_9_gram34_run0 :=
  box11434_9_gram34_run0_eq

private def box11434_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram34_run0 0 0 5 9 (51043095492913) false).map Grid.toRows)
private def box11434_9_gram34_left : Option (Grid 12) := box11434_9_gram34_leftRows.map Grid.ofRows
private theorem box11434_9_gram34_left_eq : splitChild? row11434Orientation.signs box11434_9_gram34_run0 0 0 5 9 (51043095492913) false = box11434_9_gram34_left := by decide +kernel

private def box11434_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram34_run0 0 0 5 9 (51043095492913) true).map Grid.toRows)
private def box11434_9_gram34_right : Option (Grid 12) := box11434_9_gram34_rightRows.map Grid.ofRows
private theorem box11434_9_gram34_right_eq : splitChild? row11434Orientation.signs box11434_9_gram34_run0 0 0 5 9 (51043095492913) true = box11434_9_gram34_right := by decide +kernel

private def box11434_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram34_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295))).map Grid.toRows)
private def box11434_9_gram35_run0 : Option (Grid 12) := box11434_9_gram35_run0Rows.map Grid.ofRows
private theorem box11434_9_gram35_run0_eq : (box11434_9_gram34_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295)) = box11434_9_gram35_run0 := by decide +kernel

private theorem box11434_9_gram35_run : box11434_9_gram34_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295) = box11434_9_gram35_run0 :=
  box11434_9_gram35_run0_eq

private def box11434_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram35_run0 0 0 5 6 (128195747631161) false).map Grid.toRows)
private def box11434_9_gram35_left : Option (Grid 12) := box11434_9_gram35_leftRows.map Grid.ofRows
private theorem box11434_9_gram35_left_eq : splitChild? row11434Orientation.signs box11434_9_gram35_run0 0 0 5 6 (128195747631161) false = box11434_9_gram35_left := by decide +kernel

private def box11434_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_9_gram35_run0 0 0 5 6 (128195747631161) true).map Grid.toRows)
private def box11434_9_gram35_right : Option (Grid 12) := box11434_9_gram35_rightRows.map Grid.ofRows
private theorem box11434_9_gram35_right_eq : splitChild? row11434Orientation.signs box11434_9_gram35_run0 0 0 5 6 (128195747631161) true = box11434_9_gram35_right := by decide +kernel

private def box11434_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram35_left.bind (run row11434Orientation.signs 26 0x81728732728182318721328082302130321082ba2187729597b28792b28082bab2a692a6ba96a965b0828172a95282bab2a6a265))).map Grid.toRows)
private def box11434_9_gram36_run0 : Option (Grid 12) := box11434_9_gram36_run0Rows.map Grid.ofRows
private theorem box11434_9_gram36_run0_eq : (box11434_9_gram35_left.bind (run row11434Orientation.signs 26 0x81728732728182318721328082302130321082ba2187729597b28792b28082bab2a692a6ba96a965b0828172a95282bab2a6a265)) = box11434_9_gram36_run0 := by decide +kernel

private theorem box11434_9_gram36_run : box11434_9_gram35_left.bind (run row11434Orientation.signs 26 0x81728732728182318721328082302130321082ba2187729597b28792b28082bab2a692a6ba96a965b0828172a95282bab2a6a265) = box11434_9_gram36_run0 :=
  box11434_9_gram36_run0_eq

def box11434_9_gram36 : Tree 12 := .close 26 0x81728732728182318721328082302130321082ba2187729597b28792b28082bab2a692a6ba96a965b0828172a95282bab2a6a265
private theorem box11434_9_gram36_checked : box11434_9_gram36.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box11434_9_gram36_run (by decide +kernel)

private def box11434_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram35_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265))).map Grid.toRows)
private def box11434_9_gram37_run0 : Option (Grid 12) := box11434_9_gram37_run0Rows.map Grid.ofRows
private theorem box11434_9_gram37_run0_eq : (box11434_9_gram35_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265)) = box11434_9_gram37_run0 := by decide +kernel

private theorem box11434_9_gram37_run : box11434_9_gram35_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265) = box11434_9_gram37_run0 :=
  box11434_9_gram37_run0_eq

def box11434_9_gram37 : Tree 12 := .close 7 0x312021878792328082ba9765a265
private theorem box11434_9_gram37_checked : box11434_9_gram37.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram37_run (by decide +kernel)

def box11434_9_gram35 : Tree 12 := .split 4 0xb08585bab5968295 5 6 (128195747631161) box11434_9_gram36 box11434_9_gram37
private theorem box11434_9_gram35_checked : box11434_9_gram35.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram35_run box11434_9_gram35_left_eq box11434_9_gram35_right_eq box11434_9_gram36_checked box11434_9_gram37_checked

private def box11434_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram34_right.bind (run row11434Orientation.signs 16 0x8732872182302130321082ba2187b2768792817282ba76b9b276769582959765))).map Grid.toRows)
private def box11434_9_gram38_run0 : Option (Grid 12) := box11434_9_gram38_run0Rows.map Grid.ofRows
private theorem box11434_9_gram38_run0_eq : (box11434_9_gram34_right.bind (run row11434Orientation.signs 16 0x8732872182302130321082ba2187b2768792817282ba76b9b276769582959765)) = box11434_9_gram38_run0 := by decide +kernel

private theorem box11434_9_gram38_run : box11434_9_gram34_right.bind (run row11434Orientation.signs 16 0x8732872182302130321082ba2187b2768792817282ba76b9b276769582959765) = box11434_9_gram38_run0 :=
  box11434_9_gram38_run0_eq

def box11434_9_gram38 : Tree 12 := .close 16 0x8732872182302130321082ba2187b2768792817282ba76b9b276769582959765
private theorem box11434_9_gram38_checked : box11434_9_gram38.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram38_run (by decide +kernel)

def box11434_9_gram34 : Tree 12 := .split 6 0x8792b07282ba85a682a6a265 5 9 (51043095492913) box11434_9_gram35 box11434_9_gram38
private theorem box11434_9_gram34_checked : box11434_9_gram34.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram34_run box11434_9_gram34_left_eq box11434_9_gram34_right_eq box11434_9_gram35_checked box11434_9_gram38_checked

private def box11434_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram33_right.bind (run row11434Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box11434_9_gram39_run0 : Option (Grid 12) := box11434_9_gram39_run0Rows.map Grid.ofRows
private theorem box11434_9_gram39_run0_eq : (box11434_9_gram33_right.bind (run row11434Orientation.signs 2 0x70417465)) = box11434_9_gram39_run0 := by decide +kernel

private theorem box11434_9_gram39_run : box11434_9_gram33_right.bind (run row11434Orientation.signs 2 0x70417465) = box11434_9_gram39_run0 :=
  box11434_9_gram39_run0_eq

def box11434_9_gram39 : Tree 12 := .close 2 0x70417465
private theorem box11434_9_gram39_checked : box11434_9_gram39.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram39_run (by decide +kernel)

def box11434_9_gram33 : Tree 12 := .split 0 0x0 5 6 (142423924622728) box11434_9_gram34 box11434_9_gram39
private theorem box11434_9_gram33_checked : box11434_9_gram33.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box11434_9_gram33_run box11434_9_gram33_left_eq box11434_9_gram33_right_eq box11434_9_gram34_checked box11434_9_gram39_checked

private def box11434_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_9_gram32_right.bind (run row11434Orientation.signs 6 0x97b676b997b6769597656592))).map Grid.toRows)
private def box11434_9_gram40_run0 : Option (Grid 12) := box11434_9_gram40_run0Rows.map Grid.ofRows
private theorem box11434_9_gram40_run0_eq : (box11434_9_gram32_right.bind (run row11434Orientation.signs 6 0x97b676b997b6769597656592)) = box11434_9_gram40_run0 := by decide +kernel

private theorem box11434_9_gram40_run : box11434_9_gram32_right.bind (run row11434Orientation.signs 6 0x97b676b997b6769597656592) = box11434_9_gram40_run0 :=
  box11434_9_gram40_run0_eq

def box11434_9_gram40 : Tree 12 := .close 6 0x97b676b997b6769597656592
private theorem box11434_9_gram40_checked : box11434_9_gram40.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box11434_9_gram40_run (by decide +kernel)

def box11434_9_gram32 : Tree 12 := .split 7 0x97b6b27686959765956476545062 5 9 (78768784123912) box11434_9_gram33 box11434_9_gram40
private theorem box11434_9_gram32_checked : box11434_9_gram32.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_9_gram32_run box11434_9_gram32_left_eq box11434_9_gram32_right_eq box11434_9_gram33_checked box11434_9_gram40_checked

def box11434_9_gram0 : Tree 12 := .split 5 0x213086ba937260723270 5 6 (113967570639594) box11434_9_gram1 box11434_9_gram32
private theorem box11434_9_gram0_checked : box11434_9_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_9_start = true :=
  Tree.checkToFrom_split_eq box11434_9_gram0_run box11434_9_gram0_left_eq box11434_9_gram0_right_eq box11434_9_gram1_checked box11434_9_gram32_checked

def box11434_9 : CoherenceTree 12 := .box box11434_9_gram0

theorem box11434_9_checked : box11434_9.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11434_9_gram0)
    box11434_9_start_eq box11434_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
