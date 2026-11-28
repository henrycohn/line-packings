module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11434_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11434_5_start : Option (Grid 12) := box11434_5_startRows.map Grid.ofRows
private theorem box11434_5_start_eq : (some (angleStart row11434Pattern row11434Cuts (205635062673177, 206004498580110))) = box11434_5_start := by decide +kernel

private def box11434_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_start.bind (run row11434Orientation.signs 4 0x213086baa9b83270))).map Grid.toRows)
private def box11434_5_gram0_run0 : Option (Grid 12) := box11434_5_gram0_run0Rows.map Grid.ofRows
private theorem box11434_5_gram0_run0_eq : (box11434_5_start.bind (run row11434Orientation.signs 4 0x213086baa9b83270)) = box11434_5_gram0_run0 := by decide +kernel

private theorem box11434_5_gram0_run : box11434_5_start.bind (run row11434Orientation.signs 4 0x213086baa9b83270) = box11434_5_gram0_run0 :=
  box11434_5_gram0_run0_eq

private def box11434_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram0_run0 0 0 5 6 (112494026408898) false).map Grid.toRows)
private def box11434_5_gram0_left : Option (Grid 12) := box11434_5_gram0_leftRows.map Grid.ofRows
private theorem box11434_5_gram0_left_eq : splitChild? row11434Orientation.signs box11434_5_gram0_run0 0 0 5 6 (112494026408898) false = box11434_5_gram0_left := by decide +kernel

private def box11434_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram0_run0 0 0 5 6 (112494026408898) true).map Grid.toRows)
private def box11434_5_gram0_right : Option (Grid 12) := box11434_5_gram0_rightRows.map Grid.ofRows
private theorem box11434_5_gram0_right_eq : splitChild? row11434Orientation.signs box11434_5_gram0_run0 0 0 5 6 (112494026408898) true = box11434_5_gram0_right := by decide +kernel

private def box11434_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265))).map Grid.toRows)
private def box11434_5_gram1_run0 : Option (Grid 12) := box11434_5_gram1_run0Rows.map Grid.ofRows
private theorem box11434_5_gram1_run0_eq : (box11434_5_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265)) = box11434_5_gram1_run0 := by decide +kernel

private theorem box11434_5_gram1_run : box11434_5_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265) = box11434_5_gram1_run0 :=
  box11434_5_gram1_run0_eq

private def box11434_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram1_run0 0 0 5 9 (103742023074643) false).map Grid.toRows)
private def box11434_5_gram1_left : Option (Grid 12) := box11434_5_gram1_leftRows.map Grid.ofRows
private theorem box11434_5_gram1_left_eq : splitChild? row11434Orientation.signs box11434_5_gram1_run0 0 0 5 9 (103742023074643) false = box11434_5_gram1_left := by decide +kernel

private def box11434_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram1_run0 0 0 5 9 (103742023074643) true).map Grid.toRows)
private def box11434_5_gram1_right : Option (Grid 12) := box11434_5_gram1_rightRows.map Grid.ofRows
private theorem box11434_5_gram1_right_eq : splitChild? row11434Orientation.signs box11434_5_gram1_run0 0 0 5 9 (103742023074643) true = box11434_5_gram1_right := by decide +kernel

private theorem box11434_5_gram2_run : box11434_5_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_5_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_5_gram1_left

private def box11434_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram1_left 0 0 5 6 (65738790323292) false).map Grid.toRows)
private def box11434_5_gram2_left : Option (Grid 12) := box11434_5_gram2_leftRows.map Grid.ofRows
private theorem box11434_5_gram2_left_eq : splitChild? row11434Orientation.signs box11434_5_gram1_left 0 0 5 6 (65738790323292) false = box11434_5_gram2_left := by decide +kernel

private def box11434_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram1_left 0 0 5 6 (65738790323292) true).map Grid.toRows)
private def box11434_5_gram2_right : Option (Grid 12) := box11434_5_gram2_rightRows.map Grid.ofRows
private theorem box11434_5_gram2_right_eq : splitChild? row11434Orientation.signs box11434_5_gram1_left 0 0 5 6 (65738790323292) true = box11434_5_gram2_right := by decide +kernel

private def box11434_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram2_left.bind (run row11434Orientation.signs 32 0x8231213032102183813232412130432032104265218365a281723241403121402130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031))).map Grid.toRows)
private def box11434_5_gram3_run0 : Option (Grid 12) := box11434_5_gram3_run0Rows.map Grid.ofRows
private theorem box11434_5_gram3_run0_eq : (box11434_5_gram2_left.bind (run row11434Orientation.signs 32 0x8231213032102183813232412130432032104265218365a281723241403121402130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031)) = box11434_5_gram3_run0 := by decide +kernel

private def box11434_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram3_run0.bind (run row11434Orientation.signs 5 0x82312130321021838132))).map Grid.toRows)
private def box11434_5_gram3_run32 : Option (Grid 12) := box11434_5_gram3_run32Rows.map Grid.ofRows
private theorem box11434_5_gram3_run32_eq : (box11434_5_gram3_run0.bind (run row11434Orientation.signs 5 0x82312130321021838132)) = box11434_5_gram3_run32 := by decide +kernel

private theorem box11434_5_gram3_run : box11434_5_gram2_left.bind (run row11434Orientation.signs 37 0x8231213032102183813232412130432032104265218365a281723241403121402130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031) = box11434_5_gram3_run32 :=
  run_from_eq row11434Orientation.signs 32 5 0x8231213032102183813232412130432032104265218365a281723241403121402130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031 box11434_5_gram3_run0_eq (box11434_5_gram3_run32_eq)

def box11434_5_gram3 : Tree 12 := .close 37 0x8231213032102183813232412130432032104265218365a281723241403121402130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031
private theorem box11434_5_gram3_checked : box11434_5_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_5_gram3_run (by decide +kernel)

private def box11434_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654))).map Grid.toRows)
private def box11434_5_gram4_run0 : Option (Grid 12) := box11434_5_gram4_run0Rows.map Grid.ofRows
private theorem box11434_5_gram4_run0_eq : (box11434_5_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654)) = box11434_5_gram4_run0 := by decide +kernel

private theorem box11434_5_gram4_run : box11434_5_gram2_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654) = box11434_5_gram4_run0 :=
  box11434_5_gram4_run0_eq

private def box11434_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram4_run0 0 0 5 9 (61362788656164) false).map Grid.toRows)
private def box11434_5_gram4_left : Option (Grid 12) := box11434_5_gram4_leftRows.map Grid.ofRows
private theorem box11434_5_gram4_left_eq : splitChild? row11434Orientation.signs box11434_5_gram4_run0 0 0 5 9 (61362788656164) false = box11434_5_gram4_left := by decide +kernel

private def box11434_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram4_run0 0 0 5 9 (61362788656164) true).map Grid.toRows)
private def box11434_5_gram4_right : Option (Grid 12) := box11434_5_gram4_rightRows.map Grid.ofRows
private theorem box11434_5_gram4_right_eq : splitChild? row11434Orientation.signs box11434_5_gram4_run0 0 0 5 9 (61362788656164) true = box11434_5_gram4_right := by decide +kernel

private def box11434_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram4_left.bind (run row11434Orientation.signs 5 0x40314320403143204031))).map Grid.toRows)
private def box11434_5_gram5_run0 : Option (Grid 12) := box11434_5_gram5_run0Rows.map Grid.ofRows
private theorem box11434_5_gram5_run0_eq : (box11434_5_gram4_left.bind (run row11434Orientation.signs 5 0x40314320403143204031)) = box11434_5_gram5_run0 := by decide +kernel

private theorem box11434_5_gram5_run : box11434_5_gram4_left.bind (run row11434Orientation.signs 5 0x40314320403143204031) = box11434_5_gram5_run0 :=
  box11434_5_gram5_run0_eq

private def box11434_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram5_run0 0 0 5 6 (89116408366095) false).map Grid.toRows)
private def box11434_5_gram5_left : Option (Grid 12) := box11434_5_gram5_leftRows.map Grid.ofRows
private theorem box11434_5_gram5_left_eq : splitChild? row11434Orientation.signs box11434_5_gram5_run0 0 0 5 6 (89116408366095) false = box11434_5_gram5_left := by decide +kernel

private def box11434_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram5_run0 0 0 5 6 (89116408366095) true).map Grid.toRows)
private def box11434_5_gram5_right : Option (Grid 12) := box11434_5_gram5_rightRows.map Grid.ofRows
private theorem box11434_5_gram5_right_eq : splitChild? row11434Orientation.signs box11434_5_gram5_run0 0 0 5 6 (89116408366095) true = box11434_5_gram5_right := by decide +kernel

private def box11434_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram5_left.bind (run row11434Orientation.signs 32 0x53b7b38787a585925392a782b382938287328231213032102183813282312130321021838172324182312140213043203241403121304320817232414031213043203241403121304320426532414031432082ba42a6b596a265))).map Grid.toRows)
private def box11434_5_gram6_run0 : Option (Grid 12) := box11434_5_gram6_run0Rows.map Grid.ofRows
private theorem box11434_5_gram6_run0_eq : (box11434_5_gram5_left.bind (run row11434Orientation.signs 32 0x53b7b38787a585925392a782b382938287328231213032102183813282312130321021838172324182312140213043203241403121304320817232414031213043203241403121304320426532414031432082ba42a6b596a265)) = box11434_5_gram6_run0 := by decide +kernel

private def box11434_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram6_run0.bind (run row11434Orientation.signs 13 0x53b7b38787a585925392a782b382938287328231213032102183))).map Grid.toRows)
private def box11434_5_gram6_run32 : Option (Grid 12) := box11434_5_gram6_run32Rows.map Grid.ofRows
private theorem box11434_5_gram6_run32_eq : (box11434_5_gram6_run0.bind (run row11434Orientation.signs 13 0x53b7b38787a585925392a782b382938287328231213032102183)) = box11434_5_gram6_run32 := by decide +kernel

private theorem box11434_5_gram6_run : box11434_5_gram5_left.bind (run row11434Orientation.signs 45 0x53b7b38787a585925392a782b382938287328231213032102183813282312130321021838172324182312140213043203241403121304320817232414031213043203241403121304320426532414031432082ba42a6b596a265) = box11434_5_gram6_run32 :=
  run_from_eq row11434Orientation.signs 32 13 0x53b7b38787a585925392a782b382938287328231213032102183813282312130321021838172324182312140213043203241403121304320817232414031213043203241403121304320426532414031432082ba42a6b596a265 box11434_5_gram6_run0_eq (box11434_5_gram6_run32_eq)

def box11434_5_gram6 : Tree 12 := .close 45 0x53b7b38787a585925392a782b382938287328231213032102183813282312130321021838172324182312140213043203241403121304320817232414031213043203241403121304320426532414031432082ba42a6b596a265
private theorem box11434_5_gram6_checked : box11434_5_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11434_5_gram6_run (by decide +kernel)

private def box11434_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram5_right.bind (run row11434Orientation.signs 29 0x823121303210218381723241823021304320324140312130432032414031213043204265879232414031432082ba42a6b276a265765440314320))).map Grid.toRows)
private def box11434_5_gram7_run0 : Option (Grid 12) := box11434_5_gram7_run0Rows.map Grid.ofRows
private theorem box11434_5_gram7_run0_eq : (box11434_5_gram5_right.bind (run row11434Orientation.signs 29 0x823121303210218381723241823021304320324140312130432032414031213043204265879232414031432082ba42a6b276a265765440314320)) = box11434_5_gram7_run0 := by decide +kernel

private theorem box11434_5_gram7_run : box11434_5_gram5_right.bind (run row11434Orientation.signs 29 0x823121303210218381723241823021304320324140312130432032414031213043204265879232414031432082ba42a6b276a265765440314320) = box11434_5_gram7_run0 :=
  box11434_5_gram7_run0_eq

def box11434_5_gram7 : Tree 12 := .close 29 0x823121303210218381723241823021304320324140312130432032414031213043204265879232414031432082ba42a6b276a265765440314320
private theorem box11434_5_gram7_checked : box11434_5_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box11434_5_gram7_run (by decide +kernel)

def box11434_5_gram5 : Tree 12 := .split 5 0x40314320403143204031 5 6 (89116408366095) box11434_5_gram6 box11434_5_gram7
private theorem box11434_5_gram5_checked : box11434_5_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_5_gram5_run box11434_5_gram5_left_eq box11434_5_gram5_right_eq box11434_5_gram6_checked box11434_5_gram7_checked

private def box11434_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram4_right.bind (run row11434Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11434_5_gram8_run0 : Option (Grid 12) := box11434_5_gram8_run0Rows.map Grid.ofRows
private theorem box11434_5_gram8_run0_eq : (box11434_5_gram4_right.bind (run row11434Orientation.signs 1 0x4031)) = box11434_5_gram8_run0 := by decide +kernel

private theorem box11434_5_gram8_run : box11434_5_gram4_right.bind (run row11434Orientation.signs 1 0x4031) = box11434_5_gram8_run0 :=
  box11434_5_gram8_run0_eq

private def box11434_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram8_run0 0 0 5 6 (89116408366095) false).map Grid.toRows)
private def box11434_5_gram8_left : Option (Grid 12) := box11434_5_gram8_leftRows.map Grid.ofRows
private theorem box11434_5_gram8_left_eq : splitChild? row11434Orientation.signs box11434_5_gram8_run0 0 0 5 6 (89116408366095) false = box11434_5_gram8_left := by decide +kernel

private def box11434_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram8_run0 0 0 5 6 (89116408366095) true).map Grid.toRows)
private def box11434_5_gram8_right : Option (Grid 12) := box11434_5_gram8_rightRows.map Grid.ofRows
private theorem box11434_5_gram8_right_eq : splitChild? row11434Orientation.signs box11434_5_gram8_run0 0 0 5 6 (89116408366095) true = box11434_5_gram8_right := by decide +kernel

private def box11434_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram8_left.bind (run row11434Orientation.signs 32 0x82a686a586a285a28562865282312130321021838132823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043204265859232414031432082ba42a6a26540314320))).map Grid.toRows)
private def box11434_5_gram9_run0 : Option (Grid 12) := box11434_5_gram9_run0Rows.map Grid.ofRows
private theorem box11434_5_gram9_run0_eq : (box11434_5_gram8_left.bind (run row11434Orientation.signs 32 0x82a686a586a285a28562865282312130321021838132823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043204265859232414031432082ba42a6a26540314320)) = box11434_5_gram9_run0 := by decide +kernel

private def box11434_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram9_run0.bind (run row11434Orientation.signs 12 0x82a686a586a285a285628652823121303210218381328231))).map Grid.toRows)
private def box11434_5_gram9_run32 : Option (Grid 12) := box11434_5_gram9_run32Rows.map Grid.ofRows
private theorem box11434_5_gram9_run32_eq : (box11434_5_gram9_run0.bind (run row11434Orientation.signs 12 0x82a686a586a285a285628652823121303210218381328231)) = box11434_5_gram9_run32 := by decide +kernel

private theorem box11434_5_gram9_run : box11434_5_gram8_left.bind (run row11434Orientation.signs 44 0x82a686a586a285a28562865282312130321021838132823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043204265859232414031432082ba42a6a26540314320) = box11434_5_gram9_run32 :=
  run_from_eq row11434Orientation.signs 32 12 0x82a686a586a285a28562865282312130321021838132823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043204265859232414031432082ba42a6a26540314320 box11434_5_gram9_run0_eq (box11434_5_gram9_run32_eq)

def box11434_5_gram9 : Tree 12 := .close 44 0x82a686a586a285a28562865282312130321021838132823121303210218381723241823121402130432081723241403121304320324140312130432032414031213043204265859232414031432082ba42a6a26540314320
private theorem box11434_5_gram9_checked : box11434_5_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box11434_5_gram9_run (by decide +kernel)

private def box11434_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram8_right.bind (run row11434Orientation.signs 29 0x318281328231213032102183817232412130432082bab276324140312130432076b9426587923241432082ba82a642a686959765a26540314320))).map Grid.toRows)
private def box11434_5_gram10_run0 : Option (Grid 12) := box11434_5_gram10_run0Rows.map Grid.ofRows
private theorem box11434_5_gram10_run0_eq : (box11434_5_gram8_right.bind (run row11434Orientation.signs 29 0x318281328231213032102183817232412130432082bab276324140312130432076b9426587923241432082ba82a642a686959765a26540314320)) = box11434_5_gram10_run0 := by decide +kernel

private theorem box11434_5_gram10_run : box11434_5_gram8_right.bind (run row11434Orientation.signs 29 0x318281328231213032102183817232412130432082bab276324140312130432076b9426587923241432082ba82a642a686959765a26540314320) = box11434_5_gram10_run0 :=
  box11434_5_gram10_run0_eq

def box11434_5_gram10 : Tree 12 := .close 29 0x318281328231213032102183817232412130432082bab276324140312130432076b9426587923241432082ba82a642a686959765a26540314320
private theorem box11434_5_gram10_checked : box11434_5_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box11434_5_gram10_run (by decide +kernel)

def box11434_5_gram8 : Tree 12 := .split 1 0x4031 5 6 (89116408366095) box11434_5_gram9 box11434_5_gram10
private theorem box11434_5_gram8_checked : box11434_5_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_5_gram8_run box11434_5_gram8_left_eq box11434_5_gram8_right_eq box11434_5_gram9_checked box11434_5_gram10_checked

def box11434_5_gram4 : Tree 12 := .split 4 0x42a6b276a2657654 5 9 (61362788656164) box11434_5_gram5 box11434_5_gram8
private theorem box11434_5_gram4_checked : box11434_5_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_5_gram4_run box11434_5_gram4_left_eq box11434_5_gram4_right_eq box11434_5_gram5_checked box11434_5_gram8_checked

def box11434_5_gram2 : Tree 12 := .split 0 0x0 5 6 (65738790323292) box11434_5_gram3 box11434_5_gram4
private theorem box11434_5_gram2_checked : box11434_5_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_5_gram2_run box11434_5_gram2_left_eq box11434_5_gram2_right_eq box11434_5_gram3_checked box11434_5_gram4_checked

private def box11434_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram1_right.bind (run row11434Orientation.signs 11 0x4031432040314320403143204031432040319154a952))).map Grid.toRows)
private def box11434_5_gram11_run0 : Option (Grid 12) := box11434_5_gram11_run0Rows.map Grid.ofRows
private theorem box11434_5_gram11_run0_eq : (box11434_5_gram1_right.bind (run row11434Orientation.signs 11 0x4031432040314320403143204031432040319154a952)) = box11434_5_gram11_run0 := by decide +kernel

private theorem box11434_5_gram11_run : box11434_5_gram1_right.bind (run row11434Orientation.signs 11 0x4031432040314320403143204031432040319154a952) = box11434_5_gram11_run0 :=
  box11434_5_gram11_run0_eq

private def box11434_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram11_run0 0 0 5 6 (65738790323292) false).map Grid.toRows)
private def box11434_5_gram11_left : Option (Grid 12) := box11434_5_gram11_leftRows.map Grid.ofRows
private theorem box11434_5_gram11_left_eq : splitChild? row11434Orientation.signs box11434_5_gram11_run0 0 0 5 6 (65738790323292) false = box11434_5_gram11_left := by decide +kernel

private def box11434_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram11_run0 0 0 5 6 (65738790323292) true).map Grid.toRows)
private def box11434_5_gram11_right : Option (Grid 12) := box11434_5_gram11_rightRows.map Grid.ofRows
private theorem box11434_5_gram11_right_eq : splitChild? row11434Orientation.signs box11434_5_gram11_run0 0 0 5 6 (65738790323292) true = box11434_5_gram11_right := by decide +kernel

private def box11434_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram11_left.bind (run row11434Orientation.signs 32 0x718551949154518385a287329132813271323241823121304320321082ba92a6ba96b276a965a26542655394218395a265a2859253929382937281728732324140312130432082ba76b992a6ba96b276a9659765a265426595a265a29732324140312130432076b99765a265426565a232414031432042a6a26540314320))).map Grid.toRows)
private def box11434_5_gram12_run0 : Option (Grid 12) := box11434_5_gram12_run0Rows.map Grid.ofRows
private theorem box11434_5_gram12_run0_eq : (box11434_5_gram11_left.bind (run row11434Orientation.signs 32 0x718551949154518385a287329132813271323241823121304320321082ba92a6ba96b276a965a26542655394218395a265a2859253929382937281728732324140312130432082ba76b992a6ba96b276a9659765a265426595a265a29732324140312130432076b99765a265426565a232414031432042a6a26540314320)) = box11434_5_gram12_run0 := by decide +kernel

private def box11434_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram12_run0.bind (run row11434Orientation.signs 31 0x718551949154518385a287329132813271323241823121304320321082ba92a6ba96b276a965a26542655394218395a265a2859253929382937281728732))).map Grid.toRows)
private def box11434_5_gram12_run32 : Option (Grid 12) := box11434_5_gram12_run32Rows.map Grid.ofRows
private theorem box11434_5_gram12_run32_eq : (box11434_5_gram12_run0.bind (run row11434Orientation.signs 31 0x718551949154518385a287329132813271323241823121304320321082ba92a6ba96b276a965a26542655394218395a265a2859253929382937281728732)) = box11434_5_gram12_run32 := by decide +kernel

private theorem box11434_5_gram12_run : box11434_5_gram11_left.bind (run row11434Orientation.signs 63 0x718551949154518385a287329132813271323241823121304320321082ba92a6ba96b276a965a26542655394218395a265a2859253929382937281728732324140312130432082ba76b992a6ba96b276a9659765a265426595a265a29732324140312130432076b99765a265426565a232414031432042a6a26540314320) = box11434_5_gram12_run32 :=
  run_from_eq row11434Orientation.signs 32 31 0x718551949154518385a287329132813271323241823121304320321082ba92a6ba96b276a965a26542655394218395a265a2859253929382937281728732324140312130432082ba76b992a6ba96b276a9659765a265426595a265a29732324140312130432076b99765a265426565a232414031432042a6a26540314320 box11434_5_gram12_run0_eq (box11434_5_gram12_run32_eq)

def box11434_5_gram12 : Tree 12 := .close 63 0x718551949154518385a287329132813271323241823121304320321082ba92a6ba96b276a965a26542655394218395a265a2859253929382937281728732324140312130432082ba76b992a6ba96b276a9659765a265426595a265a29732324140312130432076b99765a265426565a232414031432042a6a26540314320
private theorem box11434_5_gram12_checked : box11434_5_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box11434_5_gram12_run (by decide +kernel)

private def box11434_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram11_right.bind (run row11434Orientation.signs 32 0x76b997b6327076b997b676b997b67032327076b997b6708276b997b6829582ba76b997b6b2768792958282ba76b997b6b27676b997b676b997b676b997b676b997b676b982a6869597657465a265))).map Grid.toRows)
private def box11434_5_gram13_run0 : Option (Grid 12) := box11434_5_gram13_run0Rows.map Grid.ofRows
private theorem box11434_5_gram13_run0_eq : (box11434_5_gram11_right.bind (run row11434Orientation.signs 32 0x76b997b6327076b997b676b997b67032327076b997b6708276b997b6829582ba76b997b6b2768792958282ba76b997b6b27676b997b676b997b676b997b676b997b676b982a6869597657465a265)) = box11434_5_gram13_run0 := by decide +kernel

private def box11434_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram13_run0.bind (run row11434Orientation.signs 7 0x76b997b6327076b997b676b997b6))).map Grid.toRows)
private def box11434_5_gram13_run32 : Option (Grid 12) := box11434_5_gram13_run32Rows.map Grid.ofRows
private theorem box11434_5_gram13_run32_eq : (box11434_5_gram13_run0.bind (run row11434Orientation.signs 7 0x76b997b6327076b997b676b997b6)) = box11434_5_gram13_run32 := by decide +kernel

private theorem box11434_5_gram13_run : box11434_5_gram11_right.bind (run row11434Orientation.signs 39 0x76b997b6327076b997b676b997b67032327076b997b6708276b997b6829582ba76b997b6b2768792958282ba76b997b6b27676b997b676b997b676b997b676b997b676b982a6869597657465a265) = box11434_5_gram13_run32 :=
  run_from_eq row11434Orientation.signs 32 7 0x76b997b6327076b997b676b997b67032327076b997b6708276b997b6829582ba76b997b6b2768792958282ba76b997b6b27676b997b676b997b676b997b676b997b676b982a6869597657465a265 box11434_5_gram13_run0_eq (box11434_5_gram13_run32_eq)

private def box11434_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram13_run32 0 0 5 9 (135565676098061) false).map Grid.toRows)
private def box11434_5_gram13_left : Option (Grid 12) := box11434_5_gram13_leftRows.map Grid.ofRows
private theorem box11434_5_gram13_left_eq : splitChild? row11434Orientation.signs box11434_5_gram13_run32 0 0 5 9 (135565676098061) false = box11434_5_gram13_left := by decide +kernel

private def box11434_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram13_run32 0 0 5 9 (135565676098061) true).map Grid.toRows)
private def box11434_5_gram13_right : Option (Grid 12) := box11434_5_gram13_rightRows.map Grid.ofRows
private theorem box11434_5_gram13_right_eq : splitChild? row11434Orientation.signs box11434_5_gram13_run32 0 0 5 9 (135565676098061) true = box11434_5_gram13_right := by decide +kernel

private def box11434_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram13_left.bind (run row11434Orientation.signs 32 0x87a28732a751a251823181502130321082baa198b27672a521a591755194a7648592a1528132a751a251504182314031815021304310321082ba76b9a19897b6b276218591755194a152975140514031815021304310321082ba76b997b6b2762185917551945082975140515041403191755194859282ba76b997b691755194432076b942759175519497b6b276749582959175519491722130))).map Grid.toRows)
private def box11434_5_gram14_run0 : Option (Grid 12) := box11434_5_gram14_run0Rows.map Grid.ofRows
private theorem box11434_5_gram14_run0_eq : (box11434_5_gram13_left.bind (run row11434Orientation.signs 32 0x87a28732a751a251823181502130321082baa198b27672a521a591755194a7648592a1528132a751a251504182314031815021304310321082ba76b9a19897b6b276218591755194a152975140514031815021304310321082ba76b997b6b2762185917551945082975140515041403191755194859282ba76b997b691755194432076b942759175519497b6b276749582959175519491722130)) = box11434_5_gram14_run0 := by decide +kernel

private def box11434_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram14_run0.bind (run row11434Orientation.signs 32 0x87a28732a751a251823181502130321082baa198b27672a521a591755194a7648592a1528132a751a251504182314031815021304310321082ba76b9a19897b6b276218591755194a152975140514031815021304310321082ba))).map Grid.toRows)
private def box11434_5_gram14_run32 : Option (Grid 12) := box11434_5_gram14_run32Rows.map Grid.ofRows
private theorem box11434_5_gram14_run32_eq : (box11434_5_gram14_run0.bind (run row11434Orientation.signs 32 0x87a28732a751a251823181502130321082baa198b27672a521a591755194a7648592a1528132a751a251504182314031815021304310321082ba76b9a19897b6b276218591755194a152975140514031815021304310321082ba)) = box11434_5_gram14_run32 := by decide +kernel

private def box11434_5_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram14_run32.bind (run row11434Orientation.signs 13 0x87a28732a751a251823181502130321082baa198b27672a521a5))).map Grid.toRows)
private def box11434_5_gram14_run64 : Option (Grid 12) := box11434_5_gram14_run64Rows.map Grid.ofRows
private theorem box11434_5_gram14_run64_eq : (box11434_5_gram14_run32.bind (run row11434Orientation.signs 13 0x87a28732a751a251823181502130321082baa198b27672a521a5)) = box11434_5_gram14_run64 := by decide +kernel

private theorem box11434_5_gram14_run : box11434_5_gram13_left.bind (run row11434Orientation.signs 77 0x87a28732a751a251823181502130321082baa198b27672a521a591755194a7648592a1528132a751a251504182314031815021304310321082ba76b9a19897b6b276218591755194a152975140514031815021304310321082ba76b997b6b2762185917551945082975140515041403191755194859282ba76b997b691755194432076b942759175519497b6b276749582959175519491722130) = box11434_5_gram14_run64 :=
  run_from_eq row11434Orientation.signs 32 45 0x87a28732a751a251823181502130321082baa198b27672a521a591755194a7648592a1528132a751a251504182314031815021304310321082ba76b9a19897b6b276218591755194a152975140514031815021304310321082ba76b997b6b2762185917551945082975140515041403191755194859282ba76b997b691755194432076b942759175519497b6b276749582959175519491722130 box11434_5_gram14_run0_eq (run_from_eq row11434Orientation.signs 32 13 0x87a28732a751a251823181502130321082baa198b27672a521a591755194a7648592a1528132a751a251504182314031815021304310321082ba76b9a19897b6b276218591755194a152975140514031815021304310321082ba box11434_5_gram14_run32_eq (box11434_5_gram14_run64_eq))

def box11434_5_gram14 : Tree 12 := .close 77 0x87a28732a751a251823181502130321082baa198b27672a521a591755194a7648592a1528132a751a251504182314031815021304310321082ba76b9a19897b6b276218591755194a152975140514031815021304310321082ba76b997b6b2762185917551945082975140515041403191755194859282ba76b997b691755194432076b942759175519497b6b276749582959175519491722130
private theorem box11434_5_gram14_checked : box11434_5_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box11434_5_gram14_run (by decide +kernel)

private def box11434_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram13_right.bind (run row11434Orientation.signs 8 0x91755194915451838592539291728172))).map Grid.toRows)
private def box11434_5_gram15_run0 : Option (Grid 12) := box11434_5_gram15_run0Rows.map Grid.ofRows
private theorem box11434_5_gram15_run0_eq : (box11434_5_gram13_right.bind (run row11434Orientation.signs 8 0x91755194915451838592539291728172)) = box11434_5_gram15_run0 := by decide +kernel

private theorem box11434_5_gram15_run : box11434_5_gram13_right.bind (run row11434Orientation.signs 8 0x91755194915451838592539291728172) = box11434_5_gram15_run0 :=
  box11434_5_gram15_run0_eq

def box11434_5_gram15 : Tree 12 := .close 8 0x91755194915451838592539291728172
private theorem box11434_5_gram15_checked : box11434_5_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box11434_5_gram15_run (by decide +kernel)

def box11434_5_gram13 : Tree 12 := .split 39 0x76b997b6327076b997b676b997b67032327076b997b6708276b997b6829582ba76b997b6b2768792958282ba76b997b6b27676b997b676b997b676b997b676b997b676b982a6869597657465a265 5 9 (135565676098061) box11434_5_gram14 box11434_5_gram15
private theorem box11434_5_gram13_checked : box11434_5_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box11434_5_gram13_run box11434_5_gram13_left_eq box11434_5_gram13_right_eq box11434_5_gram14_checked box11434_5_gram15_checked

def box11434_5_gram11 : Tree 12 := .split 11 0x4031432040314320403143204031432040319154a952 5 6 (65738790323292) box11434_5_gram12 box11434_5_gram13
private theorem box11434_5_gram11_checked : box11434_5_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_5_gram11_run box11434_5_gram11_left_eq box11434_5_gram11_right_eq box11434_5_gram12_checked box11434_5_gram13_checked

def box11434_5_gram1 : Tree 12 := .split 3 0x82a642a6a265 5 9 (103742023074643) box11434_5_gram2 box11434_5_gram11
private theorem box11434_5_gram1_checked : box11434_5_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_5_gram1_run box11434_5_gram1_left_eq box11434_5_gram1_right_eq box11434_5_gram2_checked box11434_5_gram11_checked

private def box11434_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram0_right.bind (run row11434Orientation.signs 3 0xb27676549562))).map Grid.toRows)
private def box11434_5_gram16_run0 : Option (Grid 12) := box11434_5_gram16_run0Rows.map Grid.ofRows
private theorem box11434_5_gram16_run0_eq : (box11434_5_gram0_right.bind (run row11434Orientation.signs 3 0xb27676549562)) = box11434_5_gram16_run0 := by decide +kernel

private theorem box11434_5_gram16_run : box11434_5_gram0_right.bind (run row11434Orientation.signs 3 0xb27676549562) = box11434_5_gram16_run0 :=
  box11434_5_gram16_run0_eq

private def box11434_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram16_run0 0 0 5 9 (77946171322582) false).map Grid.toRows)
private def box11434_5_gram16_left : Option (Grid 12) := box11434_5_gram16_leftRows.map Grid.ofRows
private theorem box11434_5_gram16_left_eq : splitChild? row11434Orientation.signs box11434_5_gram16_run0 0 0 5 9 (77946171322582) false = box11434_5_gram16_left := by decide +kernel

private def box11434_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram16_run0 0 0 5 9 (77946171322582) true).map Grid.toRows)
private def box11434_5_gram16_right : Option (Grid 12) := box11434_5_gram16_rightRows.map Grid.ofRows
private theorem box11434_5_gram16_right_eq : splitChild? row11434Orientation.signs box11434_5_gram16_run0 0 0 5 9 (77946171322582) true = box11434_5_gram16_right := by decide +kernel

private def box11434_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram16_left.bind (run row11434Orientation.signs 2 0x65b98295))).map Grid.toRows)
private def box11434_5_gram17_run0 : Option (Grid 12) := box11434_5_gram17_run0Rows.map Grid.ofRows
private theorem box11434_5_gram17_run0_eq : (box11434_5_gram16_left.bind (run row11434Orientation.signs 2 0x65b98295)) = box11434_5_gram17_run0 := by decide +kernel

private theorem box11434_5_gram17_run : box11434_5_gram16_left.bind (run row11434Orientation.signs 2 0x65b98295) = box11434_5_gram17_run0 :=
  box11434_5_gram17_run0_eq

private def box11434_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram17_run0 0 0 5 6 (144897181660515) false).map Grid.toRows)
private def box11434_5_gram17_left : Option (Grid 12) := box11434_5_gram17_leftRows.map Grid.ofRows
private theorem box11434_5_gram17_left_eq : splitChild? row11434Orientation.signs box11434_5_gram17_run0 0 0 5 6 (144897181660515) false = box11434_5_gram17_left := by decide +kernel

private def box11434_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram17_run0 0 0 5 6 (144897181660515) true).map Grid.toRows)
private def box11434_5_gram17_right : Option (Grid 12) := box11434_5_gram17_rightRows.map Grid.ofRows
private theorem box11434_5_gram17_right_eq : splitChild? row11434Orientation.signs box11434_5_gram17_run0 0 0 5 6 (144897181660515) true = box11434_5_gram17_right := by decide +kernel

private def box11434_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram17_left.bind (run row11434Orientation.signs 3 0x82ba82a6a265))).map Grid.toRows)
private def box11434_5_gram18_run0 : Option (Grid 12) := box11434_5_gram18_run0Rows.map Grid.ofRows
private theorem box11434_5_gram18_run0_eq : (box11434_5_gram17_left.bind (run row11434Orientation.signs 3 0x82ba82a6a265)) = box11434_5_gram18_run0 := by decide +kernel

private theorem box11434_5_gram18_run : box11434_5_gram17_left.bind (run row11434Orientation.signs 3 0x82ba82a6a265) = box11434_5_gram18_run0 :=
  box11434_5_gram18_run0_eq

private def box11434_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram18_run0 0 0 5 9 (48464862780134) false).map Grid.toRows)
private def box11434_5_gram18_left : Option (Grid 12) := box11434_5_gram18_leftRows.map Grid.ofRows
private theorem box11434_5_gram18_left_eq : splitChild? row11434Orientation.signs box11434_5_gram18_run0 0 0 5 9 (48464862780134) false = box11434_5_gram18_left := by decide +kernel

private def box11434_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram18_run0 0 0 5 9 (48464862780134) true).map Grid.toRows)
private def box11434_5_gram18_right : Option (Grid 12) := box11434_5_gram18_rightRows.map Grid.ofRows
private theorem box11434_5_gram18_right_eq : splitChild? row11434Orientation.signs box11434_5_gram18_run0 0 0 5 9 (48464862780134) true = box11434_5_gram18_right := by decide +kernel

private def box11434_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram18_left.bind (run row11434Orientation.signs 1 0x8295))).map Grid.toRows)
private def box11434_5_gram19_run0 : Option (Grid 12) := box11434_5_gram19_run0Rows.map Grid.ofRows
private theorem box11434_5_gram19_run0_eq : (box11434_5_gram18_left.bind (run row11434Orientation.signs 1 0x8295)) = box11434_5_gram19_run0 := by decide +kernel

private theorem box11434_5_gram19_run : box11434_5_gram18_left.bind (run row11434Orientation.signs 1 0x8295) = box11434_5_gram19_run0 :=
  box11434_5_gram19_run0_eq

private def box11434_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram19_run0 0 0 5 6 (128695604034706) false).map Grid.toRows)
private def box11434_5_gram19_left : Option (Grid 12) := box11434_5_gram19_leftRows.map Grid.ofRows
private theorem box11434_5_gram19_left_eq : splitChild? row11434Orientation.signs box11434_5_gram19_run0 0 0 5 6 (128695604034706) false = box11434_5_gram19_left := by decide +kernel

private def box11434_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_5_gram19_run0 0 0 5 6 (128695604034706) true).map Grid.toRows)
private def box11434_5_gram19_right : Option (Grid 12) := box11434_5_gram19_rightRows.map Grid.ofRows
private theorem box11434_5_gram19_right_eq : splitChild? row11434Orientation.signs box11434_5_gram19_run0 0 0 5 6 (128695604034706) true = box11434_5_gram19_right := by decide +kernel

private def box11434_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram19_left.bind (run row11434Orientation.signs 17 0x31202183817232412130328082baba96a95292a6a9658792a952437142a67465a265))).map Grid.toRows)
private def box11434_5_gram20_run0 : Option (Grid 12) := box11434_5_gram20_run0Rows.map Grid.ofRows
private theorem box11434_5_gram20_run0_eq : (box11434_5_gram19_left.bind (run row11434Orientation.signs 17 0x31202183817232412130328082baba96a95292a6a9658792a952437142a67465a265)) = box11434_5_gram20_run0 := by decide +kernel

private theorem box11434_5_gram20_run : box11434_5_gram19_left.bind (run row11434Orientation.signs 17 0x31202183817232412130328082baba96a95292a6a9658792a952437142a67465a265) = box11434_5_gram20_run0 :=
  box11434_5_gram20_run0_eq

def box11434_5_gram20 : Tree 12 := .close 17 0x31202183817232412130328082baba96a95292a6a9658792a952437142a67465a265
private theorem box11434_5_gram20_checked : box11434_5_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box11434_5_gram20_run (by decide +kernel)

private def box11434_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram19_right.bind (run row11434Orientation.signs 10 0x3120218787928721328082bab2769765a2657654))).map Grid.toRows)
private def box11434_5_gram21_run0 : Option (Grid 12) := box11434_5_gram21_run0Rows.map Grid.ofRows
private theorem box11434_5_gram21_run0_eq : (box11434_5_gram19_right.bind (run row11434Orientation.signs 10 0x3120218787928721328082bab2769765a2657654)) = box11434_5_gram21_run0 := by decide +kernel

private theorem box11434_5_gram21_run : box11434_5_gram19_right.bind (run row11434Orientation.signs 10 0x3120218787928721328082bab2769765a2657654) = box11434_5_gram21_run0 :=
  box11434_5_gram21_run0_eq

def box11434_5_gram21 : Tree 12 := .close 10 0x3120218787928721328082bab2769765a2657654
private theorem box11434_5_gram21_checked : box11434_5_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box11434_5_gram21_run (by decide +kernel)

def box11434_5_gram19 : Tree 12 := .split 1 0x8295 5 6 (128695604034706) box11434_5_gram20 box11434_5_gram21
private theorem box11434_5_gram19_checked : box11434_5_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box11434_5_gram19_run box11434_5_gram19_left_eq box11434_5_gram19_right_eq box11434_5_gram20_checked box11434_5_gram21_checked

private def box11434_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram18_right.bind (run row11434Orientation.signs 10 0x3182813282312130321021878792817282959765))).map Grid.toRows)
private def box11434_5_gram22_run0 : Option (Grid 12) := box11434_5_gram22_run0Rows.map Grid.ofRows
private theorem box11434_5_gram22_run0_eq : (box11434_5_gram18_right.bind (run row11434Orientation.signs 10 0x3182813282312130321021878792817282959765)) = box11434_5_gram22_run0 := by decide +kernel

private theorem box11434_5_gram22_run : box11434_5_gram18_right.bind (run row11434Orientation.signs 10 0x3182813282312130321021878792817282959765) = box11434_5_gram22_run0 :=
  box11434_5_gram22_run0_eq

def box11434_5_gram22 : Tree 12 := .close 10 0x3182813282312130321021878792817282959765
private theorem box11434_5_gram22_checked : box11434_5_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box11434_5_gram22_run (by decide +kernel)

def box11434_5_gram18 : Tree 12 := .split 3 0x82ba82a6a265 5 9 (48464862780134) box11434_5_gram19 box11434_5_gram22
private theorem box11434_5_gram18_checked : box11434_5_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box11434_5_gram18_run box11434_5_gram18_left_eq box11434_5_gram18_right_eq box11434_5_gram19_checked box11434_5_gram22_checked

private def box11434_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram17_right.bind (run row11434Orientation.signs 7 0x31202187879282ba82a69765a265))).map Grid.toRows)
private def box11434_5_gram23_run0 : Option (Grid 12) := box11434_5_gram23_run0Rows.map Grid.ofRows
private theorem box11434_5_gram23_run0_eq : (box11434_5_gram17_right.bind (run row11434Orientation.signs 7 0x31202187879282ba82a69765a265)) = box11434_5_gram23_run0 := by decide +kernel

private theorem box11434_5_gram23_run : box11434_5_gram17_right.bind (run row11434Orientation.signs 7 0x31202187879282ba82a69765a265) = box11434_5_gram23_run0 :=
  box11434_5_gram23_run0_eq

def box11434_5_gram23 : Tree 12 := .close 7 0x31202187879282ba82a69765a265
private theorem box11434_5_gram23_checked : box11434_5_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_5_gram23_run (by decide +kernel)

def box11434_5_gram17 : Tree 12 := .split 2 0x65b98295 5 6 (144897181660515) box11434_5_gram18 box11434_5_gram23
private theorem box11434_5_gram17_checked : box11434_5_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box11434_5_gram17_run box11434_5_gram17_left_eq box11434_5_gram17_right_eq box11434_5_gram18_checked box11434_5_gram23_checked

private def box11434_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_5_gram16_right.bind (run row11434Orientation.signs 23 0x8721823021308120321082baa2b8218782a6b276a2658792827182ba87b976b965b9a2b882b682a68695a2959765))).map Grid.toRows)
private def box11434_5_gram24_run0 : Option (Grid 12) := box11434_5_gram24_run0Rows.map Grid.ofRows
private theorem box11434_5_gram24_run0_eq : (box11434_5_gram16_right.bind (run row11434Orientation.signs 23 0x8721823021308120321082baa2b8218782a6b276a2658792827182ba87b976b965b9a2b882b682a68695a2959765)) = box11434_5_gram24_run0 := by decide +kernel

private theorem box11434_5_gram24_run : box11434_5_gram16_right.bind (run row11434Orientation.signs 23 0x8721823021308120321082baa2b8218782a6b276a2658792827182ba87b976b965b9a2b882b682a68695a2959765) = box11434_5_gram24_run0 :=
  box11434_5_gram24_run0_eq

def box11434_5_gram24 : Tree 12 := .close 23 0x8721823021308120321082baa2b8218782a6b276a2658792827182ba87b976b965b9a2b882b682a68695a2959765
private theorem box11434_5_gram24_checked : box11434_5_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box11434_5_gram24_run (by decide +kernel)

def box11434_5_gram16 : Tree 12 := .split 3 0xb27676549562 5 9 (77946171322582) box11434_5_gram17 box11434_5_gram24
private theorem box11434_5_gram16_checked : box11434_5_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_5_gram16_run box11434_5_gram16_left_eq box11434_5_gram16_right_eq box11434_5_gram17_checked box11434_5_gram24_checked

def box11434_5_gram0 : Tree 12 := .split 4 0x213086baa9b83270 5 6 (112494026408898) box11434_5_gram1 box11434_5_gram16
private theorem box11434_5_gram0_checked : box11434_5_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_5_start = true :=
  Tree.checkToFrom_split_eq box11434_5_gram0_run box11434_5_gram0_left_eq box11434_5_gram0_right_eq box11434_5_gram1_checked box11434_5_gram16_checked

def box11434_5 : CoherenceTree 12 := .box box11434_5_gram0

theorem box11434_5_checked : box11434_5.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11434_5_gram0)
    box11434_5_start_eq box11434_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
