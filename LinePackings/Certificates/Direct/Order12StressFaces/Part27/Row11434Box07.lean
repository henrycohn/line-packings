module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11434_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11434_7_start : Option (Grid 12) := box11434_7_startRows.map Grid.ofRows
private theorem box11434_7_start_eq : (some (angleStart row11434Pattern row11434Cuts (206373934487043, 206743370393976))) = box11434_7_start := by decide +kernel

private def box11434_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_start.bind (run row11434Orientation.signs 6 0x4031213086ba607243713270))).map Grid.toRows)
private def box11434_7_gram0_run0 : Option (Grid 12) := box11434_7_gram0_run0Rows.map Grid.ofRows
private theorem box11434_7_gram0_run0_eq : (box11434_7_start.bind (run row11434Orientation.signs 6 0x4031213086ba607243713270)) = box11434_7_gram0_run0 := by decide +kernel

private theorem box11434_7_gram0_run : box11434_7_start.bind (run row11434Orientation.signs 6 0x4031213086ba607243713270) = box11434_7_gram0_run0 :=
  box11434_7_gram0_run0_eq

private def box11434_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram0_run0 0 0 5 6 (113944985933378) false).map Grid.toRows)
private def box11434_7_gram0_left : Option (Grid 12) := box11434_7_gram0_leftRows.map Grid.ofRows
private theorem box11434_7_gram0_left_eq : splitChild? row11434Orientation.signs box11434_7_gram0_run0 0 0 5 6 (113944985933378) false = box11434_7_gram0_left := by decide +kernel

private def box11434_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram0_run0 0 0 5 6 (113944985933378) true).map Grid.toRows)
private def box11434_7_gram0_right : Option (Grid 12) := box11434_7_gram0_rightRows.map Grid.ofRows
private theorem box11434_7_gram0_right_eq : splitChild? row11434Orientation.signs box11434_7_gram0_run0 0 0 5 6 (113944985933378) true = box11434_7_gram0_right := by decide +kernel

private def box11434_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box11434_7_gram1_run0 : Option (Grid 12) := box11434_7_gram1_run0Rows.map Grid.ofRows
private theorem box11434_7_gram1_run0_eq : (box11434_7_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265)) = box11434_7_gram1_run0 := by decide +kernel

private theorem box11434_7_gram1_run : box11434_7_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265) = box11434_7_gram1_run0 :=
  box11434_7_gram1_run0_eq

private def box11434_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram1_run0 0 0 5 9 (102618860148518) false).map Grid.toRows)
private def box11434_7_gram1_left : Option (Grid 12) := box11434_7_gram1_leftRows.map Grid.ofRows
private theorem box11434_7_gram1_left_eq : splitChild? row11434Orientation.signs box11434_7_gram1_run0 0 0 5 9 (102618860148518) false = box11434_7_gram1_left := by decide +kernel

private def box11434_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram1_run0 0 0 5 9 (102618860148518) true).map Grid.toRows)
private def box11434_7_gram1_right : Option (Grid 12) := box11434_7_gram1_rightRows.map Grid.ofRows
private theorem box11434_7_gram1_right_eq : splitChild? row11434Orientation.signs box11434_7_gram1_run0 0 0 5 9 (102618860148518) true = box11434_7_gram1_right := by decide +kernel

private theorem box11434_7_gram2_run : box11434_7_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_7_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_7_gram1_left

private def box11434_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram1_left 0 0 5 6 (67545793703079) false).map Grid.toRows)
private def box11434_7_gram2_left : Option (Grid 12) := box11434_7_gram2_leftRows.map Grid.ofRows
private theorem box11434_7_gram2_left_eq : splitChild? row11434Orientation.signs box11434_7_gram1_left 0 0 5 6 (67545793703079) false = box11434_7_gram2_left := by decide +kernel

private def box11434_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram1_left 0 0 5 6 (67545793703079) true).map Grid.toRows)
private def box11434_7_gram2_right : Option (Grid 12) := box11434_7_gram2_rightRows.map Grid.ofRows
private theorem box11434_7_gram2_right_eq : splitChild? row11434Orientation.signs box11434_7_gram1_left 0 0 5 6 (67545793703079) true = box11434_7_gram2_right := by decide +kernel

private def box11434_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram2_left.bind (run row11434Orientation.signs 32 0x869586a285a2823121303210218385928172873232412130432082bab276426576a265a23241403121304320a265426565a23241403121304320a265426565a232414031432042a6a265))).map Grid.toRows)
private def box11434_7_gram3_run0 : Option (Grid 12) := box11434_7_gram3_run0Rows.map Grid.ofRows
private theorem box11434_7_gram3_run0_eq : (box11434_7_gram2_left.bind (run row11434Orientation.signs 32 0x869586a285a2823121303210218385928172873232412130432082bab276426576a265a23241403121304320a265426565a23241403121304320a265426565a232414031432042a6a265)) = box11434_7_gram3_run0 := by decide +kernel

private def box11434_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram3_run0.bind (run row11434Orientation.signs 5 0x869586a285a282312130))).map Grid.toRows)
private def box11434_7_gram3_run32 : Option (Grid 12) := box11434_7_gram3_run32Rows.map Grid.ofRows
private theorem box11434_7_gram3_run32_eq : (box11434_7_gram3_run0.bind (run row11434Orientation.signs 5 0x869586a285a282312130)) = box11434_7_gram3_run32 := by decide +kernel

private theorem box11434_7_gram3_run : box11434_7_gram2_left.bind (run row11434Orientation.signs 37 0x869586a285a2823121303210218385928172873232412130432082bab276426576a265a23241403121304320a265426565a23241403121304320a265426565a232414031432042a6a265) = box11434_7_gram3_run32 :=
  run_from_eq row11434Orientation.signs 32 5 0x869586a285a2823121303210218385928172873232412130432082bab276426576a265a23241403121304320a265426565a23241403121304320a265426565a232414031432042a6a265 box11434_7_gram3_run0_eq (box11434_7_gram3_run32_eq)

def box11434_7_gram3 : Tree 12 := .close 37 0x869586a285a2823121303210218385928172873232412130432082bab276426576a265a23241403121304320a265426565a23241403121304320a265426565a232414031432042a6a265
private theorem box11434_7_gram3_checked : box11434_7_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_7_gram3_run (by decide +kernel)

private def box11434_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram2_right.bind (run row11434Orientation.signs 2 0xb2767654))).map Grid.toRows)
private def box11434_7_gram4_run0 : Option (Grid 12) := box11434_7_gram4_run0Rows.map Grid.ofRows
private theorem box11434_7_gram4_run0_eq : (box11434_7_gram2_right.bind (run row11434Orientation.signs 2 0xb2767654)) = box11434_7_gram4_run0 := by decide +kernel

private theorem box11434_7_gram4_run : box11434_7_gram2_right.bind (run row11434Orientation.signs 2 0xb2767654) = box11434_7_gram4_run0 :=
  box11434_7_gram4_run0_eq

private def box11434_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram4_run0 0 0 5 9 (61882730810649) false).map Grid.toRows)
private def box11434_7_gram4_left : Option (Grid 12) := box11434_7_gram4_leftRows.map Grid.ofRows
private theorem box11434_7_gram4_left_eq : splitChild? row11434Orientation.signs box11434_7_gram4_run0 0 0 5 9 (61882730810649) false = box11434_7_gram4_left := by decide +kernel

private def box11434_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram4_run0 0 0 5 9 (61882730810649) true).map Grid.toRows)
private def box11434_7_gram4_right : Option (Grid 12) := box11434_7_gram4_rightRows.map Grid.ofRows
private theorem box11434_7_gram4_right_eq : splitChild? row11434Orientation.signs box11434_7_gram4_run0 0 0 5 9 (61882730810649) true = box11434_7_gram4_right := by decide +kernel

private theorem box11434_7_gram5_run : box11434_7_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_7_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_7_gram4_left

private def box11434_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram4_left 0 0 5 6 (90745389818228) false).map Grid.toRows)
private def box11434_7_gram5_left : Option (Grid 12) := box11434_7_gram5_leftRows.map Grid.ofRows
private theorem box11434_7_gram5_left_eq : splitChild? row11434Orientation.signs box11434_7_gram4_left 0 0 5 6 (90745389818228) false = box11434_7_gram5_left := by decide +kernel

private def box11434_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram4_left 0 0 5 6 (90745389818228) true).map Grid.toRows)
private def box11434_7_gram5_right : Option (Grid 12) := box11434_7_gram5_rightRows.map Grid.ofRows
private theorem box11434_7_gram5_right_eq : splitChild? row11434Orientation.signs box11434_7_gram4_left 0 0 5 6 (90745389818228) true = box11434_7_gram5_right := by decide +kernel

private def box11434_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram5_left.bind (run row11434Orientation.signs 32 0x21832130321021833210218381728732823121303210218381723241823121402130432032414031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265))).map Grid.toRows)
private def box11434_7_gram6_run0 : Option (Grid 12) := box11434_7_gram6_run0Rows.map Grid.ofRows
private theorem box11434_7_gram6_run0_eq : (box11434_7_gram5_left.bind (run row11434Orientation.signs 32 0x21832130321021833210218381728732823121303210218381723241823121402130432032414031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265)) = box11434_7_gram6_run0 := by decide +kernel

private def box11434_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram6_run0.bind (run row11434Orientation.signs 20 0x21832130321021833210218381728732823121303210218381723241823121402130432032414031))).map Grid.toRows)
private def box11434_7_gram6_run32 : Option (Grid 12) := box11434_7_gram6_run32Rows.map Grid.ofRows
private theorem box11434_7_gram6_run32_eq : (box11434_7_gram6_run0.bind (run row11434Orientation.signs 20 0x21832130321021833210218381728732823121303210218381723241823121402130432032414031)) = box11434_7_gram6_run32 := by decide +kernel

private theorem box11434_7_gram6_run : box11434_7_gram5_left.bind (run row11434Orientation.signs 52 0x21832130321021833210218381728732823121303210218381723241823121402130432032414031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265) = box11434_7_gram6_run32 :=
  run_from_eq row11434Orientation.signs 32 20 0x21832130321021833210218381728732823121303210218381723241823121402130432032414031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265 box11434_7_gram6_run0_eq (box11434_7_gram6_run32_eq)

private def box11434_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram6_run32 0 0 5 9 (41514666141714) false).map Grid.toRows)
private def box11434_7_gram6_left : Option (Grid 12) := box11434_7_gram6_leftRows.map Grid.ofRows
private theorem box11434_7_gram6_left_eq : splitChild? row11434Orientation.signs box11434_7_gram6_run32 0 0 5 9 (41514666141714) false = box11434_7_gram6_left := by decide +kernel

private def box11434_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram6_run32 0 0 5 9 (41514666141714) true).map Grid.toRows)
private def box11434_7_gram6_right : Option (Grid 12) := box11434_7_gram6_rightRows.map Grid.ofRows
private theorem box11434_7_gram6_right_eq : splitChild? row11434Orientation.signs box11434_7_gram6_run32 0 0 5 9 (41514666141714) true = box11434_7_gram6_right := by decide +kernel

private def box11434_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram6_left.bind (run row11434Orientation.signs 5 0x31828132823121303210))).map Grid.toRows)
private def box11434_7_gram7_run0 : Option (Grid 12) := box11434_7_gram7_run0Rows.map Grid.ofRows
private theorem box11434_7_gram7_run0_eq : (box11434_7_gram6_left.bind (run row11434Orientation.signs 5 0x31828132823121303210)) = box11434_7_gram7_run0 := by decide +kernel

private theorem box11434_7_gram7_run : box11434_7_gram6_left.bind (run row11434Orientation.signs 5 0x31828132823121303210) = box11434_7_gram7_run0 :=
  box11434_7_gram7_run0_eq

def box11434_7_gram7 : Tree 12 := .close 5 0x31828132823121303210
private theorem box11434_7_gram7_checked : box11434_7_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box11434_7_gram7_run (by decide +kernel)

private def box11434_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram6_right.bind (run row11434Orientation.signs 5 0x31828132823121303210))).map Grid.toRows)
private def box11434_7_gram8_run0 : Option (Grid 12) := box11434_7_gram8_run0Rows.map Grid.ofRows
private theorem box11434_7_gram8_run0_eq : (box11434_7_gram6_right.bind (run row11434Orientation.signs 5 0x31828132823121303210)) = box11434_7_gram8_run0 := by decide +kernel

private theorem box11434_7_gram8_run : box11434_7_gram6_right.bind (run row11434Orientation.signs 5 0x31828132823121303210) = box11434_7_gram8_run0 :=
  box11434_7_gram8_run0_eq

def box11434_7_gram8 : Tree 12 := .close 5 0x31828132823121303210
private theorem box11434_7_gram8_checked : box11434_7_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram8_run (by decide +kernel)

def box11434_7_gram6 : Tree 12 := .split 52 0x21832130321021833210218381728732823121303210218381723241823121402130432032414031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265 5 9 (41514666141714) box11434_7_gram7 box11434_7_gram8
private theorem box11434_7_gram6_checked : box11434_7_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram6_run box11434_7_gram6_left_eq box11434_7_gram6_right_eq box11434_7_gram7_checked box11434_7_gram8_checked

private def box11434_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram5_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654))).map Grid.toRows)
private def box11434_7_gram9_run0 : Option (Grid 12) := box11434_7_gram9_run0Rows.map Grid.ofRows
private theorem box11434_7_gram9_run0_eq : (box11434_7_gram5_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654)) = box11434_7_gram9_run0 := by decide +kernel

private theorem box11434_7_gram9_run : box11434_7_gram5_right.bind (run row11434Orientation.signs 4 0x42a6b276a2657654) = box11434_7_gram9_run0 :=
  box11434_7_gram9_run0_eq

private def box11434_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram9_run0 0 0 5 9 (41514666141714) false).map Grid.toRows)
private def box11434_7_gram9_left : Option (Grid 12) := box11434_7_gram9_leftRows.map Grid.ofRows
private theorem box11434_7_gram9_left_eq : splitChild? row11434Orientation.signs box11434_7_gram9_run0 0 0 5 9 (41514666141714) false = box11434_7_gram9_left := by decide +kernel

private def box11434_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram9_run0 0 0 5 9 (41514666141714) true).map Grid.toRows)
private def box11434_7_gram9_right : Option (Grid 12) := box11434_7_gram9_rightRows.map Grid.ofRows
private theorem box11434_7_gram9_right_eq : splitChild? row11434Orientation.signs box11434_7_gram9_run0 0 0 5 9 (41514666141714) true = box11434_7_gram9_right := by decide +kernel

private def box11434_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram9_left.bind (run row11434Orientation.signs 1 0xa952))).map Grid.toRows)
private def box11434_7_gram10_run0 : Option (Grid 12) := box11434_7_gram10_run0Rows.map Grid.ofRows
private theorem box11434_7_gram10_run0_eq : (box11434_7_gram9_left.bind (run row11434Orientation.signs 1 0xa952)) = box11434_7_gram10_run0 := by decide +kernel

private theorem box11434_7_gram10_run : box11434_7_gram9_left.bind (run row11434Orientation.signs 1 0xa952) = box11434_7_gram10_run0 :=
  box11434_7_gram10_run0_eq

private def box11434_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram10_run0 0 0 5 6 (102345187875803) false).map Grid.toRows)
private def box11434_7_gram10_left : Option (Grid 12) := box11434_7_gram10_leftRows.map Grid.ofRows
private theorem box11434_7_gram10_left_eq : splitChild? row11434Orientation.signs box11434_7_gram10_run0 0 0 5 6 (102345187875803) false = box11434_7_gram10_left := by decide +kernel

private def box11434_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram10_run0 0 0 5 6 (102345187875803) true).map Grid.toRows)
private def box11434_7_gram10_right : Option (Grid 12) := box11434_7_gram10_rightRows.map Grid.ofRows
private theorem box11434_7_gram10_right_eq : splitChild? row11434Orientation.signs box11434_7_gram10_run0 0 0 5 6 (102345187875803) true = box11434_7_gram10_right := by decide +kernel

private def box11434_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram10_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265))).map Grid.toRows)
private def box11434_7_gram11_run0 : Option (Grid 12) := box11434_7_gram11_run0Rows.map Grid.ofRows
private theorem box11434_7_gram11_run0_eq : (box11434_7_gram10_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265)) = box11434_7_gram11_run0 := by decide +kernel

private theorem box11434_7_gram11_run : box11434_7_gram10_left.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265) = box11434_7_gram11_run0 :=
  box11434_7_gram11_run0_eq

def box11434_7_gram11 : Tree 12 := .close 13 0x823121303210218381723241432082bab2a6ba96a965a2654265
private theorem box11434_7_gram11_checked : box11434_7_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box11434_7_gram11_run (by decide +kernel)

private def box11434_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram10_right.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265))).map Grid.toRows)
private def box11434_7_gram12_run0 : Option (Grid 12) := box11434_7_gram12_run0Rows.map Grid.ofRows
private theorem box11434_7_gram12_run0_eq : (box11434_7_gram10_right.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265)) = box11434_7_gram12_run0 := by decide +kernel

private theorem box11434_7_gram12_run : box11434_7_gram10_right.bind (run row11434Orientation.signs 13 0x823121303210218381723241432082bab2a6ba96a965a2654265) = box11434_7_gram12_run0 :=
  box11434_7_gram12_run0_eq

def box11434_7_gram12 : Tree 12 := .close 13 0x823121303210218381723241432082bab2a6ba96a965a2654265
private theorem box11434_7_gram12_checked : box11434_7_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram12_run (by decide +kernel)

def box11434_7_gram10 : Tree 12 := .split 1 0xa952 5 6 (102345187875803) box11434_7_gram11 box11434_7_gram12
private theorem box11434_7_gram10_checked : box11434_7_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram10_run box11434_7_gram10_left_eq box11434_7_gram10_right_eq box11434_7_gram11_checked box11434_7_gram12_checked

private def box11434_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram9_right.bind (run row11434Orientation.signs 10 0x879282ba92a6a965a95240314320926540314320))).map Grid.toRows)
private def box11434_7_gram13_run0 : Option (Grid 12) := box11434_7_gram13_run0Rows.map Grid.ofRows
private theorem box11434_7_gram13_run0_eq : (box11434_7_gram9_right.bind (run row11434Orientation.signs 10 0x879282ba92a6a965a95240314320926540314320)) = box11434_7_gram13_run0 := by decide +kernel

private theorem box11434_7_gram13_run : box11434_7_gram9_right.bind (run row11434Orientation.signs 10 0x879282ba92a6a965a95240314320926540314320) = box11434_7_gram13_run0 :=
  box11434_7_gram13_run0_eq

private def box11434_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram13_run0 0 0 5 6 (102345187875803) false).map Grid.toRows)
private def box11434_7_gram13_left : Option (Grid 12) := box11434_7_gram13_leftRows.map Grid.ofRows
private theorem box11434_7_gram13_left_eq : splitChild? row11434Orientation.signs box11434_7_gram13_run0 0 0 5 6 (102345187875803) false = box11434_7_gram13_left := by decide +kernel

private def box11434_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram13_run0 0 0 5 6 (102345187875803) true).map Grid.toRows)
private def box11434_7_gram13_right : Option (Grid 12) := box11434_7_gram13_rightRows.map Grid.ofRows
private theorem box11434_7_gram13_right_eq : splitChild? row11434Orientation.signs box11434_7_gram13_run0 0 0 5 6 (102345187875803) true = box11434_7_gram13_right := by decide +kernel

private def box11434_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram13_left.bind (run row11434Orientation.signs 15 0x823121303210218381723241432082baba964295a965a265426540314320))).map Grid.toRows)
private def box11434_7_gram14_run0 : Option (Grid 12) := box11434_7_gram14_run0Rows.map Grid.ofRows
private theorem box11434_7_gram14_run0_eq : (box11434_7_gram13_left.bind (run row11434Orientation.signs 15 0x823121303210218381723241432082baba964295a965a265426540314320)) = box11434_7_gram14_run0 := by decide +kernel

private theorem box11434_7_gram14_run : box11434_7_gram13_left.bind (run row11434Orientation.signs 15 0x823121303210218381723241432082baba964295a965a265426540314320) = box11434_7_gram14_run0 :=
  box11434_7_gram14_run0_eq

def box11434_7_gram14 : Tree 12 := .close 15 0x823121303210218381723241432082baba964295a965a265426540314320
private theorem box11434_7_gram14_checked : box11434_7_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box11434_7_gram14_run (by decide +kernel)

private def box11434_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram13_right.bind (run row11434Orientation.signs 11 0x823121303210218381723241432082ba4295a2654265))).map Grid.toRows)
private def box11434_7_gram15_run0 : Option (Grid 12) := box11434_7_gram15_run0Rows.map Grid.ofRows
private theorem box11434_7_gram15_run0_eq : (box11434_7_gram13_right.bind (run row11434Orientation.signs 11 0x823121303210218381723241432082ba4295a2654265)) = box11434_7_gram15_run0 := by decide +kernel

private theorem box11434_7_gram15_run : box11434_7_gram13_right.bind (run row11434Orientation.signs 11 0x823121303210218381723241432082ba4295a2654265) = box11434_7_gram15_run0 :=
  box11434_7_gram15_run0_eq

def box11434_7_gram15 : Tree 12 := .close 11 0x823121303210218381723241432082ba4295a2654265
private theorem box11434_7_gram15_checked : box11434_7_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram15_run (by decide +kernel)

def box11434_7_gram13 : Tree 12 := .split 10 0x879282ba92a6a965a95240314320926540314320 5 6 (102345187875803) box11434_7_gram14 box11434_7_gram15
private theorem box11434_7_gram13_checked : box11434_7_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box11434_7_gram13_run box11434_7_gram13_left_eq box11434_7_gram13_right_eq box11434_7_gram14_checked box11434_7_gram15_checked

def box11434_7_gram9 : Tree 12 := .split 4 0x42a6b276a2657654 5 9 (41514666141714) box11434_7_gram10 box11434_7_gram13
private theorem box11434_7_gram9_checked : box11434_7_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box11434_7_gram9_run box11434_7_gram9_left_eq box11434_7_gram9_right_eq box11434_7_gram10_checked box11434_7_gram13_checked

def box11434_7_gram5 : Tree 12 := .split 0 0x0 5 6 (90745389818228) box11434_7_gram6 box11434_7_gram9
private theorem box11434_7_gram5_checked : box11434_7_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram5_run box11434_7_gram5_left_eq box11434_7_gram5_right_eq box11434_7_gram6_checked box11434_7_gram9_checked

private theorem box11434_7_gram16_run : box11434_7_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_7_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_7_gram4_right

private def box11434_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram4_right 0 0 5 6 (90745389818228) false).map Grid.toRows)
private def box11434_7_gram16_left : Option (Grid 12) := box11434_7_gram16_leftRows.map Grid.ofRows
private theorem box11434_7_gram16_left_eq : splitChild? row11434Orientation.signs box11434_7_gram4_right 0 0 5 6 (90745389818228) false = box11434_7_gram16_left := by decide +kernel

private def box11434_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram4_right 0 0 5 6 (90745389818228) true).map Grid.toRows)
private def box11434_7_gram16_right : Option (Grid 12) := box11434_7_gram16_rightRows.map Grid.ofRows
private theorem box11434_7_gram16_right_eq : splitChild? row11434Orientation.signs box11434_7_gram4_right 0 0 5 6 (90745389818228) true = box11434_7_gram16_right := by decide +kernel

private def box11434_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram16_left.bind (run row11434Orientation.signs 32 0x21832130321021833210218381728732823121303210218381723241214021304320324182314031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265))).map Grid.toRows)
private def box11434_7_gram17_run0 : Option (Grid 12) := box11434_7_gram17_run0Rows.map Grid.ofRows
private theorem box11434_7_gram17_run0_eq : (box11434_7_gram16_left.bind (run row11434Orientation.signs 32 0x21832130321021833210218381728732823121303210218381723241214021304320324182314031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265)) = box11434_7_gram17_run0 := by decide +kernel

private def box11434_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram17_run0.bind (run row11434Orientation.signs 20 0x21832130321021833210218381728732823121303210218381723241214021304320324182314031))).map Grid.toRows)
private def box11434_7_gram17_run32 : Option (Grid 12) := box11434_7_gram17_run32Rows.map Grid.ofRows
private theorem box11434_7_gram17_run32_eq : (box11434_7_gram17_run0.bind (run row11434Orientation.signs 20 0x21832130321021833210218381728732823121303210218381723241214021304320324182314031)) = box11434_7_gram17_run32 := by decide +kernel

private theorem box11434_7_gram17_run : box11434_7_gram16_left.bind (run row11434Orientation.signs 52 0x21832130321021833210218381728732823121303210218381723241214021304320324182314031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265) = box11434_7_gram17_run32 :=
  run_from_eq row11434Orientation.signs 32 20 0x21832130321021833210218381728732823121303210218381723241214021304320324182314031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265 box11434_7_gram17_run0_eq (box11434_7_gram17_run32_eq)

private def box11434_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram17_run32 0 0 5 9 (82250795479583) false).map Grid.toRows)
private def box11434_7_gram17_left : Option (Grid 12) := box11434_7_gram17_leftRows.map Grid.ofRows
private theorem box11434_7_gram17_left_eq : splitChild? row11434Orientation.signs box11434_7_gram17_run32 0 0 5 9 (82250795479583) false = box11434_7_gram17_left := by decide +kernel

private def box11434_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram17_run32 0 0 5 9 (82250795479583) true).map Grid.toRows)
private def box11434_7_gram17_right : Option (Grid 12) := box11434_7_gram17_rightRows.map Grid.ofRows
private theorem box11434_7_gram17_right_eq : splitChild? row11434Orientation.signs box11434_7_gram17_run32 0 0 5 9 (82250795479583) true = box11434_7_gram17_right := by decide +kernel

private def box11434_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram17_left.bind (run row11434Orientation.signs 5 0x31828132823121303210))).map Grid.toRows)
private def box11434_7_gram18_run0 : Option (Grid 12) := box11434_7_gram18_run0Rows.map Grid.ofRows
private theorem box11434_7_gram18_run0_eq : (box11434_7_gram17_left.bind (run row11434Orientation.signs 5 0x31828132823121303210)) = box11434_7_gram18_run0 := by decide +kernel

private theorem box11434_7_gram18_run : box11434_7_gram17_left.bind (run row11434Orientation.signs 5 0x31828132823121303210) = box11434_7_gram18_run0 :=
  box11434_7_gram18_run0_eq

def box11434_7_gram18 : Tree 12 := .close 5 0x31828132823121303210
private theorem box11434_7_gram18_checked : box11434_7_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box11434_7_gram18_run (by decide +kernel)

private def box11434_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram17_right.bind (run row11434Orientation.signs 5 0x31828132823121303210))).map Grid.toRows)
private def box11434_7_gram19_run0 : Option (Grid 12) := box11434_7_gram19_run0Rows.map Grid.ofRows
private theorem box11434_7_gram19_run0_eq : (box11434_7_gram17_right.bind (run row11434Orientation.signs 5 0x31828132823121303210)) = box11434_7_gram19_run0 := by decide +kernel

private theorem box11434_7_gram19_run : box11434_7_gram17_right.bind (run row11434Orientation.signs 5 0x31828132823121303210) = box11434_7_gram19_run0 :=
  box11434_7_gram19_run0_eq

def box11434_7_gram19 : Tree 12 := .close 5 0x31828132823121303210
private theorem box11434_7_gram19_checked : box11434_7_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram19_run (by decide +kernel)

def box11434_7_gram17 : Tree 12 := .split 52 0x21832130321021833210218381728732823121303210218381723241214021304320324182314031402121304320817232414031213043203241403121304320324140312130432032414031213043203241403121304320426532414031432082ba42a6a2654265 5 9 (82250795479583) box11434_7_gram18 box11434_7_gram19
private theorem box11434_7_gram17_checked : box11434_7_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram17_run box11434_7_gram17_left_eq box11434_7_gram17_right_eq box11434_7_gram18_checked box11434_7_gram19_checked

private def box11434_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram16_right.bind (run row11434Orientation.signs 13 0xb276879282ba76b9b276978282ba76b982a642a686959765a265))).map Grid.toRows)
private def box11434_7_gram20_run0 : Option (Grid 12) := box11434_7_gram20_run0Rows.map Grid.ofRows
private theorem box11434_7_gram20_run0_eq : (box11434_7_gram16_right.bind (run row11434Orientation.signs 13 0xb276879282ba76b9b276978282ba76b982a642a686959765a265)) = box11434_7_gram20_run0 := by decide +kernel

private theorem box11434_7_gram20_run : box11434_7_gram16_right.bind (run row11434Orientation.signs 13 0xb276879282ba76b9b276978282ba76b982a642a686959765a265) = box11434_7_gram20_run0 :=
  box11434_7_gram20_run0_eq

private def box11434_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram20_run0 0 0 5 9 (82250795479583) false).map Grid.toRows)
private def box11434_7_gram20_left : Option (Grid 12) := box11434_7_gram20_leftRows.map Grid.ofRows
private theorem box11434_7_gram20_left_eq : splitChild? row11434Orientation.signs box11434_7_gram20_run0 0 0 5 9 (82250795479583) false = box11434_7_gram20_left := by decide +kernel

private def box11434_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram20_run0 0 0 5 9 (82250795479583) true).map Grid.toRows)
private def box11434_7_gram20_right : Option (Grid 12) := box11434_7_gram20_rightRows.map Grid.ofRows
private theorem box11434_7_gram20_right_eq : splitChild? row11434Orientation.signs box11434_7_gram20_run0 0 0 5 9 (82250795479583) true = box11434_7_gram20_right := by decide +kernel

private def box11434_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram20_left.bind (run row11434Orientation.signs 20 0x40314320403143204031213043204031327043207032403132704320708240314320829540314320))).map Grid.toRows)
private def box11434_7_gram21_run0 : Option (Grid 12) := box11434_7_gram21_run0Rows.map Grid.ofRows
private theorem box11434_7_gram21_run0_eq : (box11434_7_gram20_left.bind (run row11434Orientation.signs 20 0x40314320403143204031213043204031327043207032403132704320708240314320829540314320)) = box11434_7_gram21_run0 := by decide +kernel

private theorem box11434_7_gram21_run : box11434_7_gram20_left.bind (run row11434Orientation.signs 20 0x40314320403143204031213043204031327043207032403132704320708240314320829540314320) = box11434_7_gram21_run0 :=
  box11434_7_gram21_run0_eq

private def box11434_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram21_run0 0 0 5 6 (102345187875803) false).map Grid.toRows)
private def box11434_7_gram21_left : Option (Grid 12) := box11434_7_gram21_leftRows.map Grid.ofRows
private theorem box11434_7_gram21_left_eq : splitChild? row11434Orientation.signs box11434_7_gram21_run0 0 0 5 6 (102345187875803) false = box11434_7_gram21_left := by decide +kernel

private def box11434_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram21_run0 0 0 5 6 (102345187875803) true).map Grid.toRows)
private def box11434_7_gram21_right : Option (Grid 12) := box11434_7_gram21_rightRows.map Grid.ofRows
private theorem box11434_7_gram21_right_eq : splitChild? row11434Orientation.signs box11434_7_gram21_run0 0 0 5 6 (102345187875803) true = box11434_7_gram21_right := by decide +kernel

private def box11434_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram21_left.bind (run row11434Orientation.signs 18 0x823121308120321082baba96a96521838172a9523241432082ba4295a265926540314320))).map Grid.toRows)
private def box11434_7_gram22_run0 : Option (Grid 12) := box11434_7_gram22_run0Rows.map Grid.ofRows
private theorem box11434_7_gram22_run0_eq : (box11434_7_gram21_left.bind (run row11434Orientation.signs 18 0x823121308120321082baba96a96521838172a9523241432082ba4295a265926540314320)) = box11434_7_gram22_run0 := by decide +kernel

private theorem box11434_7_gram22_run : box11434_7_gram21_left.bind (run row11434Orientation.signs 18 0x823121308120321082baba96a96521838172a9523241432082ba4295a265926540314320) = box11434_7_gram22_run0 :=
  box11434_7_gram22_run0_eq

def box11434_7_gram22 : Tree 12 := .close 18 0x823121308120321082baba96a96521838172a9523241432082ba4295a265926540314320
private theorem box11434_7_gram22_checked : box11434_7_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box11434_7_gram22_run (by decide +kernel)

private def box11434_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram21_right.bind (run row11434Orientation.signs 9 0x82312130321021838172324182baa2654265))).map Grid.toRows)
private def box11434_7_gram23_run0 : Option (Grid 12) := box11434_7_gram23_run0Rows.map Grid.ofRows
private theorem box11434_7_gram23_run0_eq : (box11434_7_gram21_right.bind (run row11434Orientation.signs 9 0x82312130321021838172324182baa2654265)) = box11434_7_gram23_run0 := by decide +kernel

private theorem box11434_7_gram23_run : box11434_7_gram21_right.bind (run row11434Orientation.signs 9 0x82312130321021838172324182baa2654265) = box11434_7_gram23_run0 :=
  box11434_7_gram23_run0_eq

def box11434_7_gram23 : Tree 12 := .close 9 0x82312130321021838172324182baa2654265
private theorem box11434_7_gram23_checked : box11434_7_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram23_run (by decide +kernel)

def box11434_7_gram21 : Tree 12 := .split 20 0x40314320403143204031213043204031327043207032403132704320708240314320829540314320 5 6 (102345187875803) box11434_7_gram22 box11434_7_gram23
private theorem box11434_7_gram21_checked : box11434_7_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram21_run box11434_7_gram21_left_eq box11434_7_gram21_right_eq box11434_7_gram22_checked box11434_7_gram23_checked

private def box11434_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram20_right.bind (run row11434Orientation.signs 14 0x82312130321021832130321082ba2187b27687928172769582959765))).map Grid.toRows)
private def box11434_7_gram24_run0 : Option (Grid 12) := box11434_7_gram24_run0Rows.map Grid.ofRows
private theorem box11434_7_gram24_run0_eq : (box11434_7_gram20_right.bind (run row11434Orientation.signs 14 0x82312130321021832130321082ba2187b27687928172769582959765)) = box11434_7_gram24_run0 := by decide +kernel

private theorem box11434_7_gram24_run : box11434_7_gram20_right.bind (run row11434Orientation.signs 14 0x82312130321021832130321082ba2187b27687928172769582959765) = box11434_7_gram24_run0 :=
  box11434_7_gram24_run0_eq

def box11434_7_gram24 : Tree 12 := .close 14 0x82312130321021832130321082ba2187b27687928172769582959765
private theorem box11434_7_gram24_checked : box11434_7_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram24_run (by decide +kernel)

def box11434_7_gram20 : Tree 12 := .split 13 0xb276879282ba76b9b276978282ba76b982a642a686959765a265 5 9 (82250795479583) box11434_7_gram21 box11434_7_gram24
private theorem box11434_7_gram20_checked : box11434_7_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box11434_7_gram20_run box11434_7_gram20_left_eq box11434_7_gram20_right_eq box11434_7_gram21_checked box11434_7_gram24_checked

def box11434_7_gram16 : Tree 12 := .split 0 0x0 5 6 (90745389818228) box11434_7_gram17 box11434_7_gram20
private theorem box11434_7_gram16_checked : box11434_7_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_7_gram16_run box11434_7_gram16_left_eq box11434_7_gram16_right_eq box11434_7_gram17_checked box11434_7_gram20_checked

def box11434_7_gram4 : Tree 12 := .split 2 0xb2767654 5 9 (61882730810649) box11434_7_gram5 box11434_7_gram16
private theorem box11434_7_gram4_checked : box11434_7_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_7_gram4_run box11434_7_gram4_left_eq box11434_7_gram4_right_eq box11434_7_gram5_checked box11434_7_gram16_checked

def box11434_7_gram2 : Tree 12 := .split 0 0x0 5 6 (67545793703079) box11434_7_gram3 box11434_7_gram4
private theorem box11434_7_gram2_checked : box11434_7_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram2_run box11434_7_gram2_left_eq box11434_7_gram2_right_eq box11434_7_gram3_checked box11434_7_gram4_checked

private theorem box11434_7_gram25_run : box11434_7_gram1_right.bind (run row11434Orientation.signs 0 0x0) = box11434_7_gram1_right :=
  run_from_zero row11434Orientation.signs 0 box11434_7_gram1_right

private def box11434_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram1_right 0 0 5 6 (67545793703079) false).map Grid.toRows)
private def box11434_7_gram25_left : Option (Grid 12) := box11434_7_gram25_leftRows.map Grid.ofRows
private theorem box11434_7_gram25_left_eq : splitChild? row11434Orientation.signs box11434_7_gram1_right 0 0 5 6 (67545793703079) false = box11434_7_gram25_left := by decide +kernel

private def box11434_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram1_right 0 0 5 6 (67545793703079) true).map Grid.toRows)
private def box11434_7_gram25_right : Option (Grid 12) := box11434_7_gram25_rightRows.map Grid.ofRows
private theorem box11434_7_gram25_right_eq : splitChild? row11434Orientation.signs box11434_7_gram1_right 0 0 5 6 (67545793703079) true = box11434_7_gram25_right := by decide +kernel

private def box11434_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram25_left.bind (run row11434Orientation.signs 32 0xa852853282312130321082bab276a2655394218393823241823121304320321082ba76b9b2764265218365a2859295829372817297328732324140312130432082ba76b9b2769765a265426565a287929732324140312130432082ba76b9b2769765a265426565a232414031432042a6a265))).map Grid.toRows)
private def box11434_7_gram26_run0 : Option (Grid 12) := box11434_7_gram26_run0Rows.map Grid.ofRows
private theorem box11434_7_gram26_run0_eq : (box11434_7_gram25_left.bind (run row11434Orientation.signs 32 0xa852853282312130321082bab276a2655394218393823241823121304320321082ba76b9b2764265218365a2859295829372817297328732324140312130432082ba76b9b2769765a265426565a287929732324140312130432082ba76b9b2769765a265426565a232414031432042a6a265)) = box11434_7_gram26_run0 := by decide +kernel

private def box11434_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram26_run0.bind (run row11434Orientation.signs 25 0xa852853282312130321082bab276a2655394218393823241823121304320321082ba76b9b2764265218365a2859295829372))).map Grid.toRows)
private def box11434_7_gram26_run32 : Option (Grid 12) := box11434_7_gram26_run32Rows.map Grid.ofRows
private theorem box11434_7_gram26_run32_eq : (box11434_7_gram26_run0.bind (run row11434Orientation.signs 25 0xa852853282312130321082bab276a2655394218393823241823121304320321082ba76b9b2764265218365a2859295829372)) = box11434_7_gram26_run32 := by decide +kernel

private theorem box11434_7_gram26_run : box11434_7_gram25_left.bind (run row11434Orientation.signs 57 0xa852853282312130321082bab276a2655394218393823241823121304320321082ba76b9b2764265218365a2859295829372817297328732324140312130432082ba76b9b2769765a265426565a287929732324140312130432082ba76b9b2769765a265426565a232414031432042a6a265) = box11434_7_gram26_run32 :=
  run_from_eq row11434Orientation.signs 32 25 0xa852853282312130321082bab276a2655394218393823241823121304320321082ba76b9b2764265218365a2859295829372817297328732324140312130432082ba76b9b2769765a265426565a287929732324140312130432082ba76b9b2769765a265426565a232414031432042a6a265 box11434_7_gram26_run0_eq (box11434_7_gram26_run32_eq)

def box11434_7_gram26 : Tree 12 := .close 57 0xa852853282312130321082bab276a2655394218393823241823121304320321082ba76b9b2764265218365a2859295829372817297328732324140312130432082ba76b9b2769765a265426565a287929732324140312130432082ba76b9b2769765a265426565a232414031432042a6a265
private theorem box11434_7_gram26_checked : box11434_7_gram26.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box11434_7_gram26_run (by decide +kernel)

private def box11434_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram25_right.bind (run row11434Orientation.signs 15 0x82bab27676b9327097b67082b07276b997b68295879276b982a686959765))).map Grid.toRows)
private def box11434_7_gram27_run0 : Option (Grid 12) := box11434_7_gram27_run0Rows.map Grid.ofRows
private theorem box11434_7_gram27_run0_eq : (box11434_7_gram25_right.bind (run row11434Orientation.signs 15 0x82bab27676b9327097b67082b07276b997b68295879276b982a686959765)) = box11434_7_gram27_run0 := by decide +kernel

private theorem box11434_7_gram27_run : box11434_7_gram25_right.bind (run row11434Orientation.signs 15 0x82bab27676b9327097b67082b07276b997b68295879276b982a686959765) = box11434_7_gram27_run0 :=
  box11434_7_gram27_run0_eq

private def box11434_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram27_run0 0 0 5 9 (133071746690339) false).map Grid.toRows)
private def box11434_7_gram27_left : Option (Grid 12) := box11434_7_gram27_leftRows.map Grid.ofRows
private theorem box11434_7_gram27_left_eq : splitChild? row11434Orientation.signs box11434_7_gram27_run0 0 0 5 9 (133071746690339) false = box11434_7_gram27_left := by decide +kernel

private def box11434_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram27_run0 0 0 5 9 (133071746690339) true).map Grid.toRows)
private def box11434_7_gram27_right : Option (Grid 12) := box11434_7_gram27_rightRows.map Grid.ofRows
private theorem box11434_7_gram27_right_eq : splitChild? row11434Orientation.signs box11434_7_gram27_run0 0 0 5 9 (133071746690339) true = box11434_7_gram27_right := by decide +kernel

private def box11434_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram27_left.bind (run row11434Orientation.signs 32 0x76b940312130432097b6427540313270432076b997b674954275703240313270432076b997b6749542757082703240313270432082ba76b9a2b897b6b2767495427570324031432076b997b6749542754031432076b997b67495427576b997b67495))).map Grid.toRows)
private def box11434_7_gram28_run0 : Option (Grid 12) := box11434_7_gram28_run0Rows.map Grid.ofRows
private theorem box11434_7_gram28_run0_eq : (box11434_7_gram27_left.bind (run row11434Orientation.signs 32 0x76b940312130432097b6427540313270432076b997b674954275703240313270432076b997b6749542757082703240313270432082ba76b9a2b897b6b2767495427570324031432076b997b6749542754031432076b997b67495427576b997b67495)) = box11434_7_gram28_run0 := by decide +kernel

private def box11434_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram28_run0.bind (run row11434Orientation.signs 17 0x76b940312130432097b6427540313270432076b997b6749542757032403132704320))).map Grid.toRows)
private def box11434_7_gram28_run32 : Option (Grid 12) := box11434_7_gram28_run32Rows.map Grid.ofRows
private theorem box11434_7_gram28_run32_eq : (box11434_7_gram28_run0.bind (run row11434Orientation.signs 17 0x76b940312130432097b6427540313270432076b997b6749542757032403132704320)) = box11434_7_gram28_run32 := by decide +kernel

private theorem box11434_7_gram28_run : box11434_7_gram27_left.bind (run row11434Orientation.signs 49 0x76b940312130432097b6427540313270432076b997b674954275703240313270432076b997b6749542757082703240313270432082ba76b9a2b897b6b2767495427570324031432076b997b6749542754031432076b997b67495427576b997b67495) = box11434_7_gram28_run32 :=
  run_from_eq row11434Orientation.signs 32 17 0x76b940312130432097b6427540313270432076b997b674954275703240313270432076b997b6749542757082703240313270432082ba76b9a2b897b6b2767495427570324031432076b997b6749542754031432076b997b67495427576b997b67495 box11434_7_gram28_run0_eq (box11434_7_gram28_run32_eq)

private def box11434_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram28_run32 0 0 5 6 (90745389818228) false).map Grid.toRows)
private def box11434_7_gram28_left : Option (Grid 12) := box11434_7_gram28_leftRows.map Grid.ofRows
private theorem box11434_7_gram28_left_eq : splitChild? row11434Orientation.signs box11434_7_gram28_run32 0 0 5 6 (90745389818228) false = box11434_7_gram28_left := by decide +kernel

private def box11434_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram28_run32 0 0 5 6 (90745389818228) true).map Grid.toRows)
private def box11434_7_gram28_right : Option (Grid 12) := box11434_7_gram28_rightRows.map Grid.ofRows
private theorem box11434_7_gram28_right_eq : splitChild? row11434Orientation.signs box11434_7_gram28_run32 0 0 5 6 (90745389818228) true = box11434_7_gram28_right := by decide +kernel

private def box11434_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram28_left.bind (run row11434Orientation.signs 32 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a152813240518231403121304320321082ba76b997b6b276b195917551942183324140318150b1302130432082ba76b997b6b27691755194b08250829132324140312130432082ba76b997b6b0a45042324140312130432076b997b6b276b49542658592b3729372a06232414031432082ba76b9b2a997b642a6b596b276a96597657465a265607240314320))).map Grid.toRows)
private def box11434_7_gram29_run0 : Option (Grid 12) := box11434_7_gram29_run0Rows.map Grid.ofRows
private theorem box11434_7_gram29_run0_eq : (box11434_7_gram28_left.bind (run row11434Orientation.signs 32 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a152813240518231403121304320321082ba76b997b6b276b195917551942183324140318150b1302130432082ba76b997b6b27691755194b08250829132324140312130432082ba76b997b6b0a45042324140312130432076b997b6b276b49542658592b3729372a06232414031432082ba76b9b2a997b642a6b596b276a96597657465a265607240314320)) = box11434_7_gram29_run0 := by decide +kernel

private def box11434_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram29_run0.bind (run row11434Orientation.signs 32 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a152813240518231403121304320321082ba76b997b6b276b195917551942183324140318150b1302130432082ba76b997b6b27691755194b08250829132324140312130432082ba76b997b6))).map Grid.toRows)
private def box11434_7_gram29_run32 : Option (Grid 12) := box11434_7_gram29_run32Rows.map Grid.ofRows
private theorem box11434_7_gram29_run32_eq : (box11434_7_gram29_run0.bind (run row11434Orientation.signs 32 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a152813240518231403121304320321082ba76b997b6b276b195917551942183324140318150b1302130432082ba76b997b6b27691755194b08250829132324140312130432082ba76b997b6)) = box11434_7_gram29_run32 := by decide +kernel

private def box11434_7_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram29_run32.bind (run row11434Orientation.signs 32 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a15281324051823140312130))).map Grid.toRows)
private def box11434_7_gram29_run64 : Option (Grid 12) := box11434_7_gram29_run64Rows.map Grid.ofRows
private theorem box11434_7_gram29_run64_eq : (box11434_7_gram29_run32.bind (run row11434Orientation.signs 32 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a15281324051823140312130)) = box11434_7_gram29_run64 := by decide +kernel

private def box11434_7_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram29_run64.bind (run row11434Orientation.signs 7 0xb185b175519491748592b5827432))).map Grid.toRows)
private def box11434_7_gram29_run96 : Option (Grid 12) := box11434_7_gram29_run96Rows.map Grid.ofRows
private theorem box11434_7_gram29_run96_eq : (box11434_7_gram29_run64.bind (run row11434Orientation.signs 7 0xb185b175519491748592b5827432)) = box11434_7_gram29_run96 := by decide +kernel

private theorem box11434_7_gram29_run : box11434_7_gram28_left.bind (run row11434Orientation.signs 103 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a152813240518231403121304320321082ba76b997b6b276b195917551942183324140318150b1302130432082ba76b997b6b27691755194b08250829132324140312130432082ba76b997b6b0a45042324140312130432076b997b6b276b49542658592b3729372a06232414031432082ba76b9b2a997b642a6b596b276a96597657465a265607240314320) = box11434_7_gram29_run96 :=
  run_from_eq row11434Orientation.signs 32 71 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a152813240518231403121304320321082ba76b997b6b276b195917551942183324140318150b1302130432082ba76b997b6b27691755194b08250829132324140312130432082ba76b997b6b0a45042324140312130432076b997b6b276b49542658592b3729372a06232414031432082ba76b9b2a997b642a6b596b276a96597657465a265607240314320 box11434_7_gram29_run0_eq (run_from_eq row11434Orientation.signs 32 39 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a152813240518231403121304320321082ba76b997b6b276b195917551942183324140318150b1302130432082ba76b997b6b27691755194b08250829132324140312130432082ba76b997b6 box11434_7_gram29_run32_eq (run_from_eq row11434Orientation.signs 32 7 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a15281324051823140312130 box11434_7_gram29_run64_eq (box11434_7_gram29_run96_eq)))

def box11434_7_gram29 : Tree 12 := .close 103 0xb185b175519491748592b58274327132b571b2714271725182312130432091204210321082bab1a8a19897b6b2767495b195b185917551949154905421838592b582a152813240518231403121304320321082ba76b997b6b276b195917551942183324140318150b1302130432082ba76b997b6b27691755194b08250829132324140312130432082ba76b997b6b0a45042324140312130432076b997b6b276b49542658592b3729372a06232414031432082ba76b9b2a997b642a6b596b276a96597657465a265607240314320
private theorem box11434_7_gram29_checked : box11434_7_gram29.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box11434_7_gram29_run (by decide +kernel)

private def box11434_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram28_right.bind (run row11434Orientation.signs 15 0x765272818231872121308120321082ba218782a68796869576959765a265))).map Grid.toRows)
private def box11434_7_gram30_run0 : Option (Grid 12) := box11434_7_gram30_run0Rows.map Grid.ofRows
private theorem box11434_7_gram30_run0_eq : (box11434_7_gram28_right.bind (run row11434Orientation.signs 15 0x765272818231872121308120321082ba218782a68796869576959765a265)) = box11434_7_gram30_run0 := by decide +kernel

private theorem box11434_7_gram30_run : box11434_7_gram28_right.bind (run row11434Orientation.signs 15 0x765272818231872121308120321082ba218782a68796869576959765a265) = box11434_7_gram30_run0 :=
  box11434_7_gram30_run0_eq

def box11434_7_gram30 : Tree 12 := .close 15 0x765272818231872121308120321082ba218782a68796869576959765a265
private theorem box11434_7_gram30_checked : box11434_7_gram30.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram30_run (by decide +kernel)

def box11434_7_gram28 : Tree 12 := .split 49 0x76b940312130432097b6427540313270432076b997b674954275703240313270432076b997b6749542757082703240313270432082ba76b9a2b897b6b2767495427570324031432076b997b6749542754031432076b997b67495427576b997b67495 5 6 (90745389818228) box11434_7_gram29 box11434_7_gram30
private theorem box11434_7_gram28_checked : box11434_7_gram28.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram28_run box11434_7_gram28_left_eq box11434_7_gram28_right_eq box11434_7_gram29_checked box11434_7_gram30_checked

private def box11434_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram27_right.bind (run row11434Orientation.signs 11 0x91759765519491545183859253929582917281722130))).map Grid.toRows)
private def box11434_7_gram31_run0 : Option (Grid 12) := box11434_7_gram31_run0Rows.map Grid.ofRows
private theorem box11434_7_gram31_run0_eq : (box11434_7_gram27_right.bind (run row11434Orientation.signs 11 0x91759765519491545183859253929582917281722130)) = box11434_7_gram31_run0 := by decide +kernel

private theorem box11434_7_gram31_run : box11434_7_gram27_right.bind (run row11434Orientation.signs 11 0x91759765519491545183859253929582917281722130) = box11434_7_gram31_run0 :=
  box11434_7_gram31_run0_eq

def box11434_7_gram31 : Tree 12 := .close 11 0x91759765519491545183859253929582917281722130
private theorem box11434_7_gram31_checked : box11434_7_gram31.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram31_run (by decide +kernel)

def box11434_7_gram27 : Tree 12 := .split 15 0x82bab27676b9327097b67082b07276b997b68295879276b982a686959765 5 9 (133071746690339) box11434_7_gram28 box11434_7_gram31
private theorem box11434_7_gram27_checked : box11434_7_gram27.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box11434_7_gram27_run box11434_7_gram27_left_eq box11434_7_gram27_right_eq box11434_7_gram28_checked box11434_7_gram31_checked

def box11434_7_gram25 : Tree 12 := .split 0 0x0 5 6 (67545793703079) box11434_7_gram26 box11434_7_gram27
private theorem box11434_7_gram25_checked : box11434_7_gram25.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_7_gram25_run box11434_7_gram25_left_eq box11434_7_gram25_right_eq box11434_7_gram26_checked box11434_7_gram27_checked

def box11434_7_gram1 : Tree 12 := .split 2 0x82a6a265 5 9 (102618860148518) box11434_7_gram2 box11434_7_gram25
private theorem box11434_7_gram1_checked : box11434_7_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram1_run box11434_7_gram1_left_eq box11434_7_gram1_right_eq box11434_7_gram2_checked box11434_7_gram25_checked

private def box11434_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869576546052))).map Grid.toRows)
private def box11434_7_gram32_run0 : Option (Grid 12) := box11434_7_gram32_run0Rows.map Grid.ofRows
private theorem box11434_7_gram32_run0_eq : (box11434_7_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869576546052)) = box11434_7_gram32_run0 := by decide +kernel

private theorem box11434_7_gram32_run : box11434_7_gram0_right.bind (run row11434Orientation.signs 5 0x97b6b276869576546052) = box11434_7_gram32_run0 :=
  box11434_7_gram32_run0_eq

private def box11434_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram32_run0 0 0 5 9 (78040691734400) false).map Grid.toRows)
private def box11434_7_gram32_left : Option (Grid 12) := box11434_7_gram32_leftRows.map Grid.ofRows
private theorem box11434_7_gram32_left_eq : splitChild? row11434Orientation.signs box11434_7_gram32_run0 0 0 5 9 (78040691734400) false = box11434_7_gram32_left := by decide +kernel

private def box11434_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram32_run0 0 0 5 9 (78040691734400) true).map Grid.toRows)
private def box11434_7_gram32_right : Option (Grid 12) := box11434_7_gram32_rightRows.map Grid.ofRows
private theorem box11434_7_gram32_right_eq : splitChild? row11434Orientation.signs box11434_7_gram32_run0 0 0 5 9 (78040691734400) true = box11434_7_gram32_right := by decide +kernel

private def box11434_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram32_left.bind (run row11434Orientation.signs 1 0x5062))).map Grid.toRows)
private def box11434_7_gram33_run0 : Option (Grid 12) := box11434_7_gram33_run0Rows.map Grid.ofRows
private theorem box11434_7_gram33_run0_eq : (box11434_7_gram32_left.bind (run row11434Orientation.signs 1 0x5062)) = box11434_7_gram33_run0 := by decide +kernel

private theorem box11434_7_gram33_run : box11434_7_gram32_left.bind (run row11434Orientation.signs 1 0x5062) = box11434_7_gram33_run0 :=
  box11434_7_gram33_run0_eq

private def box11434_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram33_run0 0 0 5 6 (143977201584703) false).map Grid.toRows)
private def box11434_7_gram33_left : Option (Grid 12) := box11434_7_gram33_leftRows.map Grid.ofRows
private theorem box11434_7_gram33_left_eq : splitChild? row11434Orientation.signs box11434_7_gram33_run0 0 0 5 6 (143977201584703) false = box11434_7_gram33_left := by decide +kernel

private def box11434_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram33_run0 0 0 5 6 (143977201584703) true).map Grid.toRows)
private def box11434_7_gram33_right : Option (Grid 12) := box11434_7_gram33_rightRows.map Grid.ofRows
private theorem box11434_7_gram33_right_eq : splitChild? row11434Orientation.signs box11434_7_gram33_run0 0 0 5 6 (143977201584703) true = box11434_7_gram33_right := by decide +kernel

private def box11434_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram33_left.bind (run row11434Orientation.signs 6 0x8792b07282ba85a682a6a265))).map Grid.toRows)
private def box11434_7_gram34_run0 : Option (Grid 12) := box11434_7_gram34_run0Rows.map Grid.ofRows
private theorem box11434_7_gram34_run0_eq : (box11434_7_gram33_left.bind (run row11434Orientation.signs 6 0x8792b07282ba85a682a6a265)) = box11434_7_gram34_run0 := by decide +kernel

private theorem box11434_7_gram34_run : box11434_7_gram33_left.bind (run row11434Orientation.signs 6 0x8792b07282ba85a682a6a265) = box11434_7_gram34_run0 :=
  box11434_7_gram34_run0_eq

private def box11434_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram34_run0 0 0 5 9 (49593646603590) false).map Grid.toRows)
private def box11434_7_gram34_left : Option (Grid 12) := box11434_7_gram34_leftRows.map Grid.ofRows
private theorem box11434_7_gram34_left_eq : splitChild? row11434Orientation.signs box11434_7_gram34_run0 0 0 5 9 (49593646603590) false = box11434_7_gram34_left := by decide +kernel

private def box11434_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram34_run0 0 0 5 9 (49593646603590) true).map Grid.toRows)
private def box11434_7_gram34_right : Option (Grid 12) := box11434_7_gram34_rightRows.map Grid.ofRows
private theorem box11434_7_gram34_right_eq : splitChild? row11434Orientation.signs box11434_7_gram34_run0 0 0 5 9 (49593646603590) true = box11434_7_gram34_right := by decide +kernel

private def box11434_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram34_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295))).map Grid.toRows)
private def box11434_7_gram35_run0 : Option (Grid 12) := box11434_7_gram35_run0Rows.map Grid.ofRows
private theorem box11434_7_gram35_run0_eq : (box11434_7_gram34_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295)) = box11434_7_gram35_run0 := by decide +kernel

private theorem box11434_7_gram35_run : box11434_7_gram34_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295) = box11434_7_gram35_run0 :=
  box11434_7_gram35_run0_eq

private def box11434_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram35_run0 0 0 5 6 (128961093759040) false).map Grid.toRows)
private def box11434_7_gram35_left : Option (Grid 12) := box11434_7_gram35_leftRows.map Grid.ofRows
private theorem box11434_7_gram35_left_eq : splitChild? row11434Orientation.signs box11434_7_gram35_run0 0 0 5 6 (128961093759040) false = box11434_7_gram35_left := by decide +kernel

private def box11434_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_7_gram35_run0 0 0 5 6 (128961093759040) true).map Grid.toRows)
private def box11434_7_gram35_right : Option (Grid 12) := box11434_7_gram35_rightRows.map Grid.ofRows
private theorem box11434_7_gram35_right_eq : splitChild? row11434Orientation.signs box11434_7_gram35_run0 0 0 5 6 (128961093759040) true = box11434_7_gram35_right := by decide +kernel

private def box11434_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram35_left.bind (run row11434Orientation.signs 25 0xa09890b6a9b260b2b082a082a062b28082bab2a6ba96a9b260b2a952b28082bab2a692a6ba96a965b082a95282bab2a6a265))).map Grid.toRows)
private def box11434_7_gram36_run0 : Option (Grid 12) := box11434_7_gram36_run0Rows.map Grid.ofRows
private theorem box11434_7_gram36_run0_eq : (box11434_7_gram35_left.bind (run row11434Orientation.signs 25 0xa09890b6a9b260b2b082a082a062b28082bab2a6ba96a9b260b2a952b28082bab2a692a6ba96a965b082a95282bab2a6a265)) = box11434_7_gram36_run0 := by decide +kernel

private theorem box11434_7_gram36_run : box11434_7_gram35_left.bind (run row11434Orientation.signs 25 0xa09890b6a9b260b2b082a082a062b28082bab2a6ba96a9b260b2a952b28082bab2a692a6ba96a965b082a95282bab2a6a265) = box11434_7_gram36_run0 :=
  box11434_7_gram36_run0_eq

def box11434_7_gram36 : Tree 12 := .close 25 0xa09890b6a9b260b2b082a082a062b28082bab2a6ba96a9b260b2a952b28082bab2a692a6ba96a965b082a95282bab2a6a265
private theorem box11434_7_gram36_checked : box11434_7_gram36.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box11434_7_gram36_run (by decide +kernel)

private def box11434_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram35_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265))).map Grid.toRows)
private def box11434_7_gram37_run0 : Option (Grid 12) := box11434_7_gram37_run0Rows.map Grid.ofRows
private theorem box11434_7_gram37_run0_eq : (box11434_7_gram35_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265)) = box11434_7_gram37_run0 := by decide +kernel

private theorem box11434_7_gram37_run : box11434_7_gram35_right.bind (run row11434Orientation.signs 7 0x312021878792328082ba9765a265) = box11434_7_gram37_run0 :=
  box11434_7_gram37_run0_eq

def box11434_7_gram37 : Tree 12 := .close 7 0x312021878792328082ba9765a265
private theorem box11434_7_gram37_checked : box11434_7_gram37.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram37_run (by decide +kernel)

def box11434_7_gram35 : Tree 12 := .split 4 0xb08585bab5968295 5 6 (128961093759040) box11434_7_gram36 box11434_7_gram37
private theorem box11434_7_gram35_checked : box11434_7_gram35.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram35_run box11434_7_gram35_left_eq box11434_7_gram35_right_eq box11434_7_gram36_checked box11434_7_gram37_checked

private def box11434_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram34_right.bind (run row11434Orientation.signs 13 0x8732872182302130321082ba2187b2768792817276b982959765))).map Grid.toRows)
private def box11434_7_gram38_run0 : Option (Grid 12) := box11434_7_gram38_run0Rows.map Grid.ofRows
private theorem box11434_7_gram38_run0_eq : (box11434_7_gram34_right.bind (run row11434Orientation.signs 13 0x8732872182302130321082ba2187b2768792817276b982959765)) = box11434_7_gram38_run0 := by decide +kernel

private theorem box11434_7_gram38_run : box11434_7_gram34_right.bind (run row11434Orientation.signs 13 0x8732872182302130321082ba2187b2768792817276b982959765) = box11434_7_gram38_run0 :=
  box11434_7_gram38_run0_eq

def box11434_7_gram38 : Tree 12 := .close 13 0x8732872182302130321082ba2187b2768792817276b982959765
private theorem box11434_7_gram38_checked : box11434_7_gram38.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram38_run (by decide +kernel)

def box11434_7_gram34 : Tree 12 := .split 6 0x8792b07282ba85a682a6a265 5 9 (49593646603590) box11434_7_gram35 box11434_7_gram38
private theorem box11434_7_gram34_checked : box11434_7_gram34.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram34_run box11434_7_gram34_left_eq box11434_7_gram34_right_eq box11434_7_gram35_checked box11434_7_gram38_checked

private def box11434_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram33_right.bind (run row11434Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box11434_7_gram39_run0 : Option (Grid 12) := box11434_7_gram39_run0Rows.map Grid.ofRows
private theorem box11434_7_gram39_run0_eq : (box11434_7_gram33_right.bind (run row11434Orientation.signs 2 0x70417465)) = box11434_7_gram39_run0 := by decide +kernel

private theorem box11434_7_gram39_run : box11434_7_gram33_right.bind (run row11434Orientation.signs 2 0x70417465) = box11434_7_gram39_run0 :=
  box11434_7_gram39_run0_eq

def box11434_7_gram39 : Tree 12 := .close 2 0x70417465
private theorem box11434_7_gram39_checked : box11434_7_gram39.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram39_run (by decide +kernel)

def box11434_7_gram33 : Tree 12 := .split 1 0x5062 5 6 (143977201584703) box11434_7_gram34 box11434_7_gram39
private theorem box11434_7_gram33_checked : box11434_7_gram33.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box11434_7_gram33_run box11434_7_gram33_left_eq box11434_7_gram33_right_eq box11434_7_gram34_checked box11434_7_gram39_checked

private def box11434_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_7_gram32_right.bind (run row11434Orientation.signs 4 0x96b797b676b99765))).map Grid.toRows)
private def box11434_7_gram40_run0 : Option (Grid 12) := box11434_7_gram40_run0Rows.map Grid.ofRows
private theorem box11434_7_gram40_run0_eq : (box11434_7_gram32_right.bind (run row11434Orientation.signs 4 0x96b797b676b99765)) = box11434_7_gram40_run0 := by decide +kernel

private theorem box11434_7_gram40_run : box11434_7_gram32_right.bind (run row11434Orientation.signs 4 0x96b797b676b99765) = box11434_7_gram40_run0 :=
  box11434_7_gram40_run0_eq

def box11434_7_gram40 : Tree 12 := .close 4 0x96b797b676b99765
private theorem box11434_7_gram40_checked : box11434_7_gram40.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box11434_7_gram40_run (by decide +kernel)

def box11434_7_gram32 : Tree 12 := .split 5 0x97b6b276869576546052 5 9 (78040691734400) box11434_7_gram33 box11434_7_gram40
private theorem box11434_7_gram32_checked : box11434_7_gram32.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_7_gram32_run box11434_7_gram32_left_eq box11434_7_gram32_right_eq box11434_7_gram33_checked box11434_7_gram40_checked

def box11434_7_gram0 : Tree 12 := .split 6 0x4031213086ba607243713270 5 6 (113944985933378) box11434_7_gram1 box11434_7_gram32
private theorem box11434_7_gram0_checked : box11434_7_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_7_start = true :=
  Tree.checkToFrom_split_eq box11434_7_gram0_run box11434_7_gram0_left_eq box11434_7_gram0_right_eq box11434_7_gram1_checked box11434_7_gram32_checked

def box11434_7 : CoherenceTree 12 := .box box11434_7_gram0

theorem box11434_7_checked : box11434_7.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11434_7_gram0)
    box11434_7_start_eq box11434_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
