module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box13218_5_start : Option (Grid 12) := box13218_5_startRows.map Grid.ofRows
private theorem box13218_5_start_eq : (some (angleStart row13218Pattern row13218Cuts (205635062673177, 206004498580110))) = box13218_5_start := by decide +kernel

private def box13218_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_start.bind (run row13218Orientation.signs 6 0x2130b6523260b2956592b041))).map Grid.toRows)
private def box13218_5_gram0_run0 : Option (Grid 12) := box13218_5_gram0_run0Rows.map Grid.ofRows
private theorem box13218_5_gram0_run0_eq : (box13218_5_start.bind (run row13218Orientation.signs 6 0x2130b6523260b2956592b041)) = box13218_5_gram0_run0 := by decide +kernel

private theorem box13218_5_gram0_run : box13218_5_start.bind (run row13218Orientation.signs 6 0x2130b6523260b2956592b041) = box13218_5_gram0_run0 :=
  box13218_5_gram0_run0_eq

private def box13218_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram0_run0 0 0 1 8 (114756288986714) false).map Grid.toRows)
private def box13218_5_gram0_left : Option (Grid 12) := box13218_5_gram0_leftRows.map Grid.ofRows
private theorem box13218_5_gram0_left_eq : splitChild? row13218Orientation.signs box13218_5_gram0_run0 0 0 1 8 (114756288986714) false = box13218_5_gram0_left := by decide +kernel

private def box13218_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram0_run0 0 0 1 8 (114756288986714) true).map Grid.toRows)
private def box13218_5_gram0_right : Option (Grid 12) := box13218_5_gram0_rightRows.map Grid.ofRows
private theorem box13218_5_gram0_right_eq : splitChild? row13218Orientation.signs box13218_5_gram0_run0 0 0 1 8 (114756288986714) true = box13218_5_gram0_right := by decide +kernel

private theorem box13218_5_gram1_run : box13218_5_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_5_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_5_gram0_left

private def box13218_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram0_left 0 0 1 9 (136327977756369) false).map Grid.toRows)
private def box13218_5_gram1_left : Option (Grid 12) := box13218_5_gram1_leftRows.map Grid.ofRows
private theorem box13218_5_gram1_left_eq : splitChild? row13218Orientation.signs box13218_5_gram0_left 0 0 1 9 (136327977756369) false = box13218_5_gram1_left := by decide +kernel

private def box13218_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram0_left 0 0 1 9 (136327977756369) true).map Grid.toRows)
private def box13218_5_gram1_right : Option (Grid 12) := box13218_5_gram1_rightRows.map Grid.ofRows
private theorem box13218_5_gram1_right_eq : splitChild? row13218Orientation.signs box13218_5_gram0_left 0 0 1 9 (136327977756369) true = box13218_5_gram1_right := by decide +kernel

private def box13218_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_5_gram2_run0 : Option (Grid 12) := box13218_5_gram2_run0Rows.map Grid.ofRows
private theorem box13218_5_gram2_run0_eq : (box13218_5_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_5_gram2_run0 := by decide +kernel

private theorem box13218_5_gram2_run : box13218_5_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_5_gram2_run0 :=
  box13218_5_gram2_run0_eq

def box13218_5_gram2 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_5_gram2_checked : box13218_5_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_5_gram2_run (by decide +kernel)

private def box13218_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram1_right.bind (run row13218Orientation.signs 2 0x43919381))).map Grid.toRows)
private def box13218_5_gram3_run0 : Option (Grid 12) := box13218_5_gram3_run0Rows.map Grid.ofRows
private theorem box13218_5_gram3_run0_eq : (box13218_5_gram1_right.bind (run row13218Orientation.signs 2 0x43919381)) = box13218_5_gram3_run0 := by decide +kernel

private theorem box13218_5_gram3_run : box13218_5_gram1_right.bind (run row13218Orientation.signs 2 0x43919381) = box13218_5_gram3_run0 :=
  box13218_5_gram3_run0_eq

private def box13218_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram3_run0 0 0 1 8 (69132184190016) false).map Grid.toRows)
private def box13218_5_gram3_left : Option (Grid 12) := box13218_5_gram3_leftRows.map Grid.ofRows
private theorem box13218_5_gram3_left_eq : splitChild? row13218Orientation.signs box13218_5_gram3_run0 0 0 1 8 (69132184190016) false = box13218_5_gram3_left := by decide +kernel

private def box13218_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram3_run0 0 0 1 8 (69132184190016) true).map Grid.toRows)
private def box13218_5_gram3_right : Option (Grid 12) := box13218_5_gram3_rightRows.map Grid.ofRows
private theorem box13218_5_gram3_right_eq : splitChild? row13218Orientation.signs box13218_5_gram3_run0 0 0 1 8 (69132184190016) true = box13218_5_gram3_right := by decide +kernel

private def box13218_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram3_left.bind (run row13218Orientation.signs 32 0x6098b09293819041403132604310609891844031849060329041b0959184b052849032604310509250626032904140314310609891849041843140314310918484314031431040314310403143819081))).map Grid.toRows)
private def box13218_5_gram4_run0 : Option (Grid 12) := box13218_5_gram4_run0Rows.map Grid.ofRows
private theorem box13218_5_gram4_run0_eq : (box13218_5_gram3_left.bind (run row13218Orientation.signs 32 0x6098b09293819041403132604310609891844031849060329041b0959184b052849032604310509250626032904140314310609891849041843140314310918484314031431040314310403143819081)) = box13218_5_gram4_run0 := by decide +kernel

private def box13218_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram4_run0.bind (run row13218Orientation.signs 8 0x6098b092938190414031326043106098))).map Grid.toRows)
private def box13218_5_gram4_run32 : Option (Grid 12) := box13218_5_gram4_run32Rows.map Grid.ofRows
private theorem box13218_5_gram4_run32_eq : (box13218_5_gram4_run0.bind (run row13218Orientation.signs 8 0x6098b092938190414031326043106098)) = box13218_5_gram4_run32 := by decide +kernel

private theorem box13218_5_gram4_run : box13218_5_gram3_left.bind (run row13218Orientation.signs 40 0x6098b09293819041403132604310609891844031849060329041b0959184b052849032604310509250626032904140314310609891849041843140314310918484314031431040314310403143819081) = box13218_5_gram4_run32 :=
  run_from_eq row13218Orientation.signs 32 8 0x6098b09293819041403132604310609891844031849060329041b0959184b052849032604310509250626032904140314310609891849041843140314310918484314031431040314310403143819081 box13218_5_gram4_run0_eq (box13218_5_gram4_run32_eq)

private def box13218_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram4_run32 0 0 1 9 (167961100261641) false).map Grid.toRows)
private def box13218_5_gram4_left : Option (Grid 12) := box13218_5_gram4_leftRows.map Grid.ofRows
private theorem box13218_5_gram4_left_eq : splitChild? row13218Orientation.signs box13218_5_gram4_run32 0 0 1 9 (167961100261641) false = box13218_5_gram4_left := by decide +kernel

private def box13218_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram4_run32 0 0 1 9 (167961100261641) true).map Grid.toRows)
private def box13218_5_gram4_right : Option (Grid 12) := box13218_5_gram4_rightRows.map Grid.ofRows
private theorem box13218_5_gram4_right_eq : splitChild? row13218Orientation.signs box13218_5_gram4_run32 0 0 1 9 (167961100261641) true = box13218_5_gram4_right := by decide +kernel

private def box13218_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram4_left.bind (run row13218Orientation.signs 16 0x602121b0216021306120321021b961986098b192b092603290313260b1402130))).map Grid.toRows)
private def box13218_5_gram5_run0 : Option (Grid 12) := box13218_5_gram5_run0Rows.map Grid.ofRows
private theorem box13218_5_gram5_run0_eq : (box13218_5_gram4_left.bind (run row13218Orientation.signs 16 0x602121b0216021306120321021b961986098b192b092603290313260b1402130)) = box13218_5_gram5_run0 := by decide +kernel

private theorem box13218_5_gram5_run : box13218_5_gram4_left.bind (run row13218Orientation.signs 16 0x602121b0216021306120321021b961986098b192b092603290313260b1402130) = box13218_5_gram5_run0 :=
  box13218_5_gram5_run0_eq

def box13218_5_gram5 : Tree 12 := .close 16 0x602121b0216021306120321021b961986098b192b092603290313260b1402130
private theorem box13218_5_gram5_checked : box13218_5_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_5_gram5_run (by decide +kernel)

private def box13218_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram4_right.bind (run row13218Orientation.signs 23 0x326121306120321021b961986098819491846032903184903260b1402130639860989184b0928491938190819031))).map Grid.toRows)
private def box13218_5_gram6_run0 : Option (Grid 12) := box13218_5_gram6_run0Rows.map Grid.ofRows
private theorem box13218_5_gram6_run0_eq : (box13218_5_gram4_right.bind (run row13218Orientation.signs 23 0x326121306120321021b961986098819491846032903184903260b1402130639860989184b0928491938190819031)) = box13218_5_gram6_run0 := by decide +kernel

private theorem box13218_5_gram6_run : box13218_5_gram4_right.bind (run row13218Orientation.signs 23 0x326121306120321021b961986098819491846032903184903260b1402130639860989184b0928491938190819031) = box13218_5_gram6_run0 :=
  box13218_5_gram6_run0_eq

def box13218_5_gram6 : Tree 12 := .close 23 0x326121306120321021b961986098819491846032903184903260b1402130639860989184b0928491938190819031
private theorem box13218_5_gram6_checked : box13218_5_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box13218_5_gram6_run (by decide +kernel)

def box13218_5_gram4 : Tree 12 := .split 40 0x6098b09293819041403132604310609891844031849060329041b0959184b052849032604310509250626032904140314310609891849041843140314310918484314031431040314310403143819081 1 9 (167961100261641) box13218_5_gram5 box13218_5_gram6
private theorem box13218_5_gram4_checked : box13218_5_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_5_gram4_run box13218_5_gram4_left_eq box13218_5_gram4_right_eq box13218_5_gram5_checked box13218_5_gram6_checked

private def box13218_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram3_right.bind (run row13218Orientation.signs 4 0x2130326060328031))).map Grid.toRows)
private def box13218_5_gram7_run0 : Option (Grid 12) := box13218_5_gram7_run0Rows.map Grid.ofRows
private theorem box13218_5_gram7_run0_eq : (box13218_5_gram3_right.bind (run row13218Orientation.signs 4 0x2130326060328031)) = box13218_5_gram7_run0 := by decide +kernel

private theorem box13218_5_gram7_run : box13218_5_gram3_right.bind (run row13218Orientation.signs 4 0x2130326060328031) = box13218_5_gram7_run0 :=
  box13218_5_gram7_run0_eq

private def box13218_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram7_run0 0 0 1 9 (171166238168239) false).map Grid.toRows)
private def box13218_5_gram7_left : Option (Grid 12) := box13218_5_gram7_leftRows.map Grid.ofRows
private theorem box13218_5_gram7_left_eq : splitChild? row13218Orientation.signs box13218_5_gram7_run0 0 0 1 9 (171166238168239) false = box13218_5_gram7_left := by decide +kernel

private def box13218_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram7_run0 0 0 1 9 (171166238168239) true).map Grid.toRows)
private def box13218_5_gram7_right : Option (Grid 12) := box13218_5_gram7_rightRows.map Grid.ofRows
private theorem box13218_5_gram7_right_eq : splitChild? row13218Orientation.signs box13218_5_gram7_run0 0 0 1 9 (171166238168239) true = box13218_5_gram7_right := by decide +kernel

private def box13218_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram7_left.bind (run row13218Orientation.signs 15 0x32a1a361a261326121306120321021b961986098a194b192a98190819031))).map Grid.toRows)
private def box13218_5_gram8_run0 : Option (Grid 12) := box13218_5_gram8_run0Rows.map Grid.ofRows
private theorem box13218_5_gram8_run0_eq : (box13218_5_gram7_left.bind (run row13218Orientation.signs 15 0x32a1a361a261326121306120321021b961986098a194b192a98190819031)) = box13218_5_gram8_run0 := by decide +kernel

private theorem box13218_5_gram8_run : box13218_5_gram7_left.bind (run row13218Orientation.signs 15 0x32a1a361a261326121306120321021b961986098a194b192a98190819031) = box13218_5_gram8_run0 :=
  box13218_5_gram8_run0_eq

def box13218_5_gram8 : Tree 12 := .close 15 0x32a1a361a261326121306120321021b961986098a194b192a98190819031
private theorem box13218_5_gram8_checked : box13218_5_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box13218_5_gram8_run (by decide +kernel)

private def box13218_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram7_right.bind (run row13218Orientation.signs 14 0x2130321021b9b140b092b05250925062408190316098849193819031))).map Grid.toRows)
private def box13218_5_gram9_run0 : Option (Grid 12) := box13218_5_gram9_run0Rows.map Grid.ofRows
private theorem box13218_5_gram9_run0_eq : (box13218_5_gram7_right.bind (run row13218Orientation.signs 14 0x2130321021b9b140b092b05250925062408190316098849193819031)) = box13218_5_gram9_run0 := by decide +kernel

private theorem box13218_5_gram9_run : box13218_5_gram7_right.bind (run row13218Orientation.signs 14 0x2130321021b9b140b092b05250925062408190316098849193819031) = box13218_5_gram9_run0 :=
  box13218_5_gram9_run0_eq

private def box13218_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram9_run0 0 0 1 8 (91944236588365) false).map Grid.toRows)
private def box13218_5_gram9_left : Option (Grid 12) := box13218_5_gram9_leftRows.map Grid.ofRows
private theorem box13218_5_gram9_left_eq : splitChild? row13218Orientation.signs box13218_5_gram9_run0 0 0 1 8 (91944236588365) false = box13218_5_gram9_left := by decide +kernel

private def box13218_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram9_run0 0 0 1 8 (91944236588365) true).map Grid.toRows)
private def box13218_5_gram9_right : Option (Grid 12) := box13218_5_gram9_rightRows.map Grid.ofRows
private theorem box13218_5_gram9_right_eq : splitChild? row13218Orientation.signs box13218_5_gram9_run0 0 0 1 8 (91944236588365) true = box13218_5_gram9_right := by decide +kernel

private def box13218_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram9_left.bind (run row13218Orientation.signs 28 0x3120217672b474837263426376a17481438187618490648042506130632042106498619860989086603287a1908140818031849054903210))).map Grid.toRows)
private def box13218_5_gram10_run0 : Option (Grid 12) := box13218_5_gram10_run0Rows.map Grid.ofRows
private theorem box13218_5_gram10_run0_eq : (box13218_5_gram9_left.bind (run row13218Orientation.signs 28 0x3120217672b474837263426376a17481438187618490648042506130632042106498619860989086603287a1908140818031849054903210)) = box13218_5_gram10_run0 := by decide +kernel

private theorem box13218_5_gram10_run : box13218_5_gram9_left.bind (run row13218Orientation.signs 28 0x3120217672b474837263426376a17481438187618490648042506130632042106498619860989086603287a1908140818031849054903210) = box13218_5_gram10_run0 :=
  box13218_5_gram10_run0_eq

def box13218_5_gram10 : Tree 12 := .close 28 0x3120217672b474837263426376a17481438187618490648042506130632042106498619860989086603287a1908140818031849054903210
private theorem box13218_5_gram10_checked : box13218_5_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box13218_5_gram10_run (by decide +kernel)

private def box13218_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram9_right.bind (run row13218Orientation.signs 8 0x31606130632061986098603290818031))).map Grid.toRows)
private def box13218_5_gram11_run0 : Option (Grid 12) := box13218_5_gram11_run0Rows.map Grid.ofRows
private theorem box13218_5_gram11_run0_eq : (box13218_5_gram9_right.bind (run row13218Orientation.signs 8 0x31606130632061986098603290818031)) = box13218_5_gram11_run0 := by decide +kernel

private theorem box13218_5_gram11_run : box13218_5_gram9_right.bind (run row13218Orientation.signs 8 0x31606130632061986098603290818031) = box13218_5_gram11_run0 :=
  box13218_5_gram11_run0_eq

def box13218_5_gram11 : Tree 12 := .close 8 0x31606130632061986098603290818031
private theorem box13218_5_gram11_checked : box13218_5_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box13218_5_gram11_run (by decide +kernel)

def box13218_5_gram9 : Tree 12 := .split 14 0x2130321021b9b140b092b05250925062408190316098849193819031 1 8 (91944236588365) box13218_5_gram10 box13218_5_gram11
private theorem box13218_5_gram9_checked : box13218_5_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box13218_5_gram9_run box13218_5_gram9_left_eq box13218_5_gram9_right_eq box13218_5_gram10_checked box13218_5_gram11_checked

def box13218_5_gram7 : Tree 12 := .split 4 0x2130326060328031 1 9 (171166238168239) box13218_5_gram8 box13218_5_gram9
private theorem box13218_5_gram7_checked : box13218_5_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_5_gram7_run box13218_5_gram7_left_eq box13218_5_gram7_right_eq box13218_5_gram8_checked box13218_5_gram9_checked

def box13218_5_gram3 : Tree 12 := .split 2 0x43919381 1 8 (69132184190016) box13218_5_gram4 box13218_5_gram7
private theorem box13218_5_gram3_checked : box13218_5_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_5_gram3_run box13218_5_gram3_left_eq box13218_5_gram3_right_eq box13218_5_gram4_checked box13218_5_gram7_checked

def box13218_5_gram1 : Tree 12 := .split 0 0x0 1 9 (136327977756369) box13218_5_gram2 box13218_5_gram3
private theorem box13218_5_gram1_checked : box13218_5_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_5_gram1_run box13218_5_gram1_left_eq box13218_5_gram1_right_eq box13218_5_gram2_checked box13218_5_gram3_checked

private def box13218_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram0_right.bind (run row13218Orientation.signs 4 0x849664a8849664a8))).map Grid.toRows)
private def box13218_5_gram12_run0 : Option (Grid 12) := box13218_5_gram12_run0Rows.map Grid.ofRows
private theorem box13218_5_gram12_run0_eq : (box13218_5_gram0_right.bind (run row13218Orientation.signs 4 0x849664a8849664a8)) = box13218_5_gram12_run0 := by decide +kernel

private theorem box13218_5_gram12_run : box13218_5_gram0_right.bind (run row13218Orientation.signs 4 0x849664a8849664a8) = box13218_5_gram12_run0 :=
  box13218_5_gram12_run0_eq

private def box13218_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram12_run0 0 0 1 9 (136327977756369) false).map Grid.toRows)
private def box13218_5_gram12_left : Option (Grid 12) := box13218_5_gram12_leftRows.map Grid.ofRows
private theorem box13218_5_gram12_left_eq : splitChild? row13218Orientation.signs box13218_5_gram12_run0 0 0 1 9 (136327977756369) false = box13218_5_gram12_left := by decide +kernel

private def box13218_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram12_run0 0 0 1 9 (136327977756369) true).map Grid.toRows)
private def box13218_5_gram12_right : Option (Grid 12) := box13218_5_gram12_rightRows.map Grid.ofRows
private theorem box13218_5_gram12_right_eq : splitChild? row13218Orientation.signs box13218_5_gram12_run0 0 0 1 9 (136327977756369) true = box13218_5_gram12_right := by decide +kernel

private def box13218_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_5_gram13_run0 : Option (Grid 12) := box13218_5_gram13_run0Rows.map Grid.ofRows
private theorem box13218_5_gram13_run0_eq : (box13218_5_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_5_gram13_run0 := by decide +kernel

private theorem box13218_5_gram13_run : box13218_5_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_5_gram13_run0 :=
  box13218_5_gram13_run0_eq

def box13218_5_gram13 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_5_gram13_checked : box13218_5_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box13218_5_gram13_run (by decide +kernel)

private theorem box13218_5_gram14_run : box13218_5_gram12_right.bind (run row13218Orientation.signs 0 0x0) = box13218_5_gram12_right :=
  run_from_zero row13218Orientation.signs 0 box13218_5_gram12_right

private def box13218_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram12_right 0 0 1 8 (160380393783412) false).map Grid.toRows)
private def box13218_5_gram14_left : Option (Grid 12) := box13218_5_gram14_leftRows.map Grid.ofRows
private theorem box13218_5_gram14_left_eq : splitChild? row13218Orientation.signs box13218_5_gram12_right 0 0 1 8 (160380393783412) false = box13218_5_gram14_left := by decide +kernel

private def box13218_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram12_right 0 0 1 8 (160380393783412) true).map Grid.toRows)
private def box13218_5_gram14_right : Option (Grid 12) := box13218_5_gram14_rightRows.map Grid.ofRows
private theorem box13218_5_gram14_right_eq : splitChild? row13218Orientation.signs box13218_5_gram12_right 0 0 1 8 (160380393783412) true = box13218_5_gram14_right := by decide +kernel

private def box13218_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram14_left.bind (run row13218Orientation.signs 5 0x6032603161a861988031))).map Grid.toRows)
private def box13218_5_gram15_run0 : Option (Grid 12) := box13218_5_gram15_run0Rows.map Grid.ofRows
private theorem box13218_5_gram15_run0_eq : (box13218_5_gram14_left.bind (run row13218Orientation.signs 5 0x6032603161a861988031)) = box13218_5_gram15_run0 := by decide +kernel

private theorem box13218_5_gram15_run : box13218_5_gram14_left.bind (run row13218Orientation.signs 5 0x6032603161a861988031) = box13218_5_gram15_run0 :=
  box13218_5_gram15_run0_eq

private def box13218_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram15_run0 0 0 1 9 (171166238168239) false).map Grid.toRows)
private def box13218_5_gram15_left : Option (Grid 12) := box13218_5_gram15_leftRows.map Grid.ofRows
private theorem box13218_5_gram15_left_eq : splitChild? row13218Orientation.signs box13218_5_gram15_run0 0 0 1 9 (171166238168239) false = box13218_5_gram15_left := by decide +kernel

private def box13218_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_5_gram15_run0 0 0 1 9 (171166238168239) true).map Grid.toRows)
private def box13218_5_gram15_right : Option (Grid 12) := box13218_5_gram15_rightRows.map Grid.ofRows
private theorem box13218_5_gram15_right_eq : splitChild? row13218Orientation.signs box13218_5_gram15_run0 0 0 1 9 (171166238168239) true = box13218_5_gram15_right := by decide +kernel

private def box13218_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram15_left.bind (run row13218Orientation.signs 12 0x632121306120321021b96198b183b392b192603293813260))).map Grid.toRows)
private def box13218_5_gram16_run0 : Option (Grid 12) := box13218_5_gram16_run0Rows.map Grid.ofRows
private theorem box13218_5_gram16_run0_eq : (box13218_5_gram15_left.bind (run row13218Orientation.signs 12 0x632121306120321021b96198b183b392b192603293813260)) = box13218_5_gram16_run0 := by decide +kernel

private theorem box13218_5_gram16_run : box13218_5_gram15_left.bind (run row13218Orientation.signs 12 0x632121306120321021b96198b183b392b192603293813260) = box13218_5_gram16_run0 :=
  box13218_5_gram16_run0_eq

def box13218_5_gram16 : Tree 12 := .close 12 0x632121306120321021b96198b183b392b192603293813260
private theorem box13218_5_gram16_checked : box13218_5_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box13218_5_gram16_run (by decide +kernel)

private def box13218_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram15_right.bind (run row13218Orientation.signs 32 0xb162b632b132613232616321213061203210b6732163b392603276a160316120321021b92130b120321021b92130b120321060322130321021b9b120b092b0525092506290819031603121306198938193413260))).map Grid.toRows)
private def box13218_5_gram17_run0 : Option (Grid 12) := box13218_5_gram17_run0Rows.map Grid.ofRows
private theorem box13218_5_gram17_run0_eq : (box13218_5_gram15_right.bind (run row13218Orientation.signs 32 0xb162b632b132613232616321213061203210b6732163b392603276a160316120321021b92130b120321021b92130b120321060322130321021b9b120b092b0525092506290819031603121306198938193413260)) = box13218_5_gram17_run0 := by decide +kernel

private def box13218_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram17_run0.bind (run row13218Orientation.signs 10 0xb162b632b132613232616321213061203210b673))).map Grid.toRows)
private def box13218_5_gram17_run32 : Option (Grid 12) := box13218_5_gram17_run32Rows.map Grid.ofRows
private theorem box13218_5_gram17_run32_eq : (box13218_5_gram17_run0.bind (run row13218Orientation.signs 10 0xb162b632b132613232616321213061203210b673)) = box13218_5_gram17_run32 := by decide +kernel

private theorem box13218_5_gram17_run : box13218_5_gram15_right.bind (run row13218Orientation.signs 42 0xb162b632b132613232616321213061203210b6732163b392603276a160316120321021b92130b120321021b92130b120321060322130321021b9b120b092b0525092506290819031603121306198938193413260) = box13218_5_gram17_run32 :=
  run_from_eq row13218Orientation.signs 32 10 0xb162b632b132613232616321213061203210b6732163b392603276a160316120321021b92130b120321021b92130b120321060322130321021b9b120b092b0525092506290819031603121306198938193413260 box13218_5_gram17_run0_eq (box13218_5_gram17_run32_eq)

def box13218_5_gram17 : Tree 12 := .close 42 0xb162b632b132613232616321213061203210b6732163b392603276a160316120321021b92130b120321021b92130b120321060322130321021b9b120b092b0525092506290819031603121306198938193413260
private theorem box13218_5_gram17_checked : box13218_5_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box13218_5_gram17_run (by decide +kernel)

def box13218_5_gram15 : Tree 12 := .split 5 0x6032603161a861988031 1 9 (171166238168239) box13218_5_gram16 box13218_5_gram17
private theorem box13218_5_gram15_checked : box13218_5_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box13218_5_gram15_run box13218_5_gram15_left_eq box13218_5_gram15_right_eq box13218_5_gram16_checked box13218_5_gram17_checked

private def box13218_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram14_right.bind (run row13218Orientation.signs 32 0x643242a1a2714361726132612130321061a864986398a896849621766194a184a9649364726376a193814361326072b964a861a8649891a6a896849697a46194a964746372638143603276a14361603164a861a86498a896849642966194a96464a86498849664a86498849664a86498849664a86498849664a864988431))).map Grid.toRows)
private def box13218_5_gram18_run0 : Option (Grid 12) := box13218_5_gram18_run0Rows.map Grid.ofRows
private theorem box13218_5_gram18_run0_eq : (box13218_5_gram14_right.bind (run row13218Orientation.signs 32 0x643242a1a2714361726132612130321061a864986398a896849621766194a184a9649364726376a193814361326072b964a861a8649891a6a896849697a46194a964746372638143603276a14361603164a861a86498a896849642966194a96464a86498849664a86498849664a86498849664a86498849664a864988431)) = box13218_5_gram18_run0 := by decide +kernel

private def box13218_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_5_gram18_run0.bind (run row13218Orientation.signs 31 0x643242a1a2714361726132612130321061a864986398a896849621766194a184a9649364726376a193814361326072b964a861a8649891a6a896849697a4))).map Grid.toRows)
private def box13218_5_gram18_run32 : Option (Grid 12) := box13218_5_gram18_run32Rows.map Grid.ofRows
private theorem box13218_5_gram18_run32_eq : (box13218_5_gram18_run0.bind (run row13218Orientation.signs 31 0x643242a1a2714361726132612130321061a864986398a896849621766194a184a9649364726376a193814361326072b964a861a8649891a6a896849697a4)) = box13218_5_gram18_run32 := by decide +kernel

private theorem box13218_5_gram18_run : box13218_5_gram14_right.bind (run row13218Orientation.signs 63 0x643242a1a2714361726132612130321061a864986398a896849621766194a184a9649364726376a193814361326072b964a861a8649891a6a896849697a46194a964746372638143603276a14361603164a861a86498a896849642966194a96464a86498849664a86498849664a86498849664a86498849664a864988431) = box13218_5_gram18_run32 :=
  run_from_eq row13218Orientation.signs 32 31 0x643242a1a2714361726132612130321061a864986398a896849621766194a184a9649364726376a193814361326072b964a861a8649891a6a896849697a46194a964746372638143603276a14361603164a861a86498a896849642966194a96464a86498849664a86498849664a86498849664a86498849664a864988431 box13218_5_gram18_run0_eq (box13218_5_gram18_run32_eq)

def box13218_5_gram18 : Tree 12 := .close 63 0x643242a1a2714361726132612130321061a864986398a896849621766194a184a9649364726376a193814361326072b964a861a8649891a6a896849697a46194a964746372638143603276a14361603164a861a86498a896849642966194a96464a86498849664a86498849664a86498849664a86498849664a864988431
private theorem box13218_5_gram18_checked : box13218_5_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box13218_5_gram18_run (by decide +kernel)

def box13218_5_gram14 : Tree 12 := .split 0 0x0 1 8 (160380393783412) box13218_5_gram15 box13218_5_gram18
private theorem box13218_5_gram14_checked : box13218_5_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box13218_5_gram14_run box13218_5_gram14_left_eq box13218_5_gram14_right_eq box13218_5_gram15_checked box13218_5_gram18_checked

def box13218_5_gram12 : Tree 12 := .split 4 0x849664a8849664a8 1 9 (136327977756369) box13218_5_gram13 box13218_5_gram14
private theorem box13218_5_gram12_checked : box13218_5_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_5_gram12_run box13218_5_gram12_left_eq box13218_5_gram12_right_eq box13218_5_gram13_checked box13218_5_gram14_checked

def box13218_5_gram0 : Tree 12 := .split 6 0x2130b6523260b2956592b041 1 8 (114756288986714) box13218_5_gram1 box13218_5_gram12
private theorem box13218_5_gram0_checked : box13218_5_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_5_start = true :=
  Tree.checkToFrom_split_eq box13218_5_gram0_run box13218_5_gram0_left_eq box13218_5_gram0_right_eq box13218_5_gram1_checked box13218_5_gram12_checked

def box13218_5 : CoherenceTree 12 := .box box13218_5_gram0

theorem box13218_5_checked : box13218_5.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box13218_5_gram0)
    box13218_5_start_eq box13218_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
