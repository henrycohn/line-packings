module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box18976_6_start : Option (Grid 12) := box18976_6_startRows.map Grid.ofRows
private theorem box18976_6_start_eq : (some (angleStart row18976Pattern row18976Cuts (206004498580110, 206373934487043))) = box18976_6_start := by decide +kernel

private def box18976_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_start.bind (run row18976Orientation.signs 13 0x6152653232102153213032102153213032106153215321303210))).map Grid.toRows)
private def box18976_6_gram0_run0 : Option (Grid 12) := box18976_6_gram0_run0Rows.map Grid.ofRows
private theorem box18976_6_gram0_run0_eq : (box18976_6_start.bind (run row18976Orientation.signs 13 0x6152653232102153213032102153213032106153215321303210)) = box18976_6_gram0_run0 := by decide +kernel

private theorem box18976_6_gram0_run : box18976_6_start.bind (run row18976Orientation.signs 13 0x6152653232102153213032102153213032106153215321303210) = box18976_6_gram0_run0 :=
  box18976_6_gram0_run0_eq

private def box18976_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram0_run0 0 0 4 5 (115447380884958) false).map Grid.toRows)
private def box18976_6_gram0_left : Option (Grid 12) := box18976_6_gram0_leftRows.map Grid.ofRows
private theorem box18976_6_gram0_left_eq : splitChild? row18976Orientation.signs box18976_6_gram0_run0 0 0 4 5 (115447380884958) false = box18976_6_gram0_left := by decide +kernel

private def box18976_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram0_run0 0 0 4 5 (115447380884958) true).map Grid.toRows)
private def box18976_6_gram0_right : Option (Grid 12) := box18976_6_gram0_rightRows.map Grid.ofRows
private theorem box18976_6_gram0_right_eq : splitChild? row18976Orientation.signs box18976_6_gram0_run0 0 0 4 5 (115447380884958) true = box18976_6_gram0_right := by decide +kernel

private def box18976_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram0_left.bind (run row18976Orientation.signs 12 0x613221303210215321303210215321303210215343512130))).map Grid.toRows)
private def box18976_6_gram1_run0 : Option (Grid 12) := box18976_6_gram1_run0Rows.map Grid.ofRows
private theorem box18976_6_gram1_run0_eq : (box18976_6_gram0_left.bind (run row18976Orientation.signs 12 0x613221303210215321303210215321303210215343512130)) = box18976_6_gram1_run0 := by decide +kernel

private theorem box18976_6_gram1_run : box18976_6_gram0_left.bind (run row18976Orientation.signs 12 0x613221303210215321303210215321303210215343512130) = box18976_6_gram1_run0 :=
  box18976_6_gram1_run0_eq

private def box18976_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram1_run0 0 0 3 4 (141044229993370) false).map Grid.toRows)
private def box18976_6_gram1_left : Option (Grid 12) := box18976_6_gram1_leftRows.map Grid.ofRows
private theorem box18976_6_gram1_left_eq : splitChild? row18976Orientation.signs box18976_6_gram1_run0 0 0 3 4 (141044229993370) false = box18976_6_gram1_left := by decide +kernel

private def box18976_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram1_run0 0 0 3 4 (141044229993370) true).map Grid.toRows)
private def box18976_6_gram1_right : Option (Grid 12) := box18976_6_gram1_rightRows.map Grid.ofRows
private theorem box18976_6_gram1_right_eq : splitChild? row18976Orientation.signs box18976_6_gram1_run0 0 0 3 4 (141044229993370) true = box18976_6_gram1_right := by decide +kernel

private def box18976_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram1_left.bind (run row18976Orientation.signs 23 0x63545463645365323210436553646354546321636532213032104365618463545463645381532153814365325341))).map Grid.toRows)
private def box18976_6_gram2_run0 : Option (Grid 12) := box18976_6_gram2_run0Rows.map Grid.ofRows
private theorem box18976_6_gram2_run0_eq : (box18976_6_gram1_left.bind (run row18976Orientation.signs 23 0x63545463645365323210436553646354546321636532213032104365618463545463645381532153814365325341)) = box18976_6_gram2_run0 := by decide +kernel

private theorem box18976_6_gram2_run : box18976_6_gram1_left.bind (run row18976Orientation.signs 23 0x63545463645365323210436553646354546321636532213032104365618463545463645381532153814365325341) = box18976_6_gram2_run0 :=
  box18976_6_gram2_run0_eq

def box18976_6_gram2 : Tree 12 := .close 23 0x63545463645365323210436553646354546321636532213032104365618463545463645381532153814365325341
private theorem box18976_6_gram2_checked : box18976_6_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box18976_6_gram2_run (by decide +kernel)

private def box18976_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram1_right.bind (run row18976Orientation.signs 4 0x8140645381434031))).map Grid.toRows)
private def box18976_6_gram3_run0 : Option (Grid 12) := box18976_6_gram3_run0Rows.map Grid.ofRows
private theorem box18976_6_gram3_run0_eq : (box18976_6_gram1_right.bind (run row18976Orientation.signs 4 0x8140645381434031)) = box18976_6_gram3_run0 := by decide +kernel

private theorem box18976_6_gram3_run : box18976_6_gram1_right.bind (run row18976Orientation.signs 4 0x8140645381434031) = box18976_6_gram3_run0 :=
  box18976_6_gram3_run0_eq

private def box18976_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram3_run0 0 0 4 5 (69984104083915) false).map Grid.toRows)
private def box18976_6_gram3_left : Option (Grid 12) := box18976_6_gram3_leftRows.map Grid.ofRows
private theorem box18976_6_gram3_left_eq : splitChild? row18976Orientation.signs box18976_6_gram3_run0 0 0 4 5 (69984104083915) false = box18976_6_gram3_left := by decide +kernel

private def box18976_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram3_run0 0 0 4 5 (69984104083915) true).map Grid.toRows)
private def box18976_6_gram3_right : Option (Grid 12) := box18976_6_gram3_rightRows.map Grid.ofRows
private theorem box18976_6_gram3_right_eq : splitChild? row18976Orientation.signs box18976_6_gram3_run0 0 0 4 5 (69984104083915) true = box18976_6_gram3_right := by decide +kernel

private theorem box18976_6_gram4_run : box18976_6_gram3_left.bind (run row18976Orientation.signs 0 0x0) = box18976_6_gram3_left :=
  run_from_zero row18976Orientation.signs 0 box18976_6_gram3_left

private def box18976_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram3_left 0 0 3 4 (173709082240206) false).map Grid.toRows)
private def box18976_6_gram4_left : Option (Grid 12) := box18976_6_gram4_leftRows.map Grid.ofRows
private theorem box18976_6_gram4_left_eq : splitChild? row18976Orientation.signs box18976_6_gram3_left 0 0 3 4 (173709082240206) false = box18976_6_gram4_left := by decide +kernel

private def box18976_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram3_left 0 0 3 4 (173709082240206) true).map Grid.toRows)
private def box18976_6_gram4_right : Option (Grid 12) := box18976_6_gram4_rightRows.map Grid.ofRows
private theorem box18976_6_gram4_right_eq : splitChild? row18976Orientation.signs box18976_6_gram3_left 0 0 3 4 (173709082240206) true = box18976_6_gram4_right := by decide +kernel

private def box18976_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram4_left.bind (run row18976Orientation.signs 10 0x6320326560845364635464536543653253414031))).map Grid.toRows)
private def box18976_6_gram5_run0 : Option (Grid 12) := box18976_6_gram5_run0Rows.map Grid.ofRows
private theorem box18976_6_gram5_run0_eq : (box18976_6_gram4_left.bind (run row18976Orientation.signs 10 0x6320326560845364635464536543653253414031)) = box18976_6_gram5_run0 := by decide +kernel

private theorem box18976_6_gram5_run : box18976_6_gram4_left.bind (run row18976Orientation.signs 10 0x6320326560845364635464536543653253414031) = box18976_6_gram5_run0 :=
  box18976_6_gram5_run0_eq

def box18976_6_gram5 : Tree 12 := .close 10 0x6320326560845364635464536543653253414031
private theorem box18976_6_gram5_checked : box18976_6_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box18976_6_gram5_run (by decide +kernel)

private def box18976_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram4_right.bind (run row18976Orientation.signs 18 0x106360323261632121303210618481632163613221303210618421638140618481434031))).map Grid.toRows)
private def box18976_6_gram6_run0 : Option (Grid 12) := box18976_6_gram6_run0Rows.map Grid.ofRows
private theorem box18976_6_gram6_run0_eq : (box18976_6_gram4_right.bind (run row18976Orientation.signs 18 0x106360323261632121303210618481632163613221303210618421638140618481434031)) = box18976_6_gram6_run0 := by decide +kernel

private theorem box18976_6_gram6_run : box18976_6_gram4_right.bind (run row18976Orientation.signs 18 0x106360323261632121303210618481632163613221303210618421638140618481434031) = box18976_6_gram6_run0 :=
  box18976_6_gram6_run0_eq

def box18976_6_gram6 : Tree 12 := .close 18 0x106360323261632121303210618481632163613221303210618421638140618481434031
private theorem box18976_6_gram6_checked : box18976_6_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box18976_6_gram6_run (by decide +kernel)

def box18976_6_gram4 : Tree 12 := .split 0 0x0 3 4 (173709082240206) box18976_6_gram5 box18976_6_gram6
private theorem box18976_6_gram4_checked : box18976_6_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box18976_6_gram4_run box18976_6_gram4_left_eq box18976_6_gram4_right_eq box18976_6_gram5_checked box18976_6_gram6_checked

private def box18976_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram3_right.bind (run row18976Orientation.signs 7 0x6184429621532130321021535341))).map Grid.toRows)
private def box18976_6_gram7_run0 : Option (Grid 12) := box18976_6_gram7_run0Rows.map Grid.ofRows
private theorem box18976_6_gram7_run0_eq : (box18976_6_gram3_right.bind (run row18976Orientation.signs 7 0x6184429621532130321021535341)) = box18976_6_gram7_run0 := by decide +kernel

private theorem box18976_6_gram7_run : box18976_6_gram3_right.bind (run row18976Orientation.signs 7 0x6184429621532130321021535341) = box18976_6_gram7_run0 :=
  box18976_6_gram7_run0_eq

private def box18976_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram7_run0 0 0 3 4 (173709082240206) false).map Grid.toRows)
private def box18976_6_gram7_left : Option (Grid 12) := box18976_6_gram7_leftRows.map Grid.ofRows
private theorem box18976_6_gram7_left_eq : splitChild? row18976Orientation.signs box18976_6_gram7_run0 0 0 3 4 (173709082240206) false = box18976_6_gram7_left := by decide +kernel

private def box18976_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram7_run0 0 0 3 4 (173709082240206) true).map Grid.toRows)
private def box18976_6_gram7_right : Option (Grid 12) := box18976_6_gram7_rightRows.map Grid.ofRows
private theorem box18976_6_gram7_right_eq : splitChild? row18976Orientation.signs box18976_6_gram7_run0 0 0 3 4 (173709082240206) true = box18976_6_gram7_right := by decide +kernel

private def box18976_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram7_left.bind (run row18976Orientation.signs 16 0x4263326164314231632121306320321061846084215381436132534164314031))).map Grid.toRows)
private def box18976_6_gram8_run0 : Option (Grid 12) := box18976_6_gram8_run0Rows.map Grid.ofRows
private theorem box18976_6_gram8_run0_eq : (box18976_6_gram7_left.bind (run row18976Orientation.signs 16 0x4263326164314231632121306320321061846084215381436132534164314031)) = box18976_6_gram8_run0 := by decide +kernel

private theorem box18976_6_gram8_run : box18976_6_gram7_left.bind (run row18976Orientation.signs 16 0x4263326164314231632121306320321061846084215381436132534164314031) = box18976_6_gram8_run0 :=
  box18976_6_gram8_run0_eq

def box18976_6_gram8 : Tree 12 := .close 16 0x4263326164314231632121306320321061846084215381436132534164314031
private theorem box18976_6_gram8_checked : box18976_6_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box18976_6_gram8_run (by decide +kernel)

private def box18976_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram7_right.bind (run row18976Orientation.signs 15 0x418381636132326163212130321061848163215381436132534121303210))).map Grid.toRows)
private def box18976_6_gram9_run0 : Option (Grid 12) := box18976_6_gram9_run0Rows.map Grid.ofRows
private theorem box18976_6_gram9_run0_eq : (box18976_6_gram7_right.bind (run row18976Orientation.signs 15 0x418381636132326163212130321061848163215381436132534121303210)) = box18976_6_gram9_run0 := by decide +kernel

private theorem box18976_6_gram9_run : box18976_6_gram7_right.bind (run row18976Orientation.signs 15 0x418381636132326163212130321061848163215381436132534121303210) = box18976_6_gram9_run0 :=
  box18976_6_gram9_run0_eq

def box18976_6_gram9 : Tree 12 := .close 15 0x418381636132326163212130321061848163215381436132534121303210
private theorem box18976_6_gram9_checked : box18976_6_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box18976_6_gram9_run (by decide +kernel)

def box18976_6_gram7 : Tree 12 := .split 7 0x6184429621532130321021535341 3 4 (173709082240206) box18976_6_gram8 box18976_6_gram9
private theorem box18976_6_gram7_checked : box18976_6_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box18976_6_gram7_run box18976_6_gram7_left_eq box18976_6_gram7_right_eq box18976_6_gram8_checked box18976_6_gram9_checked

def box18976_6_gram3 : Tree 12 := .split 4 0x8140645381434031 4 5 (69984104083915) box18976_6_gram4 box18976_6_gram7
private theorem box18976_6_gram3_checked : box18976_6_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_6_gram3_run box18976_6_gram3_left_eq box18976_6_gram3_right_eq box18976_6_gram4_checked box18976_6_gram7_checked

def box18976_6_gram1 : Tree 12 := .split 12 0x613221303210215321303210215321303210215343512130 3 4 (141044229993370) box18976_6_gram2 box18976_6_gram3
private theorem box18976_6_gram1_checked : box18976_6_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_6_gram1_run box18976_6_gram1_left_eq box18976_6_gram1_right_eq box18976_6_gram2_checked box18976_6_gram3_checked

private def box18976_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram0_right.bind (run row18976Orientation.signs 18 0x213032102153613221303210425321535021213032102153213032104385215321304210))).map Grid.toRows)
private def box18976_6_gram10_run0 : Option (Grid 12) := box18976_6_gram10_run0Rows.map Grid.ofRows
private theorem box18976_6_gram10_run0_eq : (box18976_6_gram0_right.bind (run row18976Orientation.signs 18 0x213032102153613221303210425321535021213032102153213032104385215321304210)) = box18976_6_gram10_run0 := by decide +kernel

private theorem box18976_6_gram10_run : box18976_6_gram0_right.bind (run row18976Orientation.signs 18 0x213032102153613221303210425321535021213032102153213032104385215321304210) = box18976_6_gram10_run0 :=
  box18976_6_gram10_run0_eq

private def box18976_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram10_run0 0 0 3 4 (139535454191940) false).map Grid.toRows)
private def box18976_6_gram10_left : Option (Grid 12) := box18976_6_gram10_leftRows.map Grid.ofRows
private theorem box18976_6_gram10_left_eq : splitChild? row18976Orientation.signs box18976_6_gram10_run0 0 0 3 4 (139535454191940) false = box18976_6_gram10_left := by decide +kernel

private def box18976_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram10_run0 0 0 3 4 (139535454191940) true).map Grid.toRows)
private def box18976_6_gram10_right : Option (Grid 12) := box18976_6_gram10_rightRows.map Grid.ofRows
private theorem box18976_6_gram10_right_eq : splitChild? row18976Orientation.signs box18976_6_gram10_run0 0 0 3 4 (139535454191940) true = box18976_6_gram10_right := by decide +kernel

private def box18976_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram10_left.bind (run row18976Orientation.signs 2 0x54838143))).map Grid.toRows)
private def box18976_6_gram11_run0 : Option (Grid 12) := box18976_6_gram11_run0Rows.map Grid.ofRows
private theorem box18976_6_gram11_run0_eq : (box18976_6_gram10_left.bind (run row18976Orientation.signs 2 0x54838143)) = box18976_6_gram11_run0 := by decide +kernel

private theorem box18976_6_gram11_run : box18976_6_gram10_left.bind (run row18976Orientation.signs 2 0x54838143) = box18976_6_gram11_run0 :=
  box18976_6_gram11_run0_eq

private def box18976_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram11_run0 0 0 4 5 (154781282219587) false).map Grid.toRows)
private def box18976_6_gram11_left : Option (Grid 12) := box18976_6_gram11_leftRows.map Grid.ofRows
private theorem box18976_6_gram11_left_eq : splitChild? row18976Orientation.signs box18976_6_gram11_run0 0 0 4 5 (154781282219587) false = box18976_6_gram11_left := by decide +kernel

private def box18976_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram11_run0 0 0 4 5 (154781282219587) true).map Grid.toRows)
private def box18976_6_gram11_right : Option (Grid 12) := box18976_6_gram11_rightRows.map Grid.ofRows
private theorem box18976_6_gram11_right_eq : splitChild? row18976Orientation.signs box18976_6_gram11_run0 0 0 4 5 (154781282219587) true = box18976_6_gram11_right := by decide +kernel

private def box18976_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram11_left.bind (run row18976Orientation.signs 2 0x61846453))).map Grid.toRows)
private def box18976_6_gram12_run0 : Option (Grid 12) := box18976_6_gram12_run0Rows.map Grid.ofRows
private theorem box18976_6_gram12_run0_eq : (box18976_6_gram11_left.bind (run row18976Orientation.signs 2 0x61846453)) = box18976_6_gram12_run0 := by decide +kernel

private theorem box18976_6_gram12_run : box18976_6_gram11_left.bind (run row18976Orientation.signs 2 0x61846453) = box18976_6_gram12_run0 :=
  box18976_6_gram12_run0_eq

private def box18976_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram12_run0 0 0 3 4 (106116214044388) false).map Grid.toRows)
private def box18976_6_gram12_left : Option (Grid 12) := box18976_6_gram12_leftRows.map Grid.ofRows
private theorem box18976_6_gram12_left_eq : splitChild? row18976Orientation.signs box18976_6_gram12_run0 0 0 3 4 (106116214044388) false = box18976_6_gram12_left := by decide +kernel

private def box18976_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_6_gram12_run0 0 0 3 4 (106116214044388) true).map Grid.toRows)
private def box18976_6_gram12_right : Option (Grid 12) := box18976_6_gram12_rightRows.map Grid.ofRows
private theorem box18976_6_gram12_right_eq : splitChild? row18976Orientation.signs box18976_6_gram12_run0 0 0 3 4 (106116214044388) true = box18976_6_gram12_right := by decide +kernel

private def box18976_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram12_left.bind (run row18976Orientation.signs 28 0x63a99342a632423132402130a3b792a663854263ba53b342854142314031324043854263a65364534253b24381436532b341934153414031))).map Grid.toRows)
private def box18976_6_gram13_run0 : Option (Grid 12) := box18976_6_gram13_run0Rows.map Grid.ofRows
private theorem box18976_6_gram13_run0_eq : (box18976_6_gram12_left.bind (run row18976Orientation.signs 28 0x63a99342a632423132402130a3b792a663854263ba53b342854142314031324043854263a65364534253b24381436532b341934153414031)) = box18976_6_gram13_run0 := by decide +kernel

private theorem box18976_6_gram13_run : box18976_6_gram12_left.bind (run row18976Orientation.signs 28 0x63a99342a632423132402130a3b792a663854263ba53b342854142314031324043854263a65364534253b24381436532b341934153414031) = box18976_6_gram13_run0 :=
  box18976_6_gram13_run0_eq

def box18976_6_gram13 : Tree 12 := .close 28 0x63a99342a632423132402130a3b792a663854263ba53b342854142314031324043854263a65364534253b24381436532b341934153414031
private theorem box18976_6_gram13_checked : box18976_6_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box18976_6_gram13_run (by decide +kernel)

private def box18976_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram12_right.bind (run row18976Orientation.signs 19 0x6432326142316321426021306420321061846084426342532153814360325341643142314031))).map Grid.toRows)
private def box18976_6_gram14_run0 : Option (Grid 12) := box18976_6_gram14_run0Rows.map Grid.ofRows
private theorem box18976_6_gram14_run0_eq : (box18976_6_gram12_right.bind (run row18976Orientation.signs 19 0x6432326142316321426021306420321061846084426342532153814360325341643142314031)) = box18976_6_gram14_run0 := by decide +kernel

private theorem box18976_6_gram14_run : box18976_6_gram12_right.bind (run row18976Orientation.signs 19 0x6432326142316321426021306420321061846084426342532153814360325341643142314031) = box18976_6_gram14_run0 :=
  box18976_6_gram14_run0_eq

def box18976_6_gram14 : Tree 12 := .close 19 0x6432326142316321426021306420321061846084426342532153814360325341643142314031
private theorem box18976_6_gram14_checked : box18976_6_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box18976_6_gram14_run (by decide +kernel)

def box18976_6_gram12 : Tree 12 := .split 2 0x61846453 3 4 (106116214044388) box18976_6_gram13 box18976_6_gram14
private theorem box18976_6_gram12_checked : box18976_6_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box18976_6_gram12_run box18976_6_gram12_left_eq box18976_6_gram12_right_eq box18976_6_gram13_checked box18976_6_gram14_checked

private def box18976_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram11_right.bind (run row18976Orientation.signs 8 0x32515341213032104385548321535341))).map Grid.toRows)
private def box18976_6_gram15_run0 : Option (Grid 12) := box18976_6_gram15_run0Rows.map Grid.ofRows
private theorem box18976_6_gram15_run0_eq : (box18976_6_gram11_right.bind (run row18976Orientation.signs 8 0x32515341213032104385548321535341)) = box18976_6_gram15_run0 := by decide +kernel

private theorem box18976_6_gram15_run : box18976_6_gram11_right.bind (run row18976Orientation.signs 8 0x32515341213032104385548321535341) = box18976_6_gram15_run0 :=
  box18976_6_gram15_run0_eq

def box18976_6_gram15 : Tree 12 := .close 8 0x32515341213032104385548321535341
private theorem box18976_6_gram15_checked : box18976_6_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box18976_6_gram15_run (by decide +kernel)

def box18976_6_gram11 : Tree 12 := .split 2 0x54838143 4 5 (154781282219587) box18976_6_gram12 box18976_6_gram15
private theorem box18976_6_gram11_checked : box18976_6_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box18976_6_gram11_run box18976_6_gram11_left_eq box18976_6_gram11_right_eq box18976_6_gram12_checked box18976_6_gram15_checked

private def box18976_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_6_gram10_right.bind (run row18976Orientation.signs 28 0x4260642064a960844253a4524352534264325432603240516431423150315021213043103210425321535432405153414253543242314031))).map Grid.toRows)
private def box18976_6_gram16_run0 : Option (Grid 12) := box18976_6_gram16_run0Rows.map Grid.ofRows
private theorem box18976_6_gram16_run0_eq : (box18976_6_gram10_right.bind (run row18976Orientation.signs 28 0x4260642064a960844253a4524352534264325432603240516431423150315021213043103210425321535432405153414253543242314031)) = box18976_6_gram16_run0 := by decide +kernel

private theorem box18976_6_gram16_run : box18976_6_gram10_right.bind (run row18976Orientation.signs 28 0x4260642064a960844253a4524352534264325432603240516431423150315021213043103210425321535432405153414253543242314031) = box18976_6_gram16_run0 :=
  box18976_6_gram16_run0_eq

def box18976_6_gram16 : Tree 12 := .close 28 0x4260642064a960844253a4524352534264325432603240516431423150315021213043103210425321535432405153414253543242314031
private theorem box18976_6_gram16_checked : box18976_6_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box18976_6_gram16_run (by decide +kernel)

def box18976_6_gram10 : Tree 12 := .split 18 0x213032102153613221303210425321535021213032102153213032104385215321304210 3 4 (139535454191940) box18976_6_gram11 box18976_6_gram16
private theorem box18976_6_gram10_checked : box18976_6_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_6_gram10_run box18976_6_gram10_left_eq box18976_6_gram10_right_eq box18976_6_gram11_checked box18976_6_gram16_checked

def box18976_6_gram0 : Tree 12 := .split 13 0x6152653232102153213032102153213032106153215321303210 4 5 (115447380884958) box18976_6_gram1 box18976_6_gram10
private theorem box18976_6_gram0_checked : box18976_6_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_6_start = true :=
  Tree.checkToFrom_split_eq box18976_6_gram0_run box18976_6_gram0_left_eq box18976_6_gram0_right_eq box18976_6_gram1_checked box18976_6_gram10_checked

def box18976_6 : CoherenceTree 12 := .box box18976_6_gram0

theorem box18976_6_checked : box18976_6.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box18976_6_gram0)
    box18976_6_start_eq box18976_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
