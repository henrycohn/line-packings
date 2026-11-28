module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box21513_5_start : Option (Grid 12) := box21513_5_startRows.map Grid.ofRows
private theorem box21513_5_start_eq : (some (angleStart row21513Pattern row21513Cuts (205635062673177, 206004498580110))) = box21513_5_start := by decide +kernel

private def box21513_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_start.bind (run row21513Orientation.signs 11 0x54324231213032102153423021303210215373823280))).map Grid.toRows)
private def box21513_5_gram0_run0 : Option (Grid 12) := box21513_5_gram0_run0Rows.map Grid.ofRows
private theorem box21513_5_gram0_run0_eq : (box21513_5_start.bind (run row21513Orientation.signs 11 0x54324231213032102153423021303210215373823280)) = box21513_5_gram0_run0 := by decide +kernel

private theorem box21513_5_gram0_run : box21513_5_start.bind (run row21513Orientation.signs 11 0x54324231213032102153423021303210215373823280) = box21513_5_gram0_run0 :=
  box21513_5_gram0_run0_eq

private def box21513_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram0_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box21513_5_gram0_left : Option (Grid 12) := box21513_5_gram0_leftRows.map Grid.ofRows
private theorem box21513_5_gram0_left_eq : splitChild? row21513Orientation.signs box21513_5_gram0_run0 0 0 4 7 (-112494026408898) false = box21513_5_gram0_left := by decide +kernel

private def box21513_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram0_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box21513_5_gram0_right : Option (Grid 12) := box21513_5_gram0_rightRows.map Grid.ofRows
private theorem box21513_5_gram0_right_eq : splitChild? row21513Orientation.signs box21513_5_gram0_run0 0 0 4 7 (-112494026408898) true = box21513_5_gram0_right := by decide +kernel

private def box21513_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram0_left.bind (run row21513Orientation.signs 15 0x213054104210321021532130321021535021213032102153213032102153))).map Grid.toRows)
private def box21513_5_gram1_run0 : Option (Grid 12) := box21513_5_gram1_run0Rows.map Grid.ofRows
private theorem box21513_5_gram1_run0_eq : (box21513_5_gram0_left.bind (run row21513Orientation.signs 15 0x213054104210321021532130321021535021213032102153213032102153)) = box21513_5_gram1_run0 := by decide +kernel

private theorem box21513_5_gram1_run : box21513_5_gram0_left.bind (run row21513Orientation.signs 15 0x213054104210321021532130321021535021213032102153213032102153) = box21513_5_gram1_run0 :=
  box21513_5_gram1_run0_eq

private def box21513_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram1_run0 0 0 0 7 (116518093140842) false).map Grid.toRows)
private def box21513_5_gram1_left : Option (Grid 12) := box21513_5_gram1_leftRows.map Grid.ofRows
private theorem box21513_5_gram1_left_eq : splitChild? row21513Orientation.signs box21513_5_gram1_run0 0 0 0 7 (116518093140842) false = box21513_5_gram1_left := by decide +kernel

private def box21513_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram1_run0 0 0 0 7 (116518093140842) true).map Grid.toRows)
private def box21513_5_gram1_right : Option (Grid 12) := box21513_5_gram1_rightRows.map Grid.ofRows
private theorem box21513_5_gram1_right_eq : splitChild? row21513Orientation.signs box21513_5_gram1_run0 0 0 0 7 (116518093140842) true = box21513_5_gram1_right := by decide +kernel

private theorem box21513_5_gram2_run : box21513_5_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_5_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_5_gram1_left

private def box21513_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram1_left 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box21513_5_gram2_left : Option (Grid 12) := box21513_5_gram2_leftRows.map Grid.ofRows
private theorem box21513_5_gram2_left_eq : splitChild? row21513Orientation.signs box21513_5_gram1_left 0 0 4 7 (-159249262494504) false = box21513_5_gram2_left := by decide +kernel

private def box21513_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram1_left 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box21513_5_gram2_right : Option (Grid 12) := box21513_5_gram2_rightRows.map Grid.ofRows
private theorem box21513_5_gram2_right_eq : splitChild? row21513Orientation.signs box21513_5_gram1_left 0 0 4 7 (-159249262494504) true = box21513_5_gram2_right := by decide +kernel

private theorem box21513_5_gram3_run : box21513_5_gram2_left.bind (run row21513Orientation.signs 0 0x0) = box21513_5_gram2_left :=
  run_from_zero row21513Orientation.signs 0 box21513_5_gram2_left

private def box21513_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram2_left 0 0 0 7 (72442970498484) false).map Grid.toRows)
private def box21513_5_gram3_left : Option (Grid 12) := box21513_5_gram3_leftRows.map Grid.ofRows
private theorem box21513_5_gram3_left_eq : splitChild? row21513Orientation.signs box21513_5_gram2_left 0 0 0 7 (72442970498484) false = box21513_5_gram3_left := by decide +kernel

private def box21513_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram2_left 0 0 0 7 (72442970498484) true).map Grid.toRows)
private def box21513_5_gram3_right : Option (Grid 12) := box21513_5_gram3_rightRows.map Grid.ofRows
private theorem box21513_5_gram3_right_eq : splitChild? row21513Orientation.signs box21513_5_gram2_left 0 0 0 7 (72442970498484) true = box21513_5_gram3_right := by decide +kernel

private def box21513_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram3_left.bind (run row21513Orientation.signs 5 0x75415470754071307320))).map Grid.toRows)
private def box21513_5_gram4_run0 : Option (Grid 12) := box21513_5_gram4_run0Rows.map Grid.ofRows
private theorem box21513_5_gram4_run0_eq : (box21513_5_gram3_left.bind (run row21513Orientation.signs 5 0x75415470754071307320)) = box21513_5_gram4_run0 := by decide +kernel

private theorem box21513_5_gram4_run : box21513_5_gram3_left.bind (run row21513Orientation.signs 5 0x75415470754071307320) = box21513_5_gram4_run0 :=
  box21513_5_gram4_run0_eq

def box21513_5_gram4 : Tree 12 := .close 5 0x75415470754071307320
private theorem box21513_5_gram4_checked : box21513_5_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_5_gram4_run (by decide +kernel)

private theorem box21513_5_gram5_run : box21513_5_gram3_right.bind (run row21513Orientation.signs 0 0x0) = box21513_5_gram3_right :=
  run_from_zero row21513Orientation.signs 0 box21513_5_gram3_right

private def box21513_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram3_right 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box21513_5_gram5_left : Option (Grid 12) := box21513_5_gram5_leftRows.map Grid.ofRows
private theorem box21513_5_gram5_left_eq : splitChild? row21513Orientation.signs box21513_5_gram3_right 0 0 4 7 (-182626880537307) false = box21513_5_gram5_left := by decide +kernel

private def box21513_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram3_right 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box21513_5_gram5_right : Option (Grid 12) := box21513_5_gram5_rightRows.map Grid.ofRows
private theorem box21513_5_gram5_right_eq : splitChild? row21513Orientation.signs box21513_5_gram3_right 0 0 4 7 (-182626880537307) true = box21513_5_gram5_right := by decide +kernel

private def box21513_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram5_left.bind (run row21513Orientation.signs 9 0x931090749072928193419041917471407194))).map Grid.toRows)
private def box21513_5_gram6_run0 : Option (Grid 12) := box21513_5_gram6_run0Rows.map Grid.ofRows
private theorem box21513_5_gram6_run0_eq : (box21513_5_gram5_left.bind (run row21513Orientation.signs 9 0x931090749072928193419041917471407194)) = box21513_5_gram6_run0 := by decide +kernel

private theorem box21513_5_gram6_run : box21513_5_gram5_left.bind (run row21513Orientation.signs 9 0x931090749072928193419041917471407194) = box21513_5_gram6_run0 :=
  box21513_5_gram6_run0_eq

def box21513_5_gram6 : Tree 12 := .close 9 0x931090749072928193419041917471407194
private theorem box21513_5_gram6_checked : box21513_5_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box21513_5_gram6_run (by decide +kernel)

private def box21513_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram5_right.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_5_gram7_run0 : Option (Grid 12) := box21513_5_gram7_run0Rows.map Grid.ofRows
private theorem box21513_5_gram7_run0_eq : (box21513_5_gram5_right.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_5_gram7_run0 := by decide +kernel

private theorem box21513_5_gram7_run : box21513_5_gram5_right.bind (run row21513Orientation.signs 2 0x50415470) = box21513_5_gram7_run0 :=
  box21513_5_gram7_run0_eq

def box21513_5_gram7 : Tree 12 := .close 2 0x50415470
private theorem box21513_5_gram7_checked : box21513_5_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box21513_5_gram7_run (by decide +kernel)

def box21513_5_gram5 : Tree 12 := .split 0 0x0 4 7 (-182626880537307) box21513_5_gram6 box21513_5_gram7
private theorem box21513_5_gram5_checked : box21513_5_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box21513_5_gram5_run box21513_5_gram5_left_eq box21513_5_gram5_right_eq box21513_5_gram6_checked box21513_5_gram7_checked

def box21513_5_gram3 : Tree 12 := .split 0 0x0 0 7 (72442970498484) box21513_5_gram4 box21513_5_gram5
private theorem box21513_5_gram3_checked : box21513_5_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_5_gram3_run box21513_5_gram3_left_eq box21513_5_gram3_right_eq box21513_5_gram4_checked box21513_5_gram5_checked

private def box21513_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram2_right.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_5_gram8_run0 : Option (Grid 12) := box21513_5_gram8_run0Rows.map Grid.ofRows
private theorem box21513_5_gram8_run0_eq : (box21513_5_gram2_right.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_5_gram8_run0 := by decide +kernel

private theorem box21513_5_gram8_run : box21513_5_gram2_right.bind (run row21513Orientation.signs 2 0x50415470) = box21513_5_gram8_run0 :=
  box21513_5_gram8_run0_eq

def box21513_5_gram8 : Tree 12 := .close 2 0x50415470
private theorem box21513_5_gram8_checked : box21513_5_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_5_gram8_run (by decide +kernel)

def box21513_5_gram2 : Tree 12 := .split 0 0x0 4 7 (-159249262494504) box21513_5_gram3 box21513_5_gram8
private theorem box21513_5_gram2_checked : box21513_5_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_5_gram2_run box21513_5_gram2_left_eq box21513_5_gram2_right_eq box21513_5_gram3_checked box21513_5_gram8_checked

private def box21513_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram1_right.bind (run row21513Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21513_5_gram9_run0 : Option (Grid 12) := box21513_5_gram9_run0Rows.map Grid.ofRows
private theorem box21513_5_gram9_run0_eq : (box21513_5_gram1_right.bind (run row21513Orientation.signs 1 0x7320)) = box21513_5_gram9_run0 := by decide +kernel

private theorem box21513_5_gram9_run : box21513_5_gram1_right.bind (run row21513Orientation.signs 1 0x7320) = box21513_5_gram9_run0 :=
  box21513_5_gram9_run0_eq

private def box21513_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram9_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box21513_5_gram9_left : Option (Grid 12) := box21513_5_gram9_leftRows.map Grid.ofRows
private theorem box21513_5_gram9_left_eq : splitChild? row21513Orientation.signs box21513_5_gram9_run0 0 0 4 7 (-159249262494504) false = box21513_5_gram9_left := by decide +kernel

private def box21513_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram9_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box21513_5_gram9_right : Option (Grid 12) := box21513_5_gram9_rightRows.map Grid.ofRows
private theorem box21513_5_gram9_right_eq : splitChild? row21513Orientation.signs box21513_5_gram9_run0 0 0 4 7 (-159249262494504) true = box21513_5_gram9_right := by decide +kernel

private def box21513_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram9_left.bind (run row21513Orientation.signs 32 0x42979174215392813240714021304210429770329281324021304210429791747354215392813240714021305410421042979174215370329281502132407140213042104297917473542153753270329281324071402130541042104297735421537032928150213240213054104210429773542153928150213240213054104210429721537532928150213240213042107354215375323240429792819174735471947140))).map Grid.toRows)
private def box21513_5_gram10_run0 : Option (Grid 12) := box21513_5_gram10_run0Rows.map Grid.ofRows
private theorem box21513_5_gram10_run0_eq : (box21513_5_gram9_left.bind (run row21513Orientation.signs 32 0x42979174215392813240714021304210429770329281324021304210429791747354215392813240714021305410421042979174215370329281502132407140213042104297917473542153753270329281324071402130541042104297735421537032928150213240213054104210429773542153928150213240213054104210429721537532928150213240213042107354215375323240429792819174735471947140)) = box21513_5_gram10_run0 := by decide +kernel

private def box21513_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram10_run0.bind (run row21513Orientation.signs 32 0x429791742153928132407140213042104297703292813240213042104297917473542153928132407140213054104210429791742153703292815021324071402130421042979174735421537532703292813240714021305410421042977354215370329281))).map Grid.toRows)
private def box21513_5_gram10_run32 : Option (Grid 12) := box21513_5_gram10_run32Rows.map Grid.ofRows
private theorem box21513_5_gram10_run32_eq : (box21513_5_gram10_run0.bind (run row21513Orientation.signs 32 0x429791742153928132407140213042104297703292813240213042104297917473542153928132407140213054104210429791742153703292815021324071402130421042979174735421537532703292813240714021305410421042977354215370329281)) = box21513_5_gram10_run32 := by decide +kernel

private def box21513_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram10_run32.bind (run row21513Orientation.signs 19 0x4297917421539281324071402130421042977032928132402130421042979174735421539281))).map Grid.toRows)
private def box21513_5_gram10_run64 : Option (Grid 12) := box21513_5_gram10_run64Rows.map Grid.ofRows
private theorem box21513_5_gram10_run64_eq : (box21513_5_gram10_run32.bind (run row21513Orientation.signs 19 0x4297917421539281324071402130421042977032928132402130421042979174735421539281)) = box21513_5_gram10_run64 := by decide +kernel

private theorem box21513_5_gram10_run : box21513_5_gram9_left.bind (run row21513Orientation.signs 83 0x42979174215392813240714021304210429770329281324021304210429791747354215392813240714021305410421042979174215370329281502132407140213042104297917473542153753270329281324071402130541042104297735421537032928150213240213054104210429773542153928150213240213054104210429721537532928150213240213042107354215375323240429792819174735471947140) = box21513_5_gram10_run64 :=
  run_from_eq row21513Orientation.signs 32 51 0x42979174215392813240714021304210429770329281324021304210429791747354215392813240714021305410421042979174215370329281502132407140213042104297917473542153753270329281324071402130541042104297735421537032928150213240213054104210429773542153928150213240213054104210429721537532928150213240213042107354215375323240429792819174735471947140 box21513_5_gram10_run0_eq (run_from_eq row21513Orientation.signs 32 19 0x429791742153928132407140213042104297703292813240213042104297917473542153928132407140213054104210429791742153703292815021324071402130421042979174735421537532703292813240714021305410421042977354215370329281 box21513_5_gram10_run32_eq (box21513_5_gram10_run64_eq))

private def box21513_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram10_run64 0 0 0 7 (159371752688224) false).map Grid.toRows)
private def box21513_5_gram10_left : Option (Grid 12) := box21513_5_gram10_leftRows.map Grid.ofRows
private theorem box21513_5_gram10_left_eq : splitChild? row21513Orientation.signs box21513_5_gram10_run64 0 0 0 7 (159371752688224) false = box21513_5_gram10_left := by decide +kernel

private def box21513_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram10_run64 0 0 0 7 (159371752688224) true).map Grid.toRows)
private def box21513_5_gram10_right : Option (Grid 12) := box21513_5_gram10_rightRows.map Grid.ofRows
private theorem box21513_5_gram10_right_eq : splitChild? row21513Orientation.signs box21513_5_gram10_run64 0 0 0 7 (159371752688224) true = box21513_5_gram10_right := by decide +kernel

private def box21513_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram10_left.bind (run row21513Orientation.signs 32 0x609464839083804393729072635260529842734284329281934142316540213054103210502121402130421042972143928132402130421042972143928132402130421042972153928132402130421042979174215392813240714021304210))).map Grid.toRows)
private def box21513_5_gram11_run0 : Option (Grid 12) := box21513_5_gram11_run0Rows.map Grid.ofRows
private theorem box21513_5_gram11_run0_eq : (box21513_5_gram10_left.bind (run row21513Orientation.signs 32 0x609464839083804393729072635260529842734284329281934142316540213054103210502121402130421042972143928132402130421042972143928132402130421042972153928132402130421042979174215392813240714021304210)) = box21513_5_gram11_run0 := by decide +kernel

private def box21513_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram11_run0.bind (run row21513Orientation.signs 16 0x6094648390838043937290726352605298427342843292819341423165402130))).map Grid.toRows)
private def box21513_5_gram11_run32 : Option (Grid 12) := box21513_5_gram11_run32Rows.map Grid.ofRows
private theorem box21513_5_gram11_run32_eq : (box21513_5_gram11_run0.bind (run row21513Orientation.signs 16 0x6094648390838043937290726352605298427342843292819341423165402130)) = box21513_5_gram11_run32 := by decide +kernel

private theorem box21513_5_gram11_run : box21513_5_gram10_left.bind (run row21513Orientation.signs 48 0x609464839083804393729072635260529842734284329281934142316540213054103210502121402130421042972143928132402130421042972143928132402130421042972153928132402130421042979174215392813240714021304210) = box21513_5_gram11_run32 :=
  run_from_eq row21513Orientation.signs 32 16 0x609464839083804393729072635260529842734284329281934142316540213054103210502121402130421042972143928132402130421042972143928132402130421042972153928132402130421042979174215392813240714021304210 box21513_5_gram11_run0_eq (box21513_5_gram11_run32_eq)

def box21513_5_gram11 : Tree 12 := .close 48 0x609464839083804393729072635260529842734284329281934142316540213054103210502121402130421042972143928132402130421042972143928132402130421042972153928132402130421042979174215392813240714021304210
private theorem box21513_5_gram11_checked : box21513_5_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box21513_5_gram11_run (by decide +kernel)

private def box21513_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram10_right.bind (run row21513Orientation.signs 8 0x21404297927595747453753295717320))).map Grid.toRows)
private def box21513_5_gram12_run0 : Option (Grid 12) := box21513_5_gram12_run0Rows.map Grid.ofRows
private theorem box21513_5_gram12_run0_eq : (box21513_5_gram10_right.bind (run row21513Orientation.signs 8 0x21404297927595747453753295717320)) = box21513_5_gram12_run0 := by decide +kernel

private theorem box21513_5_gram12_run : box21513_5_gram10_right.bind (run row21513Orientation.signs 8 0x21404297927595747453753295717320) = box21513_5_gram12_run0 :=
  box21513_5_gram12_run0_eq

def box21513_5_gram12 : Tree 12 := .close 8 0x21404297927595747453753295717320
private theorem box21513_5_gram12_checked : box21513_5_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box21513_5_gram12_run (by decide +kernel)

def box21513_5_gram10 : Tree 12 := .split 83 0x42979174215392813240714021304210429770329281324021304210429791747354215392813240714021305410421042979174215370329281502132407140213042104297917473542153753270329281324071402130541042104297735421537032928150213240213054104210429773542153928150213240213054104210429721537532928150213240213042107354215375323240429792819174735471947140 0 7 (159371752688224) box21513_5_gram11 box21513_5_gram12
private theorem box21513_5_gram10_checked : box21513_5_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box21513_5_gram10_run box21513_5_gram10_left_eq box21513_5_gram10_right_eq box21513_5_gram11_checked box21513_5_gram12_checked

private theorem box21513_5_gram13_run : box21513_5_gram9_right.bind (run row21513Orientation.signs 0 0x0) = box21513_5_gram9_right :=
  run_from_zero row21513Orientation.signs 0 box21513_5_gram9_right

private def box21513_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram9_right 0 0 0 7 (161261295860476) false).map Grid.toRows)
private def box21513_5_gram13_left : Option (Grid 12) := box21513_5_gram13_leftRows.map Grid.ofRows
private theorem box21513_5_gram13_left_eq : splitChild? row21513Orientation.signs box21513_5_gram9_right 0 0 0 7 (161261295860476) false = box21513_5_gram13_left := by decide +kernel

private def box21513_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram9_right 0 0 0 7 (161261295860476) true).map Grid.toRows)
private def box21513_5_gram13_right : Option (Grid 12) := box21513_5_gram13_rightRows.map Grid.ofRows
private theorem box21513_5_gram13_right_eq : splitChild? row21513Orientation.signs box21513_5_gram9_right 0 0 0 7 (161261295860476) true = box21513_5_gram13_right := by decide +kernel

private def box21513_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram13_left.bind (run row21513Orientation.signs 9 0x407270424270742042979281917471407120))).map Grid.toRows)
private def box21513_5_gram14_run0 : Option (Grid 12) := box21513_5_gram14_run0Rows.map Grid.ofRows
private theorem box21513_5_gram14_run0_eq : (box21513_5_gram13_left.bind (run row21513Orientation.signs 9 0x407270424270742042979281917471407120)) = box21513_5_gram14_run0 := by decide +kernel

private theorem box21513_5_gram14_run : box21513_5_gram13_left.bind (run row21513Orientation.signs 9 0x407270424270742042979281917471407120) = box21513_5_gram14_run0 :=
  box21513_5_gram14_run0_eq

def box21513_5_gram14 : Tree 12 := .close 9 0x407270424270742042979281917471407120
private theorem box21513_5_gram14_checked : box21513_5_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box21513_5_gram14_run (by decide +kernel)

private def box21513_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram13_right.bind (run row21513Orientation.signs 32 0x3194938491729842843271329281987142318721214021307120321042979174813271329281324021402130421042972143928132402130421042972143928132402130429792814231324021304210429792813240213042102153324042979281917471407320))).map Grid.toRows)
private def box21513_5_gram15_run0 : Option (Grid 12) := box21513_5_gram15_run0Rows.map Grid.ofRows
private theorem box21513_5_gram15_run0_eq : (box21513_5_gram13_right.bind (run row21513Orientation.signs 32 0x3194938491729842843271329281987142318721214021307120321042979174813271329281324021402130421042972143928132402130421042972143928132402130429792814231324021304210429792813240213042102153324042979281917471407320)) = box21513_5_gram15_run0 := by decide +kernel

private def box21513_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram15_run0.bind (run row21513Orientation.signs 20 0x31949384917298428432713292819871423187212140213071203210429791748132713292813240))).map Grid.toRows)
private def box21513_5_gram15_run32 : Option (Grid 12) := box21513_5_gram15_run32Rows.map Grid.ofRows
private theorem box21513_5_gram15_run32_eq : (box21513_5_gram15_run0.bind (run row21513Orientation.signs 20 0x31949384917298428432713292819871423187212140213071203210429791748132713292813240)) = box21513_5_gram15_run32 := by decide +kernel

private theorem box21513_5_gram15_run : box21513_5_gram13_right.bind (run row21513Orientation.signs 52 0x3194938491729842843271329281987142318721214021307120321042979174813271329281324021402130421042972143928132402130421042972143928132402130429792814231324021304210429792813240213042102153324042979281917471407320) = box21513_5_gram15_run32 :=
  run_from_eq row21513Orientation.signs 32 20 0x3194938491729842843271329281987142318721214021307120321042979174813271329281324021402130421042972143928132402130421042972143928132402130429792814231324021304210429792813240213042102153324042979281917471407320 box21513_5_gram15_run0_eq (box21513_5_gram15_run32_eq)

def box21513_5_gram15 : Tree 12 := .close 52 0x3194938491729842843271329281987142318721214021307120321042979174813271329281324021402130421042972143928132402130421042972143928132402130429792814231324021304210429792813240213042102153324042979281917471407320
private theorem box21513_5_gram15_checked : box21513_5_gram15.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box21513_5_gram15_run (by decide +kernel)

def box21513_5_gram13 : Tree 12 := .split 0 0x0 0 7 (161261295860476) box21513_5_gram14 box21513_5_gram15
private theorem box21513_5_gram13_checked : box21513_5_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box21513_5_gram13_run box21513_5_gram13_left_eq box21513_5_gram13_right_eq box21513_5_gram14_checked box21513_5_gram15_checked

def box21513_5_gram9 : Tree 12 := .split 1 0x7320 4 7 (-159249262494504) box21513_5_gram10 box21513_5_gram13
private theorem box21513_5_gram9_checked : box21513_5_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_5_gram9_run box21513_5_gram9_left_eq box21513_5_gram9_right_eq box21513_5_gram10_checked box21513_5_gram13_checked

def box21513_5_gram1 : Tree 12 := .split 15 0x213054104210321021532130321021535021213032102153213032102153 0 7 (116518093140842) box21513_5_gram2 box21513_5_gram9
private theorem box21513_5_gram1_checked : box21513_5_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_5_gram1_run box21513_5_gram1_left_eq box21513_5_gram1_right_eq box21513_5_gram2_checked box21513_5_gram9_checked

private def box21513_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram0_right.bind (run row21513Orientation.signs 11 0x42107054215332102153502121305410321021535021))).map Grid.toRows)
private def box21513_5_gram16_run0 : Option (Grid 12) := box21513_5_gram16_run0Rows.map Grid.ofRows
private theorem box21513_5_gram16_run0_eq : (box21513_5_gram0_right.bind (run row21513Orientation.signs 11 0x42107054215332102153502121305410321021535021)) = box21513_5_gram16_run0 := by decide +kernel

private theorem box21513_5_gram16_run : box21513_5_gram0_right.bind (run row21513Orientation.signs 11 0x42107054215332102153502121305410321021535021) = box21513_5_gram16_run0 :=
  box21513_5_gram16_run0_eq

private def box21513_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram16_run0 0 0 0 7 (158364340347524) false).map Grid.toRows)
private def box21513_5_gram16_left : Option (Grid 12) := box21513_5_gram16_leftRows.map Grid.ofRows
private theorem box21513_5_gram16_left_eq : splitChild? row21513Orientation.signs box21513_5_gram16_run0 0 0 0 7 (158364340347524) false = box21513_5_gram16_left := by decide +kernel

private def box21513_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram16_run0 0 0 0 7 (158364340347524) true).map Grid.toRows)
private def box21513_5_gram16_right : Option (Grid 12) := box21513_5_gram16_rightRows.map Grid.ofRows
private theorem box21513_5_gram16_right_eq : splitChild? row21513Orientation.signs box21513_5_gram16_run0 0 0 0 7 (158364340347524) true = box21513_5_gram16_right := by decide +kernel

private def box21513_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram16_left.bind (run row21513Orientation.signs 2 0x54707540))).map Grid.toRows)
private def box21513_5_gram17_run0 : Option (Grid 12) := box21513_5_gram17_run0Rows.map Grid.ofRows
private theorem box21513_5_gram17_run0_eq : (box21513_5_gram16_left.bind (run row21513Orientation.signs 2 0x54707540)) = box21513_5_gram17_run0 := by decide +kernel

private theorem box21513_5_gram17_run : box21513_5_gram16_left.bind (run row21513Orientation.signs 2 0x54707540) = box21513_5_gram17_run0 :=
  box21513_5_gram17_run0_eq

def box21513_5_gram17 : Tree 12 := .close 2 0x54707540
private theorem box21513_5_gram17_checked : box21513_5_gram17.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box21513_5_gram17_run (by decide +kernel)

private def box21513_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram16_right.bind (run row21513Orientation.signs 1 0x7120))).map Grid.toRows)
private def box21513_5_gram18_run0 : Option (Grid 12) := box21513_5_gram18_run0Rows.map Grid.ofRows
private theorem box21513_5_gram18_run0_eq : (box21513_5_gram16_right.bind (run row21513Orientation.signs 1 0x7120)) = box21513_5_gram18_run0 := by decide +kernel

private theorem box21513_5_gram18_run : box21513_5_gram16_right.bind (run row21513Orientation.signs 1 0x7120) = box21513_5_gram18_run0 :=
  box21513_5_gram18_run0_eq

private def box21513_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram18_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box21513_5_gram18_left : Option (Grid 12) := box21513_5_gram18_leftRows.map Grid.ofRows
private theorem box21513_5_gram18_left_eq : splitChild? row21513Orientation.signs box21513_5_gram18_run0 0 0 4 7 (-65738790323292) false = box21513_5_gram18_left := by decide +kernel

private def box21513_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram18_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box21513_5_gram18_right : Option (Grid 12) := box21513_5_gram18_rightRows.map Grid.ofRows
private theorem box21513_5_gram18_right_eq : splitChild? row21513Orientation.signs box21513_5_gram18_run0 0 0 4 7 (-65738790323292) true = box21513_5_gram18_right := by decide +kernel

private def box21513_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram18_left.bind (run row21513Orientation.signs 6 0x724074204297928191747140))).map Grid.toRows)
private def box21513_5_gram19_run0 : Option (Grid 12) := box21513_5_gram19_run0Rows.map Grid.ofRows
private theorem box21513_5_gram19_run0_eq : (box21513_5_gram18_left.bind (run row21513Orientation.signs 6 0x724074204297928191747140)) = box21513_5_gram19_run0 := by decide +kernel

private theorem box21513_5_gram19_run : box21513_5_gram18_left.bind (run row21513Orientation.signs 6 0x724074204297928191747140) = box21513_5_gram19_run0 :=
  box21513_5_gram19_run0_eq

def box21513_5_gram19 : Tree 12 := .close 6 0x724074204297928191747140
private theorem box21513_5_gram19_checked : box21513_5_gram19.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box21513_5_gram19_run (by decide +kernel)

private def box21513_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram18_right.bind (run row21513Orientation.signs 3 0x429754717140))).map Grid.toRows)
private def box21513_5_gram20_run0 : Option (Grid 12) := box21513_5_gram20_run0Rows.map Grid.ofRows
private theorem box21513_5_gram20_run0_eq : (box21513_5_gram18_right.bind (run row21513Orientation.signs 3 0x429754717140)) = box21513_5_gram20_run0 := by decide +kernel

private theorem box21513_5_gram20_run : box21513_5_gram18_right.bind (run row21513Orientation.signs 3 0x429754717140) = box21513_5_gram20_run0 :=
  box21513_5_gram20_run0_eq

private def box21513_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram20_run0 0 0 0 7 (182184419463817) false).map Grid.toRows)
private def box21513_5_gram20_left : Option (Grid 12) := box21513_5_gram20_leftRows.map Grid.ofRows
private theorem box21513_5_gram20_left_eq : splitChild? row21513Orientation.signs box21513_5_gram20_run0 0 0 0 7 (182184419463817) false = box21513_5_gram20_left := by decide +kernel

private def box21513_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_5_gram20_run0 0 0 0 7 (182184419463817) true).map Grid.toRows)
private def box21513_5_gram20_right : Option (Grid 12) := box21513_5_gram20_rightRows.map Grid.ofRows
private theorem box21513_5_gram20_right_eq : splitChild? row21513Orientation.signs box21513_5_gram20_run0 0 0 0 7 (182184419463817) true = box21513_5_gram20_right := by decide +kernel

private def box21513_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram20_left.bind (run row21513Orientation.signs 4 0x7052504154707540))).map Grid.toRows)
private def box21513_5_gram21_run0 : Option (Grid 12) := box21513_5_gram21_run0Rows.map Grid.ofRows
private theorem box21513_5_gram21_run0_eq : (box21513_5_gram20_left.bind (run row21513Orientation.signs 4 0x7052504154707540)) = box21513_5_gram21_run0 := by decide +kernel

private theorem box21513_5_gram21_run : box21513_5_gram20_left.bind (run row21513Orientation.signs 4 0x7052504154707540) = box21513_5_gram21_run0 :=
  box21513_5_gram21_run0_eq

def box21513_5_gram21 : Tree 12 := .close 4 0x7052504154707540
private theorem box21513_5_gram21_checked : box21513_5_gram21.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box21513_5_gram21_run (by decide +kernel)

private def box21513_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_5_gram20_right.bind (run row21513Orientation.signs 4 0x4297927442707420))).map Grid.toRows)
private def box21513_5_gram22_run0 : Option (Grid 12) := box21513_5_gram22_run0Rows.map Grid.ofRows
private theorem box21513_5_gram22_run0_eq : (box21513_5_gram20_right.bind (run row21513Orientation.signs 4 0x4297927442707420)) = box21513_5_gram22_run0 := by decide +kernel

private theorem box21513_5_gram22_run : box21513_5_gram20_right.bind (run row21513Orientation.signs 4 0x4297927442707420) = box21513_5_gram22_run0 :=
  box21513_5_gram22_run0_eq

def box21513_5_gram22 : Tree 12 := .close 4 0x4297927442707420
private theorem box21513_5_gram22_checked : box21513_5_gram22.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box21513_5_gram22_run (by decide +kernel)

def box21513_5_gram20 : Tree 12 := .split 3 0x429754717140 0 7 (182184419463817) box21513_5_gram21 box21513_5_gram22
private theorem box21513_5_gram20_checked : box21513_5_gram20.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box21513_5_gram20_run box21513_5_gram20_left_eq box21513_5_gram20_right_eq box21513_5_gram21_checked box21513_5_gram22_checked

def box21513_5_gram18 : Tree 12 := .split 1 0x7120 4 7 (-65738790323292) box21513_5_gram19 box21513_5_gram20
private theorem box21513_5_gram18_checked : box21513_5_gram18.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box21513_5_gram18_run box21513_5_gram18_left_eq box21513_5_gram18_right_eq box21513_5_gram19_checked box21513_5_gram20_checked

def box21513_5_gram16 : Tree 12 := .split 11 0x42107054215332102153502121305410321021535021 0 7 (158364340347524) box21513_5_gram17 box21513_5_gram18
private theorem box21513_5_gram16_checked : box21513_5_gram16.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_5_gram16_run box21513_5_gram16_left_eq box21513_5_gram16_right_eq box21513_5_gram17_checked box21513_5_gram18_checked

def box21513_5_gram0 : Tree 12 := .split 11 0x54324231213032102153423021303210215373823280 4 7 (-112494026408898) box21513_5_gram1 box21513_5_gram16
private theorem box21513_5_gram0_checked : box21513_5_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_5_start = true :=
  Tree.checkToFrom_split_eq box21513_5_gram0_run box21513_5_gram0_left_eq box21513_5_gram0_right_eq box21513_5_gram1_checked box21513_5_gram16_checked

def box21513_5 : CoherenceTree 12 := .box box21513_5_gram0

theorem box21513_5_checked : box21513_5.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21513_5_gram0)
    box21513_5_start_eq box21513_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
