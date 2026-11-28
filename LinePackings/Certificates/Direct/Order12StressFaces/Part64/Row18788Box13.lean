module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box18788_13_start : Option (Grid 12) := box18788_13_startRows.map Grid.ofRows
private theorem box18788_13_start_eq : (some (angleStart row18788Pattern row18788Cuts (208590549928640, 208959985835573))) = box18788_13_start := by decide +kernel

private def box18788_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_start.bind (run row18788Orientation.signs 8 0x213032102153659254a1326021303210))).map Grid.toRows)
private def box18788_13_gram0_run0 : Option (Grid 12) := box18788_13_gram0_run0Rows.map Grid.ofRows
private theorem box18788_13_gram0_run0_eq : (box18788_13_start.bind (run row18788Orientation.signs 8 0x213032102153659254a1326021303210)) = box18788_13_gram0_run0 := by decide +kernel

private theorem box18788_13_gram0_run : box18788_13_start.bind (run row18788Orientation.signs 8 0x213032102153659254a1326021303210) = box18788_13_gram0_run0 :=
  box18788_13_gram0_run0_eq

private def box18788_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram0_run0 0 0 4 5 (117210918677219) false).map Grid.toRows)
private def box18788_13_gram0_left : Option (Grid 12) := box18788_13_gram0_leftRows.map Grid.ofRows
private theorem box18788_13_gram0_left_eq : splitChild? row18788Orientation.signs box18788_13_gram0_run0 0 0 4 5 (117210918677219) false = box18788_13_gram0_left := by decide +kernel

private def box18788_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram0_run0 0 0 4 5 (117210918677219) true).map Grid.toRows)
private def box18788_13_gram0_right : Option (Grid 12) := box18788_13_gram0_rightRows.map Grid.ofRows
private theorem box18788_13_gram0_right_eq : splitChild? row18788Orientation.signs box18788_13_gram0_run0 0 0 4 5 (117210918677219) true = box18788_13_gram0_right := by decide +kernel

private def box18788_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram0_left.bind (run row18788Orientation.signs 15 0x2130321021532130321021532130321021532130321098a4215343514251))).map Grid.toRows)
private def box18788_13_gram1_run0 : Option (Grid 12) := box18788_13_gram1_run0Rows.map Grid.ofRows
private theorem box18788_13_gram1_run0_eq : (box18788_13_gram0_left.bind (run row18788Orientation.signs 15 0x2130321021532130321021532130321021532130321098a4215343514251)) = box18788_13_gram1_run0 := by decide +kernel

private theorem box18788_13_gram1_run : box18788_13_gram0_left.bind (run row18788Orientation.signs 15 0x2130321021532130321021532130321021532130321098a4215343514251) = box18788_13_gram1_run0 :=
  box18788_13_gram1_run0_eq

private def box18788_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram1_run0 0 0 3 4 (146288545921427) false).map Grid.toRows)
private def box18788_13_gram1_left : Option (Grid 12) := box18788_13_gram1_leftRows.map Grid.ofRows
private theorem box18788_13_gram1_left_eq : splitChild? row18788Orientation.signs box18788_13_gram1_run0 0 0 3 4 (146288545921427) false = box18788_13_gram1_left := by decide +kernel

private def box18788_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram1_run0 0 0 3 4 (146288545921427) true).map Grid.toRows)
private def box18788_13_gram1_right : Option (Grid 12) := box18788_13_gram1_rightRows.map Grid.ofRows
private theorem box18788_13_gram1_right_eq : splitChild? row18788Orientation.signs box18788_13_gram1_run0 0 0 3 4 (146288545921427) true = box18788_13_gram1_right := by decide +kernel

private def box18788_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram1_left.bind (run row18788Orientation.signs 32 0x316061848164635454638163645365326132603253613261632121303210436561846354546321636453814365326132213032104365618421636453653221303210618421636453653221303210618421636453653232106184216364536532213032106184216364536532613221306120321021636032213061203210618460846453215365326032213032108194915421538143534154314031))).map Grid.toRows)
private def box18788_13_gram2_run0 : Option (Grid 12) := box18788_13_gram2_run0Rows.map Grid.ofRows
private theorem box18788_13_gram2_run0_eq : (box18788_13_gram1_left.bind (run row18788Orientation.signs 32 0x316061848164635454638163645365326132603253613261632121303210436561846354546321636453814365326132213032104365618421636453653221303210618421636453653221303210618421636453653232106184216364536532213032106184216364536532613221306120321021636032213061203210618460846453215365326032213032108194915421538143534154314031)) = box18788_13_gram2_run0 := by decide +kernel

private def box18788_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram2_run0.bind (run row18788Orientation.signs 32 0x3160618481646354546381636453653261326032536132616321213032104365618463545463216364538143653261322130321043656184216364536532213032106184216364536532213032106184216364536532321061842163))).map Grid.toRows)
private def box18788_13_gram2_run32 : Option (Grid 12) := box18788_13_gram2_run32Rows.map Grid.ofRows
private theorem box18788_13_gram2_run32_eq : (box18788_13_gram2_run0.bind (run row18788Orientation.signs 32 0x3160618481646354546381636453653261326032536132616321213032104365618463545463216364538143653261322130321043656184216364536532213032106184216364536532213032106184216364536532321061842163)) = box18788_13_gram2_run32 := by decide +kernel

private def box18788_13_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram2_run32.bind (run row18788Orientation.signs 14 0x31606184816463545463816364536532613260325361326163212130))).map Grid.toRows)
private def box18788_13_gram2_run64 : Option (Grid 12) := box18788_13_gram2_run64Rows.map Grid.ofRows
private theorem box18788_13_gram2_run64_eq : (box18788_13_gram2_run32.bind (run row18788Orientation.signs 14 0x31606184816463545463816364536532613260325361326163212130)) = box18788_13_gram2_run64 := by decide +kernel

private theorem box18788_13_gram2_run : box18788_13_gram1_left.bind (run row18788Orientation.signs 78 0x316061848164635454638163645365326132603253613261632121303210436561846354546321636453814365326132213032104365618421636453653221303210618421636453653221303210618421636453653232106184216364536532213032106184216364536532613221306120321021636032213061203210618460846453215365326032213032108194915421538143534154314031) = box18788_13_gram2_run64 :=
  run_from_eq row18788Orientation.signs 32 46 0x316061848164635454638163645365326132603253613261632121303210436561846354546321636453814365326132213032104365618421636453653221303210618421636453653221303210618421636453653232106184216364536532213032106184216364536532613221306120321021636032213061203210618460846453215365326032213032108194915421538143534154314031 box18788_13_gram2_run0_eq (run_from_eq row18788Orientation.signs 32 14 0x3160618481646354546381636453653261326032536132616321213032104365618463545463216364538143653261322130321043656184216364536532213032106184216364536532213032106184216364536532321061842163 box18788_13_gram2_run32_eq (box18788_13_gram2_run64_eq))

def box18788_13_gram2 : Tree 12 := .close 78 0x316061848164635454638163645365326132603253613261632121303210436561846354546321636453814365326132213032104365618421636453653221303210618421636453653221303210618421636453653232106184216364536532213032106184216364536532613221306120321021636032213061203210618460846453215365326032213032108194915421538143534154314031
private theorem box18788_13_gram2_checked : box18788_13_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_13_gram2_run (by decide +kernel)

private def box18788_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram1_right.bind (run row18788Orientation.signs 1 0x4031))).map Grid.toRows)
private def box18788_13_gram3_run0 : Option (Grid 12) := box18788_13_gram3_run0Rows.map Grid.ofRows
private theorem box18788_13_gram3_run0_eq : (box18788_13_gram1_right.bind (run row18788Orientation.signs 1 0x4031)) = box18788_13_gram3_run0 := by decide +kernel

private theorem box18788_13_gram3_run : box18788_13_gram1_right.bind (run row18788Orientation.signs 1 0x4031) = box18788_13_gram3_run0 :=
  box18788_13_gram3_run0_eq

private def box18788_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram3_run0 0 0 4 5 (74447340409643) false).map Grid.toRows)
private def box18788_13_gram3_left : Option (Grid 12) := box18788_13_gram3_leftRows.map Grid.ofRows
private theorem box18788_13_gram3_left_eq : splitChild? row18788Orientation.signs box18788_13_gram3_run0 0 0 4 5 (74447340409643) false = box18788_13_gram3_left := by decide +kernel

private def box18788_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram3_run0 0 0 4 5 (74447340409643) true).map Grid.toRows)
private def box18788_13_gram3_right : Option (Grid 12) := box18788_13_gram3_rightRows.map Grid.ofRows
private theorem box18788_13_gram3_right_eq : splitChild? row18788Orientation.signs box18788_13_gram3_run0 0 0 4 5 (74447340409643) true = box18788_13_gram3_right := by decide +kernel

private def box18788_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram3_left.bind (run row18788Orientation.signs 32 0x943193214321213032104286219491548293925354919341423193213290648098402130428691548293809364539253215365326032549190519341329098409154925354919051934191545041))).map Grid.toRows)
private def box18788_13_gram4_run0 : Option (Grid 12) := box18788_13_gram4_run0Rows.map Grid.ofRows
private theorem box18788_13_gram4_run0_eq : (box18788_13_gram3_left.bind (run row18788Orientation.signs 32 0x943193214321213032104286219491548293925354919341423193213290648098402130428691548293809364539253215365326032549190519341329098409154925354919051934191545041)) = box18788_13_gram4_run0 := by decide +kernel

private def box18788_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram4_run0.bind (run row18788Orientation.signs 7 0x9431932143212130321042862194))).map Grid.toRows)
private def box18788_13_gram4_run32 : Option (Grid 12) := box18788_13_gram4_run32Rows.map Grid.ofRows
private theorem box18788_13_gram4_run32_eq : (box18788_13_gram4_run0.bind (run row18788Orientation.signs 7 0x9431932143212130321042862194)) = box18788_13_gram4_run32 := by decide +kernel

private theorem box18788_13_gram4_run : box18788_13_gram3_left.bind (run row18788Orientation.signs 39 0x943193214321213032104286219491548293925354919341423193213290648098402130428691548293809364539253215365326032549190519341329098409154925354919051934191545041) = box18788_13_gram4_run32 :=
  run_from_eq row18788Orientation.signs 32 7 0x943193214321213032104286219491548293925354919341423193213290648098402130428691548293809364539253215365326032549190519341329098409154925354919051934191545041 box18788_13_gram4_run0_eq (box18788_13_gram4_run32_eq)

def box18788_13_gram4 : Tree 12 := .close 39 0x943193214321213032104286219491548293925354919341423193213290648098402130428691548293809364539253215365326032549190519341329098409154925354919051934191545041
private theorem box18788_13_gram4_checked : box18788_13_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_13_gram4_run (by decide +kernel)

private def box18788_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram3_right.bind (run row18788Orientation.signs 6 0x215321303210915421535341))).map Grid.toRows)
private def box18788_13_gram5_run0 : Option (Grid 12) := box18788_13_gram5_run0Rows.map Grid.ofRows
private theorem box18788_13_gram5_run0_eq : (box18788_13_gram3_right.bind (run row18788Orientation.signs 6 0x215321303210915421535341)) = box18788_13_gram5_run0 := by decide +kernel

private theorem box18788_13_gram5_run : box18788_13_gram3_right.bind (run row18788Orientation.signs 6 0x215321303210915421535341) = box18788_13_gram5_run0 :=
  box18788_13_gram5_run0_eq

private def box18788_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram5_run0 0 0 3 4 (177624265878500) false).map Grid.toRows)
private def box18788_13_gram5_left : Option (Grid 12) := box18788_13_gram5_leftRows.map Grid.ofRows
private theorem box18788_13_gram5_left_eq : splitChild? row18788Orientation.signs box18788_13_gram5_run0 0 0 3 4 (177624265878500) false = box18788_13_gram5_left := by decide +kernel

private def box18788_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram5_run0 0 0 3 4 (177624265878500) true).map Grid.toRows)
private def box18788_13_gram5_right : Option (Grid 12) := box18788_13_gram5_rightRows.map Grid.ofRows
private theorem box18788_13_gram5_right_eq : splitChild? row18788Orientation.signs box18788_13_gram5_run0 0 0 3 4 (177624265878500) true = box18788_13_gram5_right := by decide +kernel

private def box18788_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram5_left.bind (run row18788Orientation.signs 32 0x6042603232612130321042866184608482932163925393426132643142319840814021306120321061846084645321538143904265326032905193415341504142314031))).map Grid.toRows)
private def box18788_13_gram6_run0 : Option (Grid 12) := box18788_13_gram6_run0Rows.map Grid.ofRows
private theorem box18788_13_gram6_run0_eq : (box18788_13_gram5_left.bind (run row18788Orientation.signs 32 0x6042603232612130321042866184608482932163925393426132643142319840814021306120321061846084645321538143904265326032905193415341504142314031)) = box18788_13_gram6_run0 := by decide +kernel

private def box18788_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram6_run0.bind (run row18788Orientation.signs 2 0x60426032))).map Grid.toRows)
private def box18788_13_gram6_run32 : Option (Grid 12) := box18788_13_gram6_run32Rows.map Grid.ofRows
private theorem box18788_13_gram6_run32_eq : (box18788_13_gram6_run0.bind (run row18788Orientation.signs 2 0x60426032)) = box18788_13_gram6_run32 := by decide +kernel

private theorem box18788_13_gram6_run : box18788_13_gram5_left.bind (run row18788Orientation.signs 34 0x6042603232612130321042866184608482932163925393426132643142319840814021306120321061846084645321538143904265326032905193415341504142314031) = box18788_13_gram6_run32 :=
  run_from_eq row18788Orientation.signs 32 2 0x6042603232612130321042866184608482932163925393426132643142319840814021306120321061846084645321538143904265326032905193415341504142314031 box18788_13_gram6_run0_eq (box18788_13_gram6_run32_eq)

def box18788_13_gram6 : Tree 12 := .close 34 0x6042603232612130321042866184608482932163925393426132643142319840814021306120321061846084645321538143904265326032905193415341504142314031
private theorem box18788_13_gram6_checked : box18788_13_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_13_gram6_run (by decide +kernel)

private def box18788_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram5_right.bind (run row18788Orientation.signs 28 0x4021214021303210428682939253934240514231932150218290215098402130321064532153653290519341534150414031502121303210))).map Grid.toRows)
private def box18788_13_gram7_run0 : Option (Grid 12) := box18788_13_gram7_run0Rows.map Grid.ofRows
private theorem box18788_13_gram7_run0_eq : (box18788_13_gram5_right.bind (run row18788Orientation.signs 28 0x4021214021303210428682939253934240514231932150218290215098402130321064532153653290519341534150414031502121303210)) = box18788_13_gram7_run0 := by decide +kernel

private theorem box18788_13_gram7_run : box18788_13_gram5_right.bind (run row18788Orientation.signs 28 0x4021214021303210428682939253934240514231932150218290215098402130321064532153653290519341534150414031502121303210) = box18788_13_gram7_run0 :=
  box18788_13_gram7_run0_eq

def box18788_13_gram7 : Tree 12 := .close 28 0x4021214021303210428682939253934240514231932150218290215098402130321064532153653290519341534150414031502121303210
private theorem box18788_13_gram7_checked : box18788_13_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_13_gram7_run (by decide +kernel)

def box18788_13_gram5 : Tree 12 := .split 6 0x215321303210915421535341 3 4 (177624265878500) box18788_13_gram6 box18788_13_gram7
private theorem box18788_13_gram5_checked : box18788_13_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box18788_13_gram5_run box18788_13_gram5_left_eq box18788_13_gram5_right_eq box18788_13_gram6_checked box18788_13_gram7_checked

def box18788_13_gram3 : Tree 12 := .split 1 0x4031 4 5 (74447340409643) box18788_13_gram4 box18788_13_gram5
private theorem box18788_13_gram3_checked : box18788_13_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_13_gram3_run box18788_13_gram3_left_eq box18788_13_gram3_right_eq box18788_13_gram4_checked box18788_13_gram5_checked

def box18788_13_gram1 : Tree 12 := .split 15 0x2130321021532130321021532130321021532130321098a4215343514251 3 4 (146288545921427) box18788_13_gram2 box18788_13_gram3
private theorem box18788_13_gram1_checked : box18788_13_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_13_gram1_run box18788_13_gram1_left_eq box18788_13_gram1_right_eq box18788_13_gram2_checked box18788_13_gram3_checked

private def box18788_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram0_right.bind (run row18788Orientation.signs 32 0x21534051502154802130321040515021548021303210425321534051503150215480213032102153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321061532153405153415021548021303210215340515341502154802130321021534051502121303210215321303210215353412130321043852153213042103210))).map Grid.toRows)
private def box18788_13_gram8_run0 : Option (Grid 12) := box18788_13_gram8_run0Rows.map Grid.ofRows
private theorem box18788_13_gram8_run0_eq : (box18788_13_gram0_right.bind (run row18788Orientation.signs 32 0x21534051502154802130321040515021548021303210425321534051503150215480213032102153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321061532153405153415021548021303210215340515341502154802130321021534051502121303210215321303210215353412130321043852153213042103210)) = box18788_13_gram8_run0 := by decide +kernel

private def box18788_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram8_run0.bind (run row18788Orientation.signs 32 0x215340515021548021303210405150215480213032104253215340515031502154802130321021534051534150315021548021303210215340515341503150215480213032102153615265324051534150315021548021303210))).map Grid.toRows)
private def box18788_13_gram8_run32 : Option (Grid 12) := box18788_13_gram8_run32Rows.map Grid.ofRows
private theorem box18788_13_gram8_run32_eq : (box18788_13_gram8_run0.bind (run row18788Orientation.signs 32 0x215340515021548021303210405150215480213032104253215340515031502154802130321021534051534150315021548021303210215340515341503150215480213032102153615265324051534150315021548021303210)) = box18788_13_gram8_run32 := by decide +kernel

private def box18788_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram8_run32.bind (run row18788Orientation.signs 13 0x2153405150215480213032104051502154802130321042532153))).map Grid.toRows)
private def box18788_13_gram8_run64 : Option (Grid 12) := box18788_13_gram8_run64Rows.map Grid.ofRows
private theorem box18788_13_gram8_run64_eq : (box18788_13_gram8_run32.bind (run row18788Orientation.signs 13 0x2153405150215480213032104051502154802130321042532153)) = box18788_13_gram8_run64 := by decide +kernel

private theorem box18788_13_gram8_run : box18788_13_gram0_right.bind (run row18788Orientation.signs 77 0x21534051502154802130321040515021548021303210425321534051503150215480213032102153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321061532153405153415021548021303210215340515341502154802130321021534051502121303210215321303210215353412130321043852153213042103210) = box18788_13_gram8_run64 :=
  run_from_eq row18788Orientation.signs 32 45 0x21534051502154802130321040515021548021303210425321534051503150215480213032102153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321061532153405153415021548021303210215340515341502154802130321021534051502121303210215321303210215353412130321043852153213042103210 box18788_13_gram8_run0_eq (run_from_eq row18788Orientation.signs 32 13 0x215340515021548021303210405150215480213032104253215340515031502154802130321021534051534150315021548021303210215340515341503150215480213032102153615265324051534150315021548021303210 box18788_13_gram8_run32_eq (box18788_13_gram8_run64_eq))

private def box18788_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram8_run64 0 0 3 4 (143979573377268) false).map Grid.toRows)
private def box18788_13_gram8_left : Option (Grid 12) := box18788_13_gram8_leftRows.map Grid.ofRows
private theorem box18788_13_gram8_left_eq : splitChild? row18788Orientation.signs box18788_13_gram8_run64 0 0 3 4 (143979573377268) false = box18788_13_gram8_left := by decide +kernel

private def box18788_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram8_run64 0 0 3 4 (143979573377268) true).map Grid.toRows)
private def box18788_13_gram8_right : Option (Grid 12) := box18788_13_gram8_rightRows.map Grid.ofRows
private theorem box18788_13_gram8_right_eq : splitChild? row18788Orientation.signs box18788_13_gram8_run64 0 0 3 4 (143979573377268) true = box18788_13_gram8_right := by decide +kernel

private def box18788_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram8_left.bind (run row18788Orientation.signs 1 0x4231))).map Grid.toRows)
private def box18788_13_gram9_run0 : Option (Grid 12) := box18788_13_gram9_run0Rows.map Grid.ofRows
private theorem box18788_13_gram9_run0_eq : (box18788_13_gram8_left.bind (run row18788Orientation.signs 1 0x4231)) = box18788_13_gram9_run0 := by decide +kernel

private theorem box18788_13_gram9_run : box18788_13_gram8_left.bind (run row18788Orientation.signs 1 0x4231) = box18788_13_gram9_run0 :=
  box18788_13_gram9_run0_eq

private def box18788_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram9_run0 0 0 4 5 (147485525210622) false).map Grid.toRows)
private def box18788_13_gram9_left : Option (Grid 12) := box18788_13_gram9_leftRows.map Grid.ofRows
private theorem box18788_13_gram9_left_eq : splitChild? row18788Orientation.signs box18788_13_gram9_run0 0 0 4 5 (147485525210622) false = box18788_13_gram9_left := by decide +kernel

private def box18788_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram9_run0 0 0 4 5 (147485525210622) true).map Grid.toRows)
private def box18788_13_gram9_right : Option (Grid 12) := box18788_13_gram9_rightRows.map Grid.ofRows
private theorem box18788_13_gram9_right_eq : splitChild? row18788Orientation.signs box18788_13_gram9_run0 0 0 4 5 (147485525210622) true = box18788_13_gram9_right := by decide +kernel

private def box18788_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram9_left.bind (run row18788Orientation.signs 20 0x213032108195938590852153a052613290514051503198408540a254905140515341438591545341))).map Grid.toRows)
private def box18788_13_gram10_run0 : Option (Grid 12) := box18788_13_gram10_run0Rows.map Grid.ofRows
private theorem box18788_13_gram10_run0_eq : (box18788_13_gram9_left.bind (run row18788Orientation.signs 20 0x213032108195938590852153a052613290514051503198408540a254905140515341438591545341)) = box18788_13_gram10_run0 := by decide +kernel

private theorem box18788_13_gram10_run : box18788_13_gram9_left.bind (run row18788Orientation.signs 20 0x213032108195938590852153a052613290514051503198408540a254905140515341438591545341) = box18788_13_gram10_run0 :=
  box18788_13_gram10_run0_eq

private def box18788_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram10_run0 0 0 3 4 (119632528369104) false).map Grid.toRows)
private def box18788_13_gram10_left : Option (Grid 12) := box18788_13_gram10_leftRows.map Grid.ofRows
private theorem box18788_13_gram10_left_eq : splitChild? row18788Orientation.signs box18788_13_gram10_run0 0 0 3 4 (119632528369104) false = box18788_13_gram10_left := by decide +kernel

private def box18788_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_13_gram10_run0 0 0 3 4 (119632528369104) true).map Grid.toRows)
private def box18788_13_gram10_right : Option (Grid 12) := box18788_13_gram10_rightRows.map Grid.ofRows
private theorem box18788_13_gram10_right_eq : splitChild? row18788Orientation.signs box18788_13_gram10_run0 0 0 3 4 (119632528369104) true = box18788_13_gram10_right := by decide +kernel

private def box18788_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram10_left.bind (run row18788Orientation.signs 32 0x63212160213032106184608421636432603242318031403132402130321063a84286a37681954385918461848293645382532153a643854381436532a671a34193415341643140319840a3403210))).map Grid.toRows)
private def box18788_13_gram11_run0 : Option (Grid 12) := box18788_13_gram11_run0Rows.map Grid.ofRows
private theorem box18788_13_gram11_run0_eq : (box18788_13_gram10_left.bind (run row18788Orientation.signs 32 0x63212160213032106184608421636432603242318031403132402130321063a84286a37681954385918461848293645382532153a643854381436532a671a34193415341643140319840a3403210)) = box18788_13_gram11_run0 := by decide +kernel

private def box18788_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram11_run0.bind (run row18788Orientation.signs 7 0x6321216021303210618460842163))).map Grid.toRows)
private def box18788_13_gram11_run32 : Option (Grid 12) := box18788_13_gram11_run32Rows.map Grid.ofRows
private theorem box18788_13_gram11_run32_eq : (box18788_13_gram11_run0.bind (run row18788Orientation.signs 7 0x6321216021303210618460842163)) = box18788_13_gram11_run32 := by decide +kernel

private theorem box18788_13_gram11_run : box18788_13_gram10_left.bind (run row18788Orientation.signs 39 0x63212160213032106184608421636432603242318031403132402130321063a84286a37681954385918461848293645382532153a643854381436532a671a34193415341643140319840a3403210) = box18788_13_gram11_run32 :=
  run_from_eq row18788Orientation.signs 32 7 0x63212160213032106184608421636432603242318031403132402130321063a84286a37681954385918461848293645382532153a643854381436532a671a34193415341643140319840a3403210 box18788_13_gram11_run0_eq (box18788_13_gram11_run32_eq)

def box18788_13_gram11 : Tree 12 := .close 39 0x63212160213032106184608421636432603242318031403132402130321063a84286a37681954385918461848293645382532153a643854381436532a671a34193415341643140319840a3403210
private theorem box18788_13_gram11_checked : box18788_13_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box18788_13_gram11_run (by decide +kernel)

private def box18788_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram10_right.bind (run row18788Orientation.signs 8 0x63212130321061842153814353416431))).map Grid.toRows)
private def box18788_13_gram12_run0 : Option (Grid 12) := box18788_13_gram12_run0Rows.map Grid.ofRows
private theorem box18788_13_gram12_run0_eq : (box18788_13_gram10_right.bind (run row18788Orientation.signs 8 0x63212130321061842153814353416431)) = box18788_13_gram12_run0 := by decide +kernel

private theorem box18788_13_gram12_run : box18788_13_gram10_right.bind (run row18788Orientation.signs 8 0x63212130321061842153814353416431) = box18788_13_gram12_run0 :=
  box18788_13_gram12_run0_eq

def box18788_13_gram12 : Tree 12 := .close 8 0x63212130321061842153814353416431
private theorem box18788_13_gram12_checked : box18788_13_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box18788_13_gram12_run (by decide +kernel)

def box18788_13_gram10 : Tree 12 := .split 20 0x213032108195938590852153a052613290514051503198408540a254905140515341438591545341 3 4 (119632528369104) box18788_13_gram11 box18788_13_gram12
private theorem box18788_13_gram10_checked : box18788_13_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box18788_13_gram10_run box18788_13_gram10_left_eq box18788_13_gram10_right_eq box18788_13_gram11_checked box18788_13_gram12_checked

private def box18788_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram9_right.bind (run row18788Orientation.signs 1 0xa254))).map Grid.toRows)
private def box18788_13_gram13_run0 : Option (Grid 12) := box18788_13_gram13_run0Rows.map Grid.ofRows
private theorem box18788_13_gram13_run0_eq : (box18788_13_gram9_right.bind (run row18788Orientation.signs 1 0xa254)) = box18788_13_gram13_run0 := by decide +kernel

private theorem box18788_13_gram13_run : box18788_13_gram9_right.bind (run row18788Orientation.signs 1 0xa254) = box18788_13_gram13_run0 :=
  box18788_13_gram13_run0_eq

def box18788_13_gram13 : Tree 12 := .close 1 0xa254
private theorem box18788_13_gram13_checked : box18788_13_gram13.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box18788_13_gram13_run (by decide +kernel)

def box18788_13_gram9 : Tree 12 := .split 1 0x4231 4 5 (147485525210622) box18788_13_gram10 box18788_13_gram13
private theorem box18788_13_gram9_checked : box18788_13_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box18788_13_gram9_run box18788_13_gram9_left_eq box18788_13_gram9_right_eq box18788_13_gram10_checked box18788_13_gram13_checked

private def box18788_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_13_gram8_right.bind (run row18788Orientation.signs 15 0x432121303210425321534352534254323251534142315480213043103210))).map Grid.toRows)
private def box18788_13_gram14_run0 : Option (Grid 12) := box18788_13_gram14_run0Rows.map Grid.ofRows
private theorem box18788_13_gram14_run0_eq : (box18788_13_gram8_right.bind (run row18788Orientation.signs 15 0x432121303210425321534352534254323251534142315480213043103210)) = box18788_13_gram14_run0 := by decide +kernel

private theorem box18788_13_gram14_run : box18788_13_gram8_right.bind (run row18788Orientation.signs 15 0x432121303210425321534352534254323251534142315480213043103210) = box18788_13_gram14_run0 :=
  box18788_13_gram14_run0_eq

def box18788_13_gram14 : Tree 12 := .close 15 0x432121303210425321534352534254323251534142315480213043103210
private theorem box18788_13_gram14_checked : box18788_13_gram14.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_13_gram14_run (by decide +kernel)

def box18788_13_gram8 : Tree 12 := .split 77 0x21534051502154802130321040515021548021303210425321534051503150215480213032102153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321061532153405153415021548021303210215340515341502154802130321021534051502121303210215321303210215353412130321043852153213042103210 3 4 (143979573377268) box18788_13_gram9 box18788_13_gram14
private theorem box18788_13_gram8_checked : box18788_13_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_13_gram8_run box18788_13_gram8_left_eq box18788_13_gram8_right_eq box18788_13_gram9_checked box18788_13_gram14_checked

def box18788_13_gram0 : Tree 12 := .split 8 0x213032102153659254a1326021303210 4 5 (117210918677219) box18788_13_gram1 box18788_13_gram8
private theorem box18788_13_gram0_checked : box18788_13_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_13_start = true :=
  Tree.checkToFrom_split_eq box18788_13_gram0_run box18788_13_gram0_left_eq box18788_13_gram0_right_eq box18788_13_gram1_checked box18788_13_gram8_checked

def box18788_13 : CoherenceTree 12 := .box box18788_13_gram0

theorem box18788_13_checked : box18788_13.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18788_13_gram0)
    box18788_13_start_eq box18788_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
