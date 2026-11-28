module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18788_12_start : Option (Grid 12) := box18788_12_startRows.map Grid.ofRows
private theorem box18788_12_start_eq : (some (angleStart row18788Pattern row18788Cuts (208221114021707, 208590549928640))) = box18788_12_start := by decide +kernel

private def box18788_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_start.bind (run row18788Orientation.signs 9 0x2153213032102153659254a1326021303210))).map Grid.toRows)
private def box18788_12_gram0_run0 : Option (Grid 12) := box18788_12_gram0_run0Rows.map Grid.ofRows
private theorem box18788_12_gram0_run0_eq : (box18788_12_start.bind (run row18788Orientation.signs 9 0x2153213032102153659254a1326021303210)) = box18788_12_gram0_run0 := by decide +kernel

private theorem box18788_12_gram0_run : box18788_12_start.bind (run row18788Orientation.signs 9 0x2153213032102153659254a1326021303210) = box18788_12_gram0_run0 :=
  box18788_12_gram0_run0_eq

private def box18788_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram0_run0 0 0 4 5 (117166467163331) false).map Grid.toRows)
private def box18788_12_gram0_left : Option (Grid 12) := box18788_12_gram0_leftRows.map Grid.ofRows
private theorem box18788_12_gram0_left_eq : splitChild? row18788Orientation.signs box18788_12_gram0_run0 0 0 4 5 (117166467163331) false = box18788_12_gram0_left := by decide +kernel

private def box18788_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram0_run0 0 0 4 5 (117166467163331) true).map Grid.toRows)
private def box18788_12_gram0_right : Option (Grid 12) := box18788_12_gram0_rightRows.map Grid.ofRows
private theorem box18788_12_gram0_right_eq : splitChild? row18788Orientation.signs box18788_12_gram0_run0 0 0 4 5 (117166467163331) true = box18788_12_gram0_right := by decide +kernel

private def box18788_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram0_left.bind (run row18788Orientation.signs 12 0x321021303210215321303210215398a44351425121303210))).map Grid.toRows)
private def box18788_12_gram1_run0 : Option (Grid 12) := box18788_12_gram1_run0Rows.map Grid.ofRows
private theorem box18788_12_gram1_run0_eq : (box18788_12_gram0_left.bind (run row18788Orientation.signs 12 0x321021303210215321303210215398a44351425121303210)) = box18788_12_gram1_run0 := by decide +kernel

private theorem box18788_12_gram1_run : box18788_12_gram0_left.bind (run row18788Orientation.signs 12 0x321021303210215321303210215398a44351425121303210) = box18788_12_gram1_run0 :=
  box18788_12_gram1_run0_eq

private def box18788_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram1_run0 0 0 3 4 (145442349176023) false).map Grid.toRows)
private def box18788_12_gram1_left : Option (Grid 12) := box18788_12_gram1_leftRows.map Grid.ofRows
private theorem box18788_12_gram1_left_eq : splitChild? row18788Orientation.signs box18788_12_gram1_run0 0 0 3 4 (145442349176023) false = box18788_12_gram1_left := by decide +kernel

private def box18788_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram1_run0 0 0 3 4 (145442349176023) true).map Grid.toRows)
private def box18788_12_gram1_right : Option (Grid 12) := box18788_12_gram1_rightRows.map Grid.ofRows
private theorem box18788_12_gram1_right_eq : splitChild? row18788Orientation.signs box18788_12_gram1_run0 0 0 3 4 (145442349176023) true = box18788_12_gram1_right := by decide +kernel

private def box18788_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram1_left.bind (run row18788Orientation.signs 32 0x634163212130321043656184536463545463216364538143653261323261632121303210436561846354546321636453653261322130321061842163645365322130321061842163645365326132213032106184216364536532213061203210618460846453215365326032213032108194915421538143534154314031))).map Grid.toRows)
private def box18788_12_gram2_run0 : Option (Grid 12) := box18788_12_gram2_run0Rows.map Grid.ofRows
private theorem box18788_12_gram2_run0_eq : (box18788_12_gram1_left.bind (run row18788Orientation.signs 32 0x634163212130321043656184536463545463216364538143653261323261632121303210436561846354546321636453653261322130321061842163645365322130321061842163645365326132213032106184216364536532213061203210618460846453215365326032213032108194915421538143534154314031)) = box18788_12_gram2_run0 := by decide +kernel

private def box18788_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram2_run0.bind (run row18788Orientation.signs 31 0x6341632121303210436561845364635454632163645381436532613232616321213032104365618463545463216364536532613221303210618421636453))).map Grid.toRows)
private def box18788_12_gram2_run32 : Option (Grid 12) := box18788_12_gram2_run32Rows.map Grid.ofRows
private theorem box18788_12_gram2_run32_eq : (box18788_12_gram2_run0.bind (run row18788Orientation.signs 31 0x6341632121303210436561845364635454632163645381436532613232616321213032104365618463545463216364536532613221303210618421636453)) = box18788_12_gram2_run32 := by decide +kernel

private theorem box18788_12_gram2_run : box18788_12_gram1_left.bind (run row18788Orientation.signs 63 0x634163212130321043656184536463545463216364538143653261323261632121303210436561846354546321636453653261322130321061842163645365322130321061842163645365326132213032106184216364536532213061203210618460846453215365326032213032108194915421538143534154314031) = box18788_12_gram2_run32 :=
  run_from_eq row18788Orientation.signs 32 31 0x634163212130321043656184536463545463216364538143653261323261632121303210436561846354546321636453653261322130321061842163645365322130321061842163645365326132213032106184216364536532213061203210618460846453215365326032213032108194915421538143534154314031 box18788_12_gram2_run0_eq (box18788_12_gram2_run32_eq)

def box18788_12_gram2 : Tree 12 := .close 63 0x634163212130321043656184536463545463216364538143653261323261632121303210436561846354546321636453653261322130321061842163645365322130321061842163645365326132213032106184216364536532213061203210618460846453215365326032213032108194915421538143534154314031
private theorem box18788_12_gram2_checked : box18788_12_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_12_gram2_run (by decide +kernel)

private def box18788_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram1_right.bind (run row18788Orientation.signs 1 0x8140))).map Grid.toRows)
private def box18788_12_gram3_run0 : Option (Grid 12) := box18788_12_gram3_run0Rows.map Grid.ofRows
private theorem box18788_12_gram3_run0_eq : (box18788_12_gram1_right.bind (run row18788Orientation.signs 1 0x8140)) = box18788_12_gram3_run0 := by decide +kernel

private theorem box18788_12_gram3_run : box18788_12_gram1_right.bind (run row18788Orientation.signs 1 0x8140) = box18788_12_gram3_run0 :=
  box18788_12_gram3_run0_eq

private def box18788_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram3_run0 0 0 4 5 (73909542334549) false).map Grid.toRows)
private def box18788_12_gram3_left : Option (Grid 12) := box18788_12_gram3_leftRows.map Grid.ofRows
private theorem box18788_12_gram3_left_eq : splitChild? row18788Orientation.signs box18788_12_gram3_run0 0 0 4 5 (73909542334549) false = box18788_12_gram3_left := by decide +kernel

private def box18788_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram3_run0 0 0 4 5 (73909542334549) true).map Grid.toRows)
private def box18788_12_gram3_right : Option (Grid 12) := box18788_12_gram3_rightRows.map Grid.ofRows
private theorem box18788_12_gram3_right_eq : splitChild? row18788Orientation.signs box18788_12_gram3_run0 0 0 4 5 (73909542334549) true = box18788_12_gram3_right := by decide +kernel

private def box18788_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram3_left.bind (run row18788Orientation.signs 32 0x4321213032104286219491548293925342319321329064809840213042866084829380936453925365326032549190519341329098409154925354919051934191545041))).map Grid.toRows)
private def box18788_12_gram4_run0 : Option (Grid 12) := box18788_12_gram4_run0Rows.map Grid.ofRows
private theorem box18788_12_gram4_run0_eq : (box18788_12_gram3_left.bind (run row18788Orientation.signs 32 0x4321213032104286219491548293925342319321329064809840213042866084829380936453925365326032549190519341329098409154925354919051934191545041)) = box18788_12_gram4_run0 := by decide +kernel

private def box18788_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram4_run0.bind (run row18788Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box18788_12_gram4_run32 : Option (Grid 12) := box18788_12_gram4_run32Rows.map Grid.ofRows
private theorem box18788_12_gram4_run32_eq : (box18788_12_gram4_run0.bind (run row18788Orientation.signs 2 0x43212130)) = box18788_12_gram4_run32 := by decide +kernel

private theorem box18788_12_gram4_run : box18788_12_gram3_left.bind (run row18788Orientation.signs 34 0x4321213032104286219491548293925342319321329064809840213042866084829380936453925365326032549190519341329098409154925354919051934191545041) = box18788_12_gram4_run32 :=
  run_from_eq row18788Orientation.signs 32 2 0x4321213032104286219491548293925342319321329064809840213042866084829380936453925365326032549190519341329098409154925354919051934191545041 box18788_12_gram4_run0_eq (box18788_12_gram4_run32_eq)

def box18788_12_gram4 : Tree 12 := .close 34 0x4321213032104286219491548293925342319321329064809840213042866084829380936453925365326032549190519341329098409154925354919051934191545041
private theorem box18788_12_gram4_checked : box18788_12_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_12_gram4_run (by decide +kernel)

private def box18788_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram3_right.bind (run row18788Orientation.signs 5 0x21533210915421535341))).map Grid.toRows)
private def box18788_12_gram5_run0 : Option (Grid 12) := box18788_12_gram5_run0Rows.map Grid.ofRows
private theorem box18788_12_gram5_run0_eq : (box18788_12_gram3_right.bind (run row18788Orientation.signs 5 0x21533210915421535341)) = box18788_12_gram5_run0 := by decide +kernel

private theorem box18788_12_gram5_run : box18788_12_gram3_right.bind (run row18788Orientation.signs 5 0x21533210915421535341) = box18788_12_gram5_run0 :=
  box18788_12_gram5_run0_eq

private def box18788_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram5_run0 0 0 3 4 (177016449552331) false).map Grid.toRows)
private def box18788_12_gram5_left : Option (Grid 12) := box18788_12_gram5_leftRows.map Grid.ofRows
private theorem box18788_12_gram5_left_eq : splitChild? row18788Orientation.signs box18788_12_gram5_run0 0 0 3 4 (177016449552331) false = box18788_12_gram5_left := by decide +kernel

private def box18788_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram5_run0 0 0 3 4 (177016449552331) true).map Grid.toRows)
private def box18788_12_gram5_right : Option (Grid 12) := box18788_12_gram5_rightRows.map Grid.ofRows
private theorem box18788_12_gram5_right_eq : splitChild? row18788Orientation.signs box18788_12_gram5_run0 0 0 3 4 (177016449552331) true = box18788_12_gram5_right := by decide +kernel

private def box18788_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram5_left.bind (run row18788Orientation.signs 32 0x6432326163214321213032104286618482932163925393426132643142319840814021306120321061846084645342532153814390426532603290519341534150414231403121303210))).map Grid.toRows)
private def box18788_12_gram6_run0 : Option (Grid 12) := box18788_12_gram6_run0Rows.map Grid.ofRows
private theorem box18788_12_gram6_run0_eq : (box18788_12_gram5_left.bind (run row18788Orientation.signs 32 0x6432326163214321213032104286618482932163925393426132643142319840814021306120321061846084645342532153814390426532603290519341534150414231403121303210)) = box18788_12_gram6_run0 := by decide +kernel

private def box18788_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram6_run0.bind (run row18788Orientation.signs 5 0x64323261632143212130))).map Grid.toRows)
private def box18788_12_gram6_run32 : Option (Grid 12) := box18788_12_gram6_run32Rows.map Grid.ofRows
private theorem box18788_12_gram6_run32_eq : (box18788_12_gram6_run0.bind (run row18788Orientation.signs 5 0x64323261632143212130)) = box18788_12_gram6_run32 := by decide +kernel

private theorem box18788_12_gram6_run : box18788_12_gram5_left.bind (run row18788Orientation.signs 37 0x6432326163214321213032104286618482932163925393426132643142319840814021306120321061846084645342532153814390426532603290519341534150414231403121303210) = box18788_12_gram6_run32 :=
  run_from_eq row18788Orientation.signs 32 5 0x6432326163214321213032104286618482932163925393426132643142319840814021306120321061846084645342532153814390426532603290519341534150414231403121303210 box18788_12_gram6_run0_eq (box18788_12_gram6_run32_eq)

def box18788_12_gram6 : Tree 12 := .close 37 0x6432326163214321213032104286618482932163925393426132643142319840814021306120321061846084645342532153814390426532603290519341534150414231403121303210
private theorem box18788_12_gram6_checked : box18788_12_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_12_gram6_run (by decide +kernel)

private def box18788_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram5_right.bind (run row18788Orientation.signs 32 0x214021303210428682939253934240516431423193215021829021509840213061203210618460846453215381436532603290519341534150414031502121303210))).map Grid.toRows)
private def box18788_12_gram7_run0 : Option (Grid 12) := box18788_12_gram7_run0Rows.map Grid.ofRows
private theorem box18788_12_gram7_run0_eq : (box18788_12_gram5_right.bind (run row18788Orientation.signs 32 0x214021303210428682939253934240516431423193215021829021509840213061203210618460846453215381436532603290519341534150414031502121303210)) = box18788_12_gram7_run0 := by decide +kernel

private def box18788_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram7_run0.bind (run row18788Orientation.signs 1 0x2140))).map Grid.toRows)
private def box18788_12_gram7_run32 : Option (Grid 12) := box18788_12_gram7_run32Rows.map Grid.ofRows
private theorem box18788_12_gram7_run32_eq : (box18788_12_gram7_run0.bind (run row18788Orientation.signs 1 0x2140)) = box18788_12_gram7_run32 := by decide +kernel

private theorem box18788_12_gram7_run : box18788_12_gram5_right.bind (run row18788Orientation.signs 33 0x214021303210428682939253934240516431423193215021829021509840213061203210618460846453215381436532603290519341534150414031502121303210) = box18788_12_gram7_run32 :=
  run_from_eq row18788Orientation.signs 32 1 0x214021303210428682939253934240516431423193215021829021509840213061203210618460846453215381436532603290519341534150414031502121303210 box18788_12_gram7_run0_eq (box18788_12_gram7_run32_eq)

def box18788_12_gram7 : Tree 12 := .close 33 0x214021303210428682939253934240516431423193215021829021509840213061203210618460846453215381436532603290519341534150414031502121303210
private theorem box18788_12_gram7_checked : box18788_12_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_12_gram7_run (by decide +kernel)

def box18788_12_gram5 : Tree 12 := .split 5 0x21533210915421535341 3 4 (177016449552331) box18788_12_gram6 box18788_12_gram7
private theorem box18788_12_gram5_checked : box18788_12_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box18788_12_gram5_run box18788_12_gram5_left_eq box18788_12_gram5_right_eq box18788_12_gram6_checked box18788_12_gram7_checked

def box18788_12_gram3 : Tree 12 := .split 1 0x8140 4 5 (73909542334549) box18788_12_gram4 box18788_12_gram5
private theorem box18788_12_gram3_checked : box18788_12_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_12_gram3_run box18788_12_gram3_left_eq box18788_12_gram3_right_eq box18788_12_gram4_checked box18788_12_gram5_checked

def box18788_12_gram1 : Tree 12 := .split 12 0x321021303210215321303210215398a44351425121303210 3 4 (145442349176023) box18788_12_gram2 box18788_12_gram3
private theorem box18788_12_gram1_checked : box18788_12_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_12_gram1_run box18788_12_gram1_left_eq box18788_12_gram1_right_eq box18788_12_gram2_checked box18788_12_gram3_checked

private def box18788_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram0_right.bind (run row18788Orientation.signs 20 0x21303210215321303210425321532130321021532130321021532130321043852153213042103210))).map Grid.toRows)
private def box18788_12_gram8_run0 : Option (Grid 12) := box18788_12_gram8_run0Rows.map Grid.ofRows
private theorem box18788_12_gram8_run0_eq : (box18788_12_gram0_right.bind (run row18788Orientation.signs 20 0x21303210215321303210425321532130321021532130321021532130321043852153213042103210)) = box18788_12_gram8_run0 := by decide +kernel

private theorem box18788_12_gram8_run : box18788_12_gram0_right.bind (run row18788Orientation.signs 20 0x21303210215321303210425321532130321021532130321021532130321043852153213042103210) = box18788_12_gram8_run0 :=
  box18788_12_gram8_run0_eq

private def box18788_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram8_run0 0 0 3 4 (150155184722261) false).map Grid.toRows)
private def box18788_12_gram8_left : Option (Grid 12) := box18788_12_gram8_leftRows.map Grid.ofRows
private theorem box18788_12_gram8_left_eq : splitChild? row18788Orientation.signs box18788_12_gram8_run0 0 0 3 4 (150155184722261) false = box18788_12_gram8_left := by decide +kernel

private def box18788_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram8_run0 0 0 3 4 (150155184722261) true).map Grid.toRows)
private def box18788_12_gram8_right : Option (Grid 12) := box18788_12_gram8_rightRows.map Grid.ofRows
private theorem box18788_12_gram8_right_eq : splitChild? row18788Orientation.signs box18788_12_gram8_run0 0 0 3 4 (150155184722261) true = box18788_12_gram8_right := by decide +kernel

private def box18788_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram8_left.bind (run row18788Orientation.signs 13 0x2153615250315341213032105483645361532153814365325341))).map Grid.toRows)
private def box18788_12_gram9_run0 : Option (Grid 12) := box18788_12_gram9_run0Rows.map Grid.ofRows
private theorem box18788_12_gram9_run0_eq : (box18788_12_gram8_left.bind (run row18788Orientation.signs 13 0x2153615250315341213032105483645361532153814365325341)) = box18788_12_gram9_run0 := by decide +kernel

private theorem box18788_12_gram9_run : box18788_12_gram8_left.bind (run row18788Orientation.signs 13 0x2153615250315341213032105483645361532153814365325341) = box18788_12_gram9_run0 :=
  box18788_12_gram9_run0_eq

private def box18788_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram9_run0 0 0 4 5 (150837833966667) false).map Grid.toRows)
private def box18788_12_gram9_left : Option (Grid 12) := box18788_12_gram9_leftRows.map Grid.ofRows
private theorem box18788_12_gram9_left_eq : splitChild? row18788Orientation.signs box18788_12_gram9_run0 0 0 4 5 (150837833966667) false = box18788_12_gram9_left := by decide +kernel

private def box18788_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram9_run0 0 0 4 5 (150837833966667) true).map Grid.toRows)
private def box18788_12_gram9_right : Option (Grid 12) := box18788_12_gram9_rightRows.map Grid.ofRows
private theorem box18788_12_gram9_right_eq : splitChild? row18788Orientation.signs box18788_12_gram9_run0 0 0 4 5 (150837833966667) true = box18788_12_gram9_right := by decide +kernel

private def box18788_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram9_left.bind (run row18788Orientation.signs 19 0x6184643161324231984021303210908590515021854021303210915421534051502121303210))).map Grid.toRows)
private def box18788_12_gram10_run0 : Option (Grid 12) := box18788_12_gram10_run0Rows.map Grid.ofRows
private theorem box18788_12_gram10_run0_eq : (box18788_12_gram9_left.bind (run row18788Orientation.signs 19 0x6184643161324231984021303210908590515021854021303210915421534051502121303210)) = box18788_12_gram10_run0 := by decide +kernel

private theorem box18788_12_gram10_run : box18788_12_gram9_left.bind (run row18788Orientation.signs 19 0x6184643161324231984021303210908590515021854021303210915421534051502121303210) = box18788_12_gram10_run0 :=
  box18788_12_gram10_run0_eq

private def box18788_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram10_run0 0 0 3 4 (120937502119072) false).map Grid.toRows)
private def box18788_12_gram10_left : Option (Grid 12) := box18788_12_gram10_leftRows.map Grid.ofRows
private theorem box18788_12_gram10_left_eq : splitChild? row18788Orientation.signs box18788_12_gram10_run0 0 0 3 4 (120937502119072) false = box18788_12_gram10_left := by decide +kernel

private def box18788_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_12_gram10_run0 0 0 3 4 (120937502119072) true).map Grid.toRows)
private def box18788_12_gram10_right : Option (Grid 12) := box18788_12_gram10_rightRows.map Grid.ofRows
private theorem box18788_12_gram10_right_eq : splitChild? row18788Orientation.signs box18788_12_gram10_run0 0 0 3 4 (120937502119072) true = box18788_12_gram10_right := by decide +kernel

private def box18788_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram10_left.bind (run row18788Orientation.signs 32 0x6143436264326132326142316321213032104286618482932163825364326132854193414231324021303210428681959385638591846184829382532153814365326432854193415341423140319840324021303210819593854385918590859184905442636453215385438143653253414031))).map Grid.toRows)
private def box18788_12_gram11_run0 : Option (Grid 12) := box18788_12_gram11_run0Rows.map Grid.ofRows
private theorem box18788_12_gram11_run0_eq : (box18788_12_gram10_left.bind (run row18788Orientation.signs 32 0x6143436264326132326142316321213032104286618482932163825364326132854193414231324021303210428681959385638591846184829382532153814365326432854193415341423140319840324021303210819593854385918590859184905442636453215385438143653253414031)) = box18788_12_gram11_run0 := by decide +kernel

private def box18788_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram11_run0.bind (run row18788Orientation.signs 26 0x61434362643261323261423163212130321042866184829321638253643261328541934142313240213032104286819593856385))).map Grid.toRows)
private def box18788_12_gram11_run32 : Option (Grid 12) := box18788_12_gram11_run32Rows.map Grid.ofRows
private theorem box18788_12_gram11_run32_eq : (box18788_12_gram11_run0.bind (run row18788Orientation.signs 26 0x61434362643261323261423163212130321042866184829321638253643261328541934142313240213032104286819593856385)) = box18788_12_gram11_run32 := by decide +kernel

private theorem box18788_12_gram11_run : box18788_12_gram10_left.bind (run row18788Orientation.signs 58 0x6143436264326132326142316321213032104286618482932163825364326132854193414231324021303210428681959385638591846184829382532153814365326432854193415341423140319840324021303210819593854385918590859184905442636453215385438143653253414031) = box18788_12_gram11_run32 :=
  run_from_eq row18788Orientation.signs 32 26 0x6143436264326132326142316321213032104286618482932163825364326132854193414231324021303210428681959385638591846184829382532153814365326432854193415341423140319840324021303210819593854385918590859184905442636453215385438143653253414031 box18788_12_gram11_run0_eq (box18788_12_gram11_run32_eq)

def box18788_12_gram11 : Tree 12 := .close 58 0x6143436264326132326142316321213032104286618482932163825364326132854193414231324021303210428681959385638591846184829382532153814365326432854193415341423140319840324021303210819593854385918590859184905442636453215385438143653253414031
private theorem box18788_12_gram11_checked : box18788_12_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box18788_12_gram11_run (by decide +kernel)

private def box18788_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram10_right.bind (run row18788Orientation.signs 8 0x63212130321061842153814353416431))).map Grid.toRows)
private def box18788_12_gram12_run0 : Option (Grid 12) := box18788_12_gram12_run0Rows.map Grid.ofRows
private theorem box18788_12_gram12_run0_eq : (box18788_12_gram10_right.bind (run row18788Orientation.signs 8 0x63212130321061842153814353416431)) = box18788_12_gram12_run0 := by decide +kernel

private theorem box18788_12_gram12_run : box18788_12_gram10_right.bind (run row18788Orientation.signs 8 0x63212130321061842153814353416431) = box18788_12_gram12_run0 :=
  box18788_12_gram12_run0_eq

def box18788_12_gram12 : Tree 12 := .close 8 0x63212130321061842153814353416431
private theorem box18788_12_gram12_checked : box18788_12_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box18788_12_gram12_run (by decide +kernel)

def box18788_12_gram10 : Tree 12 := .split 19 0x6184643161324231984021303210908590515021854021303210915421534051502121303210 3 4 (120937502119072) box18788_12_gram11 box18788_12_gram12
private theorem box18788_12_gram10_checked : box18788_12_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box18788_12_gram10_run box18788_12_gram10_left_eq box18788_12_gram10_right_eq box18788_12_gram11_checked box18788_12_gram12_checked

private def box18788_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram9_right.bind (run row18788Orientation.signs 4 0xa254423121303210))).map Grid.toRows)
private def box18788_12_gram13_run0 : Option (Grid 12) := box18788_12_gram13_run0Rows.map Grid.ofRows
private theorem box18788_12_gram13_run0_eq : (box18788_12_gram9_right.bind (run row18788Orientation.signs 4 0xa254423121303210)) = box18788_12_gram13_run0 := by decide +kernel

private theorem box18788_12_gram13_run : box18788_12_gram9_right.bind (run row18788Orientation.signs 4 0xa254423121303210) = box18788_12_gram13_run0 :=
  box18788_12_gram13_run0_eq

def box18788_12_gram13 : Tree 12 := .close 4 0xa254423121303210
private theorem box18788_12_gram13_checked : box18788_12_gram13.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box18788_12_gram13_run (by decide +kernel)

def box18788_12_gram9 : Tree 12 := .split 13 0x2153615250315341213032105483645361532153814365325341 4 5 (150837833966667) box18788_12_gram10 box18788_12_gram13
private theorem box18788_12_gram9_checked : box18788_12_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box18788_12_gram9_run box18788_12_gram9_left_eq box18788_12_gram9_right_eq box18788_12_gram10_checked box18788_12_gram13_checked

private def box18788_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram8_right.bind (run row18788Orientation.signs 32 0x4021426021402130321060846453425321538043435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031))).map Grid.toRows)
private def box18788_12_gram14_run0 : Option (Grid 12) := box18788_12_gram14_run0Rows.map Grid.ofRows
private theorem box18788_12_gram14_run0_eq : (box18788_12_gram8_right.bind (run row18788Orientation.signs 32 0x4021426021402130321060846453425321538043435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031)) = box18788_12_gram14_run0 := by decide +kernel

private def box18788_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_12_gram14_run0.bind (run row18788Orientation.signs 8 0x40214260214021303210608464534253))).map Grid.toRows)
private def box18788_12_gram14_run32 : Option (Grid 12) := box18788_12_gram14_run32Rows.map Grid.ofRows
private theorem box18788_12_gram14_run32_eq : (box18788_12_gram14_run0.bind (run row18788Orientation.signs 8 0x40214260214021303210608464534253)) = box18788_12_gram14_run32 := by decide +kernel

private theorem box18788_12_gram14_run : box18788_12_gram8_right.bind (run row18788Orientation.signs 40 0x4021426021402130321060846453425321538043435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031) = box18788_12_gram14_run32 :=
  run_from_eq row18788Orientation.signs 32 8 0x4021426021402130321060846453425321538043435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031 box18788_12_gram14_run0_eq (box18788_12_gram14_run32_eq)

def box18788_12_gram14 : Tree 12 := .close 40 0x4021426021402130321060846453425321538043435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031
private theorem box18788_12_gram14_checked : box18788_12_gram14.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_12_gram14_run (by decide +kernel)

def box18788_12_gram8 : Tree 12 := .split 20 0x21303210215321303210425321532130321021532130321021532130321043852153213042103210 3 4 (150155184722261) box18788_12_gram9 box18788_12_gram14
private theorem box18788_12_gram8_checked : box18788_12_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_12_gram8_run box18788_12_gram8_left_eq box18788_12_gram8_right_eq box18788_12_gram9_checked box18788_12_gram14_checked

def box18788_12_gram0 : Tree 12 := .split 9 0x2153213032102153659254a1326021303210 4 5 (117166467163331) box18788_12_gram1 box18788_12_gram8
private theorem box18788_12_gram0_checked : box18788_12_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_12_start = true :=
  Tree.checkToFrom_split_eq box18788_12_gram0_run box18788_12_gram0_left_eq box18788_12_gram0_right_eq box18788_12_gram1_checked box18788_12_gram8_checked

def box18788_12 : CoherenceTree 12 := .box box18788_12_gram0

theorem box18788_12_checked : box18788_12.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18788_12_gram0)
    box18788_12_start_eq box18788_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
