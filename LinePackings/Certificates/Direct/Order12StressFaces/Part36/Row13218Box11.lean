module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box13218_11_start : Option (Grid 12) := box13218_11_startRows.map Grid.ofRows
private theorem box13218_11_start_eq : (some (angleStart row13218Pattern row13218Cuts (207851678114774, 208221114021707))) = box13218_11_start := by decide +kernel

private def box13218_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_start.bind (run row13218Orientation.signs 7 0x21308496b29564a36592a0623260))).map Grid.toRows)
private def box13218_11_gram0_run0 : Option (Grid 12) := box13218_11_gram0_run0Rows.map Grid.ofRows
private theorem box13218_11_gram0_run0_eq : (box13218_11_start.bind (run row13218Orientation.signs 7 0x21308496b29564a36592a0623260)) = box13218_11_gram0_run0 := by decide +kernel

private theorem box13218_11_gram0_run : box13218_11_start.bind (run row13218Orientation.signs 7 0x21308496b29564a36592a0623260) = box13218_11_gram0_run0 :=
  box13218_11_gram0_run0_eq

private def box13218_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram0_run0 0 0 1 8 (118922601472234) false).map Grid.toRows)
private def box13218_11_gram0_left : Option (Grid 12) := box13218_11_gram0_leftRows.map Grid.ofRows
private theorem box13218_11_gram0_left_eq : splitChild? row13218Orientation.signs box13218_11_gram0_run0 0 0 1 8 (118922601472234) false = box13218_11_gram0_left := by decide +kernel

private def box13218_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram0_run0 0 0 1 8 (118922601472234) true).map Grid.toRows)
private def box13218_11_gram0_right : Option (Grid 12) := box13218_11_gram0_rightRows.map Grid.ofRows
private theorem box13218_11_gram0_right_eq : splitChild? row13218Orientation.signs box13218_11_gram0_run0 0 0 1 8 (118922601472234) true = box13218_11_gram0_right := by decide +kernel

private theorem box13218_11_gram1_run : box13218_11_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_11_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_11_gram0_left

private def box13218_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram0_left 0 0 1 9 (129757608746988) false).map Grid.toRows)
private def box13218_11_gram1_left : Option (Grid 12) := box13218_11_gram1_leftRows.map Grid.ofRows
private theorem box13218_11_gram1_left_eq : splitChild? row13218Orientation.signs box13218_11_gram0_left 0 0 1 9 (129757608746988) false = box13218_11_gram1_left := by decide +kernel

private def box13218_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram0_left 0 0 1 9 (129757608746988) true).map Grid.toRows)
private def box13218_11_gram1_right : Option (Grid 12) := box13218_11_gram1_rightRows.map Grid.ofRows
private theorem box13218_11_gram1_right_eq : splitChild? row13218Orientation.signs box13218_11_gram0_left 0 0 1 9 (129757608746988) true = box13218_11_gram1_right := by decide +kernel

private def box13218_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram1_left.bind (run row13218Orientation.signs 4 0xb9212130321021b9))).map Grid.toRows)
private def box13218_11_gram2_run0 : Option (Grid 12) := box13218_11_gram2_run0Rows.map Grid.ofRows
private theorem box13218_11_gram2_run0_eq : (box13218_11_gram1_left.bind (run row13218Orientation.signs 4 0xb9212130321021b9)) = box13218_11_gram2_run0 := by decide +kernel

private theorem box13218_11_gram2_run : box13218_11_gram1_left.bind (run row13218Orientation.signs 4 0xb9212130321021b9) = box13218_11_gram2_run0 :=
  box13218_11_gram2_run0_eq

def box13218_11_gram2 : Tree 12 := .close 4 0xb9212130321021b9
private theorem box13218_11_gram2_checked : box13218_11_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_11_gram2_run (by decide +kernel)

private theorem box13218_11_gram3_run : box13218_11_gram1_right.bind (run row13218Orientation.signs 0 0x0) = box13218_11_gram1_right :=
  run_from_zero row13218Orientation.signs 0 box13218_11_gram1_right

private def box13218_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram1_right 0 0 1 8 (74273345197498) false).map Grid.toRows)
private def box13218_11_gram3_left : Option (Grid 12) := box13218_11_gram3_leftRows.map Grid.ofRows
private theorem box13218_11_gram3_left_eq : splitChild? row13218Orientation.signs box13218_11_gram1_right 0 0 1 8 (74273345197498) false = box13218_11_gram3_left := by decide +kernel

private def box13218_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram1_right 0 0 1 8 (74273345197498) true).map Grid.toRows)
private def box13218_11_gram3_right : Option (Grid 12) := box13218_11_gram3_rightRows.map Grid.ofRows
private theorem box13218_11_gram3_right_eq : splitChild? row13218Orientation.signs box13218_11_gram1_right 0 0 1 8 (74273345197498) true = box13218_11_gram3_right := by decide +kernel

private def box13218_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram3_left.bind (run row13218Orientation.signs 22 0x9184843132604310609890414031431091848431403143104031431040316183a38193814381908170818731))).map Grid.toRows)
private def box13218_11_gram4_run0 : Option (Grid 12) := box13218_11_gram4_run0Rows.map Grid.ofRows
private theorem box13218_11_gram4_run0_eq : (box13218_11_gram3_left.bind (run row13218Orientation.signs 22 0x9184843132604310609890414031431091848431403143104031431040316183a38193814381908170818731)) = box13218_11_gram4_run0 := by decide +kernel

private theorem box13218_11_gram4_run : box13218_11_gram3_left.bind (run row13218Orientation.signs 22 0x9184843132604310609890414031431091848431403143104031431040316183a38193814381908170818731) = box13218_11_gram4_run0 :=
  box13218_11_gram4_run0_eq

private def box13218_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram4_run0 0 0 1 9 (166502228602732) false).map Grid.toRows)
private def box13218_11_gram4_left : Option (Grid 12) := box13218_11_gram4_leftRows.map Grid.ofRows
private theorem box13218_11_gram4_left_eq : splitChild? row13218Orientation.signs box13218_11_gram4_run0 0 0 1 9 (166502228602732) false = box13218_11_gram4_left := by decide +kernel

private def box13218_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram4_run0 0 0 1 9 (166502228602732) true).map Grid.toRows)
private def box13218_11_gram4_right : Option (Grid 12) := box13218_11_gram4_rightRows.map Grid.ofRows
private theorem box13218_11_gram4_right_eq : splitChild? row13218Orientation.signs box13218_11_gram4_run0 0 0 1 9 (166502228602732) true = box13218_11_gram4_right := by decide +kernel

private def box13218_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram4_left.bind (run row13218Orientation.signs 27 0x921021a6a194a26390b2b052a291a981a381a861b041a2319031932121306120321021b961986098a194b19250926032a98190412130))).map Grid.toRows)
private def box13218_11_gram5_run0 : Option (Grid 12) := box13218_11_gram5_run0Rows.map Grid.ofRows
private theorem box13218_11_gram5_run0_eq : (box13218_11_gram4_left.bind (run row13218Orientation.signs 27 0x921021a6a194a26390b2b052a291a981a381a861b041a2319031932121306120321021b961986098a194b19250926032a98190412130)) = box13218_11_gram5_run0 := by decide +kernel

private theorem box13218_11_gram5_run : box13218_11_gram4_left.bind (run row13218Orientation.signs 27 0x921021a6a194a26390b2b052a291a981a381a861b041a2319031932121306120321021b961986098a194b19250926032a98190412130) = box13218_11_gram5_run0 :=
  box13218_11_gram5_run0_eq

def box13218_11_gram5 : Tree 12 := .close 27 0x921021a6a194a26390b2b052a291a981a381a861b041a2319031932121306120321021b961986098a194b19250926032a98190412130
private theorem box13218_11_gram5_checked : box13218_11_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_11_gram5_run (by decide +kernel)

private def box13218_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram4_right.bind (run row13218Orientation.signs 32 0x602121306120321021a6a184a2636032a3818490a23021306120321021b960988194a1849184a084807387636032a3814081903184903260b140213063986098b0a78194a1849184ba43b092b05293814381a08190817081408190318490326060988194a1849184807387635092506260324081903184903260639860989184603284919381908190314031))).map Grid.toRows)
private def box13218_11_gram6_run0 : Option (Grid 12) := box13218_11_gram6_run0Rows.map Grid.ofRows
private theorem box13218_11_gram6_run0_eq : (box13218_11_gram4_right.bind (run row13218Orientation.signs 32 0x602121306120321021a6a184a2636032a3818490a23021306120321021b960988194a1849184a084807387636032a3814081903184903260b140213063986098b0a78194a1849184ba43b092b05293814381a08190817081408190318490326060988194a1849184807387635092506260324081903184903260639860989184603284919381908190314031)) = box13218_11_gram6_run0 := by decide +kernel

private def box13218_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram6_run0.bind (run row13218Orientation.signs 32 0x602121306120321021a6a184a2636032a3818490a23021306120321021b960988194a1849184a084807387636032a3814081903184903260b140213063986098b0a78194a1849184ba43b092))).map Grid.toRows)
private def box13218_11_gram6_run32 : Option (Grid 12) := box13218_11_gram6_run32Rows.map Grid.ofRows
private theorem box13218_11_gram6_run32_eq : (box13218_11_gram6_run0.bind (run row13218Orientation.signs 32 0x602121306120321021a6a184a2636032a3818490a23021306120321021b960988194a1849184a084807387636032a3814081903184903260b140213063986098b0a78194a1849184ba43b092)) = box13218_11_gram6_run32 := by decide +kernel

private def box13218_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram6_run32.bind (run row13218Orientation.signs 6 0x602121306120321021a6a184))).map Grid.toRows)
private def box13218_11_gram6_run64 : Option (Grid 12) := box13218_11_gram6_run64Rows.map Grid.ofRows
private theorem box13218_11_gram6_run64_eq : (box13218_11_gram6_run32.bind (run row13218Orientation.signs 6 0x602121306120321021a6a184)) = box13218_11_gram6_run64 := by decide +kernel

private theorem box13218_11_gram6_run : box13218_11_gram4_right.bind (run row13218Orientation.signs 70 0x602121306120321021a6a184a2636032a3818490a23021306120321021b960988194a1849184a084807387636032a3814081903184903260b140213063986098b0a78194a1849184ba43b092b05293814381a08190817081408190318490326060988194a1849184807387635092506260324081903184903260639860989184603284919381908190314031) = box13218_11_gram6_run64 :=
  run_from_eq row13218Orientation.signs 32 38 0x602121306120321021a6a184a2636032a3818490a23021306120321021b960988194a1849184a084807387636032a3814081903184903260b140213063986098b0a78194a1849184ba43b092b05293814381a08190817081408190318490326060988194a1849184807387635092506260324081903184903260639860989184603284919381908190314031 box13218_11_gram6_run0_eq (run_from_eq row13218Orientation.signs 32 6 0x602121306120321021a6a184a2636032a3818490a23021306120321021b960988194a1849184a084807387636032a3814081903184903260b140213063986098b0a78194a1849184ba43b092 box13218_11_gram6_run32_eq (box13218_11_gram6_run64_eq))

def box13218_11_gram6 : Tree 12 := .close 70 0x602121306120321021a6a184a2636032a3818490a23021306120321021b960988194a1849184a084807387636032a3814081903184903260b140213063986098b0a78194a1849184ba43b092b05293814381a08190817081408190318490326060988194a1849184807387635092506260324081903184903260639860989184603284919381908190314031
private theorem box13218_11_gram6_checked : box13218_11_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box13218_11_gram6_run (by decide +kernel)

def box13218_11_gram4 : Tree 12 := .split 22 0x9184843132604310609890414031431091848431403143104031431040316183a38193814381908170818731 1 9 (166502228602732) box13218_11_gram5 box13218_11_gram6
private theorem box13218_11_gram4_checked : box13218_11_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_11_gram4_run box13218_11_gram4_left_eq box13218_11_gram4_right_eq box13218_11_gram5_checked box13218_11_gram6_checked

private def box13218_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram3_right.bind (run row13218Orientation.signs 4 0x2130326060328031))).map Grid.toRows)
private def box13218_11_gram7_run0 : Option (Grid 12) := box13218_11_gram7_run0Rows.map Grid.ofRows
private theorem box13218_11_gram7_run0_eq : (box13218_11_gram3_right.bind (run row13218Orientation.signs 4 0x2130326060328031)) = box13218_11_gram7_run0 := by decide +kernel

private theorem box13218_11_gram7_run : box13218_11_gram3_right.bind (run row13218Orientation.signs 4 0x2130326060328031) = box13218_11_gram7_run0 :=
  box13218_11_gram7_run0_eq

private def box13218_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram7_run0 0 0 1 9 (168989361384347) false).map Grid.toRows)
private def box13218_11_gram7_left : Option (Grid 12) := box13218_11_gram7_leftRows.map Grid.ofRows
private theorem box13218_11_gram7_left_eq : splitChild? row13218Orientation.signs box13218_11_gram7_run0 0 0 1 9 (168989361384347) false = box13218_11_gram7_left := by decide +kernel

private def box13218_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram7_run0 0 0 1 9 (168989361384347) true).map Grid.toRows)
private def box13218_11_gram7_right : Option (Grid 12) := box13218_11_gram7_rightRows.map Grid.ofRows
private theorem box13218_11_gram7_right_eq : splitChild? row13218Orientation.signs box13218_11_gram7_run0 0 0 1 9 (168989361384347) true = box13218_11_gram7_right := by decide +kernel

private def box13218_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram7_left.bind (run row13218Orientation.signs 13 0xb920b210b192b092b052b0412130321021b9b192509290819031))).map Grid.toRows)
private def box13218_11_gram8_run0 : Option (Grid 12) := box13218_11_gram8_run0Rows.map Grid.ofRows
private theorem box13218_11_gram8_run0_eq : (box13218_11_gram7_left.bind (run row13218Orientation.signs 13 0xb920b210b192b092b052b0412130321021b9b192509290819031)) = box13218_11_gram8_run0 := by decide +kernel

private theorem box13218_11_gram8_run : box13218_11_gram7_left.bind (run row13218Orientation.signs 13 0xb920b210b192b092b052b0412130321021b9b192509290819031) = box13218_11_gram8_run0 :=
  box13218_11_gram8_run0_eq

def box13218_11_gram8 : Tree 12 := .close 13 0xb920b210b192b092b052b0412130321021b9b192509290819031
private theorem box13218_11_gram8_checked : box13218_11_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box13218_11_gram8_run (by decide +kernel)

private def box13218_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram7_right.bind (run row13218Orientation.signs 6 0x603232606098903184919381))).map Grid.toRows)
private def box13218_11_gram9_run0 : Option (Grid 12) := box13218_11_gram9_run0Rows.map Grid.ofRows
private theorem box13218_11_gram9_run0_eq : (box13218_11_gram7_right.bind (run row13218Orientation.signs 6 0x603232606098903184919381)) = box13218_11_gram9_run0 := by decide +kernel

private theorem box13218_11_gram9_run : box13218_11_gram7_right.bind (run row13218Orientation.signs 6 0x603232606098903184919381) = box13218_11_gram9_run0 :=
  box13218_11_gram9_run0_eq

private def box13218_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram9_run0 0 0 1 8 (96597973334866) false).map Grid.toRows)
private def box13218_11_gram9_left : Option (Grid 12) := box13218_11_gram9_leftRows.map Grid.ofRows
private theorem box13218_11_gram9_left_eq : splitChild? row13218Orientation.signs box13218_11_gram9_run0 0 0 1 8 (96597973334866) false = box13218_11_gram9_left := by decide +kernel

private def box13218_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram9_run0 0 0 1 8 (96597973334866) true).map Grid.toRows)
private def box13218_11_gram9_right : Option (Grid 12) := box13218_11_gram9_rightRows.map Grid.ofRows
private theorem box13218_11_gram9_right_eq : splitChild? row13218Orientation.signs box13218_11_gram9_run0 0 0 1 8 (96597973334866) true = box13218_11_gram9_right := by decide +kernel

private def box13218_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram9_left.bind (run row13218Orientation.signs 27 0x60323261632121306120321021a6a18484906180a260a230213060989086a0846032408184903260619860989086a381908140818031))).map Grid.toRows)
private def box13218_11_gram10_run0 : Option (Grid 12) := box13218_11_gram10_run0Rows.map Grid.ofRows
private theorem box13218_11_gram10_run0_eq : (box13218_11_gram9_left.bind (run row13218Orientation.signs 27 0x60323261632121306120321021a6a18484906180a260a230213060989086a0846032408184903260619860989086a381908140818031)) = box13218_11_gram10_run0 := by decide +kernel

private theorem box13218_11_gram10_run : box13218_11_gram9_left.bind (run row13218Orientation.signs 27 0x60323261632121306120321021a6a18484906180a260a230213060989086a0846032408184903260619860989086a381908140818031) = box13218_11_gram10_run0 :=
  box13218_11_gram10_run0_eq

def box13218_11_gram10 : Tree 12 := .close 27 0x60323261632121306120321021a6a18484906180a260a230213060989086a0846032408184903260619860989086a381908140818031
private theorem box13218_11_gram10_checked : box13218_11_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box13218_11_gram10_run (by decide +kernel)

private def box13218_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram9_right.bind (run row13218Orientation.signs 15 0x216021303210609890862163603261803260632061986098908690818031))).map Grid.toRows)
private def box13218_11_gram11_run0 : Option (Grid 12) := box13218_11_gram11_run0Rows.map Grid.ofRows
private theorem box13218_11_gram11_run0_eq : (box13218_11_gram9_right.bind (run row13218Orientation.signs 15 0x216021303210609890862163603261803260632061986098908690818031)) = box13218_11_gram11_run0 := by decide +kernel

private theorem box13218_11_gram11_run : box13218_11_gram9_right.bind (run row13218Orientation.signs 15 0x216021303210609890862163603261803260632061986098908690818031) = box13218_11_gram11_run0 :=
  box13218_11_gram11_run0_eq

def box13218_11_gram11 : Tree 12 := .close 15 0x216021303210609890862163603261803260632061986098908690818031
private theorem box13218_11_gram11_checked : box13218_11_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box13218_11_gram11_run (by decide +kernel)

def box13218_11_gram9 : Tree 12 := .split 6 0x603232606098903184919381 1 8 (96597973334866) box13218_11_gram10 box13218_11_gram11
private theorem box13218_11_gram9_checked : box13218_11_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box13218_11_gram9_run box13218_11_gram9_left_eq box13218_11_gram9_right_eq box13218_11_gram10_checked box13218_11_gram11_checked

def box13218_11_gram7 : Tree 12 := .split 4 0x2130326060328031 1 9 (168989361384347) box13218_11_gram8 box13218_11_gram9
private theorem box13218_11_gram7_checked : box13218_11_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_11_gram7_run box13218_11_gram7_left_eq box13218_11_gram7_right_eq box13218_11_gram8_checked box13218_11_gram9_checked

def box13218_11_gram3 : Tree 12 := .split 0 0x0 1 8 (74273345197498) box13218_11_gram4 box13218_11_gram7
private theorem box13218_11_gram3_checked : box13218_11_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_11_gram3_run box13218_11_gram3_left_eq box13218_11_gram3_right_eq box13218_11_gram4_checked box13218_11_gram7_checked

def box13218_11_gram1 : Tree 12 := .split 0 0x0 1 9 (129757608746988) box13218_11_gram2 box13218_11_gram3
private theorem box13218_11_gram1_checked : box13218_11_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_11_gram1_run box13218_11_gram1_left_eq box13218_11_gram1_right_eq box13218_11_gram2_checked box13218_11_gram3_checked

private theorem box13218_11_gram12_run : box13218_11_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_11_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_11_gram0_right

private def box13218_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram0_right 0 0 1 9 (129757608746988) false).map Grid.toRows)
private def box13218_11_gram12_left : Option (Grid 12) := box13218_11_gram12_leftRows.map Grid.ofRows
private theorem box13218_11_gram12_left_eq : splitChild? row13218Orientation.signs box13218_11_gram0_right 0 0 1 9 (129757608746988) false = box13218_11_gram12_left := by decide +kernel

private def box13218_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram0_right 0 0 1 9 (129757608746988) true).map Grid.toRows)
private def box13218_11_gram12_right : Option (Grid 12) := box13218_11_gram12_rightRows.map Grid.ofRows
private theorem box13218_11_gram12_right_eq : splitChild? row13218Orientation.signs box13218_11_gram0_right 0 0 1 9 (129757608746988) true = box13218_11_gram12_right := by decide +kernel

private def box13218_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram12_left.bind (run row13218Orientation.signs 7 0x95212130321021b9519851b4b192))).map Grid.toRows)
private def box13218_11_gram13_run0 : Option (Grid 12) := box13218_11_gram13_run0Rows.map Grid.ofRows
private theorem box13218_11_gram13_run0_eq : (box13218_11_gram12_left.bind (run row13218Orientation.signs 7 0x95212130321021b9519851b4b192)) = box13218_11_gram13_run0 := by decide +kernel

private theorem box13218_11_gram13_run : box13218_11_gram12_left.bind (run row13218Orientation.signs 7 0x95212130321021b9519851b4b192) = box13218_11_gram13_run0 :=
  box13218_11_gram13_run0_eq

def box13218_11_gram13 : Tree 12 := .close 7 0x95212130321021b9519851b4b192
private theorem box13218_11_gram13_checked : box13218_11_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box13218_11_gram13_run (by decide +kernel)

private theorem box13218_11_gram14_run : box13218_11_gram12_right.bind (run row13218Orientation.signs 0 0x0) = box13218_11_gram12_right :=
  run_from_zero row13218Orientation.signs 0 box13218_11_gram12_right

private def box13218_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram12_right 0 0 1 8 (163571857746970) false).map Grid.toRows)
private def box13218_11_gram14_left : Option (Grid 12) := box13218_11_gram14_leftRows.map Grid.ofRows
private theorem box13218_11_gram14_left_eq : splitChild? row13218Orientation.signs box13218_11_gram12_right 0 0 1 8 (163571857746970) false = box13218_11_gram14_left := by decide +kernel

private def box13218_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram12_right 0 0 1 8 (163571857746970) true).map Grid.toRows)
private def box13218_11_gram14_right : Option (Grid 12) := box13218_11_gram14_rightRows.map Grid.ofRows
private theorem box13218_11_gram14_right_eq : splitChild? row13218Orientation.signs box13218_11_gram12_right 0 0 1 8 (163571857746970) true = box13218_11_gram14_right := by decide +kernel

private def box13218_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198))).map Grid.toRows)
private def box13218_11_gram15_run0 : Option (Grid 12) := box13218_11_gram15_run0Rows.map Grid.ofRows
private theorem box13218_11_gram15_run0_eq : (box13218_11_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198)) = box13218_11_gram15_run0 := by decide +kernel

private theorem box13218_11_gram15_run : box13218_11_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198) = box13218_11_gram15_run0 :=
  box13218_11_gram15_run0_eq

private def box13218_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram15_run0 0 0 1 9 (168989361384347) false).map Grid.toRows)
private def box13218_11_gram15_left : Option (Grid 12) := box13218_11_gram15_leftRows.map Grid.ofRows
private theorem box13218_11_gram15_left_eq : splitChild? row13218Orientation.signs box13218_11_gram15_run0 0 0 1 9 (168989361384347) false = box13218_11_gram15_left := by decide +kernel

private def box13218_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram15_run0 0 0 1 9 (168989361384347) true).map Grid.toRows)
private def box13218_11_gram15_right : Option (Grid 12) := box13218_11_gram15_rightRows.map Grid.ofRows
private theorem box13218_11_gram15_right_eq : splitChild? row13218Orientation.signs box13218_11_gram15_run0 0 0 1 9 (168989361384347) true = box13218_11_gram15_right := by decide +kernel

private def box13218_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram15_left.bind (run row13218Orientation.signs 8 0x10b3b392b1922130321021b9b1929381))).map Grid.toRows)
private def box13218_11_gram16_run0 : Option (Grid 12) := box13218_11_gram16_run0Rows.map Grid.ofRows
private theorem box13218_11_gram16_run0_eq : (box13218_11_gram15_left.bind (run row13218Orientation.signs 8 0x10b3b392b1922130321021b9b1929381)) = box13218_11_gram16_run0 := by decide +kernel

private theorem box13218_11_gram16_run : box13218_11_gram15_left.bind (run row13218Orientation.signs 8 0x10b3b392b1922130321021b9b1929381) = box13218_11_gram16_run0 :=
  box13218_11_gram16_run0_eq

def box13218_11_gram16 : Tree 12 := .close 8 0x10b3b392b1922130321021b9b1929381
private theorem box13218_11_gram16_checked : box13218_11_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box13218_11_gram16_run (by decide +kernel)

private def box13218_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram15_right.bind (run row13218Orientation.signs 3 0x903193819341))).map Grid.toRows)
private def box13218_11_gram17_run0 : Option (Grid 12) := box13218_11_gram17_run0Rows.map Grid.ofRows
private theorem box13218_11_gram17_run0_eq : (box13218_11_gram15_right.bind (run row13218Orientation.signs 3 0x903193819341)) = box13218_11_gram17_run0 := by decide +kernel

private theorem box13218_11_gram17_run : box13218_11_gram15_right.bind (run row13218Orientation.signs 3 0x903193819341) = box13218_11_gram17_run0 :=
  box13218_11_gram17_run0_eq

private def box13218_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram17_run0 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box13218_11_gram17_left : Option (Grid 12) := box13218_11_gram17_leftRows.map Grid.ofRows
private theorem box13218_11_gram17_left_eq : splitChild? row13218Orientation.signs box13218_11_gram17_run0 0 0 1 8 (141247229609602) false = box13218_11_gram17_left := by decide +kernel

private def box13218_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram17_run0 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box13218_11_gram17_right : Option (Grid 12) := box13218_11_gram17_rightRows.map Grid.ofRows
private theorem box13218_11_gram17_right_eq : splitChild? row13218Orientation.signs box13218_11_gram17_run0 0 0 1 8 (141247229609602) true = box13218_11_gram17_right := by decide +kernel

private def box13218_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram17_left.bind (run row13218Orientation.signs 13 0x2160213032102163603232606320609890866198609890818031))).map Grid.toRows)
private def box13218_11_gram18_run0 : Option (Grid 12) := box13218_11_gram18_run0Rows.map Grid.ofRows
private theorem box13218_11_gram18_run0_eq : (box13218_11_gram17_left.bind (run row13218Orientation.signs 13 0x2160213032102163603232606320609890866198609890818031)) = box13218_11_gram18_run0 := by decide +kernel

private theorem box13218_11_gram18_run : box13218_11_gram17_left.bind (run row13218Orientation.signs 13 0x2160213032102163603232606320609890866198609890818031) = box13218_11_gram18_run0 :=
  box13218_11_gram18_run0_eq

def box13218_11_gram18 : Tree 12 := .close 13 0x2160213032102163603232606320609890866198609890818031
private theorem box13218_11_gram18_checked : box13218_11_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box13218_11_gram18_run (by decide +kernel)

private def box13218_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram17_right.bind (run row13218Orientation.signs 29 0x6321213032102163613021306320321021b9609890866032b1803260b85021306098b095b0526032903132606198609850929381b08190818031))).map Grid.toRows)
private def box13218_11_gram19_run0 : Option (Grid 12) := box13218_11_gram19_run0Rows.map Grid.ofRows
private theorem box13218_11_gram19_run0_eq : (box13218_11_gram17_right.bind (run row13218Orientation.signs 29 0x6321213032102163613021306320321021b9609890866032b1803260b85021306098b095b0526032903132606198609850929381b08190818031)) = box13218_11_gram19_run0 := by decide +kernel

private theorem box13218_11_gram19_run : box13218_11_gram17_right.bind (run row13218Orientation.signs 29 0x6321213032102163613021306320321021b9609890866032b1803260b85021306098b095b0526032903132606198609850929381b08190818031) = box13218_11_gram19_run0 :=
  box13218_11_gram19_run0_eq

def box13218_11_gram19 : Tree 12 := .close 29 0x6321213032102163613021306320321021b9609890866032b1803260b85021306098b095b0526032903132606198609850929381b08190818031
private theorem box13218_11_gram19_checked : box13218_11_gram19.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box13218_11_gram19_run (by decide +kernel)

def box13218_11_gram17 : Tree 12 := .split 3 0x903193819341 1 8 (141247229609602) box13218_11_gram18 box13218_11_gram19
private theorem box13218_11_gram17_checked : box13218_11_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box13218_11_gram17_run box13218_11_gram17_left_eq box13218_11_gram17_right_eq box13218_11_gram18_checked box13218_11_gram19_checked

def box13218_11_gram15 : Tree 12 := .split 6 0x213032606032603161a86198 1 9 (168989361384347) box13218_11_gram16 box13218_11_gram17
private theorem box13218_11_gram15_checked : box13218_11_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box13218_11_gram15_run box13218_11_gram15_left_eq box13218_11_gram15_right_eq box13218_11_gram16_checked box13218_11_gram17_checked

private def box13218_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram14_right.bind (run row13218Orientation.signs 32 0x64a86498a89684966194a96464a86498a8968496a964814364a86498a8968496a9644361763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664988431))).map Grid.toRows)
private def box13218_11_gram20_run0 : Option (Grid 12) := box13218_11_gram20_run0Rows.map Grid.ofRows
private theorem box13218_11_gram20_run0_eq : (box13218_11_gram14_right.bind (run row13218Orientation.signs 32 0x64a86498a89684966194a96464a86498a8968496a964814364a86498a8968496a9644361763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664988431)) = box13218_11_gram20_run0 := by decide +kernel

private def box13218_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram20_run0.bind (run row13218Orientation.signs 19 0x64a86498a89684966194a96464a86498a8968496a964814364a86498a8968496a96443617631))).map Grid.toRows)
private def box13218_11_gram20_run32 : Option (Grid 12) := box13218_11_gram20_run32Rows.map Grid.ofRows
private theorem box13218_11_gram20_run32_eq : (box13218_11_gram20_run0.bind (run row13218Orientation.signs 19 0x64a86498a89684966194a96464a86498a8968496a964814364a86498a8968496a96443617631)) = box13218_11_gram20_run32 := by decide +kernel

private theorem box13218_11_gram20_run : box13218_11_gram14_right.bind (run row13218Orientation.signs 51 0x64a86498a89684966194a96464a86498a8968496a964814364a86498a8968496a9644361763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664988431) = box13218_11_gram20_run32 :=
  run_from_eq row13218Orientation.signs 32 19 0x64a86498a89684966194a96464a86498a8968496a964814364a86498a8968496a9644361763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664988431 box13218_11_gram20_run0_eq (box13218_11_gram20_run32_eq)

private def box13218_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram20_run32 0 0 1 9 (178857610432348) false).map Grid.toRows)
private def box13218_11_gram20_left : Option (Grid 12) := box13218_11_gram20_leftRows.map Grid.ofRows
private theorem box13218_11_gram20_left_eq : splitChild? row13218Orientation.signs box13218_11_gram20_run32 0 0 1 9 (178857610432348) false = box13218_11_gram20_left := by decide +kernel

private def box13218_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_11_gram20_run32 0 0 1 9 (178857610432348) true).map Grid.toRows)
private def box13218_11_gram20_right : Option (Grid 12) := box13218_11_gram20_rightRows.map Grid.ofRows
private theorem box13218_11_gram20_right_eq : splitChild? row13218Orientation.signs box13218_11_gram20_run32 0 0 1 9 (178857610432348) true = box13218_11_gram20_right := by decide +kernel

private def box13218_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram20_left.bind (run row13218Orientation.signs 3 0xa1866194a184))).map Grid.toRows)
private def box13218_11_gram21_run0 : Option (Grid 12) := box13218_11_gram21_run0Rows.map Grid.ofRows
private theorem box13218_11_gram21_run0_eq : (box13218_11_gram20_left.bind (run row13218Orientation.signs 3 0xa1866194a184)) = box13218_11_gram21_run0 := by decide +kernel

private theorem box13218_11_gram21_run : box13218_11_gram20_left.bind (run row13218Orientation.signs 3 0xa1866194a184) = box13218_11_gram21_run0 :=
  box13218_11_gram21_run0_eq

def box13218_11_gram21 : Tree 12 := .close 3 0xa1866194a184
private theorem box13218_11_gram21_checked : box13218_11_gram21.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box13218_11_gram21_run (by decide +kernel)

private def box13218_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram20_right.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a174612130321072b964a861a864986398a8968496217697a46194a184a9649364726376a143613260213072b964a861a864986398a896849697a46194a184a96493647263814360329381746143616031326064a861a864986398a89684966194a184a96493648143603276a19381436193416031))).map Grid.toRows)
private def box13218_11_gram22_run0 : Option (Grid 12) := box13218_11_gram22_run0Rows.map Grid.ofRows
private theorem box13218_11_gram22_run0_eq : (box13218_11_gram20_right.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a174612130321072b964a861a864986398a8968496217697a46194a184a9649364726376a143613260213072b964a861a864986398a896849697a46194a184a96493647263814360329381746143616031326064a861a864986398a89684966194a184a96493648143603276a19381436193416031)) = box13218_11_gram22_run0 := by decide +kernel

private def box13218_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram22_run0.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a174612130321072b964a861a864986398a8968496217697a46194a184a9649364726376a143613260213072b964a861a864986398))).map Grid.toRows)
private def box13218_11_gram22_run32 : Option (Grid 12) := box13218_11_gram22_run32Rows.map Grid.ofRows
private theorem box13218_11_gram22_run32_eq : (box13218_11_gram22_run0.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a174612130321072b964a861a864986398a8968496217697a46194a184a9649364726376a143613260213072b964a861a864986398)) = box13218_11_gram22_run32 := by decide +kernel

private def box13218_11_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_11_gram22_run32.bind (run row13218Orientation.signs 6 0x726176212130321072b92176))).map Grid.toRows)
private def box13218_11_gram22_run64 : Option (Grid 12) := box13218_11_gram22_run64Rows.map Grid.ofRows
private theorem box13218_11_gram22_run64_eq : (box13218_11_gram22_run32.bind (run row13218Orientation.signs 6 0x726176212130321072b92176)) = box13218_11_gram22_run64 := by decide +kernel

private theorem box13218_11_gram22_run : box13218_11_gram20_right.bind (run row13218Orientation.signs 70 0x726176212130321072b9217697a4619474837263973287a174612130321072b964a861a864986398a8968496217697a46194a184a9649364726376a143613260213072b964a861a864986398a896849697a46194a184a96493647263814360329381746143616031326064a861a864986398a89684966194a184a96493648143603276a19381436193416031) = box13218_11_gram22_run64 :=
  run_from_eq row13218Orientation.signs 32 38 0x726176212130321072b9217697a4619474837263973287a174612130321072b964a861a864986398a8968496217697a46194a184a9649364726376a143613260213072b964a861a864986398a896849697a46194a184a96493647263814360329381746143616031326064a861a864986398a89684966194a184a96493648143603276a19381436193416031 box13218_11_gram22_run0_eq (run_from_eq row13218Orientation.signs 32 6 0x726176212130321072b9217697a4619474837263973287a174612130321072b964a861a864986398a8968496217697a46194a184a9649364726376a143613260213072b964a861a864986398 box13218_11_gram22_run32_eq (box13218_11_gram22_run64_eq))

def box13218_11_gram22 : Tree 12 := .close 70 0x726176212130321072b9217697a4619474837263973287a174612130321072b964a861a864986398a8968496217697a46194a184a9649364726376a143613260213072b964a861a864986398a896849697a46194a184a96493647263814360329381746143616031326064a861a864986398a89684966194a184a96493648143603276a19381436193416031
private theorem box13218_11_gram22_checked : box13218_11_gram22.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box13218_11_gram22_run (by decide +kernel)

def box13218_11_gram20 : Tree 12 := .split 51 0x64a86498a89684966194a96464a86498a8968496a964814364a86498a8968496a9644361763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664988431 1 9 (178857610432348) box13218_11_gram21 box13218_11_gram22
private theorem box13218_11_gram20_checked : box13218_11_gram20.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box13218_11_gram20_run box13218_11_gram20_left_eq box13218_11_gram20_right_eq box13218_11_gram21_checked box13218_11_gram22_checked

def box13218_11_gram14 : Tree 12 := .split 0 0x0 1 8 (163571857746970) box13218_11_gram15 box13218_11_gram20
private theorem box13218_11_gram14_checked : box13218_11_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box13218_11_gram14_run box13218_11_gram14_left_eq box13218_11_gram14_right_eq box13218_11_gram15_checked box13218_11_gram20_checked

def box13218_11_gram12 : Tree 12 := .split 0 0x0 1 9 (129757608746988) box13218_11_gram13 box13218_11_gram14
private theorem box13218_11_gram12_checked : box13218_11_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_11_gram12_run box13218_11_gram12_left_eq box13218_11_gram12_right_eq box13218_11_gram13_checked box13218_11_gram14_checked

def box13218_11_gram0 : Tree 12 := .split 7 0x21308496b29564a36592a0623260 1 8 (118922601472234) box13218_11_gram1 box13218_11_gram12
private theorem box13218_11_gram0_checked : box13218_11_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_11_start = true :=
  Tree.checkToFrom_split_eq box13218_11_gram0_run box13218_11_gram0_left_eq box13218_11_gram0_right_eq box13218_11_gram1_checked box13218_11_gram12_checked

def box13218_11 : CoherenceTree 12 := .box box13218_11_gram0

theorem box13218_11_checked : box13218_11.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13218_11_gram0)
    box13218_11_start_eq box13218_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
