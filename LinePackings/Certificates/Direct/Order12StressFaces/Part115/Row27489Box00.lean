module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27489_0_start : Option (Grid 12) := box27489_0_startRows.map Grid.ofRows
private theorem box27489_0_start_eq : (some (angleStart row27489Pattern row27489Cuts (203787883138514, 204157319045446))) = box27489_0_start := by decide +kernel

private theorem box27489_0_gram0_run : box27489_0_start.bind (run row27489Orientation.signs 0 0x0) = box27489_0_start :=
  run_from_zero row27489Orientation.signs 0 box27489_0_start

private def box27489_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_start 0 0 1 7 (-111320701832466) false).map Grid.toRows)
private def box27489_0_gram0_left : Option (Grid 12) := box27489_0_gram0_leftRows.map Grid.ofRows
private theorem box27489_0_gram0_left_eq : splitChild? row27489Orientation.signs box27489_0_start 0 0 1 7 (-111320701832466) false = box27489_0_gram0_left := by decide +kernel

private def box27489_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_start 0 0 1 7 (-111320701832466) true).map Grid.toRows)
private def box27489_0_gram0_right : Option (Grid 12) := box27489_0_gram0_rightRows.map Grid.ofRows
private theorem box27489_0_gram0_right_eq : splitChild? row27489Orientation.signs box27489_0_start 0 0 1 7 (-111320701832466) true = box27489_0_gram0_right := by decide +kernel

private def box27489_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram0_left.bind (run row27489Orientation.signs 3 0xa78170417621))).map Grid.toRows)
private def box27489_0_gram1_run0 : Option (Grid 12) := box27489_0_gram1_run0Rows.map Grid.ofRows
private theorem box27489_0_gram1_run0_eq : (box27489_0_gram0_left.bind (run row27489Orientation.signs 3 0xa78170417621)) = box27489_0_gram1_run0 := by decide +kernel

private theorem box27489_0_gram1_run : box27489_0_gram0_left.bind (run row27489Orientation.signs 3 0xa78170417621) = box27489_0_gram1_run0 :=
  box27489_0_gram1_run0_eq

private def box27489_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram1_run0 0 0 0 7 (80447676064664) false).map Grid.toRows)
private def box27489_0_gram1_left : Option (Grid 12) := box27489_0_gram1_leftRows.map Grid.ofRows
private theorem box27489_0_gram1_left_eq : splitChild? row27489Orientation.signs box27489_0_gram1_run0 0 0 0 7 (80447676064664) false = box27489_0_gram1_left := by decide +kernel

private def box27489_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram1_run0 0 0 0 7 (80447676064664) true).map Grid.toRows)
private def box27489_0_gram1_right : Option (Grid 12) := box27489_0_gram1_rightRows.map Grid.ofRows
private theorem box27489_0_gram1_right_eq : splitChild? row27489Orientation.signs box27489_0_gram1_run0 0 0 0 7 (80447676064664) true = box27489_0_gram1_right := by decide +kernel

private def box27489_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram1_left.bind (run row27489Orientation.signs 7 0x3210213032102130a17532707130))).map Grid.toRows)
private def box27489_0_gram2_run0 : Option (Grid 12) := box27489_0_gram2_run0Rows.map Grid.ofRows
private theorem box27489_0_gram2_run0_eq : (box27489_0_gram1_left.bind (run row27489Orientation.signs 7 0x3210213032102130a17532707130)) = box27489_0_gram2_run0 := by decide +kernel

private theorem box27489_0_gram2_run : box27489_0_gram1_left.bind (run row27489Orientation.signs 7 0x3210213032102130a17532707130) = box27489_0_gram2_run0 :=
  box27489_0_gram2_run0_eq

private def box27489_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram2_run0 0 0 1 7 (-148761965039146) false).map Grid.toRows)
private def box27489_0_gram2_left : Option (Grid 12) := box27489_0_gram2_leftRows.map Grid.ofRows
private theorem box27489_0_gram2_left_eq : splitChild? row27489Orientation.signs box27489_0_gram2_run0 0 0 1 7 (-148761965039146) false = box27489_0_gram2_left := by decide +kernel

private def box27489_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram2_run0 0 0 1 7 (-148761965039146) true).map Grid.toRows)
private def box27489_0_gram2_right : Option (Grid 12) := box27489_0_gram2_rightRows.map Grid.ofRows
private theorem box27489_0_gram2_right_eq : splitChild? row27489Orientation.signs box27489_0_gram2_run0 0 0 1 7 (-148761965039146) true = box27489_0_gram2_right := by decide +kernel

private def box27489_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram2_left.bind (run row27489Orientation.signs 32 0xb0a2b062a2b1b2a1a281b261a061a05160316321602150212130321061baa175b165b5a2b162a681a281a7518621652121303210a175617421736372a78182713271a75173517621))).map Grid.toRows)
private def box27489_0_gram3_run0 : Option (Grid 12) := box27489_0_gram3_run0Rows.map Grid.ofRows
private theorem box27489_0_gram3_run0_eq : (box27489_0_gram2_left.bind (run row27489Orientation.signs 32 0xb0a2b062a2b1b2a1a281b261a061a05160316321602150212130321061baa175b165b5a2b162a681a281a7518621652121303210a175617421736372a78182713271a75173517621)) = box27489_0_gram3_run0 := by decide +kernel

private def box27489_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram3_run0.bind (run row27489Orientation.signs 4 0xb0a2b062a2b1b2a1))).map Grid.toRows)
private def box27489_0_gram3_run32 : Option (Grid 12) := box27489_0_gram3_run32Rows.map Grid.ofRows
private theorem box27489_0_gram3_run32_eq : (box27489_0_gram3_run0.bind (run row27489Orientation.signs 4 0xb0a2b062a2b1b2a1)) = box27489_0_gram3_run32 := by decide +kernel

private theorem box27489_0_gram3_run : box27489_0_gram2_left.bind (run row27489Orientation.signs 36 0xb0a2b062a2b1b2a1a281b261a061a05160316321602150212130321061baa175b165b5a2b162a681a281a7518621652121303210a175617421736372a78182713271a75173517621) = box27489_0_gram3_run32 :=
  run_from_eq row27489Orientation.signs 32 4 0xb0a2b062a2b1b2a1a281b261a061a05160316321602150212130321061baa175b165b5a2b162a681a281a7518621652121303210a175617421736372a78182713271a75173517621 box27489_0_gram3_run0_eq (box27489_0_gram3_run32_eq)

def box27489_0_gram3 : Tree 12 := .close 36 0xb0a2b062a2b1b2a1a281b261a061a05160316321602150212130321061baa175b165b5a2b162a681a281a7518621652121303210a175617421736372a78182713271a75173517621
private theorem box27489_0_gram3_checked : box27489_0_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_0_gram3_run (by decide +kernel)

private def box27489_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram2_right.bind (run row27489Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27489_0_gram4_run0 : Option (Grid 12) := box27489_0_gram4_run0Rows.map Grid.ofRows
private theorem box27489_0_gram4_run0_eq : (box27489_0_gram2_right.bind (run row27489Orientation.signs 1 0x9174)) = box27489_0_gram4_run0 := by decide +kernel

private theorem box27489_0_gram4_run : box27489_0_gram2_right.bind (run row27489Orientation.signs 1 0x9174) = box27489_0_gram4_run0 :=
  box27489_0_gram4_run0_eq

private def box27489_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram4_run0 0 0 0 7 (47028777069287) false).map Grid.toRows)
private def box27489_0_gram4_left : Option (Grid 12) := box27489_0_gram4_leftRows.map Grid.ofRows
private theorem box27489_0_gram4_left_eq : splitChild? row27489Orientation.signs box27489_0_gram4_run0 0 0 0 7 (47028777069287) false = box27489_0_gram4_left := by decide +kernel

private def box27489_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram4_run0 0 0 0 7 (47028777069287) true).map Grid.toRows)
private def box27489_0_gram4_right : Option (Grid 12) := box27489_0_gram4_rightRows.map Grid.ofRows
private theorem box27489_0_gram4_right_eq : splitChild? row27489Orientation.signs box27489_0_gram4_run0 0 0 0 7 (47028777069287) true = box27489_0_gram4_right := by decide +kernel

private def box27489_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram4_left.bind (run row27489Orientation.signs 32 0x91629132613232619670213032106397329761749764926476939273907342714251423176216321602196705470735097407130213073206120321063946094907350739231762150219670437021307320321060212130637292703270917097407320))).map Grid.toRows)
private def box27489_0_gram5_run0 : Option (Grid 12) := box27489_0_gram5_run0Rows.map Grid.ofRows
private theorem box27489_0_gram5_run0_eq : (box27489_0_gram4_left.bind (run row27489Orientation.signs 32 0x91629132613232619670213032106397329761749764926476939273907342714251423176216321602196705470735097407130213073206120321063946094907350739231762150219670437021307320321060212130637292703270917097407320)) = box27489_0_gram5_run0 := by decide +kernel

private def box27489_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram5_run0.bind (run row27489Orientation.signs 18 0x916291326132326196702130321063973297617497649264769392739073427142514231))).map Grid.toRows)
private def box27489_0_gram5_run32 : Option (Grid 12) := box27489_0_gram5_run32Rows.map Grid.ofRows
private theorem box27489_0_gram5_run32_eq : (box27489_0_gram5_run0.bind (run row27489Orientation.signs 18 0x916291326132326196702130321063973297617497649264769392739073427142514231)) = box27489_0_gram5_run32 := by decide +kernel

private theorem box27489_0_gram5_run : box27489_0_gram4_left.bind (run row27489Orientation.signs 50 0x91629132613232619670213032106397329761749764926476939273907342714251423176216321602196705470735097407130213073206120321063946094907350739231762150219670437021307320321060212130637292703270917097407320) = box27489_0_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 18 0x91629132613232619670213032106397329761749764926476939273907342714251423176216321602196705470735097407130213073206120321063946094907350739231762150219670437021307320321060212130637292703270917097407320 box27489_0_gram5_run0_eq (box27489_0_gram5_run32_eq)

def box27489_0_gram5 : Tree 12 := .close 50 0x91629132613232619670213032106397329761749764926476939273907342714251423176216321602196705470735097407130213073206120321063946094907350739231762150219670437021307320321060212130637292703270917097407320
private theorem box27489_0_gram5_checked : box27489_0_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_0_gram5_run (by decide +kernel)

private def box27489_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram4_right.bind (run row27489Orientation.signs 20 0x96703210427697649264967021307620321042766072764060949670213076206094967060723270))).map Grid.toRows)
private def box27489_0_gram6_run0 : Option (Grid 12) := box27489_0_gram6_run0Rows.map Grid.ofRows
private theorem box27489_0_gram6_run0_eq : (box27489_0_gram4_right.bind (run row27489Orientation.signs 20 0x96703210427697649264967021307620321042766072764060949670213076206094967060723270)) = box27489_0_gram6_run0 := by decide +kernel

private theorem box27489_0_gram6_run : box27489_0_gram4_right.bind (run row27489Orientation.signs 20 0x96703210427697649264967021307620321042766072764060949670213076206094967060723270) = box27489_0_gram6_run0 :=
  box27489_0_gram6_run0_eq

private def box27489_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram6_run0 0 0 1 7 (-130041333435806) false).map Grid.toRows)
private def box27489_0_gram6_left : Option (Grid 12) := box27489_0_gram6_leftRows.map Grid.ofRows
private theorem box27489_0_gram6_left_eq : splitChild? row27489Orientation.signs box27489_0_gram6_run0 0 0 1 7 (-130041333435806) false = box27489_0_gram6_left := by decide +kernel

private def box27489_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram6_run0 0 0 1 7 (-130041333435806) true).map Grid.toRows)
private def box27489_0_gram6_right : Option (Grid 12) := box27489_0_gram6_rightRows.map Grid.ofRows
private theorem box27489_0_gram6_right_eq : splitChild? row27489Orientation.signs box27489_0_gram6_run0 0 0 1 7 (-130041333435806) true = box27489_0_gram6_right := by decide +kernel

private def box27489_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram6_left.bind (run row27489Orientation.signs 27 0x9760762096baa6b9a9b660949073a681a971a751405150219670864076209176a1756174976486726072a78154718271807176217310))).map Grid.toRows)
private def box27489_0_gram7_run0 : Option (Grid 12) := box27489_0_gram7_run0Rows.map Grid.ofRows
private theorem box27489_0_gram7_run0_eq : (box27489_0_gram6_left.bind (run row27489Orientation.signs 27 0x9760762096baa6b9a9b660949073a681a971a751405150219670864076209176a1756174976486726072a78154718271807176217310)) = box27489_0_gram7_run0 := by decide +kernel

private theorem box27489_0_gram7_run : box27489_0_gram6_left.bind (run row27489Orientation.signs 27 0x9760762096baa6b9a9b660949073a681a971a751405150219670864076209176a1756174976486726072a78154718271807176217310) = box27489_0_gram7_run0 :=
  box27489_0_gram7_run0_eq

def box27489_0_gram7 : Tree 12 := .close 27 0x9760762096baa6b9a9b660949073a681a971a751405150219670864076209176a1756174976486726072a78154718271807176217310
private theorem box27489_0_gram7_checked : box27489_0_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_0_gram7_run (by decide +kernel)

private def box27489_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram6_right.bind (run row27489Orientation.signs 6 0x926442519231917661745471))).map Grid.toRows)
private def box27489_0_gram8_run0 : Option (Grid 12) := box27489_0_gram8_run0Rows.map Grid.ofRows
private theorem box27489_0_gram8_run0_eq : (box27489_0_gram6_right.bind (run row27489Orientation.signs 6 0x926442519231917661745471)) = box27489_0_gram8_run0 := by decide +kernel

private theorem box27489_0_gram8_run : box27489_0_gram6_right.bind (run row27489Orientation.signs 6 0x926442519231917661745471) = box27489_0_gram8_run0 :=
  box27489_0_gram8_run0_eq

private def box27489_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram8_run0 0 0 0 7 (63738226566975) false).map Grid.toRows)
private def box27489_0_gram8_left : Option (Grid 12) := box27489_0_gram8_leftRows.map Grid.ofRows
private theorem box27489_0_gram8_left_eq : splitChild? row27489Orientation.signs box27489_0_gram8_run0 0 0 0 7 (63738226566975) false = box27489_0_gram8_left := by decide +kernel

private def box27489_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram8_run0 0 0 0 7 (63738226566975) true).map Grid.toRows)
private def box27489_0_gram8_right : Option (Grid 12) := box27489_0_gram8_rightRows.map Grid.ofRows
private theorem box27489_0_gram8_right_eq : splitChild? row27489Orientation.signs box27489_0_gram8_run0 0 0 0 7 (63738226566975) true = box27489_0_gram8_right := by decide +kernel

private def box27489_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram8_left.bind (run row27489Orientation.signs 24 0x923032103297976492647692907242519670927021707640213097204296609492644071967092704270327076207310))).map Grid.toRows)
private def box27489_0_gram9_run0 : Option (Grid 12) := box27489_0_gram9_run0Rows.map Grid.ofRows
private theorem box27489_0_gram9_run0_eq : (box27489_0_gram8_left.bind (run row27489Orientation.signs 24 0x923032103297976492647692907242519670927021707640213097204296609492644071967092704270327076207310)) = box27489_0_gram9_run0 := by decide +kernel

private theorem box27489_0_gram9_run : box27489_0_gram8_left.bind (run row27489Orientation.signs 24 0x923032103297976492647692907242519670927021707640213097204296609492644071967092704270327076207310) = box27489_0_gram9_run0 :=
  box27489_0_gram9_run0_eq

def box27489_0_gram9 : Tree 12 := .close 24 0x923032103297976492647692907242519670927021707640213097204296609492644071967092704270327076207310
private theorem box27489_0_gram9_checked : box27489_0_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27489_0_gram9_run (by decide +kernel)

private def box27489_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram8_right.bind (run row27489Orientation.signs 4 0x6092607292707640))).map Grid.toRows)
private def box27489_0_gram10_run0 : Option (Grid 12) := box27489_0_gram10_run0Rows.map Grid.ofRows
private theorem box27489_0_gram10_run0_eq : (box27489_0_gram8_right.bind (run row27489Orientation.signs 4 0x6092607292707640)) = box27489_0_gram10_run0 := by decide +kernel

private theorem box27489_0_gram10_run : box27489_0_gram8_right.bind (run row27489Orientation.signs 4 0x6092607292707640) = box27489_0_gram10_run0 :=
  box27489_0_gram10_run0_eq

def box27489_0_gram10 : Tree 12 := .close 4 0x6092607292707640
private theorem box27489_0_gram10_checked : box27489_0_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27489_0_gram10_run (by decide +kernel)

def box27489_0_gram8 : Tree 12 := .split 6 0x926442519231917661745471 0 7 (63738226566975) box27489_0_gram9 box27489_0_gram10
private theorem box27489_0_gram8_checked : box27489_0_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27489_0_gram8_run box27489_0_gram8_left_eq box27489_0_gram8_right_eq box27489_0_gram9_checked box27489_0_gram10_checked

def box27489_0_gram6 : Tree 12 := .split 20 0x96703210427697649264967021307620321042766072764060949670213076206094967060723270 1 7 (-130041333435806) box27489_0_gram7 box27489_0_gram8
private theorem box27489_0_gram6_checked : box27489_0_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_0_gram6_run box27489_0_gram6_left_eq box27489_0_gram6_right_eq box27489_0_gram7_checked box27489_0_gram8_checked

def box27489_0_gram4 : Tree 12 := .split 1 0x9174 0 7 (47028777069287) box27489_0_gram5 box27489_0_gram6
private theorem box27489_0_gram4_checked : box27489_0_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_0_gram4_run box27489_0_gram4_left_eq box27489_0_gram4_right_eq box27489_0_gram5_checked box27489_0_gram6_checked

def box27489_0_gram2 : Tree 12 := .split 7 0x3210213032102130a17532707130 1 7 (-148761965039146) box27489_0_gram3 box27489_0_gram4
private theorem box27489_0_gram2_checked : box27489_0_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_0_gram2_run box27489_0_gram2_left_eq box27489_0_gram2_right_eq box27489_0_gram3_checked box27489_0_gram4_checked

private def box27489_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram1_right.bind (run row27489Orientation.signs 6 0x769076407620609496706072))).map Grid.toRows)
private def box27489_0_gram11_run0 : Option (Grid 12) := box27489_0_gram11_run0Rows.map Grid.ofRows
private theorem box27489_0_gram11_run0_eq : (box27489_0_gram1_right.bind (run row27489Orientation.signs 6 0x769076407620609496706072)) = box27489_0_gram11_run0 := by decide +kernel

private theorem box27489_0_gram11_run : box27489_0_gram1_right.bind (run row27489Orientation.signs 6 0x769076407620609496706072) = box27489_0_gram11_run0 :=
  box27489_0_gram11_run0_eq

def box27489_0_gram11 : Tree 12 := .close 6 0x769076407620609496706072
private theorem box27489_0_gram11_checked : box27489_0_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_0_gram11_run (by decide +kernel)

def box27489_0_gram1 : Tree 12 := .split 3 0xa78170417621 0 7 (80447676064664) box27489_0_gram2 box27489_0_gram11
private theorem box27489_0_gram1_checked : box27489_0_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_0_gram1_run box27489_0_gram1_left_eq box27489_0_gram1_right_eq box27489_0_gram2_checked box27489_0_gram11_checked

private def box27489_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram0_right.bind (run row27489Orientation.signs 5 0x70626094967191747641))).map Grid.toRows)
private def box27489_0_gram12_run0 : Option (Grid 12) := box27489_0_gram12_run0Rows.map Grid.ofRows
private theorem box27489_0_gram12_run0_eq : (box27489_0_gram0_right.bind (run row27489Orientation.signs 5 0x70626094967191747641)) = box27489_0_gram12_run0 := by decide +kernel

private theorem box27489_0_gram12_run : box27489_0_gram0_right.bind (run row27489Orientation.signs 5 0x70626094967191747641) = box27489_0_gram12_run0 :=
  box27489_0_gram12_run0_eq

private def box27489_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram12_run0 0 0 0 7 (82345402758725) false).map Grid.toRows)
private def box27489_0_gram12_left : Option (Grid 12) := box27489_0_gram12_leftRows.map Grid.ofRows
private theorem box27489_0_gram12_left_eq : splitChild? row27489Orientation.signs box27489_0_gram12_run0 0 0 0 7 (82345402758725) false = box27489_0_gram12_left := by decide +kernel

private def box27489_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram12_run0 0 0 0 7 (82345402758725) true).map Grid.toRows)
private def box27489_0_gram12_right : Option (Grid 12) := box27489_0_gram12_rightRows.map Grid.ofRows
private theorem box27489_0_gram12_right_eq : splitChild? row27489Orientation.signs box27489_0_gram12_run0 0 0 0 7 (82345402758725) true = box27489_0_gram12_right := by decide +kernel

private def box27489_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram12_left.bind (run row27489Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box27489_0_gram13_run0 : Option (Grid 12) := box27489_0_gram13_run0Rows.map Grid.ofRows
private theorem box27489_0_gram13_run0_eq : (box27489_0_gram12_left.bind (run row27489Orientation.signs 2 0x32102160)) = box27489_0_gram13_run0 := by decide +kernel

private theorem box27489_0_gram13_run : box27489_0_gram12_left.bind (run row27489Orientation.signs 2 0x32102160) = box27489_0_gram13_run0 :=
  box27489_0_gram13_run0_eq

private def box27489_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram13_run0 0 0 1 7 (-64902393225976) false).map Grid.toRows)
private def box27489_0_gram13_left : Option (Grid 12) := box27489_0_gram13_leftRows.map Grid.ofRows
private theorem box27489_0_gram13_left_eq : splitChild? row27489Orientation.signs box27489_0_gram13_run0 0 0 1 7 (-64902393225976) false = box27489_0_gram13_left := by decide +kernel

private def box27489_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram13_run0 0 0 1 7 (-64902393225976) true).map Grid.toRows)
private def box27489_0_gram13_right : Option (Grid 12) := box27489_0_gram13_rightRows.map Grid.ofRows
private theorem box27489_0_gram13_right_eq : splitChild? row27489Orientation.signs box27489_0_gram13_run0 0 0 1 7 (-64902393225976) true = box27489_0_gram13_right := by decide +kernel

private def box27489_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram13_left.bind (run row27489Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27489_0_gram14_run0 : Option (Grid 12) := box27489_0_gram14_run0Rows.map Grid.ofRows
private theorem box27489_0_gram14_run0_eq : (box27489_0_gram13_left.bind (run row27489Orientation.signs 1 0x5471)) = box27489_0_gram14_run0 := by decide +kernel

private theorem box27489_0_gram14_run : box27489_0_gram13_left.bind (run row27489Orientation.signs 1 0x5471) = box27489_0_gram14_run0 :=
  box27489_0_gram14_run0_eq

private def box27489_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram14_run0 0 0 0 7 (47977640416317) false).map Grid.toRows)
private def box27489_0_gram14_left : Option (Grid 12) := box27489_0_gram14_leftRows.map Grid.ofRows
private theorem box27489_0_gram14_left_eq : splitChild? row27489Orientation.signs box27489_0_gram14_run0 0 0 0 7 (47977640416317) false = box27489_0_gram14_left := by decide +kernel

private def box27489_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram14_run0 0 0 0 7 (47977640416317) true).map Grid.toRows)
private def box27489_0_gram14_right : Option (Grid 12) := box27489_0_gram14_rightRows.map Grid.ofRows
private theorem box27489_0_gram14_right_eq : splitChild? row27489Orientation.signs box27489_0_gram14_run0 0 0 0 7 (47977640416317) true = box27489_0_gram14_right := by decide +kernel

private def box27489_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram14_left.bind (run row27489Orientation.signs 3 0x312032707310))).map Grid.toRows)
private def box27489_0_gram15_run0 : Option (Grid 12) := box27489_0_gram15_run0Rows.map Grid.ofRows
private theorem box27489_0_gram15_run0_eq : (box27489_0_gram14_left.bind (run row27489Orientation.signs 3 0x312032707310)) = box27489_0_gram15_run0 := by decide +kernel

private theorem box27489_0_gram15_run : box27489_0_gram14_left.bind (run row27489Orientation.signs 3 0x312032707310) = box27489_0_gram15_run0 :=
  box27489_0_gram15_run0_eq

def box27489_0_gram15 : Tree 12 := .close 3 0x312032707310
private theorem box27489_0_gram15_checked : box27489_0_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27489_0_gram15_run (by decide +kernel)

private def box27489_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram14_right.bind (run row27489Orientation.signs 20 0x50973295976495419264916496704276917661747620607276406094967076206094607296717620))).map Grid.toRows)
private def box27489_0_gram16_run0 : Option (Grid 12) := box27489_0_gram16_run0Rows.map Grid.ofRows
private theorem box27489_0_gram16_run0_eq : (box27489_0_gram14_right.bind (run row27489Orientation.signs 20 0x50973295976495419264916496704276917661747620607276406094967076206094607296717620)) = box27489_0_gram16_run0 := by decide +kernel

private theorem box27489_0_gram16_run : box27489_0_gram14_right.bind (run row27489Orientation.signs 20 0x50973295976495419264916496704276917661747620607276406094967076206094607296717620) = box27489_0_gram16_run0 :=
  box27489_0_gram16_run0_eq

private def box27489_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram16_run0 0 0 1 7 (-88111547529221) false).map Grid.toRows)
private def box27489_0_gram16_left : Option (Grid 12) := box27489_0_gram16_leftRows.map Grid.ofRows
private theorem box27489_0_gram16_left_eq : splitChild? row27489Orientation.signs box27489_0_gram16_run0 0 0 1 7 (-88111547529221) false = box27489_0_gram16_left := by decide +kernel

private def box27489_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_0_gram16_run0 0 0 1 7 (-88111547529221) true).map Grid.toRows)
private def box27489_0_gram16_right : Option (Grid 12) := box27489_0_gram16_rightRows.map Grid.ofRows
private theorem box27489_0_gram16_right_eq : splitChild? row27489Orientation.signs box27489_0_gram16_run0 0 0 1 7 (-88111547529221) true = box27489_0_gram16_right := by decide +kernel

private def box27489_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram16_left.bind (run row27489Orientation.signs 7 0x7062764161206094405154715071))).map Grid.toRows)
private def box27489_0_gram17_run0 : Option (Grid 12) := box27489_0_gram17_run0Rows.map Grid.ofRows
private theorem box27489_0_gram17_run0_eq : (box27489_0_gram16_left.bind (run row27489Orientation.signs 7 0x7062764161206094405154715071)) = box27489_0_gram17_run0 := by decide +kernel

private theorem box27489_0_gram17_run : box27489_0_gram16_left.bind (run row27489Orientation.signs 7 0x7062764161206094405154715071) = box27489_0_gram17_run0 :=
  box27489_0_gram17_run0_eq

def box27489_0_gram17 : Tree 12 := .close 7 0x7062764161206094405154715071
private theorem box27489_0_gram17_checked : box27489_0_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box27489_0_gram17_run (by decide +kernel)

private def box27489_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram16_right.bind (run row27489Orientation.signs 7 0x7610709660727641762121702130))).map Grid.toRows)
private def box27489_0_gram18_run0 : Option (Grid 12) := box27489_0_gram18_run0Rows.map Grid.ofRows
private theorem box27489_0_gram18_run0_eq : (box27489_0_gram16_right.bind (run row27489Orientation.signs 7 0x7610709660727641762121702130)) = box27489_0_gram18_run0 := by decide +kernel

private theorem box27489_0_gram18_run : box27489_0_gram16_right.bind (run row27489Orientation.signs 7 0x7610709660727641762121702130) = box27489_0_gram18_run0 :=
  box27489_0_gram18_run0_eq

def box27489_0_gram18 : Tree 12 := .close 7 0x7610709660727641762121702130
private theorem box27489_0_gram18_checked : box27489_0_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box27489_0_gram18_run (by decide +kernel)

def box27489_0_gram16 : Tree 12 := .split 20 0x50973295976495419264916496704276917661747620607276406094967076206094607296717620 1 7 (-88111547529221) box27489_0_gram17 box27489_0_gram18
private theorem box27489_0_gram16_checked : box27489_0_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box27489_0_gram16_run box27489_0_gram16_left_eq box27489_0_gram16_right_eq box27489_0_gram17_checked box27489_0_gram18_checked

def box27489_0_gram14 : Tree 12 := .split 1 0x5471 0 7 (47977640416317) box27489_0_gram15 box27489_0_gram16
private theorem box27489_0_gram14_checked : box27489_0_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box27489_0_gram14_run box27489_0_gram14_left_eq box27489_0_gram14_right_eq box27489_0_gram15_checked box27489_0_gram16_checked

private def box27489_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram13_right.bind (run row27489Orientation.signs 5 0x76212130764132707310))).map Grid.toRows)
private def box27489_0_gram19_run0 : Option (Grid 12) := box27489_0_gram19_run0Rows.map Grid.ofRows
private theorem box27489_0_gram19_run0_eq : (box27489_0_gram13_right.bind (run row27489Orientation.signs 5 0x76212130764132707310)) = box27489_0_gram19_run0 := by decide +kernel

private theorem box27489_0_gram19_run : box27489_0_gram13_right.bind (run row27489Orientation.signs 5 0x76212130764132707310) = box27489_0_gram19_run0 :=
  box27489_0_gram19_run0_eq

def box27489_0_gram19 : Tree 12 := .close 5 0x76212130764132707310
private theorem box27489_0_gram19_checked : box27489_0_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_0_gram19_run (by decide +kernel)

def box27489_0_gram13 : Tree 12 := .split 2 0x32102160 1 7 (-64902393225976) box27489_0_gram14 box27489_0_gram19
private theorem box27489_0_gram13_checked : box27489_0_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_0_gram13_run box27489_0_gram13_left_eq box27489_0_gram13_right_eq box27489_0_gram14_checked box27489_0_gram19_checked

private def box27489_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_0_gram12_right.bind (run row27489Orientation.signs 10 0x7690967097607620609460727062967176407620))).map Grid.toRows)
private def box27489_0_gram20_run0 : Option (Grid 12) := box27489_0_gram20_run0Rows.map Grid.ofRows
private theorem box27489_0_gram20_run0_eq : (box27489_0_gram12_right.bind (run row27489Orientation.signs 10 0x7690967097607620609460727062967176407620)) = box27489_0_gram20_run0 := by decide +kernel

private theorem box27489_0_gram20_run : box27489_0_gram12_right.bind (run row27489Orientation.signs 10 0x7690967097607620609460727062967176407620) = box27489_0_gram20_run0 :=
  box27489_0_gram20_run0_eq

def box27489_0_gram20 : Tree 12 := .close 10 0x7690967097607620609460727062967176407620
private theorem box27489_0_gram20_checked : box27489_0_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27489_0_gram20_run (by decide +kernel)

def box27489_0_gram12 : Tree 12 := .split 5 0x70626094967191747641 0 7 (82345402758725) box27489_0_gram13 box27489_0_gram20
private theorem box27489_0_gram12_checked : box27489_0_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_0_gram12_run box27489_0_gram12_left_eq box27489_0_gram12_right_eq box27489_0_gram13_checked box27489_0_gram20_checked

def box27489_0_gram0 : Tree 12 := .split 0 0x0 1 7 (-111320701832466) box27489_0_gram1 box27489_0_gram12
private theorem box27489_0_gram0_checked : box27489_0_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_0_start = true :=
  Tree.checkToFrom_split_eq box27489_0_gram0_run box27489_0_gram0_left_eq box27489_0_gram0_right_eq box27489_0_gram1_checked box27489_0_gram12_checked

def box27489_0 : CoherenceTree 12 := .box box27489_0_gram0

theorem box27489_0_checked : box27489_0.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27489_0_gram0)
    box27489_0_start_eq box27489_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
