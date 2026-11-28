module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box13218_10_start : Option (Grid 12) := box13218_10_startRows.map Grid.ofRows
private theorem box13218_10_start_eq : (some (angleStart row13218Pattern row13218Cuts (207482242207841, 207851678114774))) = box13218_10_start := by decide +kernel

private def box13218_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_start.bind (run row13218Orientation.signs 8 0x21308496b29564a387636592a0623260))).map Grid.toRows)
private def box13218_10_gram0_run0 : Option (Grid 12) := box13218_10_gram0_run0Rows.map Grid.ofRows
private theorem box13218_10_gram0_run0_eq : (box13218_10_start.bind (run row13218Orientation.signs 8 0x21308496b29564a387636592a0623260)) = box13218_10_gram0_run0 := by decide +kernel

private theorem box13218_10_gram0_run : box13218_10_start.bind (run row13218Orientation.signs 8 0x21308496b29564a387636592a0623260) = box13218_10_gram0_run0 :=
  box13218_10_gram0_run0_eq

private def box13218_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram0_run0 0 0 1 8 (118224929257558) false).map Grid.toRows)
private def box13218_10_gram0_left : Option (Grid 12) := box13218_10_gram0_leftRows.map Grid.ofRows
private theorem box13218_10_gram0_left_eq : splitChild? row13218Orientation.signs box13218_10_gram0_run0 0 0 1 8 (118224929257558) false = box13218_10_gram0_left := by decide +kernel

private def box13218_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram0_run0 0 0 1 8 (118224929257558) true).map Grid.toRows)
private def box13218_10_gram0_right : Option (Grid 12) := box13218_10_gram0_rightRows.map Grid.ofRows
private theorem box13218_10_gram0_right_eq : splitChild? row13218Orientation.signs box13218_10_gram0_run0 0 0 1 8 (118224929257558) true = box13218_10_gram0_right := by decide +kernel

private theorem box13218_10_gram1_run : box13218_10_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_10_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_10_gram0_left

private def box13218_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram0_left 0 0 1 9 (130912777652836) false).map Grid.toRows)
private def box13218_10_gram1_left : Option (Grid 12) := box13218_10_gram1_leftRows.map Grid.ofRows
private theorem box13218_10_gram1_left_eq : splitChild? row13218Orientation.signs box13218_10_gram0_left 0 0 1 9 (130912777652836) false = box13218_10_gram1_left := by decide +kernel

private def box13218_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram0_left 0 0 1 9 (130912777652836) true).map Grid.toRows)
private def box13218_10_gram1_right : Option (Grid 12) := box13218_10_gram1_rightRows.map Grid.ofRows
private theorem box13218_10_gram1_right_eq : splitChild? row13218Orientation.signs box13218_10_gram0_left 0 0 1 9 (130912777652836) true = box13218_10_gram1_right := by decide +kernel

private def box13218_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram1_left.bind (run row13218Orientation.signs 4 0xb9212130321021b9))).map Grid.toRows)
private def box13218_10_gram2_run0 : Option (Grid 12) := box13218_10_gram2_run0Rows.map Grid.ofRows
private theorem box13218_10_gram2_run0_eq : (box13218_10_gram1_left.bind (run row13218Orientation.signs 4 0xb9212130321021b9)) = box13218_10_gram2_run0 := by decide +kernel

private theorem box13218_10_gram2_run : box13218_10_gram1_left.bind (run row13218Orientation.signs 4 0xb9212130321021b9) = box13218_10_gram2_run0 :=
  box13218_10_gram2_run0_eq

def box13218_10_gram2 : Tree 12 := .close 4 0xb9212130321021b9
private theorem box13218_10_gram2_checked : box13218_10_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_10_gram2_run (by decide +kernel)

private theorem box13218_10_gram3_run : box13218_10_gram1_right.bind (run row13218Orientation.signs 0 0x0) = box13218_10_gram1_right :=
  run_from_zero row13218Orientation.signs 0 box13218_10_gram1_right

private def box13218_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram1_right 0 0 1 8 (73411554828950) false).map Grid.toRows)
private def box13218_10_gram3_left : Option (Grid 12) := box13218_10_gram3_leftRows.map Grid.ofRows
private theorem box13218_10_gram3_left_eq : splitChild? row13218Orientation.signs box13218_10_gram1_right 0 0 1 8 (73411554828950) false = box13218_10_gram3_left := by decide +kernel

private def box13218_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram1_right 0 0 1 8 (73411554828950) true).map Grid.toRows)
private def box13218_10_gram3_right : Option (Grid 12) := box13218_10_gram3_rightRows.map Grid.ofRows
private theorem box13218_10_gram3_right_eq : splitChild? row13218Orientation.signs box13218_10_gram1_right 0 0 1 8 (73411554828950) true = box13218_10_gram3_right := by decide +kernel

private def box13218_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram3_left.bind (run row13218Orientation.signs 24 0x918484313260431060986032904140314310403143104031431040314310403161838073a38193814381908170818731))).map Grid.toRows)
private def box13218_10_gram4_run0 : Option (Grid 12) := box13218_10_gram4_run0Rows.map Grid.ofRows
private theorem box13218_10_gram4_run0_eq : (box13218_10_gram3_left.bind (run row13218Orientation.signs 24 0x918484313260431060986032904140314310403143104031431040314310403161838073a38193814381908170818731)) = box13218_10_gram4_run0 := by decide +kernel

private theorem box13218_10_gram4_run : box13218_10_gram3_left.bind (run row13218Orientation.signs 24 0x918484313260431060986032904140314310403143104031431040314310403161838073a38193814381908170818731) = box13218_10_gram4_run0 :=
  box13218_10_gram4_run0_eq

private def box13218_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram4_run0 0 0 1 9 (166831841911730) false).map Grid.toRows)
private def box13218_10_gram4_left : Option (Grid 12) := box13218_10_gram4_leftRows.map Grid.ofRows
private theorem box13218_10_gram4_left_eq : splitChild? row13218Orientation.signs box13218_10_gram4_run0 0 0 1 9 (166831841911730) false = box13218_10_gram4_left := by decide +kernel

private def box13218_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram4_run0 0 0 1 9 (166831841911730) true).map Grid.toRows)
private def box13218_10_gram4_right : Option (Grid 12) := box13218_10_gram4_rightRows.map Grid.ofRows
private theorem box13218_10_gram4_right_eq : splitChild? row13218Orientation.signs box13218_10_gram4_run0 0 0 1 9 (166831841911730) true = box13218_10_gram4_right := by decide +kernel

private def box13218_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram4_left.bind (run row13218Orientation.signs 24 0x321021a6a194a263a291a981a381a8613261a2319231932121306120321021b961986098a194b1926032a98190412130))).map Grid.toRows)
private def box13218_10_gram5_run0 : Option (Grid 12) := box13218_10_gram5_run0Rows.map Grid.ofRows
private theorem box13218_10_gram5_run0_eq : (box13218_10_gram4_left.bind (run row13218Orientation.signs 24 0x321021a6a194a263a291a981a381a8613261a2319231932121306120321021b961986098a194b1926032a98190412130)) = box13218_10_gram5_run0 := by decide +kernel

private theorem box13218_10_gram5_run : box13218_10_gram4_left.bind (run row13218Orientation.signs 24 0x321021a6a194a263a291a981a381a8613261a2319231932121306120321021b961986098a194b1926032a98190412130) = box13218_10_gram5_run0 :=
  box13218_10_gram5_run0_eq

def box13218_10_gram5 : Tree 12 := .close 24 0x321021a6a194a263a291a981a381a8613261a2319231932121306120321021b961986098a194b1926032a98190412130
private theorem box13218_10_gram5_checked : box13218_10_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_10_gram5_run (by decide +kernel)

private def box13218_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram4_right.bind (run row13218Orientation.signs 32 0x60323261603121306120321021b96398609891848073876360329381903184903260b140213063986098b0a78194918480738763ba43b092b052603293814381a081908170814081903184903260639860988194a18491848073876350925062603293814081903184903260639860988194918484919381908190314031))).map Grid.toRows)
private def box13218_10_gram6_run0 : Option (Grid 12) := box13218_10_gram6_run0Rows.map Grid.ofRows
private theorem box13218_10_gram6_run0_eq : (box13218_10_gram4_right.bind (run row13218Orientation.signs 32 0x60323261603121306120321021b96398609891848073876360329381903184903260b140213063986098b0a78194918480738763ba43b092b052603293814381a081908170814081903184903260639860988194a18491848073876350925062603293814081903184903260639860988194918484919381908190314031)) = box13218_10_gram6_run0 := by decide +kernel

private def box13218_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram6_run0.bind (run row13218Orientation.signs 31 0x60323261603121306120321021b96398609891848073876360329381903184903260b140213063986098b0a78194918480738763ba43b092b05260329381))).map Grid.toRows)
private def box13218_10_gram6_run32 : Option (Grid 12) := box13218_10_gram6_run32Rows.map Grid.ofRows
private theorem box13218_10_gram6_run32_eq : (box13218_10_gram6_run0.bind (run row13218Orientation.signs 31 0x60323261603121306120321021b96398609891848073876360329381903184903260b140213063986098b0a78194918480738763ba43b092b05260329381)) = box13218_10_gram6_run32 := by decide +kernel

private theorem box13218_10_gram6_run : box13218_10_gram4_right.bind (run row13218Orientation.signs 63 0x60323261603121306120321021b96398609891848073876360329381903184903260b140213063986098b0a78194918480738763ba43b092b052603293814381a081908170814081903184903260639860988194a18491848073876350925062603293814081903184903260639860988194918484919381908190314031) = box13218_10_gram6_run32 :=
  run_from_eq row13218Orientation.signs 32 31 0x60323261603121306120321021b96398609891848073876360329381903184903260b140213063986098b0a78194918480738763ba43b092b052603293814381a081908170814081903184903260639860988194a18491848073876350925062603293814081903184903260639860988194918484919381908190314031 box13218_10_gram6_run0_eq (box13218_10_gram6_run32_eq)

def box13218_10_gram6 : Tree 12 := .close 63 0x60323261603121306120321021b96398609891848073876360329381903184903260b140213063986098b0a78194918480738763ba43b092b052603293814381a081908170814081903184903260639860988194a18491848073876350925062603293814081903184903260639860988194918484919381908190314031
private theorem box13218_10_gram6_checked : box13218_10_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box13218_10_gram6_run (by decide +kernel)

def box13218_10_gram4 : Tree 12 := .split 24 0x918484313260431060986032904140314310403143104031431040314310403161838073a38193814381908170818731 1 9 (166831841911730) box13218_10_gram5 box13218_10_gram6
private theorem box13218_10_gram4_checked : box13218_10_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_10_gram4_run box13218_10_gram4_left_eq box13218_10_gram4_right_eq box13218_10_gram5_checked box13218_10_gram6_checked

private def box13218_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram3_right.bind (run row13218Orientation.signs 7 0x213032606032603161a861988031))).map Grid.toRows)
private def box13218_10_gram7_run0 : Option (Grid 12) := box13218_10_gram7_run0Rows.map Grid.ofRows
private theorem box13218_10_gram7_run0_eq : (box13218_10_gram3_right.bind (run row13218Orientation.signs 7 0x213032606032603161a861988031)) = box13218_10_gram7_run0 := by decide +kernel

private theorem box13218_10_gram7_run : box13218_10_gram3_right.bind (run row13218Orientation.signs 7 0x213032606032603161a861988031) = box13218_10_gram7_run0 :=
  box13218_10_gram7_run0_eq

private def box13218_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram7_run0 0 0 1 9 (169382227883805) false).map Grid.toRows)
private def box13218_10_gram7_left : Option (Grid 12) := box13218_10_gram7_leftRows.map Grid.ofRows
private theorem box13218_10_gram7_left_eq : splitChild? row13218Orientation.signs box13218_10_gram7_run0 0 0 1 9 (169382227883805) false = box13218_10_gram7_left := by decide +kernel

private def box13218_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram7_run0 0 0 1 9 (169382227883805) true).map Grid.toRows)
private def box13218_10_gram7_right : Option (Grid 12) := box13218_10_gram7_rightRows.map Grid.ofRows
private theorem box13218_10_gram7_right_eq : splitChild? row13218Orientation.signs box13218_10_gram7_run0 0 0 1 9 (169382227883805) true = box13218_10_gram7_right := by decide +kernel

private def box13218_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram7_left.bind (run row13218Orientation.signs 19 0xb320b310321021b9b09590b2b1925092b052b04190312130321021b9b1925092938190819031))).map Grid.toRows)
private def box13218_10_gram8_run0 : Option (Grid 12) := box13218_10_gram8_run0Rows.map Grid.ofRows
private theorem box13218_10_gram8_run0_eq : (box13218_10_gram7_left.bind (run row13218Orientation.signs 19 0xb320b310321021b9b09590b2b1925092b052b04190312130321021b9b1925092938190819031)) = box13218_10_gram8_run0 := by decide +kernel

private theorem box13218_10_gram8_run : box13218_10_gram7_left.bind (run row13218Orientation.signs 19 0xb320b310321021b9b09590b2b1925092b052b04190312130321021b9b1925092938190819031) = box13218_10_gram8_run0 :=
  box13218_10_gram8_run0_eq

def box13218_10_gram8 : Tree 12 := .close 19 0xb320b310321021b9b09590b2b1925092b052b04190312130321021b9b1925092938190819031
private theorem box13218_10_gram8_checked : box13218_10_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box13218_10_gram8_run (by decide +kernel)

private def box13218_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram7_right.bind (run row13218Orientation.signs 5 0x60986032903184919381))).map Grid.toRows)
private def box13218_10_gram9_run0 : Option (Grid 12) := box13218_10_gram9_run0Rows.map Grid.ofRows
private theorem box13218_10_gram9_run0_eq : (box13218_10_gram7_right.bind (run row13218Orientation.signs 5 0x60986032903184919381)) = box13218_10_gram9_run0 := by decide +kernel

private theorem box13218_10_gram9_run : box13218_10_gram7_right.bind (run row13218Orientation.signs 5 0x60986032903184919381) = box13218_10_gram9_run0 :=
  box13218_10_gram9_run0_eq

private def box13218_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram9_run0 0 0 1 8 (95818242043254) false).map Grid.toRows)
private def box13218_10_gram9_left : Option (Grid 12) := box13218_10_gram9_leftRows.map Grid.ofRows
private theorem box13218_10_gram9_left_eq : splitChild? row13218Orientation.signs box13218_10_gram9_run0 0 0 1 8 (95818242043254) false = box13218_10_gram9_left := by decide +kernel

private def box13218_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram9_run0 0 0 1 8 (95818242043254) true).map Grid.toRows)
private def box13218_10_gram9_right : Option (Grid 12) := box13218_10_gram9_rightRows.map Grid.ofRows
private theorem box13218_10_gram9_right_eq : splitChild? row13218Orientation.signs box13218_10_gram9_run0 0 0 1 8 (95818242043254) true = box13218_10_gram9_right := by decide +kernel

private def box13218_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram9_left.bind (run row13218Orientation.signs 25 0x326121306120321021a6a18484906180a260a230213060989086a0846032408184903260619860989086a381908140818031))).map Grid.toRows)
private def box13218_10_gram10_run0 : Option (Grid 12) := box13218_10_gram10_run0Rows.map Grid.ofRows
private theorem box13218_10_gram10_run0_eq : (box13218_10_gram9_left.bind (run row13218Orientation.signs 25 0x326121306120321021a6a18484906180a260a230213060989086a0846032408184903260619860989086a381908140818031)) = box13218_10_gram10_run0 := by decide +kernel

private theorem box13218_10_gram10_run : box13218_10_gram9_left.bind (run row13218Orientation.signs 25 0x326121306120321021a6a18484906180a260a230213060989086a0846032408184903260619860989086a381908140818031) = box13218_10_gram10_run0 :=
  box13218_10_gram10_run0_eq

def box13218_10_gram10 : Tree 12 := .close 25 0x326121306120321021a6a18484906180a260a230213060989086a0846032408184903260619860989086a381908140818031
private theorem box13218_10_gram10_checked : box13218_10_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box13218_10_gram10_run (by decide +kernel)

private def box13218_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram9_right.bind (run row13218Orientation.signs 13 0x2160213032102163603232606130632061986098908690818031))).map Grid.toRows)
private def box13218_10_gram11_run0 : Option (Grid 12) := box13218_10_gram11_run0Rows.map Grid.ofRows
private theorem box13218_10_gram11_run0_eq : (box13218_10_gram9_right.bind (run row13218Orientation.signs 13 0x2160213032102163603232606130632061986098908690818031)) = box13218_10_gram11_run0 := by decide +kernel

private theorem box13218_10_gram11_run : box13218_10_gram9_right.bind (run row13218Orientation.signs 13 0x2160213032102163603232606130632061986098908690818031) = box13218_10_gram11_run0 :=
  box13218_10_gram11_run0_eq

def box13218_10_gram11 : Tree 12 := .close 13 0x2160213032102163603232606130632061986098908690818031
private theorem box13218_10_gram11_checked : box13218_10_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box13218_10_gram11_run (by decide +kernel)

def box13218_10_gram9 : Tree 12 := .split 5 0x60986032903184919381 1 8 (95818242043254) box13218_10_gram10 box13218_10_gram11
private theorem box13218_10_gram9_checked : box13218_10_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box13218_10_gram9_run box13218_10_gram9_left_eq box13218_10_gram9_right_eq box13218_10_gram10_checked box13218_10_gram11_checked

def box13218_10_gram7 : Tree 12 := .split 7 0x213032606032603161a861988031 1 9 (169382227883805) box13218_10_gram8 box13218_10_gram9
private theorem box13218_10_gram7_checked : box13218_10_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_10_gram7_run box13218_10_gram7_left_eq box13218_10_gram7_right_eq box13218_10_gram8_checked box13218_10_gram9_checked

def box13218_10_gram3 : Tree 12 := .split 0 0x0 1 8 (73411554828950) box13218_10_gram4 box13218_10_gram7
private theorem box13218_10_gram3_checked : box13218_10_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_10_gram3_run box13218_10_gram3_left_eq box13218_10_gram3_right_eq box13218_10_gram4_checked box13218_10_gram7_checked

def box13218_10_gram1 : Tree 12 := .split 0 0x0 1 9 (130912777652836) box13218_10_gram2 box13218_10_gram3
private theorem box13218_10_gram1_checked : box13218_10_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_10_gram1_run box13218_10_gram1_left_eq box13218_10_gram1_right_eq box13218_10_gram2_checked box13218_10_gram3_checked

private theorem box13218_10_gram12_run : box13218_10_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_10_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_10_gram0_right

private def box13218_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram0_right 0 0 1 9 (130912777652836) false).map Grid.toRows)
private def box13218_10_gram12_left : Option (Grid 12) := box13218_10_gram12_leftRows.map Grid.ofRows
private theorem box13218_10_gram12_left_eq : splitChild? row13218Orientation.signs box13218_10_gram0_right 0 0 1 9 (130912777652836) false = box13218_10_gram12_left := by decide +kernel

private def box13218_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram0_right 0 0 1 9 (130912777652836) true).map Grid.toRows)
private def box13218_10_gram12_right : Option (Grid 12) := box13218_10_gram12_rightRows.map Grid.ofRows
private theorem box13218_10_gram12_right_eq : splitChild? row13218Orientation.signs box13218_10_gram0_right 0 0 1 9 (130912777652836) true = box13218_10_gram12_right := by decide +kernel

private def box13218_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram12_left.bind (run row13218Orientation.signs 7 0x95212130321021b9519851b4b192))).map Grid.toRows)
private def box13218_10_gram13_run0 : Option (Grid 12) := box13218_10_gram13_run0Rows.map Grid.ofRows
private theorem box13218_10_gram13_run0_eq : (box13218_10_gram12_left.bind (run row13218Orientation.signs 7 0x95212130321021b9519851b4b192)) = box13218_10_gram13_run0 := by decide +kernel

private theorem box13218_10_gram13_run : box13218_10_gram12_left.bind (run row13218Orientation.signs 7 0x95212130321021b9519851b4b192) = box13218_10_gram13_run0 :=
  box13218_10_gram13_run0_eq

def box13218_10_gram13 : Tree 12 := .close 7 0x95212130321021b9519851b4b192
private theorem box13218_10_gram13_checked : box13218_10_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box13218_10_gram13_run (by decide +kernel)

private theorem box13218_10_gram14_run : box13218_10_gram12_right.bind (run row13218Orientation.signs 0 0x0) = box13218_10_gram12_right :=
  run_from_zero row13218Orientation.signs 0 box13218_10_gram12_right

private def box13218_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram12_right 0 0 1 8 (163038303686166) false).map Grid.toRows)
private def box13218_10_gram14_left : Option (Grid 12) := box13218_10_gram14_leftRows.map Grid.ofRows
private theorem box13218_10_gram14_left_eq : splitChild? row13218Orientation.signs box13218_10_gram12_right 0 0 1 8 (163038303686166) false = box13218_10_gram14_left := by decide +kernel

private def box13218_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram12_right 0 0 1 8 (163038303686166) true).map Grid.toRows)
private def box13218_10_gram14_right : Option (Grid 12) := box13218_10_gram14_rightRows.map Grid.ofRows
private theorem box13218_10_gram14_right_eq : splitChild? row13218Orientation.signs box13218_10_gram12_right 0 0 1 8 (163038303686166) true = box13218_10_gram14_right := by decide +kernel

private theorem box13218_10_gram15_run : box13218_10_gram14_left.bind (run row13218Orientation.signs 0 0x0) = box13218_10_gram14_left :=
  run_from_zero row13218Orientation.signs 0 box13218_10_gram14_left

private def box13218_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram14_left 0 0 1 9 (169382227883805) false).map Grid.toRows)
private def box13218_10_gram15_left : Option (Grid 12) := box13218_10_gram15_leftRows.map Grid.ofRows
private theorem box13218_10_gram15_left_eq : splitChild? row13218Orientation.signs box13218_10_gram14_left 0 0 1 9 (169382227883805) false = box13218_10_gram15_left := by decide +kernel

private def box13218_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram14_left 0 0 1 9 (169382227883805) true).map Grid.toRows)
private def box13218_10_gram15_right : Option (Grid 12) := box13218_10_gram15_rightRows.map Grid.ofRows
private theorem box13218_10_gram15_right_eq : splitChild? row13218Orientation.signs box13218_10_gram14_left 0 0 1 9 (169382227883805) true = box13218_10_gram15_right := by decide +kernel

private def box13218_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram15_left.bind (run row13218Orientation.signs 8 0x10b3b392b1922130321021b9b1929381))).map Grid.toRows)
private def box13218_10_gram16_run0 : Option (Grid 12) := box13218_10_gram16_run0Rows.map Grid.ofRows
private theorem box13218_10_gram16_run0_eq : (box13218_10_gram15_left.bind (run row13218Orientation.signs 8 0x10b3b392b1922130321021b9b1929381)) = box13218_10_gram16_run0 := by decide +kernel

private theorem box13218_10_gram16_run : box13218_10_gram15_left.bind (run row13218Orientation.signs 8 0x10b3b392b1922130321021b9b1929381) = box13218_10_gram16_run0 :=
  box13218_10_gram16_run0_eq

def box13218_10_gram16 : Tree 12 := .close 8 0x10b3b392b1922130321021b9b1929381
private theorem box13218_10_gram16_checked : box13218_10_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box13218_10_gram16_run (by decide +kernel)

private def box13218_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram15_right.bind (run row13218Orientation.signs 7 0x6032326060329031603161989341))).map Grid.toRows)
private def box13218_10_gram17_run0 : Option (Grid 12) := box13218_10_gram17_run0Rows.map Grid.ofRows
private theorem box13218_10_gram17_run0_eq : (box13218_10_gram15_right.bind (run row13218Orientation.signs 7 0x6032326060329031603161989341)) = box13218_10_gram17_run0 := by decide +kernel

private theorem box13218_10_gram17_run : box13218_10_gram15_right.bind (run row13218Orientation.signs 7 0x6032326060329031603161989341) = box13218_10_gram17_run0 :=
  box13218_10_gram17_run0_eq

private def box13218_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram17_run0 0 0 1 8 (140631616471862) false).map Grid.toRows)
private def box13218_10_gram17_left : Option (Grid 12) := box13218_10_gram17_leftRows.map Grid.ofRows
private theorem box13218_10_gram17_left_eq : splitChild? row13218Orientation.signs box13218_10_gram17_run0 0 0 1 8 (140631616471862) false = box13218_10_gram17_left := by decide +kernel

private def box13218_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram17_run0 0 0 1 8 (140631616471862) true).map Grid.toRows)
private def box13218_10_gram17_right : Option (Grid 12) := box13218_10_gram17_rightRows.map Grid.ofRows
private theorem box13218_10_gram17_right_eq : splitChild? row13218Orientation.signs box13218_10_gram17_run0 0 0 1 8 (140631616471862) true = box13218_10_gram17_right := by decide +kernel

private def box13218_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram17_left.bind (run row13218Orientation.signs 12 0x613063206032603132606130632061986098908690818031))).map Grid.toRows)
private def box13218_10_gram18_run0 : Option (Grid 12) := box13218_10_gram18_run0Rows.map Grid.ofRows
private theorem box13218_10_gram18_run0_eq : (box13218_10_gram17_left.bind (run row13218Orientation.signs 12 0x613063206032603132606130632061986098908690818031)) = box13218_10_gram18_run0 := by decide +kernel

private theorem box13218_10_gram18_run : box13218_10_gram17_left.bind (run row13218Orientation.signs 12 0x613063206032603132606130632061986098908690818031) = box13218_10_gram18_run0 :=
  box13218_10_gram18_run0_eq

def box13218_10_gram18 : Tree 12 := .close 12 0x613063206032603132606130632061986098908690818031
private theorem box13218_10_gram18_checked : box13218_10_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box13218_10_gram18_run (by decide +kernel)

private def box13218_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram17_right.bind (run row13218Orientation.signs 16 0x6321213032102163326061302130632060989086603232606198609890818031))).map Grid.toRows)
private def box13218_10_gram19_run0 : Option (Grid 12) := box13218_10_gram19_run0Rows.map Grid.ofRows
private theorem box13218_10_gram19_run0_eq : (box13218_10_gram17_right.bind (run row13218Orientation.signs 16 0x6321213032102163326061302130632060989086603232606198609890818031)) = box13218_10_gram19_run0 := by decide +kernel

private theorem box13218_10_gram19_run : box13218_10_gram17_right.bind (run row13218Orientation.signs 16 0x6321213032102163326061302130632060989086603232606198609890818031) = box13218_10_gram19_run0 :=
  box13218_10_gram19_run0_eq

def box13218_10_gram19 : Tree 12 := .close 16 0x6321213032102163326061302130632060989086603232606198609890818031
private theorem box13218_10_gram19_checked : box13218_10_gram19.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box13218_10_gram19_run (by decide +kernel)

def box13218_10_gram17 : Tree 12 := .split 7 0x6032326060329031603161989341 1 8 (140631616471862) box13218_10_gram18 box13218_10_gram19
private theorem box13218_10_gram17_checked : box13218_10_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box13218_10_gram17_run box13218_10_gram17_left_eq box13218_10_gram17_right_eq box13218_10_gram18_checked box13218_10_gram19_checked

def box13218_10_gram15 : Tree 12 := .split 0 0x0 1 9 (169382227883805) box13218_10_gram16 box13218_10_gram17
private theorem box13218_10_gram15_checked : box13218_10_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box13218_10_gram15_run box13218_10_gram15_left_eq box13218_10_gram15_right_eq box13218_10_gram16_checked box13218_10_gram17_checked

private def box13218_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram14_right.bind (run row13218Orientation.signs 32 0x72b964a861a86498639891a6a896849697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a14361603164a861a86498a89684966194a96464a86498a8968496a964763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a864988431))).map Grid.toRows)
private def box13218_10_gram20_run0 : Option (Grid 12) := box13218_10_gram20_run0Rows.map Grid.ofRows
private theorem box13218_10_gram20_run0_eq : (box13218_10_gram14_right.bind (run row13218Orientation.signs 32 0x72b964a861a86498639891a6a896849697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a14361603164a861a86498a89684966194a96464a86498a8968496a964763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a864988431)) = box13218_10_gram20_run0 := by decide +kernel

private def box13218_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram20_run0.bind (run row13218Orientation.signs 32 0x72b964a861a86498639891a6a896849697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a14361603164a861a86498a89684966194a96464a86498a8968496))).map Grid.toRows)
private def box13218_10_gram20_run32 : Option (Grid 12) := box13218_10_gram20_run32Rows.map Grid.ofRows
private theorem box13218_10_gram20_run32_eq : (box13218_10_gram20_run0.bind (run row13218Orientation.signs 32 0x72b964a861a86498639891a6a896849697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a14361603164a861a86498a89684966194a96464a86498a8968496)) = box13218_10_gram20_run32 := by decide +kernel

private def box13218_10_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram20_run32.bind (run row13218Orientation.signs 15 0x72b964a861a86498639891a6a896849697a46194a184a964936472638143))).map Grid.toRows)
private def box13218_10_gram20_run64 : Option (Grid 12) := box13218_10_gram20_run64Rows.map Grid.ofRows
private theorem box13218_10_gram20_run64_eq : (box13218_10_gram20_run32.bind (run row13218Orientation.signs 15 0x72b964a861a86498639891a6a896849697a46194a184a964936472638143)) = box13218_10_gram20_run64 := by decide +kernel

private theorem box13218_10_gram20_run : box13218_10_gram14_right.bind (run row13218Orientation.signs 79 0x72b964a861a86498639891a6a896849697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a14361603164a861a86498a89684966194a96464a86498a8968496a964763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a864988431) = box13218_10_gram20_run64 :=
  run_from_eq row13218Orientation.signs 32 47 0x72b964a861a86498639891a6a896849697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a14361603164a861a86498a89684966194a96464a86498a8968496a964763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a864988431 box13218_10_gram20_run0_eq (run_from_eq row13218Orientation.signs 32 15 0x72b964a861a86498639891a6a896849697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a14361603164a861a86498a89684966194a96464a86498a8968496 box13218_10_gram20_run32_eq (box13218_10_gram20_run64_eq))

private def box13218_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram20_run64 0 0 1 9 (183382456144390) false).map Grid.toRows)
private def box13218_10_gram20_left : Option (Grid 12) := box13218_10_gram20_leftRows.map Grid.ofRows
private theorem box13218_10_gram20_left_eq : splitChild? row13218Orientation.signs box13218_10_gram20_run64 0 0 1 9 (183382456144390) false = box13218_10_gram20_left := by decide +kernel

private def box13218_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_10_gram20_run64 0 0 1 9 (183382456144390) true).map Grid.toRows)
private def box13218_10_gram20_right : Option (Grid 12) := box13218_10_gram20_rightRows.map Grid.ofRows
private theorem box13218_10_gram20_right_eq : splitChild? row13218Orientation.signs box13218_10_gram20_run64 0 0 1 9 (183382456144390) true = box13218_10_gram20_right := by decide +kernel

private def box13218_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram20_left.bind (run row13218Orientation.signs 5 0x61a4a194649393814361))).map Grid.toRows)
private def box13218_10_gram21_run0 : Option (Grid 12) := box13218_10_gram21_run0Rows.map Grid.ofRows
private theorem box13218_10_gram21_run0_eq : (box13218_10_gram20_left.bind (run row13218Orientation.signs 5 0x61a4a194649393814361)) = box13218_10_gram21_run0 := by decide +kernel

private theorem box13218_10_gram21_run : box13218_10_gram20_left.bind (run row13218Orientation.signs 5 0x61a4a194649393814361) = box13218_10_gram21_run0 :=
  box13218_10_gram21_run0_eq

def box13218_10_gram21 : Tree 12 := .close 5 0x61a4a194649393814361
private theorem box13218_10_gram21_checked : box13218_10_gram21.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box13218_10_gram21_run (by decide +kernel)

private def box13218_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_10_gram20_right.bind (run row13218Orientation.signs 31 0x7621213072b932b7b3a7a396976372632163ba43b3929732a3819381321072b96398217697a46194a184a96493647263814376a193817461436132602130))).map Grid.toRows)
private def box13218_10_gram22_run0 : Option (Grid 12) := box13218_10_gram22_run0Rows.map Grid.ofRows
private theorem box13218_10_gram22_run0_eq : (box13218_10_gram20_right.bind (run row13218Orientation.signs 31 0x7621213072b932b7b3a7a396976372632163ba43b3929732a3819381321072b96398217697a46194a184a96493647263814376a193817461436132602130)) = box13218_10_gram22_run0 := by decide +kernel

private theorem box13218_10_gram22_run : box13218_10_gram20_right.bind (run row13218Orientation.signs 31 0x7621213072b932b7b3a7a396976372632163ba43b3929732a3819381321072b96398217697a46194a184a96493647263814376a193817461436132602130) = box13218_10_gram22_run0 :=
  box13218_10_gram22_run0_eq

def box13218_10_gram22 : Tree 12 := .close 31 0x7621213072b932b7b3a7a396976372632163ba43b3929732a3819381321072b96398217697a46194a184a96493647263814376a193817461436132602130
private theorem box13218_10_gram22_checked : box13218_10_gram22.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box13218_10_gram22_run (by decide +kernel)

def box13218_10_gram20 : Tree 12 := .split 79 0x72b964a861a86498639891a6a896849697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a14361603164a861a86498a89684966194a96464a86498a8968496a964763164a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a864988431 1 9 (183382456144390) box13218_10_gram21 box13218_10_gram22
private theorem box13218_10_gram20_checked : box13218_10_gram20.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box13218_10_gram20_run box13218_10_gram20_left_eq box13218_10_gram20_right_eq box13218_10_gram21_checked box13218_10_gram22_checked

def box13218_10_gram14 : Tree 12 := .split 0 0x0 1 8 (163038303686166) box13218_10_gram15 box13218_10_gram20
private theorem box13218_10_gram14_checked : box13218_10_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box13218_10_gram14_run box13218_10_gram14_left_eq box13218_10_gram14_right_eq box13218_10_gram15_checked box13218_10_gram20_checked

def box13218_10_gram12 : Tree 12 := .split 0 0x0 1 9 (130912777652836) box13218_10_gram13 box13218_10_gram14
private theorem box13218_10_gram12_checked : box13218_10_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_10_gram12_run box13218_10_gram12_left_eq box13218_10_gram12_right_eq box13218_10_gram13_checked box13218_10_gram14_checked

def box13218_10_gram0 : Tree 12 := .split 8 0x21308496b29564a387636592a0623260 1 8 (118224929257558) box13218_10_gram1 box13218_10_gram12
private theorem box13218_10_gram0_checked : box13218_10_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_10_start = true :=
  Tree.checkToFrom_split_eq box13218_10_gram0_run box13218_10_gram0_left_eq box13218_10_gram0_right_eq box13218_10_gram1_checked box13218_10_gram12_checked

def box13218_10 : CoherenceTree 12 := .box box13218_10_gram0

theorem box13218_10_checked : box13218_10.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13218_10_gram0)
    box13218_10_start_eq box13218_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
