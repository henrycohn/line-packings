module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box18679_0_start : Option (Grid 12) := box18679_0_startRows.map Grid.ofRows
private theorem box18679_0_start_eq : (some (angleStart row18679Pattern row18679Cuts (203787883138514, 204157319045446))) = box18679_0_start := by decide +kernel

private def box18679_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_start.bind (run row18679Orientation.signs 19 0x864282b6928486428240823032102153213032109174215321303210b4982153325143802130))).map Grid.toRows)
private def box18679_0_gram0_run0 : Option (Grid 12) := box18679_0_gram0_run0Rows.map Grid.ofRows
private theorem box18679_0_gram0_run0_eq : (box18679_0_start.bind (run row18679Orientation.signs 19 0x864282b6928486428240823032102153213032109174215321303210b4982153325143802130)) = box18679_0_gram0_run0 := by decide +kernel

private theorem box18679_0_gram0_run : box18679_0_start.bind (run row18679Orientation.signs 19 0x864282b6928486428240823032102153213032109174215321303210b4982153325143802130) = box18679_0_gram0_run0 :=
  box18679_0_gram0_run0_eq

private def box18679_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram0_run0 0 0 3 9 (-108883598559678) false).map Grid.toRows)
private def box18679_0_gram0_left : Option (Grid 12) := box18679_0_gram0_leftRows.map Grid.ofRows
private theorem box18679_0_gram0_left_eq : splitChild? row18679Orientation.signs box18679_0_gram0_run0 0 0 3 9 (-108883598559678) false = box18679_0_gram0_left := by decide +kernel

private def box18679_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram0_run0 0 0 3 9 (-108883598559678) true).map Grid.toRows)
private def box18679_0_gram0_right : Option (Grid 12) := box18679_0_gram0_rightRows.map Grid.ofRows
private theorem box18679_0_gram0_right_eq : splitChild? row18679Orientation.signs box18679_0_gram0_run0 0 0 3 9 (-108883598559678) true = box18679_0_gram0_right := by decide +kernel

private def box18679_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram0_left.bind (run row18679Orientation.signs 5 0x43212130439863979083))).map Grid.toRows)
private def box18679_0_gram1_run0 : Option (Grid 12) := box18679_0_gram1_run0Rows.map Grid.ofRows
private theorem box18679_0_gram1_run0_eq : (box18679_0_gram0_left.bind (run row18679Orientation.signs 5 0x43212130439863979083)) = box18679_0_gram1_run0 := by decide +kernel

private theorem box18679_0_gram1_run : box18679_0_gram0_left.bind (run row18679Orientation.signs 5 0x43212130439863979083) = box18679_0_gram1_run0 :=
  box18679_0_gram1_run0_eq

private def box18679_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram1_run0 0 0 3 9 (-156520458802562) false).map Grid.toRows)
private def box18679_0_gram1_left : Option (Grid 12) := box18679_0_gram1_leftRows.map Grid.ofRows
private theorem box18679_0_gram1_left_eq : splitChild? row18679Orientation.signs box18679_0_gram1_run0 0 0 3 9 (-156520458802562) false = box18679_0_gram1_left := by decide +kernel

private def box18679_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram1_run0 0 0 3 9 (-156520458802562) true).map Grid.toRows)
private def box18679_0_gram1_right : Option (Grid 12) := box18679_0_gram1_rightRows.map Grid.ofRows
private theorem box18679_0_gram1_right_eq : splitChild? row18679Orientation.signs box18679_0_gram1_run0 0 0 3 9 (-156520458802562) true = box18679_0_gram1_right := by decide +kernel

private def box18679_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram1_left.bind (run row18679Orientation.signs 10 0xb192916292b1b29192619130b198819391839083))).map Grid.toRows)
private def box18679_0_gram2_run0 : Option (Grid 12) := box18679_0_gram2_run0Rows.map Grid.ofRows
private theorem box18679_0_gram2_run0_eq : (box18679_0_gram1_left.bind (run row18679Orientation.signs 10 0xb192916292b1b29192619130b198819391839083)) = box18679_0_gram2_run0 := by decide +kernel

private theorem box18679_0_gram2_run : box18679_0_gram1_left.bind (run row18679Orientation.signs 10 0xb192916292b1b29192619130b198819391839083) = box18679_0_gram2_run0 :=
  box18679_0_gram2_run0_eq

def box18679_0_gram2 : Tree 12 := .close 10 0xb192916292b1b29192619130b198819391839083
private theorem box18679_0_gram2_checked : box18679_0_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_0_gram2_run (by decide +kernel)

private theorem box18679_0_gram3_run : box18679_0_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_0_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_0_gram1_right

private def box18679_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram1_right 0 0 3 4 (80949372308241) false).map Grid.toRows)
private def box18679_0_gram3_left : Option (Grid 12) := box18679_0_gram3_leftRows.map Grid.ofRows
private theorem box18679_0_gram3_left_eq : splitChild? row18679Orientation.signs box18679_0_gram1_right 0 0 3 4 (80949372308241) false = box18679_0_gram3_left := by decide +kernel

private def box18679_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram1_right 0 0 3 4 (80949372308241) true).map Grid.toRows)
private def box18679_0_gram3_right : Option (Grid 12) := box18679_0_gram3_rightRows.map Grid.ofRows
private theorem box18679_0_gram3_right_eq : splitChild? row18679Orientation.signs box18679_0_gram1_right 0 0 3 4 (80949372308241) true = box18679_0_gram3_right := by decide +kernel

private def box18679_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram3_left.bind (run row18679Orientation.signs 32 0xb480b420b298b09882b690848043b0626052b2914031502143802130b1989284b084608465329132b061403163214380824032402130b198b1846084215381438043913240313240))).map Grid.toRows)
private def box18679_0_gram4_run0 : Option (Grid 12) := box18679_0_gram4_run0Rows.map Grid.ofRows
private theorem box18679_0_gram4_run0_eq : (box18679_0_gram3_left.bind (run row18679Orientation.signs 32 0xb480b420b298b09882b690848043b0626052b2914031502143802130b1989284b084608465329132b061403163214380824032402130b198b1846084215381438043913240313240)) = box18679_0_gram4_run0 := by decide +kernel

private def box18679_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram4_run0.bind (run row18679Orientation.signs 4 0xb480b420b298b098))).map Grid.toRows)
private def box18679_0_gram4_run32 : Option (Grid 12) := box18679_0_gram4_run32Rows.map Grid.ofRows
private theorem box18679_0_gram4_run32_eq : (box18679_0_gram4_run0.bind (run row18679Orientation.signs 4 0xb480b420b298b098)) = box18679_0_gram4_run32 := by decide +kernel

private theorem box18679_0_gram4_run : box18679_0_gram3_left.bind (run row18679Orientation.signs 36 0xb480b420b298b09882b690848043b0626052b2914031502143802130b1989284b084608465329132b061403163214380824032402130b198b1846084215381438043913240313240) = box18679_0_gram4_run32 :=
  run_from_eq row18679Orientation.signs 32 4 0xb480b420b298b09882b690848043b0626052b2914031502143802130b1989284b084608465329132b061403163214380824032402130b198b1846084215381438043913240313240 box18679_0_gram4_run0_eq (box18679_0_gram4_run32_eq)

def box18679_0_gram4 : Tree 12 := .close 36 0xb480b420b298b09882b690848043b0626052b2914031502143802130b1989284b084608465329132b061403163214380824032402130b198b1846084215381438043913240313240
private theorem box18679_0_gram4_checked : box18679_0_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box18679_0_gram4_run (by decide +kernel)

private def box18679_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram3_right.bind (run row18679Orientation.signs 16 0x428082b992b8b29882b6b2969284864242318240213032102143423140313240))).map Grid.toRows)
private def box18679_0_gram5_run0 : Option (Grid 12) := box18679_0_gram5_run0Rows.map Grid.ofRows
private theorem box18679_0_gram5_run0_eq : (box18679_0_gram3_right.bind (run row18679Orientation.signs 16 0x428082b992b8b29882b6b2969284864242318240213032102143423140313240)) = box18679_0_gram5_run0 := by decide +kernel

private theorem box18679_0_gram5_run : box18679_0_gram3_right.bind (run row18679Orientation.signs 16 0x428082b992b8b29882b6b2969284864242318240213032102143423140313240) = box18679_0_gram5_run0 :=
  box18679_0_gram5_run0_eq

def box18679_0_gram5 : Tree 12 := .close 16 0x428082b992b8b29882b6b2969284864242318240213032102143423140313240
private theorem box18679_0_gram5_checked : box18679_0_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_0_gram5_run (by decide +kernel)

def box18679_0_gram3 : Tree 12 := .split 0 0x0 3 4 (80949372308241) box18679_0_gram4 box18679_0_gram5
private theorem box18679_0_gram3_checked : box18679_0_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_0_gram3_run box18679_0_gram3_left_eq box18679_0_gram3_right_eq box18679_0_gram4_checked box18679_0_gram5_checked

def box18679_0_gram1 : Tree 12 := .split 5 0x43212130439863979083 3 9 (-156520458802562) box18679_0_gram2 box18679_0_gram3
private theorem box18679_0_gram1_checked : box18679_0_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_0_gram1_run box18679_0_gram1_left_eq box18679_0_gram1_right_eq box18679_0_gram2_checked box18679_0_gram3_checked

private def box18679_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram0_right.bind (run row18679Orientation.signs 7 0x2130321021532130321021532130))).map Grid.toRows)
private def box18679_0_gram6_run0 : Option (Grid 12) := box18679_0_gram6_run0Rows.map Grid.ofRows
private theorem box18679_0_gram6_run0_eq : (box18679_0_gram0_right.bind (run row18679Orientation.signs 7 0x2130321021532130321021532130)) = box18679_0_gram6_run0 := by decide +kernel

private theorem box18679_0_gram6_run : box18679_0_gram0_right.bind (run row18679Orientation.signs 7 0x2130321021532130321021532130) = box18679_0_gram6_run0 :=
  box18679_0_gram6_run0_eq

private def box18679_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram6_run0 0 0 3 4 (122461523356815) false).map Grid.toRows)
private def box18679_0_gram6_left : Option (Grid 12) := box18679_0_gram6_leftRows.map Grid.ofRows
private theorem box18679_0_gram6_left_eq : splitChild? row18679Orientation.signs box18679_0_gram6_run0 0 0 3 4 (122461523356815) false = box18679_0_gram6_left := by decide +kernel

private def box18679_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram6_run0 0 0 3 4 (122461523356815) true).map Grid.toRows)
private def box18679_0_gram6_right : Option (Grid 12) := box18679_0_gram6_rightRows.map Grid.ofRows
private theorem box18679_0_gram6_right_eq : splitChild? row18679Orientation.signs box18679_0_gram6_run0 0 0 3 4 (122461523356815) true = box18679_0_gram6_right := by decide +kernel

private theorem box18679_0_gram7_run : box18679_0_gram6_left.bind (run row18679Orientation.signs 0 0x0) = box18679_0_gram6_left :=
  run_from_zero row18679Orientation.signs 0 box18679_0_gram6_left

private def box18679_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram6_left 0 0 3 9 (-61246738316794) false).map Grid.toRows)
private def box18679_0_gram7_left : Option (Grid 12) := box18679_0_gram7_leftRows.map Grid.ofRows
private theorem box18679_0_gram7_left_eq : splitChild? row18679Orientation.signs box18679_0_gram6_left 0 0 3 9 (-61246738316794) false = box18679_0_gram7_left := by decide +kernel

private def box18679_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram6_left 0 0 3 9 (-61246738316794) true).map Grid.toRows)
private def box18679_0_gram7_right : Option (Grid 12) := box18679_0_gram7_rightRows.map Grid.ofRows
private theorem box18679_0_gram7_right_eq : splitChild? row18679Orientation.signs box18679_0_gram6_left 0 0 3 9 (-61246738316794) true = box18679_0_gram7_right := by decide +kernel

private theorem box18679_0_gram8_run : box18679_0_gram7_left.bind (run row18679Orientation.signs 0 0x0) = box18679_0_gram7_left :=
  run_from_zero row18679Orientation.signs 0 box18679_0_gram7_left

private def box18679_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram7_left 0 0 3 4 (80949372308241) false).map Grid.toRows)
private def box18679_0_gram8_left : Option (Grid 12) := box18679_0_gram8_leftRows.map Grid.ofRows
private theorem box18679_0_gram8_left_eq : splitChild? row18679Orientation.signs box18679_0_gram7_left 0 0 3 4 (80949372308241) false = box18679_0_gram8_left := by decide +kernel

private def box18679_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_0_gram7_left 0 0 3 4 (80949372308241) true).map Grid.toRows)
private def box18679_0_gram8_right : Option (Grid 12) := box18679_0_gram8_rightRows.map Grid.ofRows
private theorem box18679_0_gram8_right_eq : splitChild? row18679Orientation.signs box18679_0_gram7_left 0 0 3 4 (80949372308241) true = box18679_0_gram8_right := by decide +kernel

private def box18679_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram8_left.bind (run row18679Orientation.signs 14 0x93626342926163213240213092b8b29882b64296b293924363413240))).map Grid.toRows)
private def box18679_0_gram9_run0 : Option (Grid 12) := box18679_0_gram9_run0Rows.map Grid.ofRows
private theorem box18679_0_gram9_run0_eq : (box18679_0_gram8_left.bind (run row18679Orientation.signs 14 0x93626342926163213240213092b8b29882b64296b293924363413240)) = box18679_0_gram9_run0 := by decide +kernel

private theorem box18679_0_gram9_run : box18679_0_gram8_left.bind (run row18679Orientation.signs 14 0x93626342926163213240213092b8b29882b64296b293924363413240) = box18679_0_gram9_run0 :=
  box18679_0_gram9_run0_eq

def box18679_0_gram9 : Tree 12 := .close 14 0x93626342926163213240213092b8b29882b64296b293924363413240
private theorem box18679_0_gram9_checked : box18679_0_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box18679_0_gram9_run (by decide +kernel)

private def box18679_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram8_right.bind (run row18679Orientation.signs 14 0xb29882b6b29692649263634263218240324021303210638442314031))).map Grid.toRows)
private def box18679_0_gram10_run0 : Option (Grid 12) := box18679_0_gram10_run0Rows.map Grid.ofRows
private theorem box18679_0_gram10_run0_eq : (box18679_0_gram8_right.bind (run row18679Orientation.signs 14 0xb29882b6b29692649263634263218240324021303210638442314031)) = box18679_0_gram10_run0 := by decide +kernel

private theorem box18679_0_gram10_run : box18679_0_gram8_right.bind (run row18679Orientation.signs 14 0xb29882b6b29692649263634263218240324021303210638442314031) = box18679_0_gram10_run0 :=
  box18679_0_gram10_run0_eq

def box18679_0_gram10 : Tree 12 := .close 14 0xb29882b6b29692649263634263218240324021303210638442314031
private theorem box18679_0_gram10_checked : box18679_0_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box18679_0_gram10_run (by decide +kernel)

def box18679_0_gram8 : Tree 12 := .split 0 0x0 3 4 (80949372308241) box18679_0_gram9 box18679_0_gram10
private theorem box18679_0_gram8_checked : box18679_0_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box18679_0_gram8_run box18679_0_gram8_left_eq box18679_0_gram8_right_eq box18679_0_gram9_checked box18679_0_gram10_checked

private def box18679_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram7_right.bind (run row18679Orientation.signs 10 0x321032b9b398b29882b621969284b29382939243))).map Grid.toRows)
private def box18679_0_gram11_run0 : Option (Grid 12) := box18679_0_gram11_run0Rows.map Grid.ofRows
private theorem box18679_0_gram11_run0_eq : (box18679_0_gram7_right.bind (run row18679Orientation.signs 10 0x321032b9b398b29882b621969284b29382939243)) = box18679_0_gram11_run0 := by decide +kernel

private theorem box18679_0_gram11_run : box18679_0_gram7_right.bind (run row18679Orientation.signs 10 0x321032b9b398b29882b621969284b29382939243) = box18679_0_gram11_run0 :=
  box18679_0_gram11_run0_eq

def box18679_0_gram11 : Tree 12 := .close 10 0x321032b9b398b29882b621969284b29382939243
private theorem box18679_0_gram11_checked : box18679_0_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box18679_0_gram11_run (by decide +kernel)

def box18679_0_gram7 : Tree 12 := .split 0 0x0 3 9 (-61246738316794) box18679_0_gram8 box18679_0_gram11
private theorem box18679_0_gram7_checked : box18679_0_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box18679_0_gram7_run box18679_0_gram7_left_eq box18679_0_gram7_right_eq box18679_0_gram8_checked box18679_0_gram11_checked

private def box18679_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_0_gram6_right.bind (run row18679Orientation.signs 2 0x32414321))).map Grid.toRows)
private def box18679_0_gram12_run0 : Option (Grid 12) := box18679_0_gram12_run0Rows.map Grid.ofRows
private theorem box18679_0_gram12_run0_eq : (box18679_0_gram6_right.bind (run row18679Orientation.signs 2 0x32414321)) = box18679_0_gram12_run0 := by decide +kernel

private theorem box18679_0_gram12_run : box18679_0_gram6_right.bind (run row18679Orientation.signs 2 0x32414321) = box18679_0_gram12_run0 :=
  box18679_0_gram12_run0_eq

def box18679_0_gram12 : Tree 12 := .close 2 0x32414321
private theorem box18679_0_gram12_checked : box18679_0_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_0_gram12_run (by decide +kernel)

def box18679_0_gram6 : Tree 12 := .split 7 0x2130321021532130321021532130 3 4 (122461523356815) box18679_0_gram7 box18679_0_gram12
private theorem box18679_0_gram6_checked : box18679_0_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_0_gram6_run box18679_0_gram6_left_eq box18679_0_gram6_right_eq box18679_0_gram7_checked box18679_0_gram12_checked

def box18679_0_gram0 : Tree 12 := .split 19 0x864282b6928486428240823032102153213032109174215321303210b4982153325143802130 3 9 (-108883598559678) box18679_0_gram1 box18679_0_gram6
private theorem box18679_0_gram0_checked : box18679_0_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_0_start = true :=
  Tree.checkToFrom_split_eq box18679_0_gram0_run box18679_0_gram0_left_eq box18679_0_gram0_right_eq box18679_0_gram1_checked box18679_0_gram6_checked

def box18679_0 : CoherenceTree 12 := .box box18679_0_gram0

theorem box18679_0_checked : box18679_0.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box18679_0_gram0)
    box18679_0_start_eq box18679_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
