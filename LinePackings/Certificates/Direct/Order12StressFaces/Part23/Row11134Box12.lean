module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11134_12_start : Option (Grid 12) := box11134_12_startRows.map Grid.ofRows
private theorem box11134_12_start_eq : (some (angleStart row11134Pattern row11134Cuts (208221114021707, 208590549928640))) = box11134_12_start := by decide +kernel

private def box11134_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_start.bind (run row11134Orientation.signs 9 0x93b8b39893b8b39893b8b39893b8b3987261))).map Grid.toRows)
private def box11134_12_gram0_run0 : Option (Grid 12) := box11134_12_gram0_run0Rows.map Grid.ofRows
private theorem box11134_12_gram0_run0_eq : (box11134_12_start.bind (run row11134Orientation.signs 9 0x93b8b39893b8b39893b8b39893b8b3987261)) = box11134_12_gram0_run0 := by decide +kernel

private theorem box11134_12_gram0_run : box11134_12_start.bind (run row11134Orientation.signs 9 0x93b8b39893b8b39893b8b39893b8b3987261) = box11134_12_gram0_run0 :=
  box11134_12_gram0_run0_eq

private def box11134_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram0_run0 0 0 3 6 (111406469427815) false).map Grid.toRows)
private def box11134_12_gram0_left : Option (Grid 12) := box11134_12_gram0_leftRows.map Grid.ofRows
private theorem box11134_12_gram0_left_eq : splitChild? row11134Orientation.signs box11134_12_gram0_run0 0 0 3 6 (111406469427815) false = box11134_12_gram0_left := by decide +kernel

private def box11134_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram0_run0 0 0 3 6 (111406469427815) true).map Grid.toRows)
private def box11134_12_gram0_right : Option (Grid 12) := box11134_12_gram0_rightRows.map Grid.ofRows
private theorem box11134_12_gram0_right_eq : splitChild? row11134Orientation.signs box11134_12_gram0_run0 0 0 3 6 (111406469427815) true = box11134_12_gram0_right := by decide +kernel

private theorem box11134_12_gram1_run : box11134_12_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_12_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_12_gram0_left

private def box11134_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram0_left 0 0 3 4 (104622441789191) false).map Grid.toRows)
private def box11134_12_gram1_left : Option (Grid 12) := box11134_12_gram1_leftRows.map Grid.ofRows
private theorem box11134_12_gram1_left_eq : splitChild? row11134Orientation.signs box11134_12_gram0_left 0 0 3 4 (104622441789191) false = box11134_12_gram1_left := by decide +kernel

private def box11134_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram0_left 0 0 3 4 (104622441789191) true).map Grid.toRows)
private def box11134_12_gram1_right : Option (Grid 12) := box11134_12_gram1_rightRows.map Grid.ofRows
private theorem box11134_12_gram1_right_eq : splitChild? row11134Orientation.signs box11134_12_gram0_left 0 0 3 4 (104622441789191) true = box11134_12_gram1_right := by decide +kernel

private def box11134_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11134_12_gram2_run0 : Option (Grid 12) := box11134_12_gram2_run0Rows.map Grid.ofRows
private theorem box11134_12_gram2_run0_eq : (box11134_12_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031)) = box11134_12_gram2_run0 := by decide +kernel

private theorem box11134_12_gram2_run : box11134_12_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031) = box11134_12_gram2_run0 :=
  box11134_12_gram2_run0_eq

private def box11134_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram2_run0 0 0 3 6 (68997315456136) false).map Grid.toRows)
private def box11134_12_gram2_left : Option (Grid 12) := box11134_12_gram2_leftRows.map Grid.ofRows
private theorem box11134_12_gram2_left_eq : splitChild? row11134Orientation.signs box11134_12_gram2_run0 0 0 3 6 (68997315456136) false = box11134_12_gram2_left := by decide +kernel

private def box11134_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram2_run0 0 0 3 6 (68997315456136) true).map Grid.toRows)
private def box11134_12_gram2_right : Option (Grid 12) := box11134_12_gram2_rightRows.map Grid.ofRows
private theorem box11134_12_gram2_right_eq : splitChild? row11134Orientation.signs box11134_12_gram2_run0 0 0 3 6 (68997315456136) true = box11134_12_gram2_right := by decide +kernel

private def box11134_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram2_left.bind (run row11134Orientation.signs 18 0xb4323261632143212130321032b443212130321032b4b2432130b39832b493b8b3989364))).map Grid.toRows)
private def box11134_12_gram3_run0 : Option (Grid 12) := box11134_12_gram3_run0Rows.map Grid.ofRows
private theorem box11134_12_gram3_run0_eq : (box11134_12_gram2_left.bind (run row11134Orientation.signs 18 0xb4323261632143212130321032b443212130321032b4b2432130b39832b493b8b3989364)) = box11134_12_gram3_run0 := by decide +kernel

private theorem box11134_12_gram3_run : box11134_12_gram2_left.bind (run row11134Orientation.signs 18 0xb4323261632143212130321032b443212130321032b4b2432130b39832b493b8b3989364) = box11134_12_gram3_run0 :=
  box11134_12_gram3_run0_eq

def box11134_12_gram3 : Tree 12 := .close 18 0xb4323261632143212130321032b443212130321032b4b2432130b39832b493b8b3989364
private theorem box11134_12_gram3_checked : box11134_12_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_12_gram3_run (by decide +kernel)

private theorem box11134_12_gram4_run : box11134_12_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_12_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_12_gram2_right

private def box11134_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram2_right 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11134_12_gram4_left : Option (Grid 12) := box11134_12_gram4_leftRows.map Grid.ofRows
private theorem box11134_12_gram4_left_eq : splitChild? row11134Orientation.signs box11134_12_gram2_right 0 0 3 4 (65605301636824) false = box11134_12_gram4_left := by decide +kernel

private def box11134_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram2_right 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11134_12_gram4_right : Option (Grid 12) := box11134_12_gram4_rightRows.map Grid.ofRows
private theorem box11134_12_gram4_right_eq : splitChild? row11134Orientation.signs box11134_12_gram2_right 0 0 3 4 (65605301636824) true = box11134_12_gram4_right := by decide +kernel

private def box11134_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram4_left.bind (run row11134Orientation.signs 32 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8b39832b46394b493b3422130321093b8b39832b4b243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b2432130321093b8b39832b4b243214093b8b39893644031))).map Grid.toRows)
private def box11134_12_gram5_run0 : Option (Grid 12) := box11134_12_gram5_run0Rows.map Grid.ofRows
private theorem box11134_12_gram5_run0_eq : (box11134_12_gram4_left.bind (run row11134Orientation.signs 32 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8b39832b46394b493b3422130321093b8b39832b4b243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b2432130321093b8b39832b4b243214093b8b39893644031)) = box11134_12_gram5_run0 := by decide +kernel

private def box11134_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram5_run0.bind (run row11134Orientation.signs 32 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8b39832b46394b493b3422130321093b8b39832b4b243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4))).map Grid.toRows)
private def box11134_12_gram5_run32 : Option (Grid 12) := box11134_12_gram5_run32Rows.map Grid.ofRows
private theorem box11134_12_gram5_run32_eq : (box11134_12_gram5_run0.bind (run row11134Orientation.signs 32 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8b39832b46394b493b3422130321093b8b39832b4b243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4)) = box11134_12_gram5_run32 := by decide +kernel

private def box11134_12_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram5_run32.bind (run row11134Orientation.signs 19 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8))).map Grid.toRows)
private def box11134_12_gram5_run64 : Option (Grid 12) := box11134_12_gram5_run64Rows.map Grid.ofRows
private theorem box11134_12_gram5_run64_eq : (box11134_12_gram5_run32.bind (run row11134Orientation.signs 19 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8)) = box11134_12_gram5_run64 := by decide +kernel

private theorem box11134_12_gram5_run : box11134_12_gram4_left.bind (run row11134Orientation.signs 83 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8b39832b46394b493b3422130321093b8b39832b4b243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b2432130321093b8b39832b4b243214093b8b39893644031) = box11134_12_gram5_run64 :=
  run_from_eq row11134Orientation.signs 32 51 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8b39832b46394b493b3422130321093b8b39832b4b243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b2432130321093b8b39832b4b243214093b8b39893644031 box11134_12_gram5_run0_eq (run_from_eq row11134Orientation.signs 32 19 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8b39832b46394b493b3422130321093b8b39832b4b243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4 box11134_12_gram5_run32_eq (box11134_12_gram5_run64_eq))

def box11134_12_gram5 : Tree 12 := .close 83 0xb043b342b042b43232414031432121303210b3984396429632966394926392432130321093b8b39832b46394b493b3422130321093b8b39832b4b243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b2432130321093b8b39832b4b243214093b8b39893644031
private theorem box11134_12_gram5_checked : box11134_12_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box11134_12_gram5_run (by decide +kernel)

private def box11134_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031))).map Grid.toRows)
private def box11134_12_gram6_run0 : Option (Grid 12) := box11134_12_gram6_run0Rows.map Grid.ofRows
private theorem box11134_12_gram6_run0_eq : (box11134_12_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031)) = box11134_12_gram6_run0 := by decide +kernel

private theorem box11134_12_gram6_run : box11134_12_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031) = box11134_12_gram6_run0 :=
  box11134_12_gram6_run0_eq

def box11134_12_gram6 : Tree 12 := .close 7 0x62939263924393b8b34232404031
private theorem box11134_12_gram6_checked : box11134_12_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_12_gram6_run (by decide +kernel)

def box11134_12_gram4 : Tree 12 := .split 0 0x0 3 4 (65605301636824) box11134_12_gram5 box11134_12_gram6
private theorem box11134_12_gram4_checked : box11134_12_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_12_gram4_run box11134_12_gram4_left_eq box11134_12_gram4_right_eq box11134_12_gram5_checked box11134_12_gram6_checked

def box11134_12_gram2 : Tree 12 := .split 3 0x321021404031 3 6 (68997315456136) box11134_12_gram3 box11134_12_gram4
private theorem box11134_12_gram2_checked : box11134_12_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_12_gram2_run box11134_12_gram2_left_eq box11134_12_gram2_right_eq box11134_12_gram3_checked box11134_12_gram4_checked

private def box11134_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_12_gram7_run0 : Option (Grid 12) := box11134_12_gram7_run0Rows.map Grid.ofRows
private theorem box11134_12_gram7_run0_eq : (box11134_12_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_12_gram7_run0 := by decide +kernel

private theorem box11134_12_gram7_run : box11134_12_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_12_gram7_run0 :=
  box11134_12_gram7_run0_eq

def box11134_12_gram7 : Tree 12 := .close 1 0x3041
private theorem box11134_12_gram7_checked : box11134_12_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_12_gram7_run (by decide +kernel)

def box11134_12_gram1 : Tree 12 := .split 0 0x0 3 4 (104622441789191) box11134_12_gram2 box11134_12_gram7
private theorem box11134_12_gram1_checked : box11134_12_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_12_gram1_run box11134_12_gram1_left_eq box11134_12_gram1_right_eq box11134_12_gram2_checked box11134_12_gram7_checked

private def box11134_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram0_right.bind (run row11134Orientation.signs 2 0x43623210))).map Grid.toRows)
private def box11134_12_gram8_run0 : Option (Grid 12) := box11134_12_gram8_run0Rows.map Grid.ofRows
private theorem box11134_12_gram8_run0_eq : (box11134_12_gram0_right.bind (run row11134Orientation.signs 2 0x43623210)) = box11134_12_gram8_run0 := by decide +kernel

private theorem box11134_12_gram8_run : box11134_12_gram0_right.bind (run row11134Orientation.signs 2 0x43623210) = box11134_12_gram8_run0 :=
  box11134_12_gram8_run0_eq

private def box11134_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram8_run0 0 0 3 4 (76908514819653) false).map Grid.toRows)
private def box11134_12_gram8_left : Option (Grid 12) := box11134_12_gram8_leftRows.map Grid.ofRows
private theorem box11134_12_gram8_left_eq : splitChild? row11134Orientation.signs box11134_12_gram8_run0 0 0 3 4 (76908514819653) false = box11134_12_gram8_left := by decide +kernel

private def box11134_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram8_run0 0 0 3 4 (76908514819653) true).map Grid.toRows)
private def box11134_12_gram8_right : Option (Grid 12) := box11134_12_gram8_rightRows.map Grid.ofRows
private theorem box11134_12_gram8_right_eq : splitChild? row11134Orientation.signs box11134_12_gram8_run0 0 0 3 4 (76908514819653) true = box11134_12_gram8_right := by decide +kernel

private def box11134_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram8_left.bind (run row11134Orientation.signs 4 0x3210213063943264))).map Grid.toRows)
private def box11134_12_gram9_run0 : Option (Grid 12) := box11134_12_gram9_run0Rows.map Grid.ofRows
private theorem box11134_12_gram9_run0_eq : (box11134_12_gram8_left.bind (run row11134Orientation.signs 4 0x3210213063943264)) = box11134_12_gram9_run0 := by decide +kernel

private theorem box11134_12_gram9_run : box11134_12_gram8_left.bind (run row11134Orientation.signs 4 0x3210213063943264) = box11134_12_gram9_run0 :=
  box11134_12_gram9_run0_eq

private def box11134_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram9_run0 0 0 3 6 (138292232287820) false).map Grid.toRows)
private def box11134_12_gram9_left : Option (Grid 12) := box11134_12_gram9_leftRows.map Grid.ofRows
private theorem box11134_12_gram9_left_eq : splitChild? row11134Orientation.signs box11134_12_gram9_run0 0 0 3 6 (138292232287820) false = box11134_12_gram9_left := by decide +kernel

private def box11134_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram9_run0 0 0 3 6 (138292232287820) true).map Grid.toRows)
private def box11134_12_gram9_right : Option (Grid 12) := box11134_12_gram9_rightRows.map Grid.ofRows
private theorem box11134_12_gram9_right_eq : splitChild? row11134Orientation.signs box11134_12_gram9_run0 0 0 3 6 (138292232287820) true = box11134_12_gram9_right := by decide +kernel

private theorem box11134_12_gram10_run : box11134_12_gram9_left.bind (run row11134Orientation.signs 0 0x0) = box11134_12_gram9_left :=
  run_from_zero row11134Orientation.signs 0 box11134_12_gram9_left

private def box11134_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram9_left 0 0 3 4 (51748338152055) false).map Grid.toRows)
private def box11134_12_gram10_left : Option (Grid 12) := box11134_12_gram10_leftRows.map Grid.ofRows
private theorem box11134_12_gram10_left_eq : splitChild? row11134Orientation.signs box11134_12_gram9_left 0 0 3 4 (51748338152055) false = box11134_12_gram10_left := by decide +kernel

private def box11134_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram9_left 0 0 3 4 (51748338152055) true).map Grid.toRows)
private def box11134_12_gram10_right : Option (Grid 12) := box11134_12_gram10_rightRows.map Grid.ofRows
private theorem box11134_12_gram10_right_eq : splitChild? row11134Orientation.signs box11134_12_gram9_left 0 0 3 4 (51748338152055) true = box11134_12_gram10_right := by decide +kernel

private def box11134_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram10_left.bind (run row11134Orientation.signs 3 0x321021303264))).map Grid.toRows)
private def box11134_12_gram11_run0 : Option (Grid 12) := box11134_12_gram11_run0Rows.map Grid.ofRows
private theorem box11134_12_gram11_run0_eq : (box11134_12_gram10_left.bind (run row11134Orientation.signs 3 0x321021303264)) = box11134_12_gram11_run0 := by decide +kernel

private theorem box11134_12_gram11_run : box11134_12_gram10_left.bind (run row11134Orientation.signs 3 0x321021303264) = box11134_12_gram11_run0 :=
  box11134_12_gram11_run0_eq

private def box11134_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram11_run0 0 0 3 6 (124849350857817) false).map Grid.toRows)
private def box11134_12_gram11_left : Option (Grid 12) := box11134_12_gram11_leftRows.map Grid.ofRows
private theorem box11134_12_gram11_left_eq : splitChild? row11134Orientation.signs box11134_12_gram11_run0 0 0 3 6 (124849350857817) false = box11134_12_gram11_left := by decide +kernel

private def box11134_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram11_run0 0 0 3 6 (124849350857817) true).map Grid.toRows)
private def box11134_12_gram11_right : Option (Grid 12) := box11134_12_gram11_rightRows.map Grid.ofRows
private theorem box11134_12_gram11_right_eq : splitChild? row11134Orientation.signs box11134_12_gram11_run0 0 0 3 6 (124849350857817) true = box11134_12_gram11_right := by decide +kernel

private def box11134_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram11_left.bind (run row11134Orientation.signs 32 0x90b8b09890839062b0526031502121305120321093b851b632b46194b493b183b643b243914365b260829162b342b14260328261b6212130321082b993b8b398429632b46194b493b183b643b243924391439162b34251422130321093b8b398429632b4b493b2439243b3422130321093b8b398429632b4b2439243b3422130321093b8b34221303210213032b4b243b143b39893648163))).map Grid.toRows)
private def box11134_12_gram12_run0 : Option (Grid 12) := box11134_12_gram12_run0Rows.map Grid.ofRows
private theorem box11134_12_gram12_run0_eq : (box11134_12_gram11_left.bind (run row11134Orientation.signs 32 0x90b8b09890839062b0526031502121305120321093b851b632b46194b493b183b643b243914365b260829162b342b14260328261b6212130321082b993b8b398429632b46194b493b183b643b243924391439162b34251422130321093b8b398429632b4b493b2439243b3422130321093b8b398429632b4b2439243b3422130321093b8b34221303210213032b4b243b143b39893648163)) = box11134_12_gram12_run0 := by decide +kernel

private def box11134_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram12_run0.bind (run row11134Orientation.signs 32 0x90b8b09890839062b0526031502121305120321093b851b632b46194b493b183b643b243914365b260829162b342b14260328261b6212130321082b993b8b398429632b46194b493b183b643b243924391439162b3425142))).map Grid.toRows)
private def box11134_12_gram12_run32 : Option (Grid 12) := box11134_12_gram12_run32Rows.map Grid.ofRows
private theorem box11134_12_gram12_run32_eq : (box11134_12_gram12_run0.bind (run row11134Orientation.signs 32 0x90b8b09890839062b0526031502121305120321093b851b632b46194b493b183b643b243914365b260829162b342b14260328261b6212130321082b993b8b398429632b46194b493b183b643b243924391439162b3425142)) = box11134_12_gram12_run32 := by decide +kernel

private def box11134_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram12_run32.bind (run row11134Orientation.signs 12 0x90b8b09890839062b0526031502121305120321093b851b6))).map Grid.toRows)
private def box11134_12_gram12_run64 : Option (Grid 12) := box11134_12_gram12_run64Rows.map Grid.ofRows
private theorem box11134_12_gram12_run64_eq : (box11134_12_gram12_run32.bind (run row11134Orientation.signs 12 0x90b8b09890839062b0526031502121305120321093b851b6)) = box11134_12_gram12_run64 := by decide +kernel

private theorem box11134_12_gram12_run : box11134_12_gram11_left.bind (run row11134Orientation.signs 76 0x90b8b09890839062b0526031502121305120321093b851b632b46194b493b183b643b243914365b260829162b342b14260328261b6212130321082b993b8b398429632b46194b493b183b643b243924391439162b34251422130321093b8b398429632b4b493b2439243b3422130321093b8b398429632b4b2439243b3422130321093b8b34221303210213032b4b243b143b39893648163) = box11134_12_gram12_run64 :=
  run_from_eq row11134Orientation.signs 32 44 0x90b8b09890839062b0526031502121305120321093b851b632b46194b493b183b643b243914365b260829162b342b14260328261b6212130321082b993b8b398429632b46194b493b183b643b243924391439162b34251422130321093b8b398429632b4b493b2439243b3422130321093b8b398429632b4b2439243b3422130321093b8b34221303210213032b4b243b143b39893648163 box11134_12_gram12_run0_eq (run_from_eq row11134Orientation.signs 32 12 0x90b8b09890839062b0526031502121305120321093b851b632b46194b493b183b643b243914365b260829162b342b14260328261b6212130321082b993b8b398429632b46194b493b183b643b243924391439162b3425142 box11134_12_gram12_run32_eq (box11134_12_gram12_run64_eq))

def box11134_12_gram12 : Tree 12 := .close 76 0x90b8b09890839062b0526031502121305120321093b851b632b46194b493b183b643b243914365b260829162b342b14260328261b6212130321082b993b8b398429632b46194b493b183b643b243924391439162b34251422130321093b8b398429632b4b493b2439243b3422130321093b8b398429632b4b2439243b3422130321093b8b34221303210213032b4b243b143b39893648163
private theorem box11134_12_gram12_checked : box11134_12_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box11134_12_gram12_run (by decide +kernel)

private def box11134_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram11_right.bind (run row11134Orientation.signs 32 0x9243b0525021429672637063b243924351b26031321093b8b3984296619451b6b24392439143904365b29162b342b6212130321093b8b3986194b183b24391439162b342b1425142213093b8b3984263b643321093b8b2439243b143b34221303210b2432130b3989364326484638163))).map Grid.toRows)
private def box11134_12_gram13_run0 : Option (Grid 12) := box11134_12_gram13_run0Rows.map Grid.ofRows
private theorem box11134_12_gram13_run0_eq : (box11134_12_gram11_right.bind (run row11134Orientation.signs 32 0x9243b0525021429672637063b243924351b26031321093b8b3984296619451b6b24392439143904365b29162b342b6212130321093b8b3986194b183b24391439162b342b1425142213093b8b3984263b643321093b8b2439243b143b34221303210b2432130b3989364326484638163)) = box11134_12_gram13_run0 := by decide +kernel

private def box11134_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram13_run0.bind (run row11134Orientation.signs 24 0x9243b0525021429672637063b243924351b26031321093b8b3984296619451b6b24392439143904365b29162b342b621))).map Grid.toRows)
private def box11134_12_gram13_run32 : Option (Grid 12) := box11134_12_gram13_run32Rows.map Grid.ofRows
private theorem box11134_12_gram13_run32_eq : (box11134_12_gram13_run0.bind (run row11134Orientation.signs 24 0x9243b0525021429672637063b243924351b26031321093b8b3984296619451b6b24392439143904365b29162b342b621)) = box11134_12_gram13_run32 := by decide +kernel

private theorem box11134_12_gram13_run : box11134_12_gram11_right.bind (run row11134Orientation.signs 56 0x9243b0525021429672637063b243924351b26031321093b8b3984296619451b6b24392439143904365b29162b342b6212130321093b8b3986194b183b24391439162b342b1425142213093b8b3984263b643321093b8b2439243b143b34221303210b2432130b3989364326484638163) = box11134_12_gram13_run32 :=
  run_from_eq row11134Orientation.signs 32 24 0x9243b0525021429672637063b243924351b26031321093b8b3984296619451b6b24392439143904365b29162b342b6212130321093b8b3986194b183b24391439162b342b1425142213093b8b3984263b643321093b8b2439243b143b34221303210b2432130b3989364326484638163 box11134_12_gram13_run0_eq (box11134_12_gram13_run32_eq)

private def box11134_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram13_run32 0 0 3 4 (39168249818256) false).map Grid.toRows)
private def box11134_12_gram13_left : Option (Grid 12) := box11134_12_gram13_leftRows.map Grid.ofRows
private theorem box11134_12_gram13_left_eq : splitChild? row11134Orientation.signs box11134_12_gram13_run32 0 0 3 4 (39168249818256) false = box11134_12_gram13_left := by decide +kernel

private def box11134_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_12_gram13_run32 0 0 3 4 (39168249818256) true).map Grid.toRows)
private def box11134_12_gram13_right : Option (Grid 12) := box11134_12_gram13_rightRows.map Grid.ofRows
private theorem box11134_12_gram13_right_eq : splitChild? row11134Orientation.signs box11134_12_gram13_run32 0 0 3 4 (39168249818256) true = box11134_12_gram13_right := by decide +kernel

private def box11134_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram13_left.bind (run row11134Orientation.signs 9 0xb98080b990b8b098904380439072b0424031))).map Grid.toRows)
private def box11134_12_gram14_run0 : Option (Grid 12) := box11134_12_gram14_run0Rows.map Grid.ofRows
private theorem box11134_12_gram14_run0_eq : (box11134_12_gram13_left.bind (run row11134Orientation.signs 9 0xb98080b990b8b098904380439072b0424031)) = box11134_12_gram14_run0 := by decide +kernel

private theorem box11134_12_gram14_run : box11134_12_gram13_left.bind (run row11134Orientation.signs 9 0xb98080b990b8b098904380439072b0424031) = box11134_12_gram14_run0 :=
  box11134_12_gram14_run0_eq

def box11134_12_gram14 : Tree 12 := .close 9 0xb98080b990b8b098904380439072b0424031
private theorem box11134_12_gram14_checked : box11134_12_gram14.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box11134_12_gram14_run (by decide +kernel)

private def box11134_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram13_right.bind (run row11134Orientation.signs 2 0x32643241))).map Grid.toRows)
private def box11134_12_gram15_run0 : Option (Grid 12) := box11134_12_gram15_run0Rows.map Grid.ofRows
private theorem box11134_12_gram15_run0_eq : (box11134_12_gram13_right.bind (run row11134Orientation.signs 2 0x32643241)) = box11134_12_gram15_run0 := by decide +kernel

private theorem box11134_12_gram15_run : box11134_12_gram13_right.bind (run row11134Orientation.signs 2 0x32643241) = box11134_12_gram15_run0 :=
  box11134_12_gram15_run0_eq

def box11134_12_gram15 : Tree 12 := .close 2 0x32643241
private theorem box11134_12_gram15_checked : box11134_12_gram15.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box11134_12_gram15_run (by decide +kernel)

def box11134_12_gram13 : Tree 12 := .split 56 0x9243b0525021429672637063b243924351b26031321093b8b3984296619451b6b24392439143904365b29162b342b6212130321093b8b3986194b183b24391439162b342b1425142213093b8b3984263b643321093b8b2439243b143b34221303210b2432130b3989364326484638163 3 4 (39168249818256) box11134_12_gram14 box11134_12_gram15
private theorem box11134_12_gram13_checked : box11134_12_gram13.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box11134_12_gram13_run box11134_12_gram13_left_eq box11134_12_gram13_right_eq box11134_12_gram14_checked box11134_12_gram15_checked

def box11134_12_gram11 : Tree 12 := .split 3 0x321021303264 3 6 (124849350857817) box11134_12_gram12 box11134_12_gram13
private theorem box11134_12_gram11_checked : box11134_12_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box11134_12_gram11_run box11134_12_gram11_left_eq box11134_12_gram11_right_eq box11134_12_gram12_checked box11134_12_gram13_checked

private def box11134_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_12_gram16_run0 : Option (Grid 12) := box11134_12_gram16_run0Rows.map Grid.ofRows
private theorem box11134_12_gram16_run0_eq : (box11134_12_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_12_gram16_run0 := by decide +kernel

private theorem box11134_12_gram16_run : box11134_12_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_12_gram16_run0 :=
  box11134_12_gram16_run0_eq

def box11134_12_gram16 : Tree 12 := .close 3 0x432032644031
private theorem box11134_12_gram16_checked : box11134_12_gram16.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box11134_12_gram16_run (by decide +kernel)

def box11134_12_gram10 : Tree 12 := .split 0 0x0 3 4 (51748338152055) box11134_12_gram11 box11134_12_gram16
private theorem box11134_12_gram10_checked : box11134_12_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box11134_12_gram10_run box11134_12_gram10_left_eq box11134_12_gram10_right_eq box11134_12_gram11_checked box11134_12_gram16_checked

private def box11134_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram9_right.bind (run row11134Orientation.signs 32 0x90b8b09890439062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b14280314321613021303210b198326460839163816321636031))).map Grid.toRows)
private def box11134_12_gram17_run0 : Option (Grid 12) := box11134_12_gram17_run0Rows.map Grid.ofRows
private theorem box11134_12_gram17_run0_eq : (box11134_12_gram9_right.bind (run row11134Orientation.signs 32 0x90b8b09890439062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b14280314321613021303210b198326460839163816321636031)) = box11134_12_gram17_run0 := by decide +kernel

private def box11134_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram17_run0.bind (run row11134Orientation.signs 2 0x90b8b098))).map Grid.toRows)
private def box11134_12_gram17_run32 : Option (Grid 12) := box11134_12_gram17_run32Rows.map Grid.ofRows
private theorem box11134_12_gram17_run32_eq : (box11134_12_gram17_run0.bind (run row11134Orientation.signs 2 0x90b8b098)) = box11134_12_gram17_run32 := by decide +kernel

private theorem box11134_12_gram17_run : box11134_12_gram9_right.bind (run row11134Orientation.signs 34 0x90b8b09890439062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b14280314321613021303210b198326460839163816321636031) = box11134_12_gram17_run32 :=
  run_from_eq row11134Orientation.signs 32 2 0x90b8b09890439062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b14280314321613021303210b198326460839163816321636031 box11134_12_gram17_run0_eq (box11134_12_gram17_run32_eq)

def box11134_12_gram17 : Tree 12 := .close 34 0x90b8b09890439062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b14280314321613021303210b198326460839163816321636031
private theorem box11134_12_gram17_checked : box11134_12_gram17.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box11134_12_gram17_run (by decide +kernel)

def box11134_12_gram9 : Tree 12 := .split 4 0x3210213063943264 3 6 (138292232287820) box11134_12_gram10 box11134_12_gram17
private theorem box11134_12_gram9_checked : box11134_12_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box11134_12_gram9_run box11134_12_gram9_left_eq box11134_12_gram9_right_eq box11134_12_gram10_checked box11134_12_gram17_checked

private def box11134_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_12_gram8_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_12_gram18_run0 : Option (Grid 12) := box11134_12_gram18_run0Rows.map Grid.ofRows
private theorem box11134_12_gram18_run0_eq : (box11134_12_gram8_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_12_gram18_run0 := by decide +kernel

private theorem box11134_12_gram18_run : box11134_12_gram8_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_12_gram18_run0 :=
  box11134_12_gram18_run0_eq

def box11134_12_gram18 : Tree 12 := .close 2 0x31203264
private theorem box11134_12_gram18_checked : box11134_12_gram18.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box11134_12_gram18_run (by decide +kernel)

def box11134_12_gram8 : Tree 12 := .split 2 0x43623210 3 4 (76908514819653) box11134_12_gram9 box11134_12_gram18
private theorem box11134_12_gram8_checked : box11134_12_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_12_gram8_run box11134_12_gram8_left_eq box11134_12_gram8_right_eq box11134_12_gram9_checked box11134_12_gram18_checked

def box11134_12_gram0 : Tree 12 := .split 9 0x93b8b39893b8b39893b8b39893b8b3987261 3 6 (111406469427815) box11134_12_gram1 box11134_12_gram8
private theorem box11134_12_gram0_checked : box11134_12_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_12_start = true :=
  Tree.checkToFrom_split_eq box11134_12_gram0_run box11134_12_gram0_left_eq box11134_12_gram0_right_eq box11134_12_gram1_checked box11134_12_gram8_checked

def box11134_12 : CoherenceTree 12 := .box box11134_12_gram0

theorem box11134_12_checked : box11134_12.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11134_12_gram0)
    box11134_12_start_eq box11134_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
