module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box17501_12_start : Option (Grid 12) := box17501_12_startRows.map Grid.ofRows
private theorem box17501_12_start_eq : (some (angleStart row17501Pattern row17501Cuts (208221114021707, 208590549928640))) = box17501_12_start := by decide +kernel

private def box17501_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_start.bind (run row17501Orientation.signs 7 0x4031b287426597a5649584b27382))).map Grid.toRows)
private def box17501_12_gram0_run0 : Option (Grid 12) := box17501_12_gram0_run0Rows.map Grid.ofRows
private theorem box17501_12_gram0_run0_eq : (box17501_12_start.bind (run row17501Orientation.signs 7 0x4031b287426597a5649584b27382)) = box17501_12_gram0_run0 := by decide +kernel

private theorem box17501_12_gram0_run : box17501_12_start.bind (run row17501Orientation.signs 7 0x4031b287426597a5649584b27382) = box17501_12_gram0_run0 :=
  box17501_12_gram0_run0_eq

private def box17501_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram0_run0 0 0 3 6 (-117589355706549) false).map Grid.toRows)
private def box17501_12_gram0_left : Option (Grid 12) := box17501_12_gram0_leftRows.map Grid.ofRows
private theorem box17501_12_gram0_left_eq : splitChild? row17501Orientation.signs box17501_12_gram0_run0 0 0 3 6 (-117589355706549) false = box17501_12_gram0_left := by decide +kernel

private def box17501_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram0_run0 0 0 3 6 (-117589355706549) true).map Grid.toRows)
private def box17501_12_gram0_right : Option (Grid 12) := box17501_12_gram0_rightRows.map Grid.ofRows
private theorem box17501_12_gram0_right_eq : splitChild? row17501Orientation.signs box17501_12_gram0_run0 0 0 3 6 (-117589355706549) true = box17501_12_gram0_right := by decide +kernel

private def box17501_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_12_gram1_run0 : Option (Grid 12) := box17501_12_gram1_run0Rows.map Grid.ofRows
private theorem box17501_12_gram1_run0_eq : (box17501_12_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_12_gram1_run0 := by decide +kernel

private theorem box17501_12_gram1_run : box17501_12_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_12_gram1_run0 :=
  box17501_12_gram1_run0_eq

private def box17501_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram1_run0 0 0 2 3 (78115529305735) false).map Grid.toRows)
private def box17501_12_gram1_left : Option (Grid 12) := box17501_12_gram1_leftRows.map Grid.ofRows
private theorem box17501_12_gram1_left_eq : splitChild? row17501Orientation.signs box17501_12_gram1_run0 0 0 2 3 (78115529305735) false = box17501_12_gram1_left := by decide +kernel

private def box17501_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram1_run0 0 0 2 3 (78115529305735) true).map Grid.toRows)
private def box17501_12_gram1_right : Option (Grid 12) := box17501_12_gram1_rightRows.map Grid.ofRows
private theorem box17501_12_gram1_right_eq : splitChild? row17501Orientation.signs box17501_12_gram1_run0 0 0 2 3 (78115529305735) true = box17501_12_gram1_right := by decide +kernel

private theorem box17501_12_gram2_run : box17501_12_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_12_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_12_gram1_left

private def box17501_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram1_left 0 0 3 6 (-163089952817595) false).map Grid.toRows)
private def box17501_12_gram2_left : Option (Grid 12) := box17501_12_gram2_leftRows.map Grid.ofRows
private theorem box17501_12_gram2_left_eq : splitChild? row17501Orientation.signs box17501_12_gram1_left 0 0 3 6 (-163089952817595) false = box17501_12_gram2_left := by decide +kernel

private def box17501_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram1_left 0 0 3 6 (-163089952817595) true).map Grid.toRows)
private def box17501_12_gram2_right : Option (Grid 12) := box17501_12_gram2_rightRows.map Grid.ofRows
private theorem box17501_12_gram2_right_eq : splitChild? row17501Orientation.signs box17501_12_gram1_left 0 0 3 6 (-163089952817595) true = box17501_12_gram2_right := by decide +kernel

private theorem box17501_12_gram3_run : box17501_12_gram2_left.bind (run row17501Orientation.signs 0 0x0) = box17501_12_gram2_left :=
  run_from_zero row17501Orientation.signs 0 box17501_12_gram2_left

private def box17501_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram2_left 0 0 3 6 (-185840251373118) false).map Grid.toRows)
private def box17501_12_gram3_left : Option (Grid 12) := box17501_12_gram3_leftRows.map Grid.ofRows
private theorem box17501_12_gram3_left_eq : splitChild? row17501Orientation.signs box17501_12_gram2_left 0 0 3 6 (-185840251373118) false = box17501_12_gram3_left := by decide +kernel

private def box17501_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram2_left 0 0 3 6 (-185840251373118) true).map Grid.toRows)
private def box17501_12_gram3_right : Option (Grid 12) := box17501_12_gram3_rightRows.map Grid.ofRows
private theorem box17501_12_gram3_right_eq : splitChild? row17501Orientation.signs box17501_12_gram2_left 0 0 3 6 (-185840251373118) true = box17501_12_gram3_right := by decide +kernel

private def box17501_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram3_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_12_gram4_run0 : Option (Grid 12) := box17501_12_gram4_run0Rows.map Grid.ofRows
private theorem box17501_12_gram4_run0_eq : (box17501_12_gram3_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_12_gram4_run0 := by decide +kernel

private theorem box17501_12_gram4_run : box17501_12_gram3_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_12_gram4_run0 :=
  box17501_12_gram4_run0_eq

def box17501_12_gram4 : Tree 12 := .close 1 0x6130
private theorem box17501_12_gram4_checked : box17501_12_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box17501_12_gram4_run (by decide +kernel)

private def box17501_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram3_right.bind (run row17501Orientation.signs 11 0x21634265619391804360859660939083986380636432))).map Grid.toRows)
private def box17501_12_gram5_run0 : Option (Grid 12) := box17501_12_gram5_run0Rows.map Grid.ofRows
private theorem box17501_12_gram5_run0_eq : (box17501_12_gram3_right.bind (run row17501Orientation.signs 11 0x21634265619391804360859660939083986380636432)) = box17501_12_gram5_run0 := by decide +kernel

private theorem box17501_12_gram5_run : box17501_12_gram3_right.bind (run row17501Orientation.signs 11 0x21634265619391804360859660939083986380636432) = box17501_12_gram5_run0 :=
  box17501_12_gram5_run0_eq

private def box17501_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram5_run0 0 0 2 3 (45382906972859) false).map Grid.toRows)
private def box17501_12_gram5_left : Option (Grid 12) := box17501_12_gram5_leftRows.map Grid.ofRows
private theorem box17501_12_gram5_left_eq : splitChild? row17501Orientation.signs box17501_12_gram5_run0 0 0 2 3 (45382906972859) false = box17501_12_gram5_left := by decide +kernel

private def box17501_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram5_run0 0 0 2 3 (45382906972859) true).map Grid.toRows)
private def box17501_12_gram5_right : Option (Grid 12) := box17501_12_gram5_rightRows.map Grid.ofRows
private theorem box17501_12_gram5_right_eq : splitChild? row17501Orientation.signs box17501_12_gram5_run0 0 0 2 3 (45382906972859) true = box17501_12_gram5_right := by decide +kernel

private def box17501_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram5_left.bind (run row17501Orientation.signs 5 0x85325386536243212130))).map Grid.toRows)
private def box17501_12_gram6_run0 : Option (Grid 12) := box17501_12_gram6_run0Rows.map Grid.ofRows
private theorem box17501_12_gram6_run0_eq : (box17501_12_gram5_left.bind (run row17501Orientation.signs 5 0x85325386536243212130)) = box17501_12_gram6_run0 := by decide +kernel

private theorem box17501_12_gram6_run : box17501_12_gram5_left.bind (run row17501Orientation.signs 5 0x85325386536243212130) = box17501_12_gram6_run0 :=
  box17501_12_gram6_run0_eq

private def box17501_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram6_run0 0 0 3 6 (-174465102095357) false).map Grid.toRows)
private def box17501_12_gram6_left : Option (Grid 12) := box17501_12_gram6_leftRows.map Grid.ofRows
private theorem box17501_12_gram6_left_eq : splitChild? row17501Orientation.signs box17501_12_gram6_run0 0 0 3 6 (-174465102095357) false = box17501_12_gram6_left := by decide +kernel

private def box17501_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram6_run0 0 0 3 6 (-174465102095357) true).map Grid.toRows)
private def box17501_12_gram6_right : Option (Grid 12) := box17501_12_gram6_rightRows.map Grid.ofRows
private theorem box17501_12_gram6_right_eq : splitChild? row17501Orientation.signs box17501_12_gram6_run0 0 0 3 6 (-174465102095357) true = box17501_12_gram6_right := by decide +kernel

private def box17501_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram6_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_12_gram7_run0 : Option (Grid 12) := box17501_12_gram7_run0Rows.map Grid.ofRows
private theorem box17501_12_gram7_run0_eq : (box17501_12_gram6_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_12_gram7_run0 := by decide +kernel

private theorem box17501_12_gram7_run : box17501_12_gram6_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_12_gram7_run0 :=
  box17501_12_gram7_run0_eq

def box17501_12_gram7 : Tree 12 := .close 1 0x6130
private theorem box17501_12_gram7_checked : box17501_12_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_12_gram7_run (by decide +kernel)

private def box17501_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram6_right.bind (run row17501Orientation.signs 29 0xba42a395a543a243b38642537132b6814321a3957395876581939163425361324321958697a52163425395628562829653869286619398639263))).map Grid.toRows)
private def box17501_12_gram8_run0 : Option (Grid 12) := box17501_12_gram8_run0Rows.map Grid.ofRows
private theorem box17501_12_gram8_run0_eq : (box17501_12_gram6_right.bind (run row17501Orientation.signs 29 0xba42a395a543a243b38642537132b6814321a3957395876581939163425361324321958697a52163425395628562829653869286619398639263)) = box17501_12_gram8_run0 := by decide +kernel

private theorem box17501_12_gram8_run : box17501_12_gram6_right.bind (run row17501Orientation.signs 29 0xba42a395a543a243b38642537132b6814321a3957395876581939163425361324321958697a52163425395628562829653869286619398639263) = box17501_12_gram8_run0 :=
  box17501_12_gram8_run0_eq

private def box17501_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram8_run0 0 0 2 3 (35985534228658) false).map Grid.toRows)
private def box17501_12_gram8_left : Option (Grid 12) := box17501_12_gram8_leftRows.map Grid.ofRows
private theorem box17501_12_gram8_left_eq : splitChild? row17501Orientation.signs box17501_12_gram8_run0 0 0 2 3 (35985534228658) false = box17501_12_gram8_left := by decide +kernel

private def box17501_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram8_run0 0 0 2 3 (35985534228658) true).map Grid.toRows)
private def box17501_12_gram8_right : Option (Grid 12) := box17501_12_gram8_rightRows.map Grid.ofRows
private theorem box17501_12_gram8_right_eq : splitChild? row17501Orientation.signs box17501_12_gram8_run0 0 0 2 3 (35985534228658) true = box17501_12_gram8_right := by decide +kernel

private def box17501_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram8_left.bind (run row17501Orientation.signs 32 0x32b77395b283b3827532b2a797a573a5b3a4ba63a543a243b3827532a690b2a79586a395b3a49083a543a243a0437382a072ba328532703287b1b68143217120b2a7958673a5a395b3a481939163a2534253a543a24353628532613270326032403143212130))).map Grid.toRows)
private def box17501_12_gram9_run0 : Option (Grid 12) := box17501_12_gram9_run0Rows.map Grid.ofRows
private theorem box17501_12_gram9_run0_eq : (box17501_12_gram8_left.bind (run row17501Orientation.signs 32 0x32b77395b283b3827532b2a797a573a5b3a4ba63a543a243b3827532a690b2a79586a395b3a49083a543a243a0437382a072ba328532703287b1b68143217120b2a7958673a5a395b3a481939163a2534253a543a24353628532613270326032403143212130)) = box17501_12_gram9_run0 := by decide +kernel

private def box17501_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram9_run0.bind (run row17501Orientation.signs 19 0x32b77395b283b3827532b2a797a573a5b3a4ba63a543a243b3827532a690b2a79586a395b3a4))).map Grid.toRows)
private def box17501_12_gram9_run32 : Option (Grid 12) := box17501_12_gram9_run32Rows.map Grid.ofRows
private theorem box17501_12_gram9_run32_eq : (box17501_12_gram9_run0.bind (run row17501Orientation.signs 19 0x32b77395b283b3827532b2a797a573a5b3a4ba63a543a243b3827532a690b2a79586a395b3a4)) = box17501_12_gram9_run32 := by decide +kernel

private theorem box17501_12_gram9_run : box17501_12_gram8_left.bind (run row17501Orientation.signs 51 0x32b77395b283b3827532b2a797a573a5b3a4ba63a543a243b3827532a690b2a79586a395b3a49083a543a243a0437382a072ba328532703287b1b68143217120b2a7958673a5a395b3a481939163a2534253a543a24353628532613270326032403143212130) = box17501_12_gram9_run32 :=
  run_from_eq row17501Orientation.signs 32 19 0x32b77395b283b3827532b2a797a573a5b3a4ba63a543a243b3827532a690b2a79586a395b3a49083a543a243a0437382a072ba328532703287b1b68143217120b2a7958673a5a395b3a481939163a2534253a543a24353628532613270326032403143212130 box17501_12_gram9_run0_eq (box17501_12_gram9_run32_eq)

def box17501_12_gram9 : Tree 12 := .close 51 0x32b77395b283b3827532b2a797a573a5b3a4ba63a543a243b3827532a690b2a79586a395b3a49083a543a243a0437382a072ba328532703287b1b68143217120b2a7958673a5a395b3a481939163a2534253a543a24353628532613270326032403143212130
private theorem box17501_12_gram9_checked : box17501_12_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box17501_12_gram9_run (by decide +kernel)

private def box17501_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram8_right.bind (run row17501Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17501_12_gram10_run0 : Option (Grid 12) := box17501_12_gram10_run0Rows.map Grid.ofRows
private theorem box17501_12_gram10_run0_eq : (box17501_12_gram8_right.bind (run row17501Orientation.signs 1 0x3120)) = box17501_12_gram10_run0 := by decide +kernel

private theorem box17501_12_gram10_run : box17501_12_gram8_right.bind (run row17501Orientation.signs 1 0x3120) = box17501_12_gram10_run0 :=
  box17501_12_gram10_run0_eq

def box17501_12_gram10 : Tree 12 := .close 1 0x3120
private theorem box17501_12_gram10_checked : box17501_12_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram10_run (by decide +kernel)

def box17501_12_gram8 : Tree 12 := .split 29 0xba42a395a543a243b38642537132b6814321a3957395876581939163425361324321958697a52163425395628562829653869286619398639263 2 3 (35985534228658) box17501_12_gram9 box17501_12_gram10
private theorem box17501_12_gram8_checked : box17501_12_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box17501_12_gram8_run box17501_12_gram8_left_eq box17501_12_gram8_right_eq box17501_12_gram9_checked box17501_12_gram10_checked

def box17501_12_gram6 : Tree 12 := .split 5 0x85325386536243212130 3 6 (-174465102095357) box17501_12_gram7 box17501_12_gram8
private theorem box17501_12_gram6_checked : box17501_12_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram6_run box17501_12_gram6_left_eq box17501_12_gram6_right_eq box17501_12_gram7_checked box17501_12_gram8_checked

private def box17501_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram5_right.bind (run row17501Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17501_12_gram11_run0 : Option (Grid 12) := box17501_12_gram11_run0Rows.map Grid.ofRows
private theorem box17501_12_gram11_run0_eq : (box17501_12_gram5_right.bind (run row17501Orientation.signs 1 0x3120)) = box17501_12_gram11_run0 := by decide +kernel

private theorem box17501_12_gram11_run : box17501_12_gram5_right.bind (run row17501Orientation.signs 1 0x3120) = box17501_12_gram11_run0 :=
  box17501_12_gram11_run0_eq

def box17501_12_gram11 : Tree 12 := .close 1 0x3120
private theorem box17501_12_gram11_checked : box17501_12_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram11_run (by decide +kernel)

def box17501_12_gram5 : Tree 12 := .split 11 0x21634265619391804360859660939083986380636432 2 3 (45382906972859) box17501_12_gram6 box17501_12_gram11
private theorem box17501_12_gram5_checked : box17501_12_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box17501_12_gram5_run box17501_12_gram5_left_eq box17501_12_gram5_right_eq box17501_12_gram6_checked box17501_12_gram11_checked

def box17501_12_gram3 : Tree 12 := .split 0 0x0 3 6 (-185840251373118) box17501_12_gram4 box17501_12_gram5
private theorem box17501_12_gram3_checked : box17501_12_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram3_run box17501_12_gram3_left_eq box17501_12_gram3_right_eq box17501_12_gram4_checked box17501_12_gram5_checked

private theorem box17501_12_gram12_run : box17501_12_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_12_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_12_gram2_right

private def box17501_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram2_right 0 0 2 3 (52351845395096) false).map Grid.toRows)
private def box17501_12_gram12_left : Option (Grid 12) := box17501_12_gram12_leftRows.map Grid.ofRows
private theorem box17501_12_gram12_left_eq : splitChild? row17501Orientation.signs box17501_12_gram2_right 0 0 2 3 (52351845395096) false = box17501_12_gram12_left := by decide +kernel

private def box17501_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram2_right 0 0 2 3 (52351845395096) true).map Grid.toRows)
private def box17501_12_gram12_right : Option (Grid 12) := box17501_12_gram12_rightRows.map Grid.ofRows
private theorem box17501_12_gram12_right_eq : splitChild? row17501Orientation.signs box17501_12_gram2_right 0 0 2 3 (52351845395096) true = box17501_12_gram12_right := by decide +kernel

private def box17501_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram12_left.bind (run row17501Orientation.signs 1 0x8032))).map Grid.toRows)
private def box17501_12_gram13_run0 : Option (Grid 12) := box17501_12_gram13_run0Rows.map Grid.ofRows
private theorem box17501_12_gram13_run0_eq : (box17501_12_gram12_left.bind (run row17501Orientation.signs 1 0x8032)) = box17501_12_gram13_run0 := by decide +kernel

private theorem box17501_12_gram13_run : box17501_12_gram12_left.bind (run row17501Orientation.signs 1 0x8032) = box17501_12_gram13_run0 :=
  box17501_12_gram13_run0_eq

private def box17501_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram13_run0 0 0 3 6 (-140339654262072) false).map Grid.toRows)
private def box17501_12_gram13_left : Option (Grid 12) := box17501_12_gram13_leftRows.map Grid.ofRows
private theorem box17501_12_gram13_left_eq : splitChild? row17501Orientation.signs box17501_12_gram13_run0 0 0 3 6 (-140339654262072) false = box17501_12_gram13_left := by decide +kernel

private def box17501_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram13_run0 0 0 3 6 (-140339654262072) true).map Grid.toRows)
private def box17501_12_gram13_right : Option (Grid 12) := box17501_12_gram13_rightRows.map Grid.ofRows
private theorem box17501_12_gram13_right_eq : splitChild? row17501Orientation.signs box17501_12_gram13_run0 0 0 3 6 (-140339654262072) true = box17501_12_gram13_right := by decide +kernel

private def box17501_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram13_left.bind (run row17501Orientation.signs 4 0x6193918085969863))).map Grid.toRows)
private def box17501_12_gram14_run0 : Option (Grid 12) := box17501_12_gram14_run0Rows.map Grid.ofRows
private theorem box17501_12_gram14_run0_eq : (box17501_12_gram13_left.bind (run row17501Orientation.signs 4 0x6193918085969863)) = box17501_12_gram14_run0 := by decide +kernel

private theorem box17501_12_gram14_run : box17501_12_gram13_left.bind (run row17501Orientation.signs 4 0x6193918085969863) = box17501_12_gram14_run0 :=
  box17501_12_gram14_run0_eq

private def box17501_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram14_run0 0 0 2 3 (39470003439777) false).map Grid.toRows)
private def box17501_12_gram14_left : Option (Grid 12) := box17501_12_gram14_leftRows.map Grid.ofRows
private theorem box17501_12_gram14_left_eq : splitChild? row17501Orientation.signs box17501_12_gram14_run0 0 0 2 3 (39470003439777) false = box17501_12_gram14_left := by decide +kernel

private def box17501_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram14_run0 0 0 2 3 (39470003439777) true).map Grid.toRows)
private def box17501_12_gram14_right : Option (Grid 12) := box17501_12_gram14_rightRows.map Grid.ofRows
private theorem box17501_12_gram14_right_eq : splitChild? row17501Orientation.signs box17501_12_gram14_run0 0 0 2 3 (39470003439777) true = box17501_12_gram14_right := by decide +kernel

private def box17501_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram14_left.bind (run row17501Orientation.signs 13 0x538661938532b681438191805386908353628132613280322130))).map Grid.toRows)
private def box17501_12_gram15_run0 : Option (Grid 12) := box17501_12_gram15_run0Rows.map Grid.ofRows
private theorem box17501_12_gram15_run0_eq : (box17501_12_gram14_left.bind (run row17501Orientation.signs 13 0x538661938532b681438191805386908353628132613280322130)) = box17501_12_gram15_run0 := by decide +kernel

private theorem box17501_12_gram15_run : box17501_12_gram14_left.bind (run row17501Orientation.signs 13 0x538661938532b681438191805386908353628132613280322130) = box17501_12_gram15_run0 :=
  box17501_12_gram15_run0_eq

private def box17501_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram15_run0 0 0 3 6 (-151714803539834) false).map Grid.toRows)
private def box17501_12_gram15_left : Option (Grid 12) := box17501_12_gram15_leftRows.map Grid.ofRows
private theorem box17501_12_gram15_left_eq : splitChild? row17501Orientation.signs box17501_12_gram15_run0 0 0 3 6 (-151714803539834) false = box17501_12_gram15_left := by decide +kernel

private def box17501_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram15_run0 0 0 3 6 (-151714803539834) true).map Grid.toRows)
private def box17501_12_gram15_right : Option (Grid 12) := box17501_12_gram15_rightRows.map Grid.ofRows
private theorem box17501_12_gram15_right_eq : splitChild? row17501Orientation.signs box17501_12_gram15_run0 0 0 3 6 (-151714803539834) true = box17501_12_gram15_right := by decide +kernel

private def box17501_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram15_left.bind (run row17501Orientation.signs 30 0x97a5a3957395928342534321b28782969586853253868765928342538532b98143218296b98653868193619380939283986391634253536261324321))).map Grid.toRows)
private def box17501_12_gram16_run0 : Option (Grid 12) := box17501_12_gram16_run0Rows.map Grid.ofRows
private theorem box17501_12_gram16_run0_eq : (box17501_12_gram15_left.bind (run row17501Orientation.signs 30 0x97a5a3957395928342534321b28782969586853253868765928342538532b98143218296b98653868193619380939283986391634253536261324321)) = box17501_12_gram16_run0 := by decide +kernel

private theorem box17501_12_gram16_run : box17501_12_gram15_left.bind (run row17501Orientation.signs 30 0x97a5a3957395928342534321b28782969586853253868765928342538532b98143218296b98653868193619380939283986391634253536261324321) = box17501_12_gram16_run0 :=
  box17501_12_gram16_run0_eq

private def box17501_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram16_run0 0 0 2 3 (33029082462117) false).map Grid.toRows)
private def box17501_12_gram16_left : Option (Grid 12) := box17501_12_gram16_leftRows.map Grid.ofRows
private theorem box17501_12_gram16_left_eq : splitChild? row17501Orientation.signs box17501_12_gram16_run0 0 0 2 3 (33029082462117) false = box17501_12_gram16_left := by decide +kernel

private def box17501_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram16_run0 0 0 2 3 (33029082462117) true).map Grid.toRows)
private def box17501_12_gram16_right : Option (Grid 12) := box17501_12_gram16_rightRows.map Grid.ofRows
private theorem box17501_12_gram16_right_eq : splitChild? row17501Orientation.signs box17501_12_gram16_run0 0 0 2 3 (33029082462117) true = box17501_12_gram16_right := by decide +kernel

private def box17501_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram16_left.bind (run row17501Orientation.signs 20 0x97a5a2437532a3957395b28795867382853287b18721712042535362813271326132703243212130))).map Grid.toRows)
private def box17501_12_gram17_run0 : Option (Grid 12) := box17501_12_gram17_run0Rows.map Grid.ofRows
private theorem box17501_12_gram17_run0_eq : (box17501_12_gram16_left.bind (run row17501Orientation.signs 20 0x97a5a2437532a3957395b28795867382853287b18721712042535362813271326132703243212130)) = box17501_12_gram17_run0 := by decide +kernel

private theorem box17501_12_gram17_run : box17501_12_gram16_left.bind (run row17501Orientation.signs 20 0x97a5a2437532a3957395b28795867382853287b18721712042535362813271326132703243212130) = box17501_12_gram17_run0 :=
  box17501_12_gram17_run0_eq

private def box17501_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram17_run0 0 0 3 6 (-157402378178715) false).map Grid.toRows)
private def box17501_12_gram17_left : Option (Grid 12) := box17501_12_gram17_leftRows.map Grid.ofRows
private theorem box17501_12_gram17_left_eq : splitChild? row17501Orientation.signs box17501_12_gram17_run0 0 0 3 6 (-157402378178715) false = box17501_12_gram17_left := by decide +kernel

private def box17501_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram17_run0 0 0 3 6 (-157402378178715) true).map Grid.toRows)
private def box17501_12_gram17_right : Option (Grid 12) := box17501_12_gram17_rightRows.map Grid.ofRows
private theorem box17501_12_gram17_right_eq : splitChild? row17501Orientation.signs box17501_12_gram17_run0 0 0 3 6 (-157402378178715) true = box17501_12_gram17_right := by decide +kernel

private def box17501_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram17_left.bind (run row17501Orientation.signs 32 0xa395a375a5b473b453b4b57474b3ba43b54343b2b382ba72b56275327432a2b7b2a773a5a395b3a4ba63a543a243b382a672b3727532b271a6907198958697a573a5a395a09590834253a543a24387927382a07285327532803287b176b1b681b281432182969586538697a5a3957395819392839863856392639163a2534253a5435362506261326032))).map Grid.toRows)
private def box17501_12_gram18_run0 : Option (Grid 12) := box17501_12_gram18_run0Rows.map Grid.ofRows
private theorem box17501_12_gram18_run0_eq : (box17501_12_gram17_left.bind (run row17501Orientation.signs 32 0xa395a375a5b473b453b4b57474b3ba43b54343b2b382ba72b56275327432a2b7b2a773a5a395b3a4ba63a543a243b382a672b3727532b271a6907198958697a573a5a395a09590834253a543a24387927382a07285327532803287b176b1b681b281432182969586538697a5a3957395819392839863856392639163a2534253a5435362506261326032)) = box17501_12_gram18_run0 := by decide +kernel

private def box17501_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram18_run0.bind (run row17501Orientation.signs 32 0xa395a375a5b473b453b4b57474b3ba43b54343b2b382ba72b56275327432a2b7b2a773a5a395b3a4ba63a543a243b382a672b3727532b271a6907198958697a573a5a395a09590834253))).map Grid.toRows)
private def box17501_12_gram18_run32 : Option (Grid 12) := box17501_12_gram18_run32Rows.map Grid.ofRows
private theorem box17501_12_gram18_run32_eq : (box17501_12_gram18_run0.bind (run row17501Orientation.signs 32 0xa395a375a5b473b453b4b57474b3ba43b54343b2b382ba72b56275327432a2b7b2a773a5a395b3a4ba63a543a243b382a672b3727532b271a6907198958697a573a5a395a09590834253)) = box17501_12_gram18_run32 := by decide +kernel

private def box17501_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram18_run32.bind (run row17501Orientation.signs 5 0xa395a375a5b473b453b4))).map Grid.toRows)
private def box17501_12_gram18_run64 : Option (Grid 12) := box17501_12_gram18_run64Rows.map Grid.ofRows
private theorem box17501_12_gram18_run64_eq : (box17501_12_gram18_run32.bind (run row17501Orientation.signs 5 0xa395a375a5b473b453b4)) = box17501_12_gram18_run64 := by decide +kernel

private theorem box17501_12_gram18_run : box17501_12_gram17_left.bind (run row17501Orientation.signs 69 0xa395a375a5b473b453b4b57474b3ba43b54343b2b382ba72b56275327432a2b7b2a773a5a395b3a4ba63a543a243b382a672b3727532b271a6907198958697a573a5a395a09590834253a543a24387927382a07285327532803287b176b1b681b281432182969586538697a5a3957395819392839863856392639163a2534253a5435362506261326032) = box17501_12_gram18_run64 :=
  run_from_eq row17501Orientation.signs 32 37 0xa395a375a5b473b453b4b57474b3ba43b54343b2b382ba72b56275327432a2b7b2a773a5a395b3a4ba63a543a243b382a672b3727532b271a6907198958697a573a5a395a09590834253a543a24387927382a07285327532803287b176b1b681b281432182969586538697a5a3957395819392839863856392639163a2534253a5435362506261326032 box17501_12_gram18_run0_eq (run_from_eq row17501Orientation.signs 32 5 0xa395a375a5b473b453b4b57474b3ba43b54343b2b382ba72b56275327432a2b7b2a773a5a395b3a4ba63a543a243b382a672b3727532b271a6907198958697a573a5a395a09590834253 box17501_12_gram18_run32_eq (box17501_12_gram18_run64_eq))

def box17501_12_gram18 : Tree 12 := .close 69 0xa395a375a5b473b453b4b57474b3ba43b54343b2b382ba72b56275327432a2b7b2a773a5a395b3a4ba63a543a243b382a672b3727532b271a6907198958697a573a5a395a09590834253a543a24387927382a07285327532803287b176b1b681b281432182969586538697a5a3957395819392839863856392639163a2534253a5435362506261326032
private theorem box17501_12_gram18_checked : box17501_12_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box17501_12_gram18_run (by decide +kernel)

private def box17501_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram17_right.bind (run row17501Orientation.signs 26 0xb297928797a5b2839753a54387927382b972b372753287b1b981b2818296958697a573a5a39585938193986392639163a5435362))).map Grid.toRows)
private def box17501_12_gram19_run0 : Option (Grid 12) := box17501_12_gram19_run0Rows.map Grid.ofRows
private theorem box17501_12_gram19_run0_eq : (box17501_12_gram17_right.bind (run row17501Orientation.signs 26 0xb297928797a5b2839753a54387927382b972b372753287b1b981b2818296958697a573a5a39585938193986392639163a5435362)) = box17501_12_gram19_run0 := by decide +kernel

private theorem box17501_12_gram19_run : box17501_12_gram17_right.bind (run row17501Orientation.signs 26 0xb297928797a5b2839753a54387927382b972b372753287b1b981b2818296958697a573a5a39585938193986392639163a5435362) = box17501_12_gram19_run0 :=
  box17501_12_gram19_run0_eq

def box17501_12_gram19 : Tree 12 := .close 26 0xb297928797a5b2839753a54387927382b972b372753287b1b981b2818296958697a573a5a39585938193986392639163a5435362
private theorem box17501_12_gram19_checked : box17501_12_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram19_run (by decide +kernel)

def box17501_12_gram17 : Tree 12 := .split 20 0x97a5a2437532a3957395b28795867382853287b18721712042535362813271326132703243212130 3 6 (-157402378178715) box17501_12_gram18 box17501_12_gram19
private theorem box17501_12_gram17_checked : box17501_12_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram17_run box17501_12_gram17_left_eq box17501_12_gram17_right_eq box17501_12_gram18_checked box17501_12_gram19_checked

private def box17501_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram16_right.bind (run row17501Orientation.signs 32 0x71b6b176b1a4ba7474a37453a14371b27692978273827182ba7287b1b681b28182619231872143217120b29797a573a5a3958193926391634253a543a243b97295625362713261327032b2819231432182302130))).map Grid.toRows)
private def box17501_12_gram20_run0 : Option (Grid 12) := box17501_12_gram20_run0Rows.map Grid.ofRows
private theorem box17501_12_gram20_run0_eq : (box17501_12_gram16_right.bind (run row17501Orientation.signs 32 0x71b6b176b1a4ba7474a37453a14371b27692978273827182ba7287b1b681b28182619231872143217120b29797a573a5a3958193926391634253a543a243b97295625362713261327032b2819231432182302130)) = box17501_12_gram20_run0 := by decide +kernel

private def box17501_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram20_run0.bind (run row17501Orientation.signs 10 0x71b6b176b1a4ba7474a37453a14371b276929782))).map Grid.toRows)
private def box17501_12_gram20_run32 : Option (Grid 12) := box17501_12_gram20_run32Rows.map Grid.ofRows
private theorem box17501_12_gram20_run32_eq : (box17501_12_gram20_run0.bind (run row17501Orientation.signs 10 0x71b6b176b1a4ba7474a37453a14371b276929782)) = box17501_12_gram20_run32 := by decide +kernel

private theorem box17501_12_gram20_run : box17501_12_gram16_right.bind (run row17501Orientation.signs 42 0x71b6b176b1a4ba7474a37453a14371b27692978273827182ba7287b1b681b28182619231872143217120b29797a573a5a3958193926391634253a543a243b97295625362713261327032b2819231432182302130) = box17501_12_gram20_run32 :=
  run_from_eq row17501Orientation.signs 32 10 0x71b6b176b1a4ba7474a37453a14371b27692978273827182ba7287b1b681b28182619231872143217120b29797a573a5a3958193926391634253a543a243b97295625362713261327032b2819231432182302130 box17501_12_gram20_run0_eq (box17501_12_gram20_run32_eq)

def box17501_12_gram20 : Tree 12 := .close 42 0x71b6b176b1a4ba7474a37453a14371b27692978273827182ba7287b1b681b28182619231872143217120b29797a573a5a3958193926391634253a543a243b97295625362713261327032b2819231432182302130
private theorem box17501_12_gram20_checked : box17501_12_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram20_run (by decide +kernel)

def box17501_12_gram16 : Tree 12 := .split 30 0x97a5a3957395928342534321b28782969586853253868765928342538532b98143218296b98653868193619380939283986391634253536261324321 2 3 (33029082462117) box17501_12_gram17 box17501_12_gram20
private theorem box17501_12_gram16_checked : box17501_12_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram16_run box17501_12_gram16_left_eq box17501_12_gram16_right_eq box17501_12_gram17_checked box17501_12_gram20_checked

private def box17501_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram15_right.bind (run row17501Orientation.signs 22 0xba42a24397a573a5a3958193958642538532432191308296b986928390839863926391639253425353624321))).map Grid.toRows)
private def box17501_12_gram21_run0 : Option (Grid 12) := box17501_12_gram21_run0Rows.map Grid.ofRows
private theorem box17501_12_gram21_run0_eq : (box17501_12_gram15_right.bind (run row17501Orientation.signs 22 0xba42a24397a573a5a3958193958642538532432191308296b986928390839863926391639253425353624321)) = box17501_12_gram21_run0 := by decide +kernel

private theorem box17501_12_gram21_run : box17501_12_gram15_right.bind (run row17501Orientation.signs 22 0xba42a24397a573a5a3958193958642538532432191308296b986928390839863926391639253425353624321) = box17501_12_gram21_run0 :=
  box17501_12_gram21_run0_eq

private def box17501_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram21_run0 0 0 2 3 (33029082462117) false).map Grid.toRows)
private def box17501_12_gram21_left : Option (Grid 12) := box17501_12_gram21_leftRows.map Grid.ofRows
private theorem box17501_12_gram21_left_eq : splitChild? row17501Orientation.signs box17501_12_gram21_run0 0 0 2 3 (33029082462117) false = box17501_12_gram21_left := by decide +kernel

private def box17501_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram21_run0 0 0 2 3 (33029082462117) true).map Grid.toRows)
private def box17501_12_gram21_right : Option (Grid 12) := box17501_12_gram21_rightRows.map Grid.ofRows
private theorem box17501_12_gram21_right_eq : splitChild? row17501Orientation.signs box17501_12_gram21_run0 0 0 2 3 (33029082462117) true = box17501_12_gram21_right := by decide +kernel

private def box17501_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram21_left.bind (run row17501Orientation.signs 26 0xb84384b243b2b382b342b2a7ba95b584a243b97295628432b981b281b2a78296a395859392634253a24353629132813243212130))).map Grid.toRows)
private def box17501_12_gram22_run0 : Option (Grid 12) := box17501_12_gram22_run0Rows.map Grid.ofRows
private theorem box17501_12_gram22_run0_eq : (box17501_12_gram21_left.bind (run row17501Orientation.signs 26 0xb84384b243b2b382b342b2a7ba95b584a243b97295628432b981b281b2a78296a395859392634253a24353629132813243212130)) = box17501_12_gram22_run0 := by decide +kernel

private theorem box17501_12_gram22_run : box17501_12_gram21_left.bind (run row17501Orientation.signs 26 0xb84384b243b2b382b342b2a7ba95b584a243b97295628432b981b281b2a78296a395859392634253a24353629132813243212130) = box17501_12_gram22_run0 :=
  box17501_12_gram22_run0_eq

def box17501_12_gram22 : Tree 12 := .close 26 0xb84384b243b2b382b342b2a7ba95b584a243b97295628432b981b281b2a78296a395859392634253a24353629132813243212130
private theorem box17501_12_gram22_checked : box17501_12_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box17501_12_gram22_run (by decide +kernel)

private def box17501_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram21_right.bind (run row17501Orientation.signs 29 0xa273a24373b2b3827382b34287b1b2817120b2a7829673a5a395819391634253a543a24387b295625362ba42713261327032b281923143212130))).map Grid.toRows)
private def box17501_12_gram23_run0 : Option (Grid 12) := box17501_12_gram23_run0Rows.map Grid.ofRows
private theorem box17501_12_gram23_run0_eq : (box17501_12_gram21_right.bind (run row17501Orientation.signs 29 0xa273a24373b2b3827382b34287b1b2817120b2a7829673a5a395819391634253a543a24387b295625362ba42713261327032b281923143212130)) = box17501_12_gram23_run0 := by decide +kernel

private theorem box17501_12_gram23_run : box17501_12_gram21_right.bind (run row17501Orientation.signs 29 0xa273a24373b2b3827382b34287b1b2817120b2a7829673a5a395819391634253a543a24387b295625362ba42713261327032b281923143212130) = box17501_12_gram23_run0 :=
  box17501_12_gram23_run0_eq

def box17501_12_gram23 : Tree 12 := .close 29 0xa273a24373b2b3827382b34287b1b2817120b2a7829673a5a395819391634253a543a24387b295625362ba42713261327032b281923143212130
private theorem box17501_12_gram23_checked : box17501_12_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram23_run (by decide +kernel)

def box17501_12_gram21 : Tree 12 := .split 22 0xba42a24397a573a5a3958193958642538532432191308296b986928390839863926391639253425353624321 2 3 (33029082462117) box17501_12_gram22 box17501_12_gram23
private theorem box17501_12_gram21_checked : box17501_12_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box17501_12_gram21_run box17501_12_gram21_left_eq box17501_12_gram21_right_eq box17501_12_gram22_checked box17501_12_gram23_checked

def box17501_12_gram15 : Tree 12 := .split 13 0x538661938532b681438191805386908353628132613280322130 3 6 (-151714803539834) box17501_12_gram16 box17501_12_gram21
private theorem box17501_12_gram15_checked : box17501_12_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram15_run box17501_12_gram15_left_eq box17501_12_gram15_right_eq box17501_12_gram16_checked box17501_12_gram21_checked

private def box17501_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram14_right.bind (run row17501Orientation.signs 32 0x82a992a8a2b7ba95a8b4b5a4b983a243a892b382ba72b972ba42b5428432b32143214230a2b7b2a797a5ba95a8b4b564a543a243b9728432643240316421532143214230b287829697a5a39587b295625162ba42b981b681b2818261a3419231403143214210538681936193b98392839163536261324031b321432140212130))).map Grid.toRows)
private def box17501_12_gram24_run0 : Option (Grid 12) := box17501_12_gram24_run0Rows.map Grid.ofRows
private theorem box17501_12_gram24_run0_eq : (box17501_12_gram14_right.bind (run row17501Orientation.signs 32 0x82a992a8a2b7ba95a8b4b5a4b983a243a892b382ba72b972ba42b5428432b32143214230a2b7b2a797a5ba95a8b4b564a543a243b9728432643240316421532143214230b287829697a5a39587b295625162ba42b981b681b2818261a3419231403143214210538681936193b98392839163536261324031b321432140212130)) = box17501_12_gram24_run0 := by decide +kernel

private def box17501_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram24_run0.bind (run row17501Orientation.signs 32 0x82a992a8a2b7ba95a8b4b5a4b983a243a892b382ba72b972ba42b5428432b32143214230a2b7b2a797a5ba95a8b4b564a543a243b97284326432403164215321))).map Grid.toRows)
private def box17501_12_gram24_run32 : Option (Grid 12) := box17501_12_gram24_run32Rows.map Grid.ofRows
private theorem box17501_12_gram24_run32_eq : (box17501_12_gram24_run0.bind (run row17501Orientation.signs 32 0x82a992a8a2b7ba95a8b4b5a4b983a243a892b382ba72b972ba42b5428432b32143214230a2b7b2a797a5ba95a8b4b564a543a243b97284326432403164215321)) = box17501_12_gram24_run32 := by decide +kernel

private theorem box17501_12_gram24_run : box17501_12_gram14_right.bind (run row17501Orientation.signs 64 0x82a992a8a2b7ba95a8b4b5a4b983a243a892b382ba72b972ba42b5428432b32143214230a2b7b2a797a5ba95a8b4b564a543a243b9728432643240316421532143214230b287829697a5a39587b295625162ba42b981b681b2818261a3419231403143214210538681936193b98392839163536261324031b321432140212130) = box17501_12_gram24_run32 :=
  run_from_eq row17501Orientation.signs 32 32 0x82a992a8a2b7ba95a8b4b5a4b983a243a892b382ba72b972ba42b5428432b32143214230a2b7b2a797a5ba95a8b4b564a543a243b9728432643240316421532143214230b287829697a5a39587b295625162ba42b981b681b2818261a3419231403143214210538681936193b98392839163536261324031b321432140212130 box17501_12_gram24_run0_eq (box17501_12_gram24_run32_eq)

def box17501_12_gram24 : Tree 12 := .close 64 0x82a992a8a2b7ba95a8b4b5a4b983a243a892b382ba72b972ba42b5428432b32143214230a2b7b2a797a5ba95a8b4b564a543a243b9728432643240316421532143214230b287829697a5a39587b295625162ba42b981b681b2818261a3419231403143214210538681936193b98392839163536261324031b321432140212130
private theorem box17501_12_gram24_checked : box17501_12_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram24_run (by decide +kernel)

def box17501_12_gram14 : Tree 12 := .split 4 0x6193918085969863 2 3 (39470003439777) box17501_12_gram15 box17501_12_gram24
private theorem box17501_12_gram14_checked : box17501_12_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram14_run box17501_12_gram14_left_eq box17501_12_gram14_right_eq box17501_12_gram15_checked box17501_12_gram24_checked

private def box17501_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram13_right.bind (run row17501Orientation.signs 5 0x61939180859692839863))).map Grid.toRows)
private def box17501_12_gram25_run0 : Option (Grid 12) := box17501_12_gram25_run0Rows.map Grid.ofRows
private theorem box17501_12_gram25_run0_eq : (box17501_12_gram13_right.bind (run row17501Orientation.signs 5 0x61939180859692839863)) = box17501_12_gram25_run0 := by decide +kernel

private theorem box17501_12_gram25_run : box17501_12_gram13_right.bind (run row17501Orientation.signs 5 0x61939180859692839863) = box17501_12_gram25_run0 :=
  box17501_12_gram25_run0_eq

private def box17501_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram25_run0 0 0 2 3 (39470003439777) false).map Grid.toRows)
private def box17501_12_gram25_left : Option (Grid 12) := box17501_12_gram25_leftRows.map Grid.ofRows
private theorem box17501_12_gram25_left_eq : splitChild? row17501Orientation.signs box17501_12_gram25_run0 0 0 2 3 (39470003439777) false = box17501_12_gram25_left := by decide +kernel

private def box17501_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram25_run0 0 0 2 3 (39470003439777) true).map Grid.toRows)
private def box17501_12_gram25_right : Option (Grid 12) := box17501_12_gram25_rightRows.map Grid.ofRows
private theorem box17501_12_gram25_right_eq : splitChild? row17501Orientation.signs box17501_12_gram25_run0 0 0 2 3 (39470003439777) true = box17501_12_gram25_right := by decide +kernel

private def box17501_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram25_left.bind (run row17501Orientation.signs 13 0x4321425353625386856281324321829692634381928381322130))).map Grid.toRows)
private def box17501_12_gram26_run0 : Option (Grid 12) := box17501_12_gram26_run0Rows.map Grid.ofRows
private theorem box17501_12_gram26_run0_eq : (box17501_12_gram25_left.bind (run row17501Orientation.signs 13 0x4321425353625386856281324321829692634381928381322130)) = box17501_12_gram26_run0 := by decide +kernel

private theorem box17501_12_gram26_run : box17501_12_gram25_left.bind (run row17501Orientation.signs 13 0x4321425353625386856281324321829692634381928381322130) = box17501_12_gram26_run0 :=
  box17501_12_gram26_run0_eq

private def box17501_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram26_run0 0 0 3 6 (-128964504984311) false).map Grid.toRows)
private def box17501_12_gram26_left : Option (Grid 12) := box17501_12_gram26_leftRows.map Grid.ofRows
private theorem box17501_12_gram26_left_eq : splitChild? row17501Orientation.signs box17501_12_gram26_run0 0 0 3 6 (-128964504984311) false = box17501_12_gram26_left := by decide +kernel

private def box17501_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram26_run0 0 0 3 6 (-128964504984311) true).map Grid.toRows)
private def box17501_12_gram26_right : Option (Grid 12) := box17501_12_gram26_rightRows.map Grid.ofRows
private theorem box17501_12_gram26_right_eq : splitChild? row17501Orientation.signs box17501_12_gram26_run0 0 0 3 6 (-128964504984311) true = box17501_12_gram26_right := by decide +kernel

private def box17501_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram26_left.bind (run row17501Orientation.signs 32 0x325442b3b27373b243b2b3827382b34287b1b2a7ba95b983b3827182b972b34287b17120b2a7ba957395a243b972ba4271327032b981b281b28797a573a5a395b584b98387b28792b38291829562853284328132b281829692839863926342535362))).map Grid.toRows)
private def box17501_12_gram27_run0 : Option (Grid 12) := box17501_12_gram27_run0Rows.map Grid.ofRows
private theorem box17501_12_gram27_run0_eq : (box17501_12_gram26_left.bind (run row17501Orientation.signs 32 0x325442b3b27373b243b2b3827382b34287b1b2a7ba95b983b3827182b972b34287b17120b2a7ba957395a243b972ba4271327032b981b281b28797a573a5a395b584b98387b28792b38291829562853284328132b281829692839863926342535362)) = box17501_12_gram27_run0 := by decide +kernel

private def box17501_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram27_run0.bind (run row17501Orientation.signs 17 0x325442b3b27373b243b2b3827382b34287b1b2a7ba95b983b3827182b972b34287b1))).map Grid.toRows)
private def box17501_12_gram27_run32 : Option (Grid 12) := box17501_12_gram27_run32Rows.map Grid.ofRows
private theorem box17501_12_gram27_run32_eq : (box17501_12_gram27_run0.bind (run row17501Orientation.signs 17 0x325442b3b27373b243b2b3827382b34287b1b2a7ba95b983b3827182b972b34287b1)) = box17501_12_gram27_run32 := by decide +kernel

private theorem box17501_12_gram27_run : box17501_12_gram26_left.bind (run row17501Orientation.signs 49 0x325442b3b27373b243b2b3827382b34287b1b2a7ba95b983b3827182b972b34287b17120b2a7ba957395a243b972ba4271327032b981b281b28797a573a5a395b584b98387b28792b38291829562853284328132b281829692839863926342535362) = box17501_12_gram27_run32 :=
  run_from_eq row17501Orientation.signs 32 17 0x325442b3b27373b243b2b3827382b34287b1b2a7ba95b983b3827182b972b34287b17120b2a7ba957395a243b972ba4271327032b981b281b28797a573a5a395b584b98387b28792b38291829562853284328132b281829692839863926342535362 box17501_12_gram27_run0_eq (box17501_12_gram27_run32_eq)

def box17501_12_gram27 : Tree 12 := .close 49 0x325442b3b27373b243b2b3827382b34287b1b2a7ba95b983b3827182b972b34287b17120b2a7ba957395a243b972ba4271327032b981b281b28797a573a5a395b584b98387b28792b38291829562853284328132b281829692839863926342535362
private theorem box17501_12_gram27_checked : box17501_12_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box17501_12_gram27_run (by decide +kernel)

private def box17501_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram26_right.bind (run row17501Orientation.signs 32 0x65426432432142b821b8b2a78296ba954265b584b9839283a243b382ba72b97295626452853284326432b281a2b7b2a7829697a5ba95a395a295b9854265b5849283a253b972956264528532843264328132b281b28787968296a395b98392839863926342535362))).map Grid.toRows)
private def box17501_12_gram28_run0 : Option (Grid 12) := box17501_12_gram28_run0Rows.map Grid.ofRows
private theorem box17501_12_gram28_run0_eq : (box17501_12_gram26_right.bind (run row17501Orientation.signs 32 0x65426432432142b821b8b2a78296ba954265b584b9839283a243b382ba72b97295626452853284326432b281a2b7b2a7829697a5ba95a395a295b9854265b5849283a253b972956264528532843264328132b281b28787968296a395b98392839863926342535362)) = box17501_12_gram28_run0 := by decide +kernel

private def box17501_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram28_run0.bind (run row17501Orientation.signs 20 0x65426432432142b821b8b2a78296ba954265b584b9839283a243b382ba72b9729562645285328432))).map Grid.toRows)
private def box17501_12_gram28_run32 : Option (Grid 12) := box17501_12_gram28_run32Rows.map Grid.ofRows
private theorem box17501_12_gram28_run32_eq : (box17501_12_gram28_run0.bind (run row17501Orientation.signs 20 0x65426432432142b821b8b2a78296ba954265b584b9839283a243b382ba72b9729562645285328432)) = box17501_12_gram28_run32 := by decide +kernel

private theorem box17501_12_gram28_run : box17501_12_gram26_right.bind (run row17501Orientation.signs 52 0x65426432432142b821b8b2a78296ba954265b584b9839283a243b382ba72b97295626452853284326432b281a2b7b2a7829697a5ba95a395a295b9854265b5849283a253b972956264528532843264328132b281b28787968296a395b98392839863926342535362) = box17501_12_gram28_run32 :=
  run_from_eq row17501Orientation.signs 32 20 0x65426432432142b821b8b2a78296ba954265b584b9839283a243b382ba72b97295626452853284326432b281a2b7b2a7829697a5ba95a395a295b9854265b5849283a253b972956264528532843264328132b281b28787968296a395b98392839863926342535362 box17501_12_gram28_run0_eq (box17501_12_gram28_run32_eq)

def box17501_12_gram28 : Tree 12 := .close 52 0x65426432432142b821b8b2a78296ba954265b584b9839283a243b382ba72b97295626452853284326432b281a2b7b2a7829697a5ba95a395a295b9854265b5849283a253b972956264528532843264328132b281b28787968296a395b98392839863926342535362
private theorem box17501_12_gram28_checked : box17501_12_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram28_run (by decide +kernel)

def box17501_12_gram26 : Tree 12 := .split 13 0x4321425353625386856281324321829692634381928381322130 3 6 (-128964504984311) box17501_12_gram27 box17501_12_gram28
private theorem box17501_12_gram26_checked : box17501_12_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram26_run box17501_12_gram26_left_eq box17501_12_gram26_right_eq box17501_12_gram27_checked box17501_12_gram28_checked

private def box17501_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram25_right.bind (run row17501Orientation.signs 32 0x21b8b2a7ba95b5a4b1a4b983b543b9a2b382ba72b972ba42b342a142b532a132a241a2b7b2a74253a143ba42a241b32143219586a39542539243a143853243215320a39542535362b281826153214321502161204210819361939163918251626132403143212130))).map Grid.toRows)
private def box17501_12_gram29_run0 : Option (Grid 12) := box17501_12_gram29_run0Rows.map Grid.ofRows
private theorem box17501_12_gram29_run0_eq : (box17501_12_gram25_right.bind (run row17501Orientation.signs 32 0x21b8b2a7ba95b5a4b1a4b983b543b9a2b382ba72b972ba42b342a142b532a132a241a2b7b2a74253a143ba42a241b32143219586a39542539243a143853243215320a39542535362b281826153214321502161204210819361939163918251626132403143212130)) = box17501_12_gram29_run0 := by decide +kernel

private def box17501_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram29_run0.bind (run row17501Orientation.signs 20 0x21b8b2a7ba95b5a4b1a4b983b543b9a2b382ba72b972ba42b342a142b532a132a241a2b7b2a74253))).map Grid.toRows)
private def box17501_12_gram29_run32 : Option (Grid 12) := box17501_12_gram29_run32Rows.map Grid.ofRows
private theorem box17501_12_gram29_run32_eq : (box17501_12_gram29_run0.bind (run row17501Orientation.signs 20 0x21b8b2a7ba95b5a4b1a4b983b543b9a2b382ba72b972ba42b342a142b532a132a241a2b7b2a74253)) = box17501_12_gram29_run32 := by decide +kernel

private theorem box17501_12_gram29_run : box17501_12_gram25_right.bind (run row17501Orientation.signs 52 0x21b8b2a7ba95b5a4b1a4b983b543b9a2b382ba72b972ba42b342a142b532a132a241a2b7b2a74253a143ba42a241b32143219586a39542539243a143853243215320a39542535362b281826153214321502161204210819361939163918251626132403143212130) = box17501_12_gram29_run32 :=
  run_from_eq row17501Orientation.signs 32 20 0x21b8b2a7ba95b5a4b1a4b983b543b9a2b382ba72b972ba42b342a142b532a132a241a2b7b2a74253a143ba42a241b32143219586a39542539243a143853243215320a39542535362b281826153214321502161204210819361939163918251626132403143212130 box17501_12_gram29_run0_eq (box17501_12_gram29_run32_eq)

def box17501_12_gram29 : Tree 12 := .close 52 0x21b8b2a7ba95b5a4b1a4b983b543b9a2b382ba72b972ba42b342a142b532a132a241a2b7b2a74253a143ba42a241b32143219586a39542539243a143853243215320a39542535362b281826153214321502161204210819361939163918251626132403143212130
private theorem box17501_12_gram29_checked : box17501_12_gram29.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram29_run (by decide +kernel)

def box17501_12_gram25 : Tree 12 := .split 5 0x61939180859692839863 2 3 (39470003439777) box17501_12_gram26 box17501_12_gram29
private theorem box17501_12_gram25_checked : box17501_12_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box17501_12_gram25_run box17501_12_gram25_left_eq box17501_12_gram25_right_eq box17501_12_gram26_checked box17501_12_gram29_checked

def box17501_12_gram13 : Tree 12 := .split 1 0x8032 3 6 (-140339654262072) box17501_12_gram14 box17501_12_gram25
private theorem box17501_12_gram13_checked : box17501_12_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram13_run box17501_12_gram13_left_eq box17501_12_gram13_right_eq box17501_12_gram14_checked box17501_12_gram25_checked

private def box17501_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_12_gram30_run0 : Option (Grid 12) := box17501_12_gram30_run0Rows.map Grid.ofRows
private theorem box17501_12_gram30_run0_eq : (box17501_12_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_12_gram30_run0 := by decide +kernel

private theorem box17501_12_gram30_run : box17501_12_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_12_gram30_run0 :=
  box17501_12_gram30_run0_eq

def box17501_12_gram30 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_12_gram30_checked : box17501_12_gram30.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram30_run (by decide +kernel)

def box17501_12_gram12 : Tree 12 := .split 0 0x0 2 3 (52351845395096) box17501_12_gram13 box17501_12_gram30
private theorem box17501_12_gram12_checked : box17501_12_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_12_gram12_run box17501_12_gram12_left_eq box17501_12_gram12_right_eq box17501_12_gram13_checked box17501_12_gram30_checked

def box17501_12_gram2 : Tree 12 := .split 0 0x0 3 6 (-163089952817595) box17501_12_gram3 box17501_12_gram12
private theorem box17501_12_gram2_checked : box17501_12_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram2_run box17501_12_gram2_left_eq box17501_12_gram2_right_eq box17501_12_gram3_checked box17501_12_gram12_checked

private def box17501_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320))).map Grid.toRows)
private def box17501_12_gram31_run0 : Option (Grid 12) := box17501_12_gram31_run0Rows.map Grid.ofRows
private theorem box17501_12_gram31_run0_eq : (box17501_12_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320)) = box17501_12_gram31_run0 := by decide +kernel

private theorem box17501_12_gram31_run : box17501_12_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320) = box17501_12_gram31_run0 :=
  box17501_12_gram31_run0_eq

def box17501_12_gram31 : Tree 12 := .close 4 0x3241432121304320
private theorem box17501_12_gram31_checked : box17501_12_gram31.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram31_run (by decide +kernel)

def box17501_12_gram1 : Tree 12 := .split 1 0x3260 2 3 (78115529305735) box17501_12_gram2 box17501_12_gram31
private theorem box17501_12_gram1_checked : box17501_12_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram1_run box17501_12_gram1_left_eq box17501_12_gram1_right_eq box17501_12_gram2_checked box17501_12_gram31_checked

private def box17501_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram0_right.bind (run row17501Orientation.signs 2 0x32805396))).map Grid.toRows)
private def box17501_12_gram32_run0 : Option (Grid 12) := box17501_12_gram32_run0Rows.map Grid.ofRows
private theorem box17501_12_gram32_run0_eq : (box17501_12_gram0_right.bind (run row17501Orientation.signs 2 0x32805396)) = box17501_12_gram32_run0 := by decide +kernel

private theorem box17501_12_gram32_run : box17501_12_gram0_right.bind (run row17501Orientation.signs 2 0x32805396) = box17501_12_gram32_run0 :=
  box17501_12_gram32_run0_eq

private def box17501_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram32_run0 0 0 2 3 (85227699919697) false).map Grid.toRows)
private def box17501_12_gram32_left : Option (Grid 12) := box17501_12_gram32_leftRows.map Grid.ofRows
private theorem box17501_12_gram32_left_eq : splitChild? row17501Orientation.signs box17501_12_gram32_run0 0 0 2 3 (85227699919697) false = box17501_12_gram32_left := by decide +kernel

private def box17501_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram32_run0 0 0 2 3 (85227699919697) true).map Grid.toRows)
private def box17501_12_gram32_right : Option (Grid 12) := box17501_12_gram32_rightRows.map Grid.ofRows
private theorem box17501_12_gram32_right_eq : splitChild? row17501Orientation.signs box17501_12_gram32_run0 0 0 2 3 (85227699919697) true = box17501_12_gram32_right := by decide +kernel

private def box17501_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram32_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_12_gram33_run0 : Option (Grid 12) := box17501_12_gram33_run0Rows.map Grid.ofRows
private theorem box17501_12_gram33_run0_eq : (box17501_12_gram32_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_12_gram33_run0 := by decide +kernel

private theorem box17501_12_gram33_run : box17501_12_gram32_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_12_gram33_run0 :=
  box17501_12_gram33_run0_eq

private def box17501_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram33_run0 0 0 3 6 (-72088758595504) false).map Grid.toRows)
private def box17501_12_gram33_left : Option (Grid 12) := box17501_12_gram33_leftRows.map Grid.ofRows
private theorem box17501_12_gram33_left_eq : splitChild? row17501Orientation.signs box17501_12_gram33_run0 0 0 3 6 (-72088758595504) false = box17501_12_gram33_left := by decide +kernel

private def box17501_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram33_run0 0 0 3 6 (-72088758595504) true).map Grid.toRows)
private def box17501_12_gram33_right : Option (Grid 12) := box17501_12_gram33_rightRows.map Grid.ofRows
private theorem box17501_12_gram33_right_eq : splitChild? row17501Orientation.signs box17501_12_gram33_run0 0 0 3 6 (-72088758595504) true = box17501_12_gram33_right := by decide +kernel

private theorem box17501_12_gram34_run : box17501_12_gram33_left.bind (run row17501Orientation.signs 0 0x0) = box17501_12_gram33_left :=
  run_from_zero row17501Orientation.signs 0 box17501_12_gram33_left

private def box17501_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram33_left 0 0 2 3 (55907930702077) false).map Grid.toRows)
private def box17501_12_gram34_left : Option (Grid 12) := box17501_12_gram34_leftRows.map Grid.ofRows
private theorem box17501_12_gram34_left_eq : splitChild? row17501Orientation.signs box17501_12_gram33_left 0 0 2 3 (55907930702077) false = box17501_12_gram34_left := by decide +kernel

private def box17501_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram33_left 0 0 2 3 (55907930702077) true).map Grid.toRows)
private def box17501_12_gram34_right : Option (Grid 12) := box17501_12_gram34_rightRows.map Grid.ofRows
private theorem box17501_12_gram34_right_eq : splitChild? row17501Orientation.signs box17501_12_gram33_left 0 0 2 3 (55907930702077) true = box17501_12_gram34_right := by decide +kernel

private def box17501_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram34_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_12_gram35_run0 : Option (Grid 12) := box17501_12_gram35_run0Rows.map Grid.ofRows
private theorem box17501_12_gram35_run0_eq : (box17501_12_gram34_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_12_gram35_run0 := by decide +kernel

private theorem box17501_12_gram35_run : box17501_12_gram34_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_12_gram35_run0 :=
  box17501_12_gram35_run0_eq

private def box17501_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram35_run0 0 0 3 6 (-94839057151027) false).map Grid.toRows)
private def box17501_12_gram35_left : Option (Grid 12) := box17501_12_gram35_leftRows.map Grid.ofRows
private theorem box17501_12_gram35_left_eq : splitChild? row17501Orientation.signs box17501_12_gram35_run0 0 0 3 6 (-94839057151027) false = box17501_12_gram35_left := by decide +kernel

private def box17501_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram35_run0 0 0 3 6 (-94839057151027) true).map Grid.toRows)
private def box17501_12_gram35_right : Option (Grid 12) := box17501_12_gram35_rightRows.map Grid.ofRows
private theorem box17501_12_gram35_right_eq : splitChild? row17501Orientation.signs box17501_12_gram35_run0 0 0 3 6 (-94839057151027) true = box17501_12_gram35_right := by decide +kernel

private def box17501_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram35_left.bind (run row17501Orientation.signs 7 0x6193918080328296809692839863))).map Grid.toRows)
private def box17501_12_gram36_run0 : Option (Grid 12) := box17501_12_gram36_run0Rows.map Grid.ofRows
private theorem box17501_12_gram36_run0_eq : (box17501_12_gram35_left.bind (run row17501Orientation.signs 7 0x6193918080328296809692839863)) = box17501_12_gram36_run0 := by decide +kernel

private theorem box17501_12_gram36_run : box17501_12_gram35_left.bind (run row17501Orientation.signs 7 0x6193918080328296809692839863) = box17501_12_gram36_run0 :=
  box17501_12_gram36_run0_eq

private def box17501_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram36_run0 0 0 2 3 (41248046093267) false).map Grid.toRows)
private def box17501_12_gram36_left : Option (Grid 12) := box17501_12_gram36_leftRows.map Grid.ofRows
private theorem box17501_12_gram36_left_eq : splitChild? row17501Orientation.signs box17501_12_gram36_run0 0 0 2 3 (41248046093267) false = box17501_12_gram36_left := by decide +kernel

private def box17501_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_12_gram36_run0 0 0 2 3 (41248046093267) true).map Grid.toRows)
private def box17501_12_gram36_right : Option (Grid 12) := box17501_12_gram36_rightRows.map Grid.ofRows
private theorem box17501_12_gram36_right_eq : splitChild? row17501Orientation.signs box17501_12_gram36_run0 0 0 2 3 (41248046093267) true = box17501_12_gram36_right := by decide +kernel

private def box17501_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram36_left.bind (run row17501Orientation.signs 23 0x10636052504261324031615443626452643242656452643243214253432151324381536251626152813221305320))).map Grid.toRows)
private def box17501_12_gram37_run0 : Option (Grid 12) := box17501_12_gram37_run0Rows.map Grid.ofRows
private theorem box17501_12_gram37_run0_eq : (box17501_12_gram36_left.bind (run row17501Orientation.signs 23 0x10636052504261324031615443626452643242656452643243214253432151324381536251626152813221305320)) = box17501_12_gram37_run0 := by decide +kernel

private theorem box17501_12_gram37_run : box17501_12_gram36_left.bind (run row17501Orientation.signs 23 0x10636052504261324031615443626452643242656452643243214253432151324381536251626152813221305320) = box17501_12_gram37_run0 :=
  box17501_12_gram37_run0_eq

def box17501_12_gram37 : Tree 12 := .close 23 0x10636052504261324031615443626452643242656452643243214253432151324381536251626152813221305320
private theorem box17501_12_gram37_checked : box17501_12_gram37.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box17501_12_gram37_run (by decide +kernel)

private def box17501_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram36_right.bind (run row17501Orientation.signs 7 0x6031613061206083613280322130))).map Grid.toRows)
private def box17501_12_gram38_run0 : Option (Grid 12) := box17501_12_gram38_run0Rows.map Grid.ofRows
private theorem box17501_12_gram38_run0_eq : (box17501_12_gram36_right.bind (run row17501Orientation.signs 7 0x6031613061206083613280322130)) = box17501_12_gram38_run0 := by decide +kernel

private theorem box17501_12_gram38_run : box17501_12_gram36_right.bind (run row17501Orientation.signs 7 0x6031613061206083613280322130) = box17501_12_gram38_run0 :=
  box17501_12_gram38_run0_eq

def box17501_12_gram38 : Tree 12 := .close 7 0x6031613061206083613280322130
private theorem box17501_12_gram38_checked : box17501_12_gram38.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram38_run (by decide +kernel)

def box17501_12_gram36 : Tree 12 := .split 7 0x6193918080328296809692839863 2 3 (41248046093267) box17501_12_gram37 box17501_12_gram38
private theorem box17501_12_gram36_checked : box17501_12_gram36.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram36_run box17501_12_gram36_left_eq box17501_12_gram36_right_eq box17501_12_gram37_checked box17501_12_gram38_checked

private def box17501_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram35_right.bind (run row17501Orientation.signs 5 0x10636152216061306183))).map Grid.toRows)
private def box17501_12_gram39_run0 : Option (Grid 12) := box17501_12_gram39_run0Rows.map Grid.ofRows
private theorem box17501_12_gram39_run0_eq : (box17501_12_gram35_right.bind (run row17501Orientation.signs 5 0x10636152216061306183)) = box17501_12_gram39_run0 := by decide +kernel

private theorem box17501_12_gram39_run : box17501_12_gram35_right.bind (run row17501Orientation.signs 5 0x10636152216061306183) = box17501_12_gram39_run0 :=
  box17501_12_gram39_run0_eq

def box17501_12_gram39 : Tree 12 := .close 5 0x10636152216061306183
private theorem box17501_12_gram39_checked : box17501_12_gram39.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram39_run (by decide +kernel)

def box17501_12_gram35 : Tree 12 := .split 1 0x2130 3 6 (-94839057151027) box17501_12_gram36 box17501_12_gram39
private theorem box17501_12_gram35_checked : box17501_12_gram35.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram35_run box17501_12_gram35_left_eq box17501_12_gram35_right_eq box17501_12_gram36_checked box17501_12_gram39_checked

private def box17501_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_12_gram40_run0 : Option (Grid 12) := box17501_12_gram40_run0Rows.map Grid.ofRows
private theorem box17501_12_gram40_run0_eq : (box17501_12_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_12_gram40_run0 := by decide +kernel

private theorem box17501_12_gram40_run : box17501_12_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_12_gram40_run0 :=
  box17501_12_gram40_run0_eq

def box17501_12_gram40 : Tree 12 := .close 3 0x324143212130
private theorem box17501_12_gram40_checked : box17501_12_gram40.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram40_run (by decide +kernel)

def box17501_12_gram34 : Tree 12 := .split 0 0x0 2 3 (55907930702077) box17501_12_gram35 box17501_12_gram40
private theorem box17501_12_gram34_checked : box17501_12_gram34.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram34_run box17501_12_gram34_left_eq box17501_12_gram34_right_eq box17501_12_gram35_checked box17501_12_gram40_checked

private def box17501_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram33_right.bind (run row17501Orientation.signs 4 0x6152216061306183))).map Grid.toRows)
private def box17501_12_gram41_run0 : Option (Grid 12) := box17501_12_gram41_run0Rows.map Grid.ofRows
private theorem box17501_12_gram41_run0_eq : (box17501_12_gram33_right.bind (run row17501Orientation.signs 4 0x6152216061306183)) = box17501_12_gram41_run0 := by decide +kernel

private theorem box17501_12_gram41_run : box17501_12_gram33_right.bind (run row17501Orientation.signs 4 0x6152216061306183) = box17501_12_gram41_run0 :=
  box17501_12_gram41_run0_eq

def box17501_12_gram41 : Tree 12 := .close 4 0x6152216061306183
private theorem box17501_12_gram41_checked : box17501_12_gram41.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram41_run (by decide +kernel)

def box17501_12_gram33 : Tree 12 := .split 1 0x2130 3 6 (-72088758595504) box17501_12_gram34 box17501_12_gram41
private theorem box17501_12_gram33_checked : box17501_12_gram33.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box17501_12_gram33_run box17501_12_gram33_left_eq box17501_12_gram33_right_eq box17501_12_gram34_checked box17501_12_gram41_checked

private def box17501_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_12_gram32_right.bind (run row17501Orientation.signs 3 0x324121304320))).map Grid.toRows)
private def box17501_12_gram42_run0 : Option (Grid 12) := box17501_12_gram42_run0Rows.map Grid.ofRows
private theorem box17501_12_gram42_run0_eq : (box17501_12_gram32_right.bind (run row17501Orientation.signs 3 0x324121304320)) = box17501_12_gram42_run0 := by decide +kernel

private theorem box17501_12_gram42_run : box17501_12_gram32_right.bind (run row17501Orientation.signs 3 0x324121304320) = box17501_12_gram42_run0 :=
  box17501_12_gram42_run0_eq

def box17501_12_gram42 : Tree 12 := .close 3 0x324121304320
private theorem box17501_12_gram42_checked : box17501_12_gram42.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box17501_12_gram42_run (by decide +kernel)

def box17501_12_gram32 : Tree 12 := .split 2 0x32805396 2 3 (85227699919697) box17501_12_gram33 box17501_12_gram42
private theorem box17501_12_gram32_checked : box17501_12_gram32.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_12_gram32_run box17501_12_gram32_left_eq box17501_12_gram32_right_eq box17501_12_gram33_checked box17501_12_gram42_checked

def box17501_12_gram0 : Tree 12 := .split 7 0x4031b287426597a5649584b27382 3 6 (-117589355706549) box17501_12_gram1 box17501_12_gram32
private theorem box17501_12_gram0_checked : box17501_12_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_12_start = true :=
  Tree.checkToFrom_split_eq box17501_12_gram0_run box17501_12_gram0_left_eq box17501_12_gram0_right_eq box17501_12_gram1_checked box17501_12_gram32_checked

def box17501_12 : CoherenceTree 12 := .box box17501_12_gram0

theorem box17501_12_checked : box17501_12.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box17501_12_gram0)
    box17501_12_start_eq box17501_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
