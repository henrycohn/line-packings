module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box9456_11_start : Option (Grid 12) := box9456_11_startRows.map Grid.ofRows
private theorem box9456_11_start_eq : (some (angleStart row9456Pattern row9456Cuts (208221114021707, 208590549928640))) = box9456_11_start := by decide +kernel

private def box9456_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_start.bind (run row9456Orientation.signs 4 0x9674908390425042))).map Grid.toRows)
private def box9456_11_gram0_run0 : Option (Grid 12) := box9456_11_gram0_run0Rows.map Grid.ofRows
private theorem box9456_11_gram0_run0_eq : (box9456_11_start.bind (run row9456Orientation.signs 4 0x9674908390425042)) = box9456_11_gram0_run0 := by decide +kernel

private theorem box9456_11_gram0_run : box9456_11_start.bind (run row9456Orientation.signs 4 0x9674908390425042) = box9456_11_gram0_run0 :=
  box9456_11_gram0_run0_eq

private def box9456_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram0_run0 0 0 5 6 (112494542167747) false).map Grid.toRows)
private def box9456_11_gram0_left : Option (Grid 12) := box9456_11_gram0_leftRows.map Grid.ofRows
private theorem box9456_11_gram0_left_eq : splitChild? row9456Orientation.signs box9456_11_gram0_run0 0 0 5 6 (112494542167747) false = box9456_11_gram0_left := by decide +kernel

private def box9456_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram0_run0 0 0 5 6 (112494542167747) true).map Grid.toRows)
private def box9456_11_gram0_right : Option (Grid 12) := box9456_11_gram0_rightRows.map Grid.ofRows
private theorem box9456_11_gram0_right_eq : splitChild? row9456Orientation.signs box9456_11_gram0_run0 0 0 5 6 (112494542167747) true = box9456_11_gram0_right := by decide +kernel

private def box9456_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram0_left.bind (run row9456Orientation.signs 12 0x40314380431076b940314380431040314380431040314380))).map Grid.toRows)
private def box9456_11_gram1_run0 : Option (Grid 12) := box9456_11_gram1_run0Rows.map Grid.ofRows
private theorem box9456_11_gram1_run0_eq : (box9456_11_gram0_left.bind (run row9456Orientation.signs 12 0x40314380431076b940314380431040314380431040314380)) = box9456_11_gram1_run0 := by decide +kernel

private theorem box9456_11_gram1_run : box9456_11_gram0_left.bind (run row9456Orientation.signs 12 0x40314380431076b940314380431040314380431040314380) = box9456_11_gram1_run0 :=
  box9456_11_gram1_run0_eq

private def box9456_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram1_run0 0 0 6 9 (-118378778415149) false).map Grid.toRows)
private def box9456_11_gram1_left : Option (Grid 12) := box9456_11_gram1_leftRows.map Grid.ofRows
private theorem box9456_11_gram1_left_eq : splitChild? row9456Orientation.signs box9456_11_gram1_run0 0 0 6 9 (-118378778415149) false = box9456_11_gram1_left := by decide +kernel

private def box9456_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram1_run0 0 0 6 9 (-118378778415149) true).map Grid.toRows)
private def box9456_11_gram1_right : Option (Grid 12) := box9456_11_gram1_rightRows.map Grid.ofRows
private theorem box9456_11_gram1_right_eq : splitChild? row9456Orientation.signs box9456_11_gram1_run0 0 0 6 9 (-118378778415149) true = box9456_11_gram1_right := by decide +kernel

private def box9456_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_11_gram2_run0 : Option (Grid 12) := box9456_11_gram2_run0Rows.map Grid.ofRows
private theorem box9456_11_gram2_run0_eq : (box9456_11_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_11_gram2_run0 := by decide +kernel

private theorem box9456_11_gram2_run : box9456_11_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_11_gram2_run0 :=
  box9456_11_gram2_run0_eq

def box9456_11_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_11_gram2_checked : box9456_11_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_11_gram2_run (by decide +kernel)

private def box9456_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram1_right.bind (run row9456Orientation.signs 5 0xa9852140814340314310))).map Grid.toRows)
private def box9456_11_gram3_run0 : Option (Grid 12) := box9456_11_gram3_run0Rows.map Grid.ofRows
private theorem box9456_11_gram3_run0_eq : (box9456_11_gram1_right.bind (run row9456Orientation.signs 5 0xa9852140814340314310)) = box9456_11_gram3_run0 := by decide +kernel

private theorem box9456_11_gram3_run : box9456_11_gram1_right.bind (run row9456Orientation.signs 5 0xa9852140814340314310) = box9456_11_gram3_run0 :=
  box9456_11_gram3_run0_eq

private def box9456_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram3_run0 0 0 5 6 (69541351826102) false).map Grid.toRows)
private def box9456_11_gram3_left : Option (Grid 12) := box9456_11_gram3_leftRows.map Grid.ofRows
private theorem box9456_11_gram3_left_eq : splitChild? row9456Orientation.signs box9456_11_gram3_run0 0 0 5 6 (69541351826102) false = box9456_11_gram3_left := by decide +kernel

private def box9456_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram3_run0 0 0 5 6 (69541351826102) true).map Grid.toRows)
private def box9456_11_gram3_right : Option (Grid 12) := box9456_11_gram3_rightRows.map Grid.ofRows
private theorem box9456_11_gram3_right_eq : splitChild? row9456Orientation.signs box9456_11_gram3_run0 0 0 5 6 (69541351826102) true = box9456_11_gram3_right := by decide +kernel

private def box9456_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box9456_11_gram4_run0 : Option (Grid 12) := box9456_11_gram4_run0Rows.map Grid.ofRows
private theorem box9456_11_gram4_run0_eq : (box9456_11_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265)) = box9456_11_gram4_run0 := by decide +kernel

private theorem box9456_11_gram4_run : box9456_11_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265) = box9456_11_gram4_run0 :=
  box9456_11_gram4_run0_eq

def box9456_11_gram4 : Tree 12 := .close 2 0xa652a265
private theorem box9456_11_gram4_checked : box9456_11_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_11_gram4_run (by decide +kernel)

private def box9456_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram3_right.bind (run row9456Orientation.signs 2 0x92a5a265))).map Grid.toRows)
private def box9456_11_gram5_run0 : Option (Grid 12) := box9456_11_gram5_run0Rows.map Grid.ofRows
private theorem box9456_11_gram5_run0_eq : (box9456_11_gram3_right.bind (run row9456Orientation.signs 2 0x92a5a265)) = box9456_11_gram5_run0 := by decide +kernel

private theorem box9456_11_gram5_run : box9456_11_gram3_right.bind (run row9456Orientation.signs 2 0x92a5a265) = box9456_11_gram5_run0 :=
  box9456_11_gram5_run0_eq

private def box9456_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram5_run0 0 0 6 9 (-86907994105656) false).map Grid.toRows)
private def box9456_11_gram5_left : Option (Grid 12) := box9456_11_gram5_leftRows.map Grid.ofRows
private theorem box9456_11_gram5_left_eq : splitChild? row9456Orientation.signs box9456_11_gram5_run0 0 0 6 9 (-86907994105656) false = box9456_11_gram5_left := by decide +kernel

private def box9456_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram5_run0 0 0 6 9 (-86907994105656) true).map Grid.toRows)
private def box9456_11_gram5_right : Option (Grid 12) := box9456_11_gram5_rightRows.map Grid.ofRows
private theorem box9456_11_gram5_right_eq : splitChild? row9456Orientation.signs box9456_11_gram5_run0 0 0 6 9 (-86907994105656) true = box9456_11_gram5_right := by decide +kernel

private def box9456_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram5_left.bind (run row9456Orientation.signs 3 0x8793938776b9))).map Grid.toRows)
private def box9456_11_gram6_run0 : Option (Grid 12) := box9456_11_gram6_run0Rows.map Grid.ofRows
private theorem box9456_11_gram6_run0_eq : (box9456_11_gram5_left.bind (run row9456Orientation.signs 3 0x8793938776b9)) = box9456_11_gram6_run0 := by decide +kernel

private theorem box9456_11_gram6_run : box9456_11_gram5_left.bind (run row9456Orientation.signs 3 0x8793938776b9) = box9456_11_gram6_run0 :=
  box9456_11_gram6_run0_eq

private def box9456_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram6_run0 0 0 5 6 (91017946996924) false).map Grid.toRows)
private def box9456_11_gram6_left : Option (Grid 12) := box9456_11_gram6_leftRows.map Grid.ofRows
private theorem box9456_11_gram6_left_eq : splitChild? row9456Orientation.signs box9456_11_gram6_run0 0 0 5 6 (91017946996924) false = box9456_11_gram6_left := by decide +kernel

private def box9456_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram6_run0 0 0 5 6 (91017946996924) true).map Grid.toRows)
private def box9456_11_gram6_right : Option (Grid 12) := box9456_11_gram6_rightRows.map Grid.ofRows
private theorem box9456_11_gram6_right_eq : splitChild? row9456Orientation.signs box9456_11_gram6_run0 0 0 5 6 (91017946996924) true = box9456_11_gram6_right := by decide +kernel

private def box9456_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram6_left.bind (run row9456Orientation.signs 8 0x82a6867187939387b2a5a26587648671))).map Grid.toRows)
private def box9456_11_gram7_run0 : Option (Grid 12) := box9456_11_gram7_run0Rows.map Grid.ofRows
private theorem box9456_11_gram7_run0_eq : (box9456_11_gram6_left.bind (run row9456Orientation.signs 8 0x82a6867187939387b2a5a26587648671)) = box9456_11_gram7_run0 := by decide +kernel

private theorem box9456_11_gram7_run : box9456_11_gram6_left.bind (run row9456Orientation.signs 8 0x82a6867187939387b2a5a26587648671) = box9456_11_gram7_run0 :=
  box9456_11_gram7_run0_eq

private def box9456_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram7_run0 0 0 6 9 (-102643386260403) false).map Grid.toRows)
private def box9456_11_gram7_left : Option (Grid 12) := box9456_11_gram7_leftRows.map Grid.ofRows
private theorem box9456_11_gram7_left_eq : splitChild? row9456Orientation.signs box9456_11_gram7_run0 0 0 6 9 (-102643386260403) false = box9456_11_gram7_left := by decide +kernel

private def box9456_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram7_run0 0 0 6 9 (-102643386260403) true).map Grid.toRows)
private def box9456_11_gram7_right : Option (Grid 12) := box9456_11_gram7_rightRows.map Grid.ofRows
private theorem box9456_11_gram7_right_eq : splitChild? row9456Orientation.signs box9456_11_gram7_run0 0 0 6 9 (-102643386260403) true = box9456_11_gram7_right := by decide +kernel

private def box9456_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram7_left.bind (run row9456Orientation.signs 32 0x42b8b897428782a6b49682967286b2768674876487939873867172612130321076b996b7938782a672962184817461748764867176b974b942b6b496b29681969176))).map Grid.toRows)
private def box9456_11_gram8_run0 : Option (Grid 12) := box9456_11_gram8_run0Rows.map Grid.ofRows
private theorem box9456_11_gram8_run0_eq : (box9456_11_gram7_left.bind (run row9456Orientation.signs 32 0x42b8b897428782a6b49682967286b2768674876487939873867172612130321076b996b7938782a672962184817461748764867176b974b942b6b496b29681969176)) = box9456_11_gram8_run0 := by decide +kernel

private def box9456_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram8_run0.bind (run row9456Orientation.signs 1 0x42b8))).map Grid.toRows)
private def box9456_11_gram8_run32 : Option (Grid 12) := box9456_11_gram8_run32Rows.map Grid.ofRows
private theorem box9456_11_gram8_run32_eq : (box9456_11_gram8_run0.bind (run row9456Orientation.signs 1 0x42b8)) = box9456_11_gram8_run32 := by decide +kernel

private theorem box9456_11_gram8_run : box9456_11_gram7_left.bind (run row9456Orientation.signs 33 0x42b8b897428782a6b49682967286b2768674876487939873867172612130321076b996b7938782a672962184817461748764867176b974b942b6b496b29681969176) = box9456_11_gram8_run32 :=
  run_from_eq row9456Orientation.signs 32 1 0x42b8b897428782a6b49682967286b2768674876487939873867172612130321076b996b7938782a672962184817461748764867176b974b942b6b496b29681969176 box9456_11_gram8_run0_eq (box9456_11_gram8_run32_eq)

def box9456_11_gram8 : Tree 12 := .close 33 0x42b8b897428782a6b49682967286b2768674876487939873867172612130321076b996b7938782a672962184817461748764867176b974b942b6b496b29681969176
private theorem box9456_11_gram8_checked : box9456_11_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box9456_11_gram8_run (by decide +kernel)

private def box9456_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram7_right.bind (run row9456Orientation.signs 32 0x3210329893b7b397218782a6729692a5a96586748174879372839873867372637163a9802130321063b9b398639893b7b397937621848764a06260329041603163b9b3986398b897b397938782a69176817686949873632032106084b8648764867176b974b9b49681969176))).map Grid.toRows)
private def box9456_11_gram9_run0 : Option (Grid 12) := box9456_11_gram9_run0Rows.map Grid.ofRows
private theorem box9456_11_gram9_run0_eq : (box9456_11_gram7_right.bind (run row9456Orientation.signs 32 0x3210329893b7b397218782a6729692a5a96586748174879372839873867372637163a9802130321063b9b398639893b7b397937621848764a06260329041603163b9b3986398b897b397938782a69176817686949873632032106084b8648764867176b974b9b49681969176)) = box9456_11_gram9_run0 := by decide +kernel

private def box9456_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram9_run0.bind (run row9456Orientation.signs 22 0x3210329893b7b397218782a6729692a5a96586748174879372839873867372637163a9802130321063b9b398))).map Grid.toRows)
private def box9456_11_gram9_run32 : Option (Grid 12) := box9456_11_gram9_run32Rows.map Grid.ofRows
private theorem box9456_11_gram9_run32_eq : (box9456_11_gram9_run0.bind (run row9456Orientation.signs 22 0x3210329893b7b397218782a6729692a5a96586748174879372839873867372637163a9802130321063b9b398)) = box9456_11_gram9_run32 := by decide +kernel

private theorem box9456_11_gram9_run : box9456_11_gram7_right.bind (run row9456Orientation.signs 54 0x3210329893b7b397218782a6729692a5a96586748174879372839873867372637163a9802130321063b9b398639893b7b397937621848764a06260329041603163b9b3986398b897b397938782a69176817686949873632032106084b8648764867176b974b9b49681969176) = box9456_11_gram9_run32 :=
  run_from_eq row9456Orientation.signs 32 22 0x3210329893b7b397218782a6729692a5a96586748174879372839873867372637163a9802130321063b9b398639893b7b397937621848764a06260329041603163b9b3986398b897b397938782a69176817686949873632032106084b8648764867176b974b9b49681969176 box9456_11_gram9_run0_eq (box9456_11_gram9_run32_eq)

def box9456_11_gram9 : Tree 12 := .close 54 0x3210329893b7b397218782a6729692a5a96586748174879372839873867372637163a9802130321063b9b398639893b7b397937621848764a06260329041603163b9b3986398b897b397938782a69176817686949873632032106084b8648764867176b974b9b49681969176
private theorem box9456_11_gram9_checked : box9456_11_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box9456_11_gram9_run (by decide +kernel)

def box9456_11_gram7 : Tree 12 := .split 8 0x82a6867187939387b2a5a26587648671 6 9 (-102643386260403) box9456_11_gram8 box9456_11_gram9
private theorem box9456_11_gram7_checked : box9456_11_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box9456_11_gram7_run box9456_11_gram7_left_eq box9456_11_gram7_right_eq box9456_11_gram8_checked box9456_11_gram9_checked

private def box9456_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram6_right.bind (run row9456Orientation.signs 9 0x82a68671879393878176a265926587648671))).map Grid.toRows)
private def box9456_11_gram10_run0 : Option (Grid 12) := box9456_11_gram10_run0Rows.map Grid.ofRows
private theorem box9456_11_gram10_run0_eq : (box9456_11_gram6_right.bind (run row9456Orientation.signs 9 0x82a68671879393878176a265926587648671)) = box9456_11_gram10_run0 := by decide +kernel

private theorem box9456_11_gram10_run : box9456_11_gram6_right.bind (run row9456Orientation.signs 9 0x82a68671879393878176a265926587648671) = box9456_11_gram10_run0 :=
  box9456_11_gram10_run0_eq

private def box9456_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram10_run0 0 0 6 9 (-102643386260403) false).map Grid.toRows)
private def box9456_11_gram10_left : Option (Grid 12) := box9456_11_gram10_leftRows.map Grid.ofRows
private theorem box9456_11_gram10_left_eq : splitChild? row9456Orientation.signs box9456_11_gram10_run0 0 0 6 9 (-102643386260403) false = box9456_11_gram10_left := by decide +kernel

private def box9456_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram10_run0 0 0 6 9 (-102643386260403) true).map Grid.toRows)
private def box9456_11_gram10_right : Option (Grid 12) := box9456_11_gram10_rightRows.map Grid.ofRows
private theorem box9456_11_gram10_right_eq : splitChild? row9456Orientation.signs box9456_11_gram10_run0 0 0 6 9 (-102643386260403) true = box9456_11_gram10_right := by decide +kernel

private def box9456_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram10_left.bind (run row9456Orientation.signs 20 0x8174879371838132823121303210938782a62184817487648671829076b974b9b496819691769265))).map Grid.toRows)
private def box9456_11_gram11_run0 : Option (Grid 12) := box9456_11_gram11_run0Rows.map Grid.ofRows
private theorem box9456_11_gram11_run0_eq : (box9456_11_gram10_left.bind (run row9456Orientation.signs 20 0x8174879371838132823121303210938782a62184817487648671829076b974b9b496819691769265)) = box9456_11_gram11_run0 := by decide +kernel

private theorem box9456_11_gram11_run : box9456_11_gram10_left.bind (run row9456Orientation.signs 20 0x8174879371838132823121303210938782a62184817487648671829076b974b9b496819691769265) = box9456_11_gram11_run0 :=
  box9456_11_gram11_run0_eq

def box9456_11_gram11 : Tree 12 := .close 20 0x8174879371838132823121303210938782a62184817487648671829076b974b9b496819691769265
private theorem box9456_11_gram11_checked : box9456_11_gram11.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box9456_11_gram11_run (by decide +kernel)

private def box9456_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram10_right.bind (run row9456Orientation.signs 32 0x408280428231403121304310321043b993b7b39782a69376218486734031829063b943b9b3986398b897b397938781768694b86487648793718398739082867190416320938782a69176817660848764867176b974b9b49681969176))).map Grid.toRows)
private def box9456_11_gram12_run0 : Option (Grid 12) := box9456_11_gram12_run0Rows.map Grid.ofRows
private theorem box9456_11_gram12_run0_eq : (box9456_11_gram10_right.bind (run row9456Orientation.signs 32 0x408280428231403121304310321043b993b7b39782a69376218486734031829063b943b9b3986398b897b397938781768694b86487648793718398739082867190416320938782a69176817660848764867176b974b9b49681969176)) = box9456_11_gram12_run0 := by decide +kernel

private def box9456_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram12_run0.bind (run row9456Orientation.signs 14 0x408280428231403121304310321043b993b7b39782a6937621848673))).map Grid.toRows)
private def box9456_11_gram12_run32 : Option (Grid 12) := box9456_11_gram12_run32Rows.map Grid.ofRows
private theorem box9456_11_gram12_run32_eq : (box9456_11_gram12_run0.bind (run row9456Orientation.signs 14 0x408280428231403121304310321043b993b7b39782a6937621848673)) = box9456_11_gram12_run32 := by decide +kernel

private theorem box9456_11_gram12_run : box9456_11_gram10_right.bind (run row9456Orientation.signs 46 0x408280428231403121304310321043b993b7b39782a69376218486734031829063b943b9b3986398b897b397938781768694b86487648793718398739082867190416320938782a69176817660848764867176b974b9b49681969176) = box9456_11_gram12_run32 :=
  run_from_eq row9456Orientation.signs 32 14 0x408280428231403121304310321043b993b7b39782a69376218486734031829063b943b9b3986398b897b397938781768694b86487648793718398739082867190416320938782a69176817660848764867176b974b9b49681969176 box9456_11_gram12_run0_eq (box9456_11_gram12_run32_eq)

def box9456_11_gram12 : Tree 12 := .close 46 0x408280428231403121304310321043b993b7b39782a69376218486734031829063b943b9b3986398b897b397938781768694b86487648793718398739082867190416320938782a69176817660848764867176b974b9b49681969176
private theorem box9456_11_gram12_checked : box9456_11_gram12.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box9456_11_gram12_run (by decide +kernel)

def box9456_11_gram10 : Tree 12 := .split 9 0x82a68671879393878176a265926587648671 6 9 (-102643386260403) box9456_11_gram11 box9456_11_gram12
private theorem box9456_11_gram10_checked : box9456_11_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box9456_11_gram10_run box9456_11_gram10_left_eq box9456_11_gram10_right_eq box9456_11_gram11_checked box9456_11_gram12_checked

def box9456_11_gram6 : Tree 12 := .split 3 0x8793938776b9 5 6 (91017946996924) box9456_11_gram7 box9456_11_gram10
private theorem box9456_11_gram6_checked : box9456_11_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box9456_11_gram6_run box9456_11_gram6_left_eq box9456_11_gram6_right_eq box9456_11_gram7_checked box9456_11_gram10_checked

private def box9456_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram5_right.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873438281328231403172302130321074b9938782a6b496a49681968694218487648793708398737263438282312130321085ba76b963988196218496749174b86487648231321076b974b9938782a6b496819686942184967491748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164))).map Grid.toRows)
private def box9456_11_gram13_run0 : Option (Grid 12) := box9456_11_gram13_run0Rows.map Grid.ofRows
private theorem box9456_11_gram13_run0_eq : (box9456_11_gram5_right.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873438281328231403172302130321074b9938782a6b496a49681968694218487648793708398737263438282312130321085ba76b963988196218496749174b86487648231321076b974b9938782a6b496819686942184967491748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164)) = box9456_11_gram13_run0 := by decide +kernel

private def box9456_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram13_run0.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873438281328231403172302130321074b9938782a6b496a49681968694218487648793708398737263438282312130321085ba76b963988196218496749174b864))).map Grid.toRows)
private def box9456_11_gram13_run32 : Option (Grid 12) := box9456_11_gram13_run32Rows.map Grid.ofRows
private theorem box9456_11_gram13_run32_eq : (box9456_11_gram13_run0.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873438281328231403172302130321074b9938782a6b496a49681968694218487648793708398737263438282312130321085ba76b963988196218496749174b864)) = box9456_11_gram13_run32 := by decide +kernel

private def box9456_11_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram13_run32.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873))).map Grid.toRows)
private def box9456_11_gram13_run64 : Option (Grid 12) := box9456_11_gram13_run64Rows.map Grid.ofRows
private theorem box9456_11_gram13_run64_eq : (box9456_11_gram13_run32.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873)) = box9456_11_gram13_run64 := by decide +kernel

private def box9456_11_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram13_run64.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a183718370838073))).map Grid.toRows)
private def box9456_11_gram13_run96 : Option (Grid 12) := box9456_11_gram13_run96Rows.map Grid.ofRows
private theorem box9456_11_gram13_run96_eq : (box9456_11_gram13_run64.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a183718370838073)) = box9456_11_gram13_run96 := by decide +kernel

private def box9456_11_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram13_run96.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b2))).map Grid.toRows)
private def box9456_11_gram13_run128 : Option (Grid 12) := box9456_11_gram13_run128Rows.map Grid.ofRows
private theorem box9456_11_gram13_run128_eq : (box9456_11_gram13_run96.bind (run row9456Orientation.signs 32 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b2)) = box9456_11_gram13_run128 := by decide +kernel

private def box9456_11_gram13_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram13_run128.bind (run row9456Orientation.signs 12 0x3296937692a5a295a98563a463749263a4b285a26392a382))).map Grid.toRows)
private def box9456_11_gram13_run160 : Option (Grid 12) := box9456_11_gram13_run160Rows.map Grid.ofRows
private theorem box9456_11_gram13_run160_eq : (box9456_11_gram13_run128.bind (run row9456Orientation.signs 12 0x3296937692a5a295a98563a463749263a4b285a26392a382)) = box9456_11_gram13_run160 := by decide +kernel

private theorem box9456_11_gram13_run : box9456_11_gram5_right.bind (run row9456Orientation.signs 172 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873438281328231403172302130321074b9938782a6b496a49681968694218487648793708398737263438282312130321085ba76b963988196218496749174b86487648231321076b974b9938782a6b496819686942184967491748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164) = box9456_11_gram13_run160 :=
  run_from_eq row9456Orientation.signs 32 140 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873438281328231403172302130321074b9938782a6b496a49681968694218487648793708398737263438282312130321085ba76b963988196218496749174b86487648231321076b974b9938782a6b496819686942184967491748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164 box9456_11_gram13_run0_eq (run_from_eq row9456Orientation.signs 32 108 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873438281328231403172302130321074b9938782a6b496a49681968694218487648793708398737263438282312130321085ba76b963988196218496749174b864 box9456_11_gram13_run32_eq (run_from_eq row9456Orientation.signs 32 76 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873 box9456_11_gram13_run64_eq (run_from_eq row9456Orientation.signs 32 44 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a183718370838073 box9456_11_gram13_run96_eq (run_from_eq row9456Orientation.signs 32 12 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b2 box9456_11_gram13_run128_eq (box9456_11_gram13_run160_eq)))))

def box9456_11_gram13 : Tree 12 := .close 172 0x3296937692a5a295a98563a463749263a4b285a26392a3824382a342b261a26182316321a980a48043802130321063b9a1b8a0b8b3989387a08782a621a6b285928586946394b19491746174907471839873b0737043a1b243829082b372a0628042b832813260714071a761b261438082402130321085baa1b8b2859285b1946094218491746174b86487648793a783a1837183708380737043a3b24382908281327032b261726190418231403143802130321085bab397938782a6b276b28592858694b1942184967491746174b8648793728371839873438281328231403172302130321074b9938782a6b496a49681968694218487648793708398737263438282312130321085ba76b963988196218496749174b86487648231321076b974b9938782a6b496819686942184967491748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164
private theorem box9456_11_gram13_checked : box9456_11_gram13.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box9456_11_gram13_run (by decide +kernel)

def box9456_11_gram5 : Tree 12 := .split 2 0x92a5a265 6 9 (-86907994105656) box9456_11_gram6 box9456_11_gram13
private theorem box9456_11_gram5_checked : box9456_11_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_11_gram5_run box9456_11_gram5_left_eq box9456_11_gram5_right_eq box9456_11_gram6_checked box9456_11_gram13_checked

def box9456_11_gram3 : Tree 12 := .split 5 0xa9852140814340314310 5 6 (69541351826102) box9456_11_gram4 box9456_11_gram5
private theorem box9456_11_gram3_checked : box9456_11_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_11_gram3_run box9456_11_gram3_left_eq box9456_11_gram3_right_eq box9456_11_gram4_checked box9456_11_gram5_checked

def box9456_11_gram1 : Tree 12 := .split 12 0x40314380431076b940314380431040314380431040314380 6 9 (-118378778415149) box9456_11_gram2 box9456_11_gram3
private theorem box9456_11_gram1_checked : box9456_11_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_11_gram1_run box9456_11_gram1_left_eq box9456_11_gram1_right_eq box9456_11_gram2_checked box9456_11_gram3_checked

private def box9456_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram0_right.bind (run row9456Orientation.signs 19 0x8241403143802140431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box9456_11_gram14_run0 : Option (Grid 12) := box9456_11_gram14_run0Rows.map Grid.ofRows
private theorem box9456_11_gram14_run0_eq : (box9456_11_gram0_right.bind (run row9456Orientation.signs 19 0x8241403143802140431040314380431040314380431040314380431040314380431040314380)) = box9456_11_gram14_run0 := by decide +kernel

private theorem box9456_11_gram14_run : box9456_11_gram0_right.bind (run row9456Orientation.signs 19 0x8241403143802140431040314380431040314380431040314380431040314380431040314380) = box9456_11_gram14_run0 :=
  box9456_11_gram14_run0_eq

private def box9456_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram14_run0 0 0 6 9 (-108045347890450) false).map Grid.toRows)
private def box9456_11_gram14_left : Option (Grid 12) := box9456_11_gram14_leftRows.map Grid.ofRows
private theorem box9456_11_gram14_left_eq : splitChild? row9456Orientation.signs box9456_11_gram14_run0 0 0 6 9 (-108045347890450) false = box9456_11_gram14_left := by decide +kernel

private def box9456_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram14_run0 0 0 6 9 (-108045347890450) true).map Grid.toRows)
private def box9456_11_gram14_right : Option (Grid 12) := box9456_11_gram14_rightRows.map Grid.ofRows
private theorem box9456_11_gram14_right_eq : splitChild? row9456Orientation.signs box9456_11_gram14_run0 0 0 6 9 (-108045347890450) true = box9456_11_gram14_right := by decide +kernel

private def box9456_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram14_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_11_gram15_run0 : Option (Grid 12) := box9456_11_gram15_run0Rows.map Grid.ofRows
private theorem box9456_11_gram15_run0_eq : (box9456_11_gram14_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_11_gram15_run0 := by decide +kernel

private theorem box9456_11_gram15_run : box9456_11_gram14_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_11_gram15_run0 :=
  box9456_11_gram15_run0_eq

def box9456_11_gram15 : Tree 12 := .close 1 0x9065
private theorem box9456_11_gram15_checked : box9456_11_gram15.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box9456_11_gram15_run (by decide +kernel)

private def box9456_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram14_right.bind (run row9456Orientation.signs 10 0x60529674657440314380431074b9b49640314310))).map Grid.toRows)
private def box9456_11_gram16_run0 : Option (Grid 12) := box9456_11_gram16_run0Rows.map Grid.ofRows
private theorem box9456_11_gram16_run0_eq : (box9456_11_gram14_right.bind (run row9456Orientation.signs 10 0x60529674657440314380431074b9b49640314310)) = box9456_11_gram16_run0 := by decide +kernel

private theorem box9456_11_gram16_run : box9456_11_gram14_right.bind (run row9456Orientation.signs 10 0x60529674657440314380431074b9b49640314310) = box9456_11_gram16_run0 :=
  box9456_11_gram16_run0_eq

private def box9456_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram16_run0 0 0 5 6 (147157788620525) false).map Grid.toRows)
private def box9456_11_gram16_left : Option (Grid 12) := box9456_11_gram16_leftRows.map Grid.ofRows
private theorem box9456_11_gram16_left_eq : splitChild? row9456Orientation.signs box9456_11_gram16_run0 0 0 5 6 (147157788620525) false = box9456_11_gram16_left := by decide +kernel

private def box9456_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram16_run0 0 0 5 6 (147157788620525) true).map Grid.toRows)
private def box9456_11_gram16_right : Option (Grid 12) := box9456_11_gram16_rightRows.map Grid.ofRows
private theorem box9456_11_gram16_right_eq : splitChild? row9456Orientation.signs box9456_11_gram16_run0 0 0 5 6 (147157788620525) true = box9456_11_gram16_right := by decide +kernel

private def box9456_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram16_left.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_11_gram17_run0 : Option (Grid 12) := box9456_11_gram17_run0Rows.map Grid.ofRows
private theorem box9456_11_gram17_run0_eq : (box9456_11_gram16_left.bind (run row9456Orientation.signs 1 0xa265)) = box9456_11_gram17_run0 := by decide +kernel

private theorem box9456_11_gram17_run : box9456_11_gram16_left.bind (run row9456Orientation.signs 1 0xa265) = box9456_11_gram17_run0 :=
  box9456_11_gram17_run0_eq

private def box9456_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram17_run0 0 0 6 9 (-82485097124274) false).map Grid.toRows)
private def box9456_11_gram17_left : Option (Grid 12) := box9456_11_gram17_leftRows.map Grid.ofRows
private theorem box9456_11_gram17_left_eq : splitChild? row9456Orientation.signs box9456_11_gram17_run0 0 0 6 9 (-82485097124274) false = box9456_11_gram17_left := by decide +kernel

private def box9456_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_11_gram17_run0 0 0 6 9 (-82485097124274) true).map Grid.toRows)
private def box9456_11_gram17_right : Option (Grid 12) := box9456_11_gram17_rightRows.map Grid.ofRows
private theorem box9456_11_gram17_right_eq : splitChild? row9456Orientation.signs box9456_11_gram17_run0 0 0 6 9 (-82485097124274) true = box9456_11_gram17_right := by decide +kernel

private def box9456_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram17_left.bind (run row9456Orientation.signs 32 0x50a8a098509885a6a0968096908686a59082a062506260529042504286908290548092808540609885a682a686a59873908250628540609885a682a68764506286906098908276b982a65496a96592658690))).map Grid.toRows)
private def box9456_11_gram18_run0 : Option (Grid 12) := box9456_11_gram18_run0Rows.map Grid.ofRows
private theorem box9456_11_gram18_run0_eq : (box9456_11_gram17_left.bind (run row9456Orientation.signs 32 0x50a8a098509885a6a0968096908686a59082a062506260529042504286908290548092808540609885a682a686a59873908250628540609885a682a68764506286906098908276b982a65496a96592658690)) = box9456_11_gram18_run0 := by decide +kernel

private def box9456_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram18_run0.bind (run row9456Orientation.signs 9 0x50a8a098509885a6a0968096908686a59082))).map Grid.toRows)
private def box9456_11_gram18_run32 : Option (Grid 12) := box9456_11_gram18_run32Rows.map Grid.ofRows
private theorem box9456_11_gram18_run32_eq : (box9456_11_gram18_run0.bind (run row9456Orientation.signs 9 0x50a8a098509885a6a0968096908686a59082)) = box9456_11_gram18_run32 := by decide +kernel

private theorem box9456_11_gram18_run : box9456_11_gram17_left.bind (run row9456Orientation.signs 41 0x50a8a098509885a6a0968096908686a59082a062506260529042504286908290548092808540609885a682a686a59873908250628540609885a682a68764506286906098908276b982a65496a96592658690) = box9456_11_gram18_run32 :=
  run_from_eq row9456Orientation.signs 32 9 0x50a8a098509885a6a0968096908686a59082a062506260529042504286908290548092808540609885a682a686a59873908250628540609885a682a68764506286906098908276b982a65496a96592658690 box9456_11_gram18_run0_eq (box9456_11_gram18_run32_eq)

def box9456_11_gram18 : Tree 12 := .close 41 0x50a8a098509885a6a0968096908686a59082a062506260529042504286908290548092808540609885a682a686a59873908250628540609885a682a68764506286906098908276b982a65496a96592658690
private theorem box9456_11_gram18_checked : box9456_11_gram18.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box9456_11_gram18_run (by decide +kernel)

private def box9456_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram17_right.bind (run row9456Orientation.signs 32 0xa095a084a06490644082506240318290a980a4804380a4609240609882a680969085a065869496749873a06260525042548085ba74b9b496a4969674b86487645062904174b9609885a6b496869476949164))).map Grid.toRows)
private def box9456_11_gram19_run0 : Option (Grid 12) := box9456_11_gram19_run0Rows.map Grid.ofRows
private theorem box9456_11_gram19_run0_eq : (box9456_11_gram17_right.bind (run row9456Orientation.signs 32 0xa095a084a06490644082506240318290a980a4804380a4609240609882a680969085a065869496749873a06260525042548085ba74b9b496a4969674b86487645062904174b9609885a6b496869476949164)) = box9456_11_gram19_run0 := by decide +kernel

private def box9456_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram19_run0.bind (run row9456Orientation.signs 9 0xa095a084a06490644082506240318290a980))).map Grid.toRows)
private def box9456_11_gram19_run32 : Option (Grid 12) := box9456_11_gram19_run32Rows.map Grid.ofRows
private theorem box9456_11_gram19_run32_eq : (box9456_11_gram19_run0.bind (run row9456Orientation.signs 9 0xa095a084a06490644082506240318290a980)) = box9456_11_gram19_run32 := by decide +kernel

private theorem box9456_11_gram19_run : box9456_11_gram17_right.bind (run row9456Orientation.signs 41 0xa095a084a06490644082506240318290a980a4804380a4609240609882a680969085a065869496749873a06260525042548085ba74b9b496a4969674b86487645062904174b9609885a6b496869476949164) = box9456_11_gram19_run32 :=
  run_from_eq row9456Orientation.signs 32 9 0xa095a084a06490644082506240318290a980a4804380a4609240609882a680969085a065869496749873a06260525042548085ba74b9b496a4969674b86487645062904174b9609885a6b496869476949164 box9456_11_gram19_run0_eq (box9456_11_gram19_run32_eq)

def box9456_11_gram19 : Tree 12 := .close 41 0xa095a084a06490644082506240318290a980a4804380a4609240609882a680969085a065869496749873a06260525042548085ba74b9b496a4969674b86487645062904174b9609885a6b496869476949164
private theorem box9456_11_gram19_checked : box9456_11_gram19.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box9456_11_gram19_run (by decide +kernel)

def box9456_11_gram17 : Tree 12 := .split 1 0xa265 6 9 (-82485097124274) box9456_11_gram18 box9456_11_gram19
private theorem box9456_11_gram17_checked : box9456_11_gram17.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box9456_11_gram17_run box9456_11_gram17_left_eq box9456_11_gram17_right_eq box9456_11_gram18_checked box9456_11_gram19_checked

private def box9456_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_11_gram16_right.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_11_gram20_run0 : Option (Grid 12) := box9456_11_gram20_run0Rows.map Grid.ofRows
private theorem box9456_11_gram20_run0_eq : (box9456_11_gram16_right.bind (run row9456Orientation.signs 1 0x9065)) = box9456_11_gram20_run0 := by decide +kernel

private theorem box9456_11_gram20_run : box9456_11_gram16_right.bind (run row9456Orientation.signs 1 0x9065) = box9456_11_gram20_run0 :=
  box9456_11_gram20_run0_eq

def box9456_11_gram20 : Tree 12 := .close 1 0x9065
private theorem box9456_11_gram20_checked : box9456_11_gram20.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box9456_11_gram20_run (by decide +kernel)

def box9456_11_gram16 : Tree 12 := .split 10 0x60529674657440314380431074b9b49640314310 5 6 (147157788620525) box9456_11_gram17 box9456_11_gram20
private theorem box9456_11_gram16_checked : box9456_11_gram16.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box9456_11_gram16_run box9456_11_gram16_left_eq box9456_11_gram16_right_eq box9456_11_gram17_checked box9456_11_gram20_checked

def box9456_11_gram14 : Tree 12 := .split 19 0x8241403143802140431040314380431040314380431040314380431040314380431040314380 6 9 (-108045347890450) box9456_11_gram15 box9456_11_gram16
private theorem box9456_11_gram14_checked : box9456_11_gram14.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_11_gram14_run box9456_11_gram14_left_eq box9456_11_gram14_right_eq box9456_11_gram15_checked box9456_11_gram16_checked

def box9456_11_gram0 : Tree 12 := .split 4 0x9674908390425042 5 6 (112494542167747) box9456_11_gram1 box9456_11_gram14
private theorem box9456_11_gram0_checked : box9456_11_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_11_start = true :=
  Tree.checkToFrom_split_eq box9456_11_gram0_run box9456_11_gram0_left_eq box9456_11_gram0_right_eq box9456_11_gram1_checked box9456_11_gram14_checked

def box9456_11 : CoherenceTree 12 := .box box9456_11_gram0

theorem box9456_11_checked : box9456_11.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box9456_11_gram0)
    box9456_11_start_eq box9456_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
