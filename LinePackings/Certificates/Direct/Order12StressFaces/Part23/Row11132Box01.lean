module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11132_1_start : Option (Grid 12) := box11132_1_startRows.map Grid.ofRows
private theorem box11132_1_start_eq : (some (angleStart row11132Pattern row11132Cuts (204157319045446, 204526754952379))) = box11132_1_start := by decide +kernel

private def box11132_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_start.bind (run row11132Orientation.signs 4 0x438174a982a4b254))).map Grid.toRows)
private def box11132_1_gram0_run0 : Option (Grid 12) := box11132_1_gram0_run0Rows.map Grid.ofRows
private theorem box11132_1_gram0_run0_eq : (box11132_1_start.bind (run row11132Orientation.signs 4 0x438174a982a4b254)) = box11132_1_gram0_run0 := by decide +kernel

private theorem box11132_1_gram0_run : box11132_1_start.bind (run row11132Orientation.signs 4 0x438174a982a4b254) = box11132_1_gram0_run0 :=
  box11132_1_gram0_run0_eq

private def box11132_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram0_run0 0 0 4 7 (-123017388743602) false).map Grid.toRows)
private def box11132_1_gram0_left : Option (Grid 12) := box11132_1_gram0_leftRows.map Grid.ofRows
private theorem box11132_1_gram0_left_eq : splitChild? row11132Orientation.signs box11132_1_gram0_run0 0 0 4 7 (-123017388743602) false = box11132_1_gram0_left := by decide +kernel

private def box11132_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram0_run0 0 0 4 7 (-123017388743602) true).map Grid.toRows)
private def box11132_1_gram0_right : Option (Grid 12) := box11132_1_gram0_rightRows.map Grid.ofRows
private theorem box11132_1_gram0_right_eq : splitChild? row11132Orientation.signs box11132_1_gram0_run0 0 0 4 7 (-123017388743602) true = box11132_1_gram0_right := by decide +kernel

private theorem box11132_1_gram1_run : box11132_1_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_1_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_1_gram0_left

private def box11132_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram0_left 0 0 3 4 (71569936701486) false).map Grid.toRows)
private def box11132_1_gram1_left : Option (Grid 12) := box11132_1_gram1_leftRows.map Grid.ofRows
private theorem box11132_1_gram1_left_eq : splitChild? row11132Orientation.signs box11132_1_gram0_left 0 0 3 4 (71569936701486) false = box11132_1_gram1_left := by decide +kernel

private def box11132_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram0_left 0 0 3 4 (71569936701486) true).map Grid.toRows)
private def box11132_1_gram1_right : Option (Grid 12) := box11132_1_gram1_rightRows.map Grid.ofRows
private theorem box11132_1_gram1_right_eq : splitChild? row11132Orientation.signs box11132_1_gram0_left 0 0 3 4 (71569936701486) true = box11132_1_gram1_right := by decide +kernel

private theorem box11132_1_gram2_run : box11132_1_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_1_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_1_gram1_left

private def box11132_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram1_left 0 0 4 7 (-163772071847991) false).map Grid.toRows)
private def box11132_1_gram2_left : Option (Grid 12) := box11132_1_gram2_leftRows.map Grid.ofRows
private theorem box11132_1_gram2_left_eq : splitChild? row11132Orientation.signs box11132_1_gram1_left 0 0 4 7 (-163772071847991) false = box11132_1_gram2_left := by decide +kernel

private def box11132_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram1_left 0 0 4 7 (-163772071847991) true).map Grid.toRows)
private def box11132_1_gram2_right : Option (Grid 12) := box11132_1_gram2_rightRows.map Grid.ofRows
private theorem box11132_1_gram2_right_eq : splitChild? row11132Orientation.signs box11132_1_gram1_left 0 0 4 7 (-163772071847991) true = box11132_1_gram2_right := by decide +kernel

private theorem box11132_1_gram3_run : box11132_1_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_1_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_1_gram2_left

private def box11132_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram2_left 0 0 3 4 (43125335465563) false).map Grid.toRows)
private def box11132_1_gram3_left : Option (Grid 12) := box11132_1_gram3_leftRows.map Grid.ofRows
private theorem box11132_1_gram3_left_eq : splitChild? row11132Orientation.signs box11132_1_gram2_left 0 0 3 4 (43125335465563) false = box11132_1_gram3_left := by decide +kernel

private def box11132_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram2_left 0 0 3 4 (43125335465563) true).map Grid.toRows)
private def box11132_1_gram3_right : Option (Grid 12) := box11132_1_gram3_rightRows.map Grid.ofRows
private theorem box11132_1_gram3_right_eq : splitChild? row11132Orientation.signs box11132_1_gram2_left 0 0 3 4 (43125335465563) true = box11132_1_gram3_right := by decide +kernel

private theorem box11132_1_gram4_run : box11132_1_gram3_left.bind (run row11132Orientation.signs 0 0x0) = box11132_1_gram3_left :=
  run_from_zero row11132Orientation.signs 0 box11132_1_gram3_left

private def box11132_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram3_left 0 0 4 7 (-184149413400185) false).map Grid.toRows)
private def box11132_1_gram4_left : Option (Grid 12) := box11132_1_gram4_leftRows.map Grid.ofRows
private theorem box11132_1_gram4_left_eq : splitChild? row11132Orientation.signs box11132_1_gram3_left 0 0 4 7 (-184149413400185) false = box11132_1_gram4_left := by decide +kernel

private def box11132_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram3_left 0 0 4 7 (-184149413400185) true).map Grid.toRows)
private def box11132_1_gram4_right : Option (Grid 12) := box11132_1_gram4_rightRows.map Grid.ofRows
private theorem box11132_1_gram4_right_eq : splitChild? row11132Orientation.signs box11132_1_gram3_left 0 0 4 7 (-184149413400185) true = box11132_1_gram4_right := by decide +kernel

private def box11132_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram4_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_1_gram5_run0 : Option (Grid 12) := box11132_1_gram5_run0Rows.map Grid.ofRows
private theorem box11132_1_gram5_run0_eq : (box11132_1_gram4_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_1_gram5_run0 := by decide +kernel

private theorem box11132_1_gram5_run : box11132_1_gram4_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_1_gram5_run0 :=
  box11132_1_gram5_run0_eq

def box11132_1_gram5 : Tree 12 := .close 1 0x7041
private theorem box11132_1_gram5_checked : box11132_1_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11132_1_gram5_run (by decide +kernel)

private def box11132_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram4_right.bind (run row11132Orientation.signs 6 0xa964a164a697a67491749764))).map Grid.toRows)
private def box11132_1_gram6_run0 : Option (Grid 12) := box11132_1_gram6_run0Rows.map Grid.ofRows
private theorem box11132_1_gram6_run0_eq : (box11132_1_gram4_right.bind (run row11132Orientation.signs 6 0xa964a164a697a67491749764)) = box11132_1_gram6_run0 := by decide +kernel

private theorem box11132_1_gram6_run : box11132_1_gram4_right.bind (run row11132Orientation.signs 6 0xa964a164a697a67491749764) = box11132_1_gram6_run0 :=
  box11132_1_gram6_run0_eq

private def box11132_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram6_run0 0 0 3 4 (28903034847601) false).map Grid.toRows)
private def box11132_1_gram6_left : Option (Grid 12) := box11132_1_gram6_leftRows.map Grid.ofRows
private theorem box11132_1_gram6_left_eq : splitChild? row11132Orientation.signs box11132_1_gram6_run0 0 0 3 4 (28903034847601) false = box11132_1_gram6_left := by decide +kernel

private def box11132_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram6_run0 0 0 3 4 (28903034847601) true).map Grid.toRows)
private def box11132_1_gram6_right : Option (Grid 12) := box11132_1_gram6_rightRows.map Grid.ofRows
private theorem box11132_1_gram6_right_eq : splitChild? row11132Orientation.signs box11132_1_gram6_run0 0 0 3 4 (28903034847601) true = box11132_1_gram6_right := by decide +kernel

private def box11132_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram6_left.bind (run row11132Orientation.signs 5 0x92433240874393414031))).map Grid.toRows)
private def box11132_1_gram7_run0 : Option (Grid 12) := box11132_1_gram7_run0Rows.map Grid.ofRows
private theorem box11132_1_gram7_run0_eq : (box11132_1_gram6_left.bind (run row11132Orientation.signs 5 0x92433240874393414031)) = box11132_1_gram7_run0 := by decide +kernel

private theorem box11132_1_gram7_run : box11132_1_gram6_left.bind (run row11132Orientation.signs 5 0x92433240874393414031) = box11132_1_gram7_run0 :=
  box11132_1_gram7_run0_eq

private def box11132_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram7_run0 0 0 4 7 (-173960742624088) false).map Grid.toRows)
private def box11132_1_gram7_left : Option (Grid 12) := box11132_1_gram7_leftRows.map Grid.ofRows
private theorem box11132_1_gram7_left_eq : splitChild? row11132Orientation.signs box11132_1_gram7_run0 0 0 4 7 (-173960742624088) false = box11132_1_gram7_left := by decide +kernel

private def box11132_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram7_run0 0 0 4 7 (-173960742624088) true).map Grid.toRows)
private def box11132_1_gram7_right : Option (Grid 12) := box11132_1_gram7_rightRows.map Grid.ofRows
private theorem box11132_1_gram7_right_eq : splitChild? row11132Orientation.signs box11132_1_gram7_run0 0 0 4 7 (-173960742624088) true = box11132_1_gram7_right := by decide +kernel

private def box11132_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram7_left.bind (run row11132Orientation.signs 19 0xb394b384b493b48293a782a5b384a384824384b985a9b39898a7a296a974a674937497648743))).map Grid.toRows)
private def box11132_1_gram8_run0 : Option (Grid 12) := box11132_1_gram8_run0Rows.map Grid.ofRows
private theorem box11132_1_gram8_run0_eq : (box11132_1_gram7_left.bind (run row11132Orientation.signs 19 0xb394b384b493b48293a782a5b384a384824384b985a9b39898a7a296a974a674937497648743)) = box11132_1_gram8_run0 := by decide +kernel

private theorem box11132_1_gram8_run : box11132_1_gram7_left.bind (run row11132Orientation.signs 19 0xb394b384b493b48293a782a5b384a384824384b985a9b39898a7a296a974a674937497648743) = box11132_1_gram8_run0 :=
  box11132_1_gram8_run0_eq

def box11132_1_gram8 : Tree 12 := .close 19 0xb394b384b493b48293a782a5b384a384824384b985a9b39898a7a296a974a674937497648743
private theorem box11132_1_gram8_checked : box11132_1_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_1_gram8_run (by decide +kernel)

private def box11132_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram7_right.bind (run row11132Orientation.signs 12 0x43b9b39898a793a787a4a384a96484b998a7a974a6749764))).map Grid.toRows)
private def box11132_1_gram9_run0 : Option (Grid 12) := box11132_1_gram9_run0Rows.map Grid.ofRows
private theorem box11132_1_gram9_run0_eq : (box11132_1_gram7_right.bind (run row11132Orientation.signs 12 0x43b9b39898a793a787a4a384a96484b998a7a974a6749764)) = box11132_1_gram9_run0 := by decide +kernel

private theorem box11132_1_gram9_run : box11132_1_gram7_right.bind (run row11132Orientation.signs 12 0x43b9b39898a793a787a4a384a96484b998a7a974a6749764) = box11132_1_gram9_run0 :=
  box11132_1_gram9_run0_eq

def box11132_1_gram9 : Tree 12 := .close 12 0x43b9b39898a793a787a4a384a96484b998a7a974a6749764
private theorem box11132_1_gram9_checked : box11132_1_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram9_run (by decide +kernel)

def box11132_1_gram7 : Tree 12 := .split 5 0x92433240874393414031 4 7 (-173960742624088) box11132_1_gram8 box11132_1_gram9
private theorem box11132_1_gram7_checked : box11132_1_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram7_run box11132_1_gram7_left_eq box11132_1_gram7_right_eq box11132_1_gram8_checked box11132_1_gram9_checked

private def box11132_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram6_right.bind (run row11132Orientation.signs 32 0x81b991b898a7b18687a486a4b6948694b1948143b482824084b982b5b254b482543253a882b5b254857353625432657153a851a48573536265425432984053a8a3848243804353626342324084b985a998a7a3748743714390414031))).map Grid.toRows)
private def box11132_1_gram10_run0 : Option (Grid 12) := box11132_1_gram10_run0Rows.map Grid.ofRows
private theorem box11132_1_gram10_run0_eq : (box11132_1_gram6_right.bind (run row11132Orientation.signs 32 0x81b991b898a7b18687a486a4b6948694b1948143b482824084b982b5b254b482543253a882b5b254857353625432657153a851a48573536265425432984053a8a3848243804353626342324084b985a998a7a3748743714390414031)) = box11132_1_gram10_run0 := by decide +kernel

private def box11132_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram10_run0.bind (run row11132Orientation.signs 14 0x81b991b898a7b18687a486a4b6948694b1948143b482824084b982b5))).map Grid.toRows)
private def box11132_1_gram10_run32 : Option (Grid 12) := box11132_1_gram10_run32Rows.map Grid.ofRows
private theorem box11132_1_gram10_run32_eq : (box11132_1_gram10_run0.bind (run row11132Orientation.signs 14 0x81b991b898a7b18687a486a4b6948694b1948143b482824084b982b5)) = box11132_1_gram10_run32 := by decide +kernel

private theorem box11132_1_gram10_run : box11132_1_gram6_right.bind (run row11132Orientation.signs 46 0x81b991b898a7b18687a486a4b6948694b1948143b482824084b982b5b254b482543253a882b5b254857353625432657153a851a48573536265425432984053a8a3848243804353626342324084b985a998a7a3748743714390414031) = box11132_1_gram10_run32 :=
  run_from_eq row11132Orientation.signs 32 14 0x81b991b898a7b18687a486a4b6948694b1948143b482824084b982b5b254b482543253a882b5b254857353625432657153a851a48573536265425432984053a8a3848243804353626342324084b985a998a7a3748743714390414031 box11132_1_gram10_run0_eq (box11132_1_gram10_run32_eq)

def box11132_1_gram10 : Tree 12 := .close 46 0x81b991b898a7b18687a486a4b6948694b1948143b482824084b982b5b254b482543253a882b5b254857353625432657153a851a48573536265425432984053a8a3848243804353626342324084b985a998a7a3748743714390414031
private theorem box11132_1_gram10_checked : box11132_1_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram10_run (by decide +kernel)

def box11132_1_gram6 : Tree 12 := .split 6 0xa964a164a697a67491749764 3 4 (28903034847601) box11132_1_gram7 box11132_1_gram10
private theorem box11132_1_gram6_checked : box11132_1_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_1_gram6_run box11132_1_gram6_left_eq box11132_1_gram6_right_eq box11132_1_gram7_checked box11132_1_gram10_checked

def box11132_1_gram4 : Tree 12 := .split 0 0x0 4 7 (-184149413400185) box11132_1_gram5 box11132_1_gram6
private theorem box11132_1_gram4_checked : box11132_1_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram4_run box11132_1_gram4_left_eq box11132_1_gram4_right_eq box11132_1_gram5_checked box11132_1_gram6_checked

private def box11132_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram3_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_1_gram11_run0 : Option (Grid 12) := box11132_1_gram11_run0Rows.map Grid.ofRows
private theorem box11132_1_gram11_run0_eq : (box11132_1_gram3_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_1_gram11_run0 := by decide +kernel

private theorem box11132_1_gram11_run : box11132_1_gram3_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_1_gram11_run0 :=
  box11132_1_gram11_run0_eq

def box11132_1_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_1_gram11_checked : box11132_1_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram11_run (by decide +kernel)

def box11132_1_gram3 : Tree 12 := .split 0 0x0 3 4 (43125335465563) box11132_1_gram4 box11132_1_gram11
private theorem box11132_1_gram3_checked : box11132_1_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram3_run box11132_1_gram3_left_eq box11132_1_gram3_right_eq box11132_1_gram4_checked box11132_1_gram11_checked

private theorem box11132_1_gram12_run : box11132_1_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_1_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_1_gram2_right

private def box11132_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram2_right 0 0 3 4 (43125335465563) false).map Grid.toRows)
private def box11132_1_gram12_left : Option (Grid 12) := box11132_1_gram12_leftRows.map Grid.ofRows
private theorem box11132_1_gram12_left_eq : splitChild? row11132Orientation.signs box11132_1_gram2_right 0 0 3 4 (43125335465563) false = box11132_1_gram12_left := by decide +kernel

private def box11132_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram2_right 0 0 3 4 (43125335465563) true).map Grid.toRows)
private def box11132_1_gram12_right : Option (Grid 12) := box11132_1_gram12_rightRows.map Grid.ofRows
private theorem box11132_1_gram12_right_eq : splitChild? row11132Orientation.signs box11132_1_gram2_right 0 0 3 4 (43125335465563) true = box11132_1_gram12_right := by decide +kernel

private theorem box11132_1_gram13_run : box11132_1_gram12_left.bind (run row11132Orientation.signs 0 0x0) = box11132_1_gram12_left :=
  run_from_zero row11132Orientation.signs 0 box11132_1_gram12_left

private def box11132_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram12_left 0 0 4 7 (-143394730295797) false).map Grid.toRows)
private def box11132_1_gram13_left : Option (Grid 12) := box11132_1_gram13_leftRows.map Grid.ofRows
private theorem box11132_1_gram13_left_eq : splitChild? row11132Orientation.signs box11132_1_gram12_left 0 0 4 7 (-143394730295797) false = box11132_1_gram13_left := by decide +kernel

private def box11132_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram12_left 0 0 4 7 (-143394730295797) true).map Grid.toRows)
private def box11132_1_gram13_right : Option (Grid 12) := box11132_1_gram13_rightRows.map Grid.ofRows
private theorem box11132_1_gram13_right_eq : splitChild? row11132Orientation.signs box11132_1_gram12_left 0 0 4 7 (-143394730295797) true = box11132_1_gram13_right := by decide +kernel

private def box11132_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram13_left.bind (run row11132Orientation.signs 10 0x82a584b985a998a7a296a964a674937497648743))).map Grid.toRows)
private def box11132_1_gram14_run0 : Option (Grid 12) := box11132_1_gram14_run0Rows.map Grid.ofRows
private theorem box11132_1_gram14_run0_eq : (box11132_1_gram13_left.bind (run row11132Orientation.signs 10 0x82a584b985a998a7a296a964a674937497648743)) = box11132_1_gram14_run0 := by decide +kernel

private theorem box11132_1_gram14_run : box11132_1_gram13_left.bind (run row11132Orientation.signs 10 0x82a584b985a998a7a296a964a674937497648743) = box11132_1_gram14_run0 :=
  box11132_1_gram14_run0_eq

private def box11132_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram14_run0 0 0 3 4 (28903034847601) false).map Grid.toRows)
private def box11132_1_gram14_left : Option (Grid 12) := box11132_1_gram14_leftRows.map Grid.ofRows
private theorem box11132_1_gram14_left_eq : splitChild? row11132Orientation.signs box11132_1_gram14_run0 0 0 3 4 (28903034847601) false = box11132_1_gram14_left := by decide +kernel

private def box11132_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram14_run0 0 0 3 4 (28903034847601) true).map Grid.toRows)
private def box11132_1_gram14_right : Option (Grid 12) := box11132_1_gram14_rightRows.map Grid.ofRows
private theorem box11132_1_gram14_right_eq : splitChild? row11132Orientation.signs box11132_1_gram14_run0 0 0 3 4 (28903034847601) true = box11132_1_gram14_right := by decide +kernel

private def box11132_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram14_left.bind (run row11132Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11132_1_gram15_run0 : Option (Grid 12) := box11132_1_gram15_run0Rows.map Grid.ofRows
private theorem box11132_1_gram15_run0_eq : (box11132_1_gram14_left.bind (run row11132Orientation.signs 1 0x6341)) = box11132_1_gram15_run0 := by decide +kernel

private theorem box11132_1_gram15_run : box11132_1_gram14_left.bind (run row11132Orientation.signs 1 0x6341) = box11132_1_gram15_run0 :=
  box11132_1_gram15_run0_eq

private def box11132_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram15_run0 0 0 4 7 (-153583401071894) false).map Grid.toRows)
private def box11132_1_gram15_left : Option (Grid 12) := box11132_1_gram15_leftRows.map Grid.ofRows
private theorem box11132_1_gram15_left_eq : splitChild? row11132Orientation.signs box11132_1_gram15_run0 0 0 4 7 (-153583401071894) false = box11132_1_gram15_left := by decide +kernel

private def box11132_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram15_run0 0 0 4 7 (-153583401071894) true).map Grid.toRows)
private def box11132_1_gram15_right : Option (Grid 12) := box11132_1_gram15_rightRows.map Grid.ofRows
private theorem box11132_1_gram15_right_eq : splitChild? row11132Orientation.signs box11132_1_gram15_run0 0 0 4 7 (-153583401071894) true = box11132_1_gram15_right := by decide +kernel

private def box11132_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram15_left.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743))).map Grid.toRows)
private def box11132_1_gram16_run0 : Option (Grid 12) := box11132_1_gram16_run0Rows.map Grid.ofRows
private theorem box11132_1_gram16_run0_eq : (box11132_1_gram15_left.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743)) = box11132_1_gram16_run0 := by decide +kernel

private theorem box11132_1_gram16_run : box11132_1_gram15_left.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743) = box11132_1_gram16_run0 :=
  box11132_1_gram16_run0_eq

def box11132_1_gram16 : Tree 12 := .close 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743
private theorem box11132_1_gram16_checked : box11132_1_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box11132_1_gram16_run (by decide +kernel)

private def box11132_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram15_right.bind (run row11132Orientation.signs 5 0x63848674637486738743))).map Grid.toRows)
private def box11132_1_gram17_run0 : Option (Grid 12) := box11132_1_gram17_run0Rows.map Grid.ofRows
private theorem box11132_1_gram17_run0_eq : (box11132_1_gram15_right.bind (run row11132Orientation.signs 5 0x63848674637486738743)) = box11132_1_gram17_run0 := by decide +kernel

private theorem box11132_1_gram17_run : box11132_1_gram15_right.bind (run row11132Orientation.signs 5 0x63848674637486738743) = box11132_1_gram17_run0 :=
  box11132_1_gram17_run0_eq

def box11132_1_gram17 : Tree 12 := .close 5 0x63848674637486738743
private theorem box11132_1_gram17_checked : box11132_1_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram17_run (by decide +kernel)

def box11132_1_gram15 : Tree 12 := .split 1 0x6341 4 7 (-153583401071894) box11132_1_gram16 box11132_1_gram17
private theorem box11132_1_gram15_checked : box11132_1_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram15_run box11132_1_gram15_left_eq box11132_1_gram15_right_eq box11132_1_gram16_checked box11132_1_gram17_checked

private def box11132_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram14_right.bind (run row11132Orientation.signs 31 0x81b991b8b18686a4b6948694b194986491438143b4829840824084b9b49893a782a58694a3848043b4829840824084b985a998a786a78743804390414031))).map Grid.toRows)
private def box11132_1_gram18_run0 : Option (Grid 12) := box11132_1_gram18_run0Rows.map Grid.ofRows
private theorem box11132_1_gram18_run0_eq : (box11132_1_gram14_right.bind (run row11132Orientation.signs 31 0x81b991b8b18686a4b6948694b194986491438143b4829840824084b9b49893a782a58694a3848043b4829840824084b985a998a786a78743804390414031)) = box11132_1_gram18_run0 := by decide +kernel

private theorem box11132_1_gram18_run : box11132_1_gram14_right.bind (run row11132Orientation.signs 31 0x81b991b8b18686a4b6948694b194986491438143b4829840824084b9b49893a782a58694a3848043b4829840824084b985a998a786a78743804390414031) = box11132_1_gram18_run0 :=
  box11132_1_gram18_run0_eq

def box11132_1_gram18 : Tree 12 := .close 31 0x81b991b8b18686a4b6948694b194986491438143b4829840824084b9b49893a782a58694a3848043b4829840824084b985a998a786a78743804390414031
private theorem box11132_1_gram18_checked : box11132_1_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram18_run (by decide +kernel)

def box11132_1_gram14 : Tree 12 := .split 10 0x82a584b985a998a7a296a964a674937497648743 3 4 (28903034847601) box11132_1_gram15 box11132_1_gram18
private theorem box11132_1_gram14_checked : box11132_1_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram14_run box11132_1_gram14_left_eq box11132_1_gram14_right_eq box11132_1_gram15_checked box11132_1_gram18_checked

private def box11132_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram13_right.bind (run row11132Orientation.signs 12 0x82a5b4a9a964b25463a75487a387a296a674937497648743))).map Grid.toRows)
private def box11132_1_gram19_run0 : Option (Grid 12) := box11132_1_gram19_run0Rows.map Grid.ofRows
private theorem box11132_1_gram19_run0_eq : (box11132_1_gram13_right.bind (run row11132Orientation.signs 12 0x82a5b4a9a964b25463a75487a387a296a674937497648743)) = box11132_1_gram19_run0 := by decide +kernel

private theorem box11132_1_gram19_run : box11132_1_gram13_right.bind (run row11132Orientation.signs 12 0x82a5b4a9a964b25463a75487a387a296a674937497648743) = box11132_1_gram19_run0 :=
  box11132_1_gram19_run0_eq

private def box11132_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram19_run0 0 0 3 4 (28903034847601) false).map Grid.toRows)
private def box11132_1_gram19_left : Option (Grid 12) := box11132_1_gram19_leftRows.map Grid.ofRows
private theorem box11132_1_gram19_left_eq : splitChild? row11132Orientation.signs box11132_1_gram19_run0 0 0 3 4 (28903034847601) false = box11132_1_gram19_left := by decide +kernel

private def box11132_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram19_run0 0 0 3 4 (28903034847601) true).map Grid.toRows)
private def box11132_1_gram19_right : Option (Grid 12) := box11132_1_gram19_rightRows.map Grid.ofRows
private theorem box11132_1_gram19_right_eq : splitChild? row11132Orientation.signs box11132_1_gram19_run0 0 0 3 4 (28903034847601) true = box11132_1_gram19_right := by decide +kernel

private def box11132_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram19_left.bind (run row11132Orientation.signs 3 0x437663746341))).map Grid.toRows)
private def box11132_1_gram20_run0 : Option (Grid 12) := box11132_1_gram20_run0Rows.map Grid.ofRows
private theorem box11132_1_gram20_run0_eq : (box11132_1_gram19_left.bind (run row11132Orientation.signs 3 0x437663746341)) = box11132_1_gram20_run0 := by decide +kernel

private theorem box11132_1_gram20_run : box11132_1_gram19_left.bind (run row11132Orientation.signs 3 0x437663746341) = box11132_1_gram20_run0 :=
  box11132_1_gram20_run0_eq

def box11132_1_gram20 : Tree 12 := .close 3 0x437663746341
private theorem box11132_1_gram20_checked : box11132_1_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box11132_1_gram20_run (by decide +kernel)

private def box11132_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram19_right.bind (run row11132Orientation.signs 24 0x81b991b8b197b796b186b6948694b1948674b7838173874391438143b482824084b998a786a793a7b384874380434031))).map Grid.toRows)
private def box11132_1_gram21_run0 : Option (Grid 12) := box11132_1_gram21_run0Rows.map Grid.ofRows
private theorem box11132_1_gram21_run0_eq : (box11132_1_gram19_right.bind (run row11132Orientation.signs 24 0x81b991b8b197b796b186b6948694b1948674b7838173874391438143b482824084b998a786a793a7b384874380434031)) = box11132_1_gram21_run0 := by decide +kernel

private theorem box11132_1_gram21_run : box11132_1_gram19_right.bind (run row11132Orientation.signs 24 0x81b991b8b197b796b186b6948694b1948674b7838173874391438143b482824084b998a786a793a7b384874380434031) = box11132_1_gram21_run0 :=
  box11132_1_gram21_run0_eq

def box11132_1_gram21 : Tree 12 := .close 24 0x81b991b8b197b796b186b6948694b1948674b7838173874391438143b482824084b998a786a793a7b384874380434031
private theorem box11132_1_gram21_checked : box11132_1_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram21_run (by decide +kernel)

def box11132_1_gram19 : Tree 12 := .split 12 0x82a5b4a9a964b25463a75487a387a296a674937497648743 3 4 (28903034847601) box11132_1_gram20 box11132_1_gram21
private theorem box11132_1_gram19_checked : box11132_1_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box11132_1_gram19_run box11132_1_gram19_left_eq box11132_1_gram19_right_eq box11132_1_gram20_checked box11132_1_gram21_checked

def box11132_1_gram13 : Tree 12 := .split 0 0x0 4 7 (-143394730295797) box11132_1_gram14 box11132_1_gram19
private theorem box11132_1_gram13_checked : box11132_1_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram13_run box11132_1_gram13_left_eq box11132_1_gram13_right_eq box11132_1_gram14_checked box11132_1_gram19_checked

private def box11132_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram12_right.bind (run row11132Orientation.signs 2 0x87434031))).map Grid.toRows)
private def box11132_1_gram22_run0 : Option (Grid 12) := box11132_1_gram22_run0Rows.map Grid.ofRows
private theorem box11132_1_gram22_run0_eq : (box11132_1_gram12_right.bind (run row11132Orientation.signs 2 0x87434031)) = box11132_1_gram22_run0 := by decide +kernel

private theorem box11132_1_gram22_run : box11132_1_gram12_right.bind (run row11132Orientation.signs 2 0x87434031) = box11132_1_gram22_run0 :=
  box11132_1_gram22_run0_eq

private def box11132_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram22_run0 0 0 4 7 (-143394730295797) false).map Grid.toRows)
private def box11132_1_gram22_left : Option (Grid 12) := box11132_1_gram22_leftRows.map Grid.ofRows
private theorem box11132_1_gram22_left_eq : splitChild? row11132Orientation.signs box11132_1_gram22_run0 0 0 4 7 (-143394730295797) false = box11132_1_gram22_left := by decide +kernel

private def box11132_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram22_run0 0 0 4 7 (-143394730295797) true).map Grid.toRows)
private def box11132_1_gram22_right : Option (Grid 12) := box11132_1_gram22_rightRows.map Grid.ofRows
private theorem box11132_1_gram22_right_eq : splitChild? row11132Orientation.signs box11132_1_gram22_run0 0 0 4 7 (-143394730295797) true = box11132_1_gram22_right := by decide +kernel

private def box11132_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram22_left.bind (run row11132Orientation.signs 13 0x84b9b482824082a5804384b985a998a7a296a964a67497648743))).map Grid.toRows)
private def box11132_1_gram23_run0 : Option (Grid 12) := box11132_1_gram23_run0Rows.map Grid.ofRows
private theorem box11132_1_gram23_run0_eq : (box11132_1_gram22_left.bind (run row11132Orientation.signs 13 0x84b9b482824082a5804384b985a998a7a296a964a67497648743)) = box11132_1_gram23_run0 := by decide +kernel

private theorem box11132_1_gram23_run : box11132_1_gram22_left.bind (run row11132Orientation.signs 13 0x84b9b482824082a5804384b985a998a7a296a964a67497648743) = box11132_1_gram23_run0 :=
  box11132_1_gram23_run0_eq

def box11132_1_gram23 : Tree 12 := .close 13 0x84b9b482824082a5804384b985a998a7a296a964a67497648743
private theorem box11132_1_gram23_checked : box11132_1_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box11132_1_gram23_run (by decide +kernel)

private def box11132_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram22_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764))).map Grid.toRows)
private def box11132_1_gram24_run0 : Option (Grid 12) := box11132_1_gram24_run0Rows.map Grid.ofRows
private theorem box11132_1_gram24_run0_eq : (box11132_1_gram22_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764)) = box11132_1_gram24_run0 := by decide +kernel

private theorem box11132_1_gram24_run : box11132_1_gram22_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764) = box11132_1_gram24_run0 :=
  box11132_1_gram24_run0_eq

def box11132_1_gram24 : Tree 12 := .close 10 0x84b9b482824084b998a782a5a964a296a6749764
private theorem box11132_1_gram24_checked : box11132_1_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram24_run (by decide +kernel)

def box11132_1_gram22 : Tree 12 := .split 2 0x87434031 4 7 (-143394730295797) box11132_1_gram23 box11132_1_gram24
private theorem box11132_1_gram22_checked : box11132_1_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box11132_1_gram22_run box11132_1_gram22_left_eq box11132_1_gram22_right_eq box11132_1_gram23_checked box11132_1_gram24_checked

def box11132_1_gram12 : Tree 12 := .split 0 0x0 3 4 (43125335465563) box11132_1_gram13 box11132_1_gram22
private theorem box11132_1_gram12_checked : box11132_1_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_1_gram12_run box11132_1_gram12_left_eq box11132_1_gram12_right_eq box11132_1_gram13_checked box11132_1_gram22_checked

def box11132_1_gram2 : Tree 12 := .split 0 0x0 4 7 (-163772071847991) box11132_1_gram3 box11132_1_gram12
private theorem box11132_1_gram2_checked : box11132_1_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram2_run box11132_1_gram2_left_eq box11132_1_gram2_right_eq box11132_1_gram3_checked box11132_1_gram12_checked

private def box11132_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram1_right.bind (run row11132Orientation.signs 5 0x32408743403143104031))).map Grid.toRows)
private def box11132_1_gram25_run0 : Option (Grid 12) := box11132_1_gram25_run0Rows.map Grid.ofRows
private theorem box11132_1_gram25_run0_eq : (box11132_1_gram1_right.bind (run row11132Orientation.signs 5 0x32408743403143104031)) = box11132_1_gram25_run0 := by decide +kernel

private theorem box11132_1_gram25_run : box11132_1_gram1_right.bind (run row11132Orientation.signs 5 0x32408743403143104031) = box11132_1_gram25_run0 :=
  box11132_1_gram25_run0_eq

private def box11132_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram25_run0 0 0 4 7 (-142504867719054) false).map Grid.toRows)
private def box11132_1_gram25_left : Option (Grid 12) := box11132_1_gram25_leftRows.map Grid.ofRows
private theorem box11132_1_gram25_left_eq : splitChild? row11132Orientation.signs box11132_1_gram25_run0 0 0 4 7 (-142504867719054) false = box11132_1_gram25_left := by decide +kernel

private def box11132_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram25_run0 0 0 4 7 (-142504867719054) true).map Grid.toRows)
private def box11132_1_gram25_right : Option (Grid 12) := box11132_1_gram25_rightRows.map Grid.ofRows
private theorem box11132_1_gram25_right_eq : splitChild? row11132Orientation.signs box11132_1_gram25_run0 0 0 4 7 (-142504867719054) true = box11132_1_gram25_right := by decide +kernel

private def box11132_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram25_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_1_gram26_run0 : Option (Grid 12) := box11132_1_gram26_run0Rows.map Grid.ofRows
private theorem box11132_1_gram26_run0_eq : (box11132_1_gram25_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_1_gram26_run0 := by decide +kernel

private theorem box11132_1_gram26_run : box11132_1_gram25_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_1_gram26_run0 :=
  box11132_1_gram26_run0_eq

def box11132_1_gram26 : Tree 12 := .close 1 0x7043
private theorem box11132_1_gram26_checked : box11132_1_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box11132_1_gram26_run (by decide +kernel)

private def box11132_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram25_right.bind (run row11132Orientation.signs 14 0x84b9b482824084b998a782a5a974a274976472644231403121304310))).map Grid.toRows)
private def box11132_1_gram27_run0 : Option (Grid 12) := box11132_1_gram27_run0Rows.map Grid.ofRows
private theorem box11132_1_gram27_run0_eq : (box11132_1_gram25_right.bind (run row11132Orientation.signs 14 0x84b9b482824084b998a782a5a974a274976472644231403121304310)) = box11132_1_gram27_run0 := by decide +kernel

private theorem box11132_1_gram27_run : box11132_1_gram25_right.bind (run row11132Orientation.signs 14 0x84b9b482824084b998a782a5a974a274976472644231403121304310) = box11132_1_gram27_run0 :=
  box11132_1_gram27_run0_eq

def box11132_1_gram27 : Tree 12 := .close 14 0x84b9b482824084b998a782a5a974a274976472644231403121304310
private theorem box11132_1_gram27_checked : box11132_1_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram27_run (by decide +kernel)

def box11132_1_gram25 : Tree 12 := .split 5 0x32408743403143104031 4 7 (-142504867719054) box11132_1_gram26 box11132_1_gram27
private theorem box11132_1_gram25_checked : box11132_1_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_1_gram25_run box11132_1_gram25_left_eq box11132_1_gram25_right_eq box11132_1_gram26_checked box11132_1_gram27_checked

def box11132_1_gram1 : Tree 12 := .split 0 0x0 3 4 (71569936701486) box11132_1_gram2 box11132_1_gram25
private theorem box11132_1_gram1_checked : box11132_1_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram1_run box11132_1_gram1_left_eq box11132_1_gram1_right_eq box11132_1_gram2_checked box11132_1_gram25_checked

private def box11132_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram0_right.bind (run row11132Orientation.signs 2 0x5476a674))).map Grid.toRows)
private def box11132_1_gram28_run0 : Option (Grid 12) := box11132_1_gram28_run0Rows.map Grid.ofRows
private theorem box11132_1_gram28_run0_eq : (box11132_1_gram0_right.bind (run row11132Orientation.signs 2 0x5476a674)) = box11132_1_gram28_run0 := by decide +kernel

private theorem box11132_1_gram28_run : box11132_1_gram0_right.bind (run row11132Orientation.signs 2 0x5476a674) = box11132_1_gram28_run0 :=
  box11132_1_gram28_run0_eq

private def box11132_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram28_run0 0 0 3 4 (76351462322518) false).map Grid.toRows)
private def box11132_1_gram28_left : Option (Grid 12) := box11132_1_gram28_leftRows.map Grid.ofRows
private theorem box11132_1_gram28_left_eq : splitChild? row11132Orientation.signs box11132_1_gram28_run0 0 0 3 4 (76351462322518) false = box11132_1_gram28_left := by decide +kernel

private def box11132_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram28_run0 0 0 3 4 (76351462322518) true).map Grid.toRows)
private def box11132_1_gram28_right : Option (Grid 12) := box11132_1_gram28_rightRows.map Grid.ofRows
private theorem box11132_1_gram28_right_eq : splitChild? row11132Orientation.signs box11132_1_gram28_run0 0 0 3 4 (76351462322518) true = box11132_1_gram28_right := by decide +kernel

private theorem box11132_1_gram29_run : box11132_1_gram28_left.bind (run row11132Orientation.signs 0 0x0) = box11132_1_gram28_left :=
  run_from_zero row11132Orientation.signs 0 box11132_1_gram28_left

private def box11132_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram28_left 0 0 4 7 (-82262705639214) false).map Grid.toRows)
private def box11132_1_gram29_left : Option (Grid 12) := box11132_1_gram29_leftRows.map Grid.ofRows
private theorem box11132_1_gram29_left_eq : splitChild? row11132Orientation.signs box11132_1_gram28_left 0 0 4 7 (-82262705639214) false = box11132_1_gram29_left := by decide +kernel

private def box11132_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram28_left 0 0 4 7 (-82262705639214) true).map Grid.toRows)
private def box11132_1_gram29_right : Option (Grid 12) := box11132_1_gram29_rightRows.map Grid.ofRows
private theorem box11132_1_gram29_right_eq : splitChild? row11132Orientation.signs box11132_1_gram28_left 0 0 4 7 (-82262705639214) true = box11132_1_gram29_right := by decide +kernel

private def box11132_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram29_left.bind (run row11132Orientation.signs 5 0x82a5a26454a7a6747264))).map Grid.toRows)
private def box11132_1_gram30_run0 : Option (Grid 12) := box11132_1_gram30_run0Rows.map Grid.ofRows
private theorem box11132_1_gram30_run0_eq : (box11132_1_gram29_left.bind (run row11132Orientation.signs 5 0x82a5a26454a7a6747264)) = box11132_1_gram30_run0 := by decide +kernel

private theorem box11132_1_gram30_run : box11132_1_gram29_left.bind (run row11132Orientation.signs 5 0x82a5a26454a7a6747264) = box11132_1_gram30_run0 :=
  box11132_1_gram30_run0_eq

private def box11132_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram30_run0 0 0 3 4 (45516098276079) false).map Grid.toRows)
private def box11132_1_gram30_left : Option (Grid 12) := box11132_1_gram30_leftRows.map Grid.ofRows
private theorem box11132_1_gram30_left_eq : splitChild? row11132Orientation.signs box11132_1_gram30_run0 0 0 3 4 (45516098276079) false = box11132_1_gram30_left := by decide +kernel

private def box11132_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram30_run0 0 0 3 4 (45516098276079) true).map Grid.toRows)
private def box11132_1_gram30_right : Option (Grid 12) := box11132_1_gram30_rightRows.map Grid.ofRows
private theorem box11132_1_gram30_right_eq : splitChild? row11132Orientation.signs box11132_1_gram30_run0 0 0 3 4 (45516098276079) true = box11132_1_gram30_right := by decide +kernel

private def box11132_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram30_left.bind (run row11132Orientation.signs 19 0x321032a8a276217682b58574a374a364b254824372432130321063a75487a387217672848743))).map Grid.toRows)
private def box11132_1_gram31_run0 : Option (Grid 12) := box11132_1_gram31_run0Rows.map Grid.ofRows
private theorem box11132_1_gram31_run0_eq : (box11132_1_gram30_left.bind (run row11132Orientation.signs 19 0x321032a8a276217682b58574a374a364b254824372432130321063a75487a387217672848743)) = box11132_1_gram31_run0 := by decide +kernel

private theorem box11132_1_gram31_run : box11132_1_gram30_left.bind (run row11132Orientation.signs 19 0x321032a8a276217682b58574a374a364b254824372432130321063a75487a387217672848743) = box11132_1_gram31_run0 :=
  box11132_1_gram31_run0_eq

def box11132_1_gram31 : Tree 12 := .close 19 0x321032a8a276217682b58574a374a364b254824372432130321063a75487a387217672848743
private theorem box11132_1_gram31_checked : box11132_1_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box11132_1_gram31_run (by decide +kernel)

private def box11132_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram30_right.bind (run row11132Orientation.signs 23 0x906260819362634287328671324086a7427682a59274b25487407240704272612130a27672438240324081434031))).map Grid.toRows)
private def box11132_1_gram32_run0 : Option (Grid 12) := box11132_1_gram32_run0Rows.map Grid.ofRows
private theorem box11132_1_gram32_run0_eq : (box11132_1_gram30_right.bind (run row11132Orientation.signs 23 0x906260819362634287328671324086a7427682a59274b25487407240704272612130a27672438240324081434031)) = box11132_1_gram32_run0 := by decide +kernel

private theorem box11132_1_gram32_run : box11132_1_gram30_right.bind (run row11132Orientation.signs 23 0x906260819362634287328671324086a7427682a59274b25487407240704272612130a27672438240324081434031) = box11132_1_gram32_run0 :=
  box11132_1_gram32_run0_eq

private def box11132_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram32_run0 0 0 4 7 (-102640047191408) false).map Grid.toRows)
private def box11132_1_gram32_left : Option (Grid 12) := box11132_1_gram32_leftRows.map Grid.ofRows
private theorem box11132_1_gram32_left_eq : splitChild? row11132Orientation.signs box11132_1_gram32_run0 0 0 4 7 (-102640047191408) false = box11132_1_gram32_left := by decide +kernel

private def box11132_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_1_gram32_run0 0 0 4 7 (-102640047191408) true).map Grid.toRows)
private def box11132_1_gram32_right : Option (Grid 12) := box11132_1_gram32_rightRows.map Grid.ofRows
private theorem box11132_1_gram32_right_eq : splitChild? row11132Orientation.signs box11132_1_gram32_run0 0 0 4 7 (-102640047191408) true = box11132_1_gram32_right := by decide +kernel

private def box11132_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram32_left.bind (run row11132Orientation.signs 24 0x43b993b8b39898a7b394a964b48293728732926193419840824084b998a782a5a974a674a27492749174907497647243))).map Grid.toRows)
private def box11132_1_gram33_run0 : Option (Grid 12) := box11132_1_gram33_run0Rows.map Grid.ofRows
private theorem box11132_1_gram33_run0_eq : (box11132_1_gram32_left.bind (run row11132Orientation.signs 24 0x43b993b8b39898a7b394a964b48293728732926193419840824084b998a782a5a974a674a27492749174907497647243)) = box11132_1_gram33_run0 := by decide +kernel

private theorem box11132_1_gram33_run : box11132_1_gram32_left.bind (run row11132Orientation.signs 24 0x43b993b8b39898a7b394a964b48293728732926193419840824084b998a782a5a974a674a27492749174907497647243) = box11132_1_gram33_run0 :=
  box11132_1_gram33_run0_eq

def box11132_1_gram33 : Tree 12 := .close 24 0x43b993b8b39898a7b394a964b48293728732926193419840824084b998a782a5a974a674a27492749174907497647243
private theorem box11132_1_gram33_checked : box11132_1_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box11132_1_gram33_run (by decide +kernel)

private def box11132_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram32_right.bind (run row11132Orientation.signs 3 0x743272417240))).map Grid.toRows)
private def box11132_1_gram34_run0 : Option (Grid 12) := box11132_1_gram34_run0Rows.map Grid.ofRows
private theorem box11132_1_gram34_run0_eq : (box11132_1_gram32_right.bind (run row11132Orientation.signs 3 0x743272417240)) = box11132_1_gram34_run0 := by decide +kernel

private theorem box11132_1_gram34_run : box11132_1_gram32_right.bind (run row11132Orientation.signs 3 0x743272417240) = box11132_1_gram34_run0 :=
  box11132_1_gram34_run0_eq

def box11132_1_gram34 : Tree 12 := .close 3 0x743272417240
private theorem box11132_1_gram34_checked : box11132_1_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram34_run (by decide +kernel)

def box11132_1_gram32 : Tree 12 := .split 23 0x906260819362634287328671324086a7427682a59274b25487407240704272612130a27672438240324081434031 4 7 (-102640047191408) box11132_1_gram33 box11132_1_gram34
private theorem box11132_1_gram32_checked : box11132_1_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box11132_1_gram32_run box11132_1_gram32_left_eq box11132_1_gram32_right_eq box11132_1_gram33_checked box11132_1_gram34_checked

def box11132_1_gram30 : Tree 12 := .split 5 0x82a5a26454a7a6747264 3 4 (45516098276079) box11132_1_gram31 box11132_1_gram32
private theorem box11132_1_gram30_checked : box11132_1_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram30_run box11132_1_gram30_left_eq box11132_1_gram30_right_eq box11132_1_gram31_checked box11132_1_gram32_checked

private def box11132_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram29_right.bind (run row11132Orientation.signs 13 0x61a7a187a17687a47194619491849874a6749174817487548743))).map Grid.toRows)
private def box11132_1_gram35_run0 : Option (Grid 12) := box11132_1_gram35_run0Rows.map Grid.ofRows
private theorem box11132_1_gram35_run0_eq : (box11132_1_gram29_right.bind (run row11132Orientation.signs 13 0x61a7a187a17687a47194619491849874a6749174817487548743)) = box11132_1_gram35_run0 := by decide +kernel

private theorem box11132_1_gram35_run : box11132_1_gram29_right.bind (run row11132Orientation.signs 13 0x61a7a187a17687a47194619491849874a6749174817487548743) = box11132_1_gram35_run0 :=
  box11132_1_gram35_run0_eq

def box11132_1_gram35 : Tree 12 := .close 13 0x61a7a187a17687a47194619491849874a6749174817487548743
private theorem box11132_1_gram35_checked : box11132_1_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram35_run (by decide +kernel)

def box11132_1_gram29 : Tree 12 := .split 0 0x0 4 7 (-82262705639214) box11132_1_gram30 box11132_1_gram35
private theorem box11132_1_gram29_checked : box11132_1_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box11132_1_gram29_run box11132_1_gram29_left_eq box11132_1_gram29_right_eq box11132_1_gram30_checked box11132_1_gram35_checked

private def box11132_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram28_right.bind (run row11132Orientation.signs 32 0x84b99864b482864242318240213084b982b5b254b4829840824082b5b25454729062743242314031854072403240213043105074926472645062704260427481608186714231403132402130431065a754a78643924381437261423140318740324021304310938440313240431086a787434031))).map Grid.toRows)
private def box11132_1_gram36_run0 : Option (Grid 12) := box11132_1_gram36_run0Rows.map Grid.ofRows
private theorem box11132_1_gram36_run0_eq : (box11132_1_gram28_right.bind (run row11132Orientation.signs 32 0x84b99864b482864242318240213084b982b5b254b4829840824082b5b25454729062743242314031854072403240213043105074926472645062704260427481608186714231403132402130431065a754a78643924381437261423140318740324021304310938440313240431086a787434031)) = box11132_1_gram36_run0 := by decide +kernel

private def box11132_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_1_gram36_run0.bind (run row11132Orientation.signs 26 0x84b99864b482864242318240213084b982b5b254b4829840824082b5b25454729062743242314031854072403240213043105074))).map Grid.toRows)
private def box11132_1_gram36_run32 : Option (Grid 12) := box11132_1_gram36_run32Rows.map Grid.ofRows
private theorem box11132_1_gram36_run32_eq : (box11132_1_gram36_run0.bind (run row11132Orientation.signs 26 0x84b99864b482864242318240213084b982b5b254b4829840824082b5b25454729062743242314031854072403240213043105074)) = box11132_1_gram36_run32 := by decide +kernel

private theorem box11132_1_gram36_run : box11132_1_gram28_right.bind (run row11132Orientation.signs 58 0x84b99864b482864242318240213084b982b5b254b4829840824082b5b25454729062743242314031854072403240213043105074926472645062704260427481608186714231403132402130431065a754a78643924381437261423140318740324021304310938440313240431086a787434031) = box11132_1_gram36_run32 :=
  run_from_eq row11132Orientation.signs 32 26 0x84b99864b482864242318240213084b982b5b254b4829840824082b5b25454729062743242314031854072403240213043105074926472645062704260427481608186714231403132402130431065a754a78643924381437261423140318740324021304310938440313240431086a787434031 box11132_1_gram36_run0_eq (box11132_1_gram36_run32_eq)

def box11132_1_gram36 : Tree 12 := .close 58 0x84b99864b482864242318240213084b982b5b254b4829840824082b5b25454729062743242314031854072403240213043105074926472645062704260427481608186714231403132402130431065a754a78643924381437261423140318740324021304310938440313240431086a787434031
private theorem box11132_1_gram36_checked : box11132_1_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box11132_1_gram36_run (by decide +kernel)

def box11132_1_gram28 : Tree 12 := .split 2 0x5476a674 3 4 (76351462322518) box11132_1_gram29 box11132_1_gram36
private theorem box11132_1_gram28_checked : box11132_1_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_1_gram28_run box11132_1_gram28_left_eq box11132_1_gram28_right_eq box11132_1_gram29_checked box11132_1_gram36_checked

def box11132_1_gram0 : Tree 12 := .split 4 0x438174a982a4b254 4 7 (-123017388743602) box11132_1_gram1 box11132_1_gram28
private theorem box11132_1_gram0_checked : box11132_1_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_1_start = true :=
  Tree.checkToFrom_split_eq box11132_1_gram0_run box11132_1_gram0_left_eq box11132_1_gram0_right_eq box11132_1_gram1_checked box11132_1_gram28_checked

def box11132_1 : CoherenceTree 12 := .box box11132_1_gram0

theorem box11132_1_checked : box11132_1.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11132_1_gram0)
    box11132_1_start_eq box11132_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
