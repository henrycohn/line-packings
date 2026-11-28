module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12117_2_start : Option (Grid 12) := box12117_2_startRows.map Grid.ofRows
private theorem box12117_2_start_eq : (some (angleStart row12117Pattern row12117Cuts (204526754952379, 204896190859312))) = box12117_2_start := by decide +kernel

private def box12117_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_start.bind (run row12117Orientation.signs 11 0x63b787b3437121303210b387b4a67496a96421303210))).map Grid.toRows)
private def box12117_2_gram0_run0 : Option (Grid 12) := box12117_2_gram0_run0Rows.map Grid.ofRows
private theorem box12117_2_gram0_run0_eq : (box12117_2_start.bind (run row12117Orientation.signs 11 0x63b787b3437121303210b387b4a67496a96421303210)) = box12117_2_gram0_run0 := by decide +kernel

private theorem box12117_2_gram0_run : box12117_2_start.bind (run row12117Orientation.signs 11 0x63b787b3437121303210b387b4a67496a96421303210) = box12117_2_gram0_run0 :=
  box12117_2_gram0_run0_eq

private def box12117_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram0_run0 0 0 5 9 (-110324860391599) false).map Grid.toRows)
private def box12117_2_gram0_left : Option (Grid 12) := box12117_2_gram0_leftRows.map Grid.ofRows
private theorem box12117_2_gram0_left_eq : splitChild? row12117Orientation.signs box12117_2_gram0_run0 0 0 5 9 (-110324860391599) false = box12117_2_gram0_left := by decide +kernel

private def box12117_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram0_run0 0 0 5 9 (-110324860391599) true).map Grid.toRows)
private def box12117_2_gram0_right : Option (Grid 12) := box12117_2_gram0_rightRows.map Grid.ofRows
private theorem box12117_2_gram0_right_eq : splitChild? row12117Orientation.signs box12117_2_gram0_run0 0 0 5 9 (-110324860391599) true = box12117_2_gram0_right := by decide +kernel

private def box12117_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram0_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_2_gram1_run0 : Option (Grid 12) := box12117_2_gram1_run0Rows.map Grid.ofRows
private theorem box12117_2_gram1_run0_eq : (box12117_2_gram0_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_2_gram1_run0 := by decide +kernel

private theorem box12117_2_gram1_run : box12117_2_gram0_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_2_gram1_run0 :=
  box12117_2_gram1_run0_eq

private def box12117_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram1_run0 0 0 5 11 (-81873960210109) false).map Grid.toRows)
private def box12117_2_gram1_left : Option (Grid 12) := box12117_2_gram1_leftRows.map Grid.ofRows
private theorem box12117_2_gram1_left_eq : splitChild? row12117Orientation.signs box12117_2_gram1_run0 0 0 5 11 (-81873960210109) false = box12117_2_gram1_left := by decide +kernel

private def box12117_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram1_run0 0 0 5 11 (-81873960210109) true).map Grid.toRows)
private def box12117_2_gram1_right : Option (Grid 12) := box12117_2_gram1_rightRows.map Grid.ofRows
private theorem box12117_2_gram1_right_eq : splitChild? row12117Orientation.signs box12117_2_gram1_run0 0 0 5 11 (-81873960210109) true = box12117_2_gram1_right := by decide +kernel

private def box12117_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_2_gram2_run0 : Option (Grid 12) := box12117_2_gram2_run0Rows.map Grid.ofRows
private theorem box12117_2_gram2_run0_eq : (box12117_2_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_2_gram2_run0 := by decide +kernel

private theorem box12117_2_gram2_run : box12117_2_gram1_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_2_gram2_run0 :=
  box12117_2_gram2_run0_eq

def box12117_2_gram2 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_2_gram2_checked : box12117_2_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram2_run (by decide +kernel)

private theorem box12117_2_gram3_run : box12117_2_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_2_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_2_gram1_right

private def box12117_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram1_right 0 0 5 9 (-157610525625456) false).map Grid.toRows)
private def box12117_2_gram3_left : Option (Grid 12) := box12117_2_gram3_leftRows.map Grid.ofRows
private theorem box12117_2_gram3_left_eq : splitChild? row12117Orientation.signs box12117_2_gram1_right 0 0 5 9 (-157610525625456) false = box12117_2_gram3_left := by decide +kernel

private def box12117_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram1_right 0 0 5 9 (-157610525625456) true).map Grid.toRows)
private def box12117_2_gram3_right : Option (Grid 12) := box12117_2_gram3_rightRows.map Grid.ofRows
private theorem box12117_2_gram3_right_eq : splitChild? row12117Orientation.signs box12117_2_gram1_right 0 0 5 9 (-157610525625456) true = box12117_2_gram3_right := by decide +kernel

private def box12117_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram3_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_2_gram4_run0 : Option (Grid 12) := box12117_2_gram4_run0Rows.map Grid.ofRows
private theorem box12117_2_gram4_run0_eq : (box12117_2_gram3_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_2_gram4_run0 := by decide +kernel

private theorem box12117_2_gram4_run : box12117_2_gram3_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_2_gram4_run0 :=
  box12117_2_gram4_run0_eq

def box12117_2_gram4 : Tree 12 := .close 1 0xa095
private theorem box12117_2_gram4_checked : box12117_2_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram4_run (by decide +kernel)

private theorem box12117_2_gram5_run : box12117_2_gram3_right.bind (run row12117Orientation.signs 0 0x0) = box12117_2_gram3_right :=
  run_from_zero row12117Orientation.signs 0 box12117_2_gram3_right

private def box12117_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram3_right 0 0 5 11 (-48813745066998) false).map Grid.toRows)
private def box12117_2_gram5_left : Option (Grid 12) := box12117_2_gram5_leftRows.map Grid.ofRows
private theorem box12117_2_gram5_left_eq : splitChild? row12117Orientation.signs box12117_2_gram3_right 0 0 5 11 (-48813745066998) false = box12117_2_gram5_left := by decide +kernel

private def box12117_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram3_right 0 0 5 11 (-48813745066998) true).map Grid.toRows)
private def box12117_2_gram5_right : Option (Grid 12) := box12117_2_gram5_rightRows.map Grid.ofRows
private theorem box12117_2_gram5_right_eq : splitChild? row12117Orientation.signs box12117_2_gram3_right 0 0 5 11 (-48813745066998) true = box12117_2_gram5_right := by decide +kernel

private def box12117_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram5_left.bind (run row12117Orientation.signs 2 0x74b6b495))).map Grid.toRows)
private def box12117_2_gram6_run0 : Option (Grid 12) := box12117_2_gram6_run0Rows.map Grid.ofRows
private theorem box12117_2_gram6_run0_eq : (box12117_2_gram5_left.bind (run row12117Orientation.signs 2 0x74b6b495)) = box12117_2_gram6_run0 := by decide +kernel

private theorem box12117_2_gram6_run : box12117_2_gram5_left.bind (run row12117Orientation.signs 2 0x74b6b495) = box12117_2_gram6_run0 :=
  box12117_2_gram6_run0_eq

private def box12117_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram6_run0 0 0 5 9 (-133967693008528) false).map Grid.toRows)
private def box12117_2_gram6_left : Option (Grid 12) := box12117_2_gram6_leftRows.map Grid.ofRows
private theorem box12117_2_gram6_left_eq : splitChild? row12117Orientation.signs box12117_2_gram6_run0 0 0 5 9 (-133967693008528) false = box12117_2_gram6_left := by decide +kernel

private def box12117_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram6_run0 0 0 5 9 (-133967693008528) true).map Grid.toRows)
private def box12117_2_gram6_right : Option (Grid 12) := box12117_2_gram6_rightRows.map Grid.ofRows
private theorem box12117_2_gram6_right_eq : splitChild? row12117Orientation.signs box12117_2_gram6_run0 0 0 5 9 (-133967693008528) true = box12117_2_gram6_right := by decide +kernel

private def box12117_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram6_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_2_gram7_run0 : Option (Grid 12) := box12117_2_gram7_run0Rows.map Grid.ofRows
private theorem box12117_2_gram7_run0_eq : (box12117_2_gram6_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_2_gram7_run0 := by decide +kernel

private theorem box12117_2_gram7_run : box12117_2_gram6_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_2_gram7_run0 :=
  box12117_2_gram7_run0_eq

def box12117_2_gram7 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_2_gram7_checked : box12117_2_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram7_run (by decide +kernel)

private def box12117_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram6_right.bind (run row12117Orientation.signs 20 0x621021b77296726392b16371603191b7b176b1a461a461949174a197619791a4a197a7b9a796a9b5))).map Grid.toRows)
private def box12117_2_gram8_run0 : Option (Grid 12) := box12117_2_gram8_run0Rows.map Grid.ofRows
private theorem box12117_2_gram8_run0_eq : (box12117_2_gram6_right.bind (run row12117Orientation.signs 20 0x621021b77296726392b16371603191b7b176b1a461a461949174a197619791a4a197a7b9a796a9b5)) = box12117_2_gram8_run0 := by decide +kernel

private theorem box12117_2_gram8_run : box12117_2_gram6_right.bind (run row12117Orientation.signs 20 0x621021b77296726392b16371603191b7b176b1a461a461949174a197619791a4a197a7b9a796a9b5) = box12117_2_gram8_run0 :=
  box12117_2_gram8_run0_eq

def box12117_2_gram8 : Tree 12 := .close 20 0x621021b77296726392b16371603191b7b176b1a461a461949174a197619791a4a197a7b9a796a9b5
private theorem box12117_2_gram8_checked : box12117_2_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram8_run (by decide +kernel)

def box12117_2_gram6 : Tree 12 := .split 2 0x74b6b495 5 9 (-133967693008528) box12117_2_gram7 box12117_2_gram8
private theorem box12117_2_gram6_checked : box12117_2_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram6_run box12117_2_gram6_left_eq box12117_2_gram6_right_eq box12117_2_gram7_checked box12117_2_gram8_checked

private def box12117_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram5_right.bind (run row12117Orientation.signs 26 0xb5212130321021b85198b1975197b1769176b1a461a4619481b2a1976197b1a491a451a4a19791a475baa7b9a197a796a9b582b5))).map Grid.toRows)
private def box12117_2_gram9_run0 : Option (Grid 12) := box12117_2_gram9_run0Rows.map Grid.ofRows
private theorem box12117_2_gram9_run0_eq : (box12117_2_gram5_right.bind (run row12117Orientation.signs 26 0xb5212130321021b85198b1975197b1769176b1a461a4619481b2a1976197b1a491a451a4a19791a475baa7b9a197a796a9b582b5)) = box12117_2_gram9_run0 := by decide +kernel

private theorem box12117_2_gram9_run : box12117_2_gram5_right.bind (run row12117Orientation.signs 26 0xb5212130321021b85198b1975197b1769176b1a461a4619481b2a1976197b1a491a451a4a19791a475baa7b9a197a796a9b582b5) = box12117_2_gram9_run0 :=
  box12117_2_gram9_run0_eq

def box12117_2_gram9 : Tree 12 := .close 26 0xb5212130321021b85198b1975197b1769176b1a461a4619481b2a1976197b1a491a451a4a19791a475baa7b9a197a796a9b582b5
private theorem box12117_2_gram9_checked : box12117_2_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram9_run (by decide +kernel)

def box12117_2_gram5 : Tree 12 := .split 0 0x0 5 11 (-48813745066998) box12117_2_gram6 box12117_2_gram9
private theorem box12117_2_gram5_checked : box12117_2_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram5_run box12117_2_gram5_left_eq box12117_2_gram5_right_eq box12117_2_gram6_checked box12117_2_gram9_checked

def box12117_2_gram3 : Tree 12 := .split 0 0x0 5 9 (-157610525625456) box12117_2_gram4 box12117_2_gram5
private theorem box12117_2_gram3_checked : box12117_2_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram3_run box12117_2_gram3_left_eq box12117_2_gram3_right_eq box12117_2_gram4_checked box12117_2_gram5_checked

def box12117_2_gram1 : Tree 12 := .split 1 0xb495 5 11 (-81873960210109) box12117_2_gram2 box12117_2_gram3
private theorem box12117_2_gram1_checked : box12117_2_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram1_run box12117_2_gram1_left_eq box12117_2_gram1_right_eq box12117_2_gram2_checked box12117_2_gram3_checked

private def box12117_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram0_right.bind (run row12117Orientation.signs 4 0x4310403143104031))).map Grid.toRows)
private def box12117_2_gram10_run0 : Option (Grid 12) := box12117_2_gram10_run0Rows.map Grid.ofRows
private theorem box12117_2_gram10_run0_eq : (box12117_2_gram0_right.bind (run row12117Orientation.signs 4 0x4310403143104031)) = box12117_2_gram10_run0 := by decide +kernel

private theorem box12117_2_gram10_run : box12117_2_gram0_right.bind (run row12117Orientation.signs 4 0x4310403143104031) = box12117_2_gram10_run0 :=
  box12117_2_gram10_run0_eq

private def box12117_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram10_run0 0 0 5 11 (-110324860391599) false).map Grid.toRows)
private def box12117_2_gram10_left : Option (Grid 12) := box12117_2_gram10_leftRows.map Grid.ofRows
private theorem box12117_2_gram10_left_eq : splitChild? row12117Orientation.signs box12117_2_gram10_run0 0 0 5 11 (-110324860391599) false = box12117_2_gram10_left := by decide +kernel

private def box12117_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram10_run0 0 0 5 11 (-110324860391599) true).map Grid.toRows)
private def box12117_2_gram10_right : Option (Grid 12) := box12117_2_gram10_rightRows.map Grid.ofRows
private theorem box12117_2_gram10_right_eq : splitChild? row12117Orientation.signs box12117_2_gram10_run0 0 0 5 11 (-110324860391599) true = box12117_2_gram10_right := by decide +kernel

private def box12117_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram10_left.bind (run row12117Orientation.signs 6 0x54bab5a8a8b582b5b8a5b495))).map Grid.toRows)
private def box12117_2_gram11_run0 : Option (Grid 12) := box12117_2_gram11_run0Rows.map Grid.ofRows
private theorem box12117_2_gram11_run0_eq : (box12117_2_gram10_left.bind (run row12117Orientation.signs 6 0x54bab5a8a8b582b5b8a5b495)) = box12117_2_gram11_run0 := by decide +kernel

private theorem box12117_2_gram11_run : box12117_2_gram10_left.bind (run row12117Orientation.signs 6 0x54bab5a8a8b582b5b8a5b495) = box12117_2_gram11_run0 :=
  box12117_2_gram11_run0_eq

private def box12117_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram11_run0 0 0 5 9 (-63039195157743) false).map Grid.toRows)
private def box12117_2_gram11_left : Option (Grid 12) := box12117_2_gram11_leftRows.map Grid.ofRows
private theorem box12117_2_gram11_left_eq : splitChild? row12117Orientation.signs box12117_2_gram11_run0 0 0 5 9 (-63039195157743) false = box12117_2_gram11_left := by decide +kernel

private def box12117_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram11_run0 0 0 5 9 (-63039195157743) true).map Grid.toRows)
private def box12117_2_gram11_right : Option (Grid 12) := box12117_2_gram11_rightRows.map Grid.ofRows
private theorem box12117_2_gram11_right_eq : splitChild? row12117Orientation.signs box12117_2_gram11_run0 0 0 5 9 (-63039195157743) true = box12117_2_gram11_right := by decide +kernel

private def box12117_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram11_left.bind (run row12117Orientation.signs 5 0x7296728575b992b5b495))).map Grid.toRows)
private def box12117_2_gram12_run0 : Option (Grid 12) := box12117_2_gram12_run0Rows.map Grid.ofRows
private theorem box12117_2_gram12_run0_eq : (box12117_2_gram11_left.bind (run row12117Orientation.signs 5 0x7296728575b992b5b495)) = box12117_2_gram12_run0 := by decide +kernel

private theorem box12117_2_gram12_run : box12117_2_gram11_left.bind (run row12117Orientation.signs 5 0x7296728575b992b5b495) = box12117_2_gram12_run0 :=
  box12117_2_gram12_run0_eq

private def box12117_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram12_run0 0 0 5 11 (-139274221267853) false).map Grid.toRows)
private def box12117_2_gram12_left : Option (Grid 12) := box12117_2_gram12_leftRows.map Grid.ofRows
private theorem box12117_2_gram12_left_eq : splitChild? row12117Orientation.signs box12117_2_gram12_run0 0 0 5 11 (-139274221267853) false = box12117_2_gram12_left := by decide +kernel

private def box12117_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram12_run0 0 0 5 11 (-139274221267853) true).map Grid.toRows)
private def box12117_2_gram12_right : Option (Grid 12) := box12117_2_gram12_rightRows.map Grid.ofRows
private theorem box12117_2_gram12_right_eq : splitChild? row12117Orientation.signs box12117_2_gram12_run0 0 0 5 11 (-139274221267853) true = box12117_2_gram12_right := by decide +kernel

private def box12117_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram12_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_2_gram13_run0 : Option (Grid 12) := box12117_2_gram13_run0Rows.map Grid.ofRows
private theorem box12117_2_gram13_run0_eq : (box12117_2_gram12_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_2_gram13_run0 := by decide +kernel

private theorem box12117_2_gram13_run : box12117_2_gram12_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_2_gram13_run0 :=
  box12117_2_gram13_run0_eq

def box12117_2_gram13 : Tree 12 := .close 1 0xb8a5
private theorem box12117_2_gram13_checked : box12117_2_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram13_run (by decide +kernel)

private def box12117_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram12_right.bind (run row12117Orientation.signs 1 0x54ba))).map Grid.toRows)
private def box12117_2_gram14_run0 : Option (Grid 12) := box12117_2_gram14_run0Rows.map Grid.ofRows
private theorem box12117_2_gram14_run0_eq : (box12117_2_gram12_right.bind (run row12117Orientation.signs 1 0x54ba)) = box12117_2_gram14_run0 := by decide +kernel

private theorem box12117_2_gram14_run : box12117_2_gram12_right.bind (run row12117Orientation.signs 1 0x54ba) = box12117_2_gram14_run0 :=
  box12117_2_gram14_run0_eq

private def box12117_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram14_run0 0 0 5 9 (-86682027774671) false).map Grid.toRows)
private def box12117_2_gram14_left : Option (Grid 12) := box12117_2_gram14_leftRows.map Grid.ofRows
private theorem box12117_2_gram14_left_eq : splitChild? row12117Orientation.signs box12117_2_gram14_run0 0 0 5 9 (-86682027774671) false = box12117_2_gram14_left := by decide +kernel

private def box12117_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram14_run0 0 0 5 9 (-86682027774671) true).map Grid.toRows)
private def box12117_2_gram14_right : Option (Grid 12) := box12117_2_gram14_rightRows.map Grid.ofRows
private theorem box12117_2_gram14_right_eq : splitChild? row12117Orientation.signs box12117_2_gram14_run0 0 0 5 9 (-86682027774671) true = box12117_2_gram14_right := by decide +kernel

private def box12117_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram14_left.bind (run row12117Orientation.signs 11 0x4210219791747264427174b942b6729692b542b5b495))).map Grid.toRows)
private def box12117_2_gram15_run0 : Option (Grid 12) := box12117_2_gram15_run0Rows.map Grid.ofRows
private theorem box12117_2_gram15_run0_eq : (box12117_2_gram14_left.bind (run row12117Orientation.signs 11 0x4210219791747264427174b942b6729692b542b5b495)) = box12117_2_gram15_run0 := by decide +kernel

private theorem box12117_2_gram15_run : box12117_2_gram14_left.bind (run row12117Orientation.signs 11 0x4210219791747264427174b942b6729692b542b5b495) = box12117_2_gram15_run0 :=
  box12117_2_gram15_run0_eq

def box12117_2_gram15 : Tree 12 := .close 11 0x4210219791747264427174b942b6729692b542b5b495
private theorem box12117_2_gram15_checked : box12117_2_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram15_run (by decide +kernel)

private def box12117_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram14_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_2_gram16_run0 : Option (Grid 12) := box12117_2_gram16_run0Rows.map Grid.ofRows
private theorem box12117_2_gram16_run0_eq : (box12117_2_gram14_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_2_gram16_run0 := by decide +kernel

private theorem box12117_2_gram16_run : box12117_2_gram14_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_2_gram16_run0 :=
  box12117_2_gram16_run0_eq

private def box12117_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram16_run0 0 0 5 11 (-124799540829726) false).map Grid.toRows)
private def box12117_2_gram16_left : Option (Grid 12) := box12117_2_gram16_leftRows.map Grid.ofRows
private theorem box12117_2_gram16_left_eq : splitChild? row12117Orientation.signs box12117_2_gram16_run0 0 0 5 11 (-124799540829726) false = box12117_2_gram16_left := by decide +kernel

private def box12117_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram16_run0 0 0 5 11 (-124799540829726) true).map Grid.toRows)
private def box12117_2_gram16_right : Option (Grid 12) := box12117_2_gram16_rightRows.map Grid.ofRows
private theorem box12117_2_gram16_right_eq : splitChild? row12117Orientation.signs box12117_2_gram16_run0 0 0 5 11 (-124799540829726) true = box12117_2_gram16_right := by decide +kernel

private def box12117_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram16_left.bind (run row12117Orientation.signs 20 0xb1949174b1729172213074b932b8b1a8a197b3877296a9b5a8b5a7b587b592b582b5b8a5b4a5b495))).map Grid.toRows)
private def box12117_2_gram17_run0 : Option (Grid 12) := box12117_2_gram17_run0Rows.map Grid.ofRows
private theorem box12117_2_gram17_run0_eq : (box12117_2_gram16_left.bind (run row12117Orientation.signs 20 0xb1949174b1729172213074b932b8b1a8a197b3877296a9b5a8b5a7b587b592b582b5b8a5b4a5b495)) = box12117_2_gram17_run0 := by decide +kernel

private theorem box12117_2_gram17_run : box12117_2_gram16_left.bind (run row12117Orientation.signs 20 0xb1949174b1729172213074b932b8b1a8a197b3877296a9b5a8b5a7b587b592b582b5b8a5b4a5b495) = box12117_2_gram17_run0 :=
  box12117_2_gram17_run0_eq

def box12117_2_gram17 : Tree 12 := .close 20 0xb1949174b1729172213074b932b8b1a8a197b3877296a9b5a8b5a7b587b592b582b5b8a5b4a5b495
private theorem box12117_2_gram17_checked : box12117_2_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram17_run (by decide +kernel)

private def box12117_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram16_right.bind (run row12117Orientation.signs 19 0xb673b37263424271b3212130321021b742a6a2b542b5b1a474b9a2b8a197a187a9b5a8b5a7b5))).map Grid.toRows)
private def box12117_2_gram18_run0 : Option (Grid 12) := box12117_2_gram18_run0Rows.map Grid.ofRows
private theorem box12117_2_gram18_run0_eq : (box12117_2_gram16_right.bind (run row12117Orientation.signs 19 0xb673b37263424271b3212130321021b742a6a2b542b5b1a474b9a2b8a197a187a9b5a8b5a7b5)) = box12117_2_gram18_run0 := by decide +kernel

private theorem box12117_2_gram18_run : box12117_2_gram16_right.bind (run row12117Orientation.signs 19 0xb673b37263424271b3212130321021b742a6a2b542b5b1a474b9a2b8a197a187a9b5a8b5a7b5) = box12117_2_gram18_run0 :=
  box12117_2_gram18_run0_eq

def box12117_2_gram18 : Tree 12 := .close 19 0xb673b37263424271b3212130321021b742a6a2b542b5b1a474b9a2b8a197a187a9b5a8b5a7b5
private theorem box12117_2_gram18_checked : box12117_2_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram18_run (by decide +kernel)

def box12117_2_gram16 : Tree 12 := .split 2 0x75b97596 5 11 (-124799540829726) box12117_2_gram17 box12117_2_gram18
private theorem box12117_2_gram16_checked : box12117_2_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram16_run box12117_2_gram16_left_eq box12117_2_gram16_right_eq box12117_2_gram17_checked box12117_2_gram18_checked

def box12117_2_gram14 : Tree 12 := .split 1 0x54ba 5 9 (-86682027774671) box12117_2_gram15 box12117_2_gram16
private theorem box12117_2_gram14_checked : box12117_2_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram14_run box12117_2_gram14_left_eq box12117_2_gram14_right_eq box12117_2_gram15_checked box12117_2_gram16_checked

def box12117_2_gram12 : Tree 12 := .split 5 0x7296728575b992b5b495 5 11 (-139274221267853) box12117_2_gram13 box12117_2_gram14
private theorem box12117_2_gram12_checked : box12117_2_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram12_run box12117_2_gram12_left_eq box12117_2_gram12_right_eq box12117_2_gram13_checked box12117_2_gram14_checked

private def box12117_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram11_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_2_gram19_run0 : Option (Grid 12) := box12117_2_gram19_run0Rows.map Grid.ofRows
private theorem box12117_2_gram19_run0_eq : (box12117_2_gram11_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_2_gram19_run0 := by decide +kernel

private theorem box12117_2_gram19_run : box12117_2_gram11_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_2_gram19_run0 :=
  box12117_2_gram19_run0_eq

private def box12117_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram19_run0 0 0 5 11 (-142928689887013) false).map Grid.toRows)
private def box12117_2_gram19_left : Option (Grid 12) := box12117_2_gram19_leftRows.map Grid.ofRows
private theorem box12117_2_gram19_left_eq : splitChild? row12117Orientation.signs box12117_2_gram19_run0 0 0 5 11 (-142928689887013) false = box12117_2_gram19_left := by decide +kernel

private def box12117_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram19_run0 0 0 5 11 (-142928689887013) true).map Grid.toRows)
private def box12117_2_gram19_right : Option (Grid 12) := box12117_2_gram19_rightRows.map Grid.ofRows
private theorem box12117_2_gram19_right_eq : splitChild? row12117Orientation.signs box12117_2_gram19_run0 0 0 5 11 (-142928689887013) true = box12117_2_gram19_right := by decide +kernel

private def box12117_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram19_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_2_gram20_run0 : Option (Grid 12) := box12117_2_gram20_run0Rows.map Grid.ofRows
private theorem box12117_2_gram20_run0_eq : (box12117_2_gram19_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_2_gram20_run0 := by decide +kernel

private theorem box12117_2_gram20_run : box12117_2_gram19_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_2_gram20_run0 :=
  box12117_2_gram20_run0_eq

def box12117_2_gram20 : Tree 12 := .close 1 0xb8a5
private theorem box12117_2_gram20_checked : box12117_2_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram20_run (by decide +kernel)

private theorem box12117_2_gram21_run : box12117_2_gram19_right.bind (run row12117Orientation.signs 0 0x0) = box12117_2_gram19_right :=
  run_from_zero row12117Orientation.signs 0 box12117_2_gram19_right

private def box12117_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram19_right 0 0 5 9 (-39396362540815) false).map Grid.toRows)
private def box12117_2_gram21_left : Option (Grid 12) := box12117_2_gram21_leftRows.map Grid.ofRows
private theorem box12117_2_gram21_left_eq : splitChild? row12117Orientation.signs box12117_2_gram19_right 0 0 5 9 (-39396362540815) false = box12117_2_gram21_left := by decide +kernel

private def box12117_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram19_right 0 0 5 9 (-39396362540815) true).map Grid.toRows)
private def box12117_2_gram21_right : Option (Grid 12) := box12117_2_gram21_rightRows.map Grid.ofRows
private theorem box12117_2_gram21_right_eq : splitChild? row12117Orientation.signs box12117_2_gram19_right 0 0 5 9 (-39396362540815) true = box12117_2_gram21_right := by decide +kernel

private def box12117_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram21_left.bind (run row12117Orientation.signs 32 0x409590854065906450644031431040656054506260545062403143106054506240314310605450624031431060544031431040314371749554ba65b97596b495))).map Grid.toRows)
private def box12117_2_gram22_run0 : Option (Grid 12) := box12117_2_gram22_run0Rows.map Grid.ofRows
private theorem box12117_2_gram22_run0_eq : (box12117_2_gram21_left.bind (run row12117Orientation.signs 32 0x409590854065906450644031431040656054506260545062403143106054506240314310605450624031431060544031431040314371749554ba65b97596b495)) = box12117_2_gram22_run0 := by decide +kernel

private theorem box12117_2_gram22_run : box12117_2_gram21_left.bind (run row12117Orientation.signs 32 0x409590854065906450644031431040656054506260545062403143106054506240314310605450624031431060544031431040314371749554ba65b97596b495) = box12117_2_gram22_run0 :=
  box12117_2_gram22_run0_eq

def box12117_2_gram22 : Tree 12 := .close 32 0x409590854065906450644031431040656054506260545062403143106054506240314310605450624031431060544031431040314371749554ba65b97596b495
private theorem box12117_2_gram22_checked : box12117_2_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram22_run (by decide +kernel)

private def box12117_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram21_right.bind (run row12117Orientation.signs 24 0x40b54095b0859085906450646054403143105098b0769064605440314310437140317495437175b965b974b9b4957495))).map Grid.toRows)
private def box12117_2_gram23_run0 : Option (Grid 12) := box12117_2_gram23_run0Rows.map Grid.ofRows
private theorem box12117_2_gram23_run0_eq : (box12117_2_gram21_right.bind (run row12117Orientation.signs 24 0x40b54095b0859085906450646054403143105098b0769064605440314310437140317495437175b965b974b9b4957495)) = box12117_2_gram23_run0 := by decide +kernel

private theorem box12117_2_gram23_run : box12117_2_gram21_right.bind (run row12117Orientation.signs 24 0x40b54095b0859085906450646054403143105098b0769064605440314310437140317495437175b965b974b9b4957495) = box12117_2_gram23_run0 :=
  box12117_2_gram23_run0_eq

def box12117_2_gram23 : Tree 12 := .close 24 0x40b54095b0859085906450646054403143105098b0769064605440314310437140317495437175b965b974b9b4957495
private theorem box12117_2_gram23_checked : box12117_2_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram23_run (by decide +kernel)

def box12117_2_gram21 : Tree 12 := .split 0 0x0 5 9 (-39396362540815) box12117_2_gram22 box12117_2_gram23
private theorem box12117_2_gram21_checked : box12117_2_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram21_run box12117_2_gram21_left_eq box12117_2_gram21_right_eq box12117_2_gram22_checked box12117_2_gram23_checked

def box12117_2_gram19 : Tree 12 := .split 2 0x75b97596 5 11 (-142928689887013) box12117_2_gram20 box12117_2_gram21
private theorem box12117_2_gram19_checked : box12117_2_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram19_run box12117_2_gram19_left_eq box12117_2_gram19_right_eq box12117_2_gram20_checked box12117_2_gram21_checked

def box12117_2_gram11 : Tree 12 := .split 6 0x54bab5a8a8b582b5b8a5b495 5 9 (-63039195157743) box12117_2_gram12 box12117_2_gram19
private theorem box12117_2_gram11_checked : box12117_2_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram11_run box12117_2_gram11_left_eq box12117_2_gram11_right_eq box12117_2_gram12_checked box12117_2_gram19_checked

private theorem box12117_2_gram24_run : box12117_2_gram10_right.bind (run row12117Orientation.signs 0 0x0) = box12117_2_gram10_right :=
  run_from_zero row12117Orientation.signs 0 box12117_2_gram10_right

private def box12117_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram10_right 0 0 5 9 (-63039195157743) false).map Grid.toRows)
private def box12117_2_gram24_left : Option (Grid 12) := box12117_2_gram24_leftRows.map Grid.ofRows
private theorem box12117_2_gram24_left_eq : splitChild? row12117Orientation.signs box12117_2_gram10_right 0 0 5 9 (-63039195157743) false = box12117_2_gram24_left := by decide +kernel

private def box12117_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram10_right 0 0 5 9 (-63039195157743) true).map Grid.toRows)
private def box12117_2_gram24_right : Option (Grid 12) := box12117_2_gram24_rightRows.map Grid.ofRows
private theorem box12117_2_gram24_right_eq : splitChild? row12117Orientation.signs box12117_2_gram10_right 0 0 5 9 (-63039195157743) true = box12117_2_gram24_right := by decide +kernel

private theorem box12117_2_gram25_run : box12117_2_gram24_left.bind (run row12117Orientation.signs 0 0x0) = box12117_2_gram24_left :=
  run_from_zero row12117Orientation.signs 0 box12117_2_gram24_left

private def box12117_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram24_left 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box12117_2_gram25_left : Option (Grid 12) := box12117_2_gram25_leftRows.map Grid.ofRows
private theorem box12117_2_gram25_left_eq : splitChild? row12117Orientation.signs box12117_2_gram24_left 0 0 5 11 (-63039195157743) false = box12117_2_gram25_left := by decide +kernel

private def box12117_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram24_left 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box12117_2_gram25_right : Option (Grid 12) := box12117_2_gram25_rightRows.map Grid.ofRows
private theorem box12117_2_gram25_right_eq : splitChild? row12117Orientation.signs box12117_2_gram24_left 0 0 5 11 (-63039195157743) true = box12117_2_gram25_right := by decide +kernel

private theorem box12117_2_gram26_run : box12117_2_gram25_left.bind (run row12117Orientation.signs 0 0x0) = box12117_2_gram25_left :=
  run_from_zero row12117Orientation.signs 0 box12117_2_gram25_left

private def box12117_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram25_left 0 0 5 9 (-86682027774671) false).map Grid.toRows)
private def box12117_2_gram26_left : Option (Grid 12) := box12117_2_gram26_leftRows.map Grid.ofRows
private theorem box12117_2_gram26_left_eq : splitChild? row12117Orientation.signs box12117_2_gram25_left 0 0 5 9 (-86682027774671) false = box12117_2_gram26_left := by decide +kernel

private def box12117_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram25_left 0 0 5 9 (-86682027774671) true).map Grid.toRows)
private def box12117_2_gram26_right : Option (Grid 12) := box12117_2_gram26_rightRows.map Grid.ofRows
private theorem box12117_2_gram26_right_eq : splitChild? row12117Orientation.signs box12117_2_gram25_left 0 0 5 9 (-86682027774671) true = box12117_2_gram26_right := by decide +kernel

private def box12117_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram26_left.bind (run row12117Orientation.signs 4 0x437154ba74b9b495))).map Grid.toRows)
private def box12117_2_gram27_run0 : Option (Grid 12) := box12117_2_gram27_run0Rows.map Grid.ofRows
private theorem box12117_2_gram27_run0_eq : (box12117_2_gram26_left.bind (run row12117Orientation.signs 4 0x437154ba74b9b495)) = box12117_2_gram27_run0 := by decide +kernel

private theorem box12117_2_gram27_run : box12117_2_gram26_left.bind (run row12117Orientation.signs 4 0x437154ba74b9b495) = box12117_2_gram27_run0 :=
  box12117_2_gram27_run0_eq

private def box12117_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram27_run0 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box12117_2_gram27_left : Option (Grid 12) := box12117_2_gram27_leftRows.map Grid.ofRows
private theorem box12117_2_gram27_left_eq : splitChild? row12117Orientation.signs box12117_2_gram27_run0 0 0 5 11 (-86682027774671) false = box12117_2_gram27_left := by decide +kernel

private def box12117_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram27_run0 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box12117_2_gram27_right : Option (Grid 12) := box12117_2_gram27_rightRows.map Grid.ofRows
private theorem box12117_2_gram27_right_eq : splitChild? row12117Orientation.signs box12117_2_gram27_run0 0 0 5 11 (-86682027774671) true = box12117_2_gram27_right := by decide +kernel

private def box12117_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram27_left.bind (run row12117Orientation.signs 10 0x729672b54031431054ba75b964b992b5b4954031))).map Grid.toRows)
private def box12117_2_gram28_run0 : Option (Grid 12) := box12117_2_gram28_run0Rows.map Grid.ofRows
private theorem box12117_2_gram28_run0_eq : (box12117_2_gram27_left.bind (run row12117Orientation.signs 10 0x729672b54031431054ba75b964b992b5b4954031)) = box12117_2_gram28_run0 := by decide +kernel

private theorem box12117_2_gram28_run : box12117_2_gram27_left.bind (run row12117Orientation.signs 10 0x729672b54031431054ba75b964b992b5b4954031) = box12117_2_gram28_run0 :=
  box12117_2_gram28_run0_eq

private def box12117_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram28_run0 0 0 5 9 (-98503444083135) false).map Grid.toRows)
private def box12117_2_gram28_left : Option (Grid 12) := box12117_2_gram28_leftRows.map Grid.ofRows
private theorem box12117_2_gram28_left_eq : splitChild? row12117Orientation.signs box12117_2_gram28_run0 0 0 5 9 (-98503444083135) false = box12117_2_gram28_left := by decide +kernel

private def box12117_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram28_run0 0 0 5 9 (-98503444083135) true).map Grid.toRows)
private def box12117_2_gram28_right : Option (Grid 12) := box12117_2_gram28_rightRows.map Grid.ofRows
private theorem box12117_2_gram28_right_eq : splitChild? row12117Orientation.signs box12117_2_gram28_run0 0 0 5 9 (-98503444083135) true = box12117_2_gram28_right := by decide +kernel

private def box12117_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram28_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495))).map Grid.toRows)
private def box12117_2_gram29_run0 : Option (Grid 12) := box12117_2_gram29_run0Rows.map Grid.ofRows
private theorem box12117_2_gram29_run0_eq : (box12117_2_gram28_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495)) = box12117_2_gram29_run0 := by decide +kernel

private theorem box12117_2_gram29_run : box12117_2_gram28_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495) = box12117_2_gram29_run0 :=
  box12117_2_gram29_run0_eq

def box12117_2_gram29 : Tree 12 := .close 7 0x31202197917474b9729692b5b495
private theorem box12117_2_gram29_checked : box12117_2_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram29_run (by decide +kernel)

private def box12117_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram28_right.bind (run row12117Orientation.signs 15 0xa16461326120321021b7a197b1a491a4a197a7b9a7b5605465b97596a9b5))).map Grid.toRows)
private def box12117_2_gram30_run0 : Option (Grid 12) := box12117_2_gram30_run0Rows.map Grid.ofRows
private theorem box12117_2_gram30_run0_eq : (box12117_2_gram28_right.bind (run row12117Orientation.signs 15 0xa16461326120321021b7a197b1a491a4a197a7b9a7b5605465b97596a9b5)) = box12117_2_gram30_run0 := by decide +kernel

private theorem box12117_2_gram30_run : box12117_2_gram28_right.bind (run row12117Orientation.signs 15 0xa16461326120321021b7a197b1a491a4a197a7b9a7b5605465b97596a9b5) = box12117_2_gram30_run0 :=
  box12117_2_gram30_run0_eq

def box12117_2_gram30 : Tree 12 := .close 15 0xa16461326120321021b7a197b1a491a4a197a7b9a7b5605465b97596a9b5
private theorem box12117_2_gram30_checked : box12117_2_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram30_run (by decide +kernel)

def box12117_2_gram28 : Tree 12 := .split 10 0x729672b54031431054ba75b964b992b5b4954031 5 9 (-98503444083135) box12117_2_gram29 box12117_2_gram30
private theorem box12117_2_gram28_checked : box12117_2_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram28_run box12117_2_gram28_left_eq box12117_2_gram28_right_eq box12117_2_gram29_checked box12117_2_gram30_checked

private def box12117_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram27_right.bind (run row12117Orientation.signs 11 0x8173a7b542b542a575b97596a2b565b9a2b8a8b582b5))).map Grid.toRows)
private def box12117_2_gram31_run0 : Option (Grid 12) := box12117_2_gram31_run0Rows.map Grid.ofRows
private theorem box12117_2_gram31_run0_eq : (box12117_2_gram27_right.bind (run row12117Orientation.signs 11 0x8173a7b542b542a575b97596a2b565b9a2b8a8b582b5)) = box12117_2_gram31_run0 := by decide +kernel

private theorem box12117_2_gram31_run : box12117_2_gram27_right.bind (run row12117Orientation.signs 11 0x8173a7b542b542a575b97596a2b565b9a2b8a8b582b5) = box12117_2_gram31_run0 :=
  box12117_2_gram31_run0_eq

private def box12117_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram31_run0 0 0 5 9 (-98503444083135) false).map Grid.toRows)
private def box12117_2_gram31_left : Option (Grid 12) := box12117_2_gram31_leftRows.map Grid.ofRows
private theorem box12117_2_gram31_left_eq : splitChild? row12117Orientation.signs box12117_2_gram31_run0 0 0 5 9 (-98503444083135) false = box12117_2_gram31_left := by decide +kernel

private def box12117_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram31_run0 0 0 5 9 (-98503444083135) true).map Grid.toRows)
private def box12117_2_gram31_right : Option (Grid 12) := box12117_2_gram31_rightRows.map Grid.ofRows
private theorem box12117_2_gram31_right_eq : splitChild? row12117Orientation.signs box12117_2_gram31_run0 0 0 5 9 (-98503444083135) true = box12117_2_gram31_right := by decide +kernel

private def box12117_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram31_left.bind (run row12117Orientation.signs 22 0x519491745174916461546152654251424251519851b7519742b5b1a491a451a454ba75b974b9a197a9b5b495))).map Grid.toRows)
private def box12117_2_gram32_run0 : Option (Grid 12) := box12117_2_gram32_run0Rows.map Grid.ofRows
private theorem box12117_2_gram32_run0_eq : (box12117_2_gram31_left.bind (run row12117Orientation.signs 22 0x519491745174916461546152654251424251519851b7519742b5b1a491a451a454ba75b974b9a197a9b5b495)) = box12117_2_gram32_run0 := by decide +kernel

private theorem box12117_2_gram32_run : box12117_2_gram31_left.bind (run row12117Orientation.signs 22 0x519491745174916461546152654251424251519851b7519742b5b1a491a451a454ba75b974b9a197a9b5b495) = box12117_2_gram32_run0 :=
  box12117_2_gram32_run0_eq

def box12117_2_gram32 : Tree 12 := .close 22 0x519491745174916461546152654251424251519851b7519742b5b1a491a451a454ba75b974b9a197a9b5b495
private theorem box12117_2_gram32_checked : box12117_2_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram32_run (by decide +kernel)

private def box12117_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram31_right.bind (run row12117Orientation.signs 15 0x514242512130321051985197219791a451a4a197a7b5926575b965b9a9b5))).map Grid.toRows)
private def box12117_2_gram33_run0 : Option (Grid 12) := box12117_2_gram33_run0Rows.map Grid.ofRows
private theorem box12117_2_gram33_run0_eq : (box12117_2_gram31_right.bind (run row12117Orientation.signs 15 0x514242512130321051985197219791a451a4a197a7b5926575b965b9a9b5)) = box12117_2_gram33_run0 := by decide +kernel

private theorem box12117_2_gram33_run : box12117_2_gram31_right.bind (run row12117Orientation.signs 15 0x514242512130321051985197219791a451a4a197a7b5926575b965b9a9b5) = box12117_2_gram33_run0 :=
  box12117_2_gram33_run0_eq

def box12117_2_gram33 : Tree 12 := .close 15 0x514242512130321051985197219791a451a4a197a7b5926575b965b9a9b5
private theorem box12117_2_gram33_checked : box12117_2_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram33_run (by decide +kernel)

def box12117_2_gram31 : Tree 12 := .split 11 0x8173a7b542b542a575b97596a2b565b9a2b8a8b582b5 5 9 (-98503444083135) box12117_2_gram32 box12117_2_gram33
private theorem box12117_2_gram31_checked : box12117_2_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram31_run box12117_2_gram31_left_eq box12117_2_gram31_right_eq box12117_2_gram32_checked box12117_2_gram33_checked

def box12117_2_gram27 : Tree 12 := .split 4 0x437154ba74b9b495 5 11 (-86682027774671) box12117_2_gram28 box12117_2_gram31
private theorem box12117_2_gram27_checked : box12117_2_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram27_run box12117_2_gram27_left_eq box12117_2_gram27_right_eq box12117_2_gram28_checked box12117_2_gram31_checked

private def box12117_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram26_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_2_gram34_run0 : Option (Grid 12) := box12117_2_gram34_run0Rows.map Grid.ofRows
private theorem box12117_2_gram34_run0_eq : (box12117_2_gram26_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_2_gram34_run0 := by decide +kernel

private theorem box12117_2_gram34_run : box12117_2_gram26_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_2_gram34_run0 :=
  box12117_2_gram34_run0_eq

private def box12117_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram34_run0 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box12117_2_gram34_left : Option (Grid 12) := box12117_2_gram34_leftRows.map Grid.ofRows
private theorem box12117_2_gram34_left_eq : splitChild? row12117Orientation.signs box12117_2_gram34_run0 0 0 5 11 (-86682027774671) false = box12117_2_gram34_left := by decide +kernel

private def box12117_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram34_run0 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box12117_2_gram34_right : Option (Grid 12) := box12117_2_gram34_rightRows.map Grid.ofRows
private theorem box12117_2_gram34_right_eq : splitChild? row12117Orientation.signs box12117_2_gram34_run0 0 0 5 11 (-86682027774671) true = box12117_2_gram34_right := by decide +kernel

private def box12117_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram34_left.bind (run row12117Orientation.signs 6 0x87b3b387a7b554ba75b9b495))).map Grid.toRows)
private def box12117_2_gram35_run0 : Option (Grid 12) := box12117_2_gram35_run0Rows.map Grid.ofRows
private theorem box12117_2_gram35_run0_eq : (box12117_2_gram34_left.bind (run row12117Orientation.signs 6 0x87b3b387a7b554ba75b9b495)) = box12117_2_gram35_run0 := by decide +kernel

private theorem box12117_2_gram35_run : box12117_2_gram34_left.bind (run row12117Orientation.signs 6 0x87b3b387a7b554ba75b9b495) = box12117_2_gram35_run0 :=
  box12117_2_gram35_run0_eq

private def box12117_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram35_run0 0 0 5 9 (-74860611466207) false).map Grid.toRows)
private def box12117_2_gram35_left : Option (Grid 12) := box12117_2_gram35_leftRows.map Grid.ofRows
private theorem box12117_2_gram35_left_eq : splitChild? row12117Orientation.signs box12117_2_gram35_run0 0 0 5 9 (-74860611466207) false = box12117_2_gram35_left := by decide +kernel

private def box12117_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram35_run0 0 0 5 9 (-74860611466207) true).map Grid.toRows)
private def box12117_2_gram35_right : Option (Grid 12) := box12117_2_gram35_rightRows.map Grid.ofRows
private theorem box12117_2_gram35_right_eq : splitChild? row12117Orientation.signs box12117_2_gram35_run0 0 0 5 9 (-74860611466207) true = box12117_2_gram35_right := by decide +kernel

private def box12117_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram35_left.bind (run row12117Orientation.signs 22 0x51ba5198b197a1975197b1769176b19561a461948173a1976197519791a451a4a197a187a9b5a8b5b8958795))).map Grid.toRows)
private def box12117_2_gram36_run0 : Option (Grid 12) := box12117_2_gram36_run0Rows.map Grid.ofRows
private theorem box12117_2_gram36_run0_eq : (box12117_2_gram35_left.bind (run row12117Orientation.signs 22 0x51ba5198b197a1975197b1769176b19561a461948173a1976197519791a451a4a197a187a9b5a8b5b8958795)) = box12117_2_gram36_run0 := by decide +kernel

private theorem box12117_2_gram36_run : box12117_2_gram35_left.bind (run row12117Orientation.signs 22 0x51ba5198b197a1975197b1769176b19561a461948173a1976197519791a451a4a197a187a9b5a8b5b8958795) = box12117_2_gram36_run0 :=
  box12117_2_gram36_run0_eq

def box12117_2_gram36 : Tree 12 := .close 22 0x51ba5198b197a1975197b1769176b19561a461948173a1976197519791a451a4a197a187a9b5a8b5b8958795
private theorem box12117_2_gram36_checked : box12117_2_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram36_run (by decide +kernel)

private def box12117_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram35_right.bind (run row12117Orientation.signs 30 0x504242515041403143105198519742b591a48173403151ba42b9a197a18742a6a7b59265a964437175b965b974b964b9a2b8a9b5a8b582b5b895b495))).map Grid.toRows)
private def box12117_2_gram37_run0 : Option (Grid 12) := box12117_2_gram37_run0Rows.map Grid.ofRows
private theorem box12117_2_gram37_run0_eq : (box12117_2_gram35_right.bind (run row12117Orientation.signs 30 0x504242515041403143105198519742b591a48173403151ba42b9a197a18742a6a7b59265a964437175b965b974b964b9a2b8a9b5a8b582b5b895b495)) = box12117_2_gram37_run0 := by decide +kernel

private theorem box12117_2_gram37_run : box12117_2_gram35_right.bind (run row12117Orientation.signs 30 0x504242515041403143105198519742b591a48173403151ba42b9a197a18742a6a7b59265a964437175b965b974b964b9a2b8a9b5a8b582b5b895b495) = box12117_2_gram37_run0 :=
  box12117_2_gram37_run0_eq

def box12117_2_gram37 : Tree 12 := .close 30 0x504242515041403143105198519742b591a48173403151ba42b9a197a18742a6a7b59265a964437175b965b974b964b9a2b8a9b5a8b582b5b895b495
private theorem box12117_2_gram37_checked : box12117_2_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram37_run (by decide +kernel)

def box12117_2_gram35 : Tree 12 := .split 6 0x87b3b387a7b554ba75b9b495 5 9 (-74860611466207) box12117_2_gram36 box12117_2_gram37
private theorem box12117_2_gram35_checked : box12117_2_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram35_run box12117_2_gram35_left_eq box12117_2_gram35_right_eq box12117_2_gram36_checked box12117_2_gram37_checked

private def box12117_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram34_right.bind (run row12117Orientation.signs 9 0xa9769276a7b572959265517375b965b953b8))).map Grid.toRows)
private def box12117_2_gram38_run0 : Option (Grid 12) := box12117_2_gram38_run0Rows.map Grid.ofRows
private theorem box12117_2_gram38_run0_eq : (box12117_2_gram34_right.bind (run row12117Orientation.signs 9 0xa9769276a7b572959265517375b965b953b8)) = box12117_2_gram38_run0 := by decide +kernel

private theorem box12117_2_gram38_run : box12117_2_gram34_right.bind (run row12117Orientation.signs 9 0xa9769276a7b572959265517375b965b953b8) = box12117_2_gram38_run0 :=
  box12117_2_gram38_run0_eq

private def box12117_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram38_run0 0 0 5 9 (-74860611466207) false).map Grid.toRows)
private def box12117_2_gram38_left : Option (Grid 12) := box12117_2_gram38_leftRows.map Grid.ofRows
private theorem box12117_2_gram38_left_eq : splitChild? row12117Orientation.signs box12117_2_gram38_run0 0 0 5 9 (-74860611466207) false = box12117_2_gram38_left := by decide +kernel

private def box12117_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram38_run0 0 0 5 9 (-74860611466207) true).map Grid.toRows)
private def box12117_2_gram38_right : Option (Grid 12) := box12117_2_gram38_rightRows.map Grid.ofRows
private theorem box12117_2_gram38_right_eq : splitChild? row12117Orientation.signs box12117_2_gram38_run0 0 0 5 9 (-74860611466207) true = box12117_2_gram38_right := by decide +kernel

private def box12117_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram38_left.bind (run row12117Orientation.signs 12 0x312021979276729591a475b9a197a1879276a9b5a8b57295))).map Grid.toRows)
private def box12117_2_gram39_run0 : Option (Grid 12) := box12117_2_gram39_run0Rows.map Grid.ofRows
private theorem box12117_2_gram39_run0_eq : (box12117_2_gram38_left.bind (run row12117Orientation.signs 12 0x312021979276729591a475b9a197a1879276a9b5a8b57295)) = box12117_2_gram39_run0 := by decide +kernel

private theorem box12117_2_gram39_run : box12117_2_gram38_left.bind (run row12117Orientation.signs 12 0x312021979276729591a475b9a197a1879276a9b5a8b57295) = box12117_2_gram39_run0 :=
  box12117_2_gram39_run0_eq

def box12117_2_gram39 : Tree 12 := .close 12 0x312021979276729591a475b9a197a1879276a9b5a8b57295
private theorem box12117_2_gram39_checked : box12117_2_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram39_run (by decide +kernel)

private def box12117_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram38_right.bind (run row12117Orientation.signs 17 0xa971a941a7b991a7a197a9b5a7b5a975917591a4a19475b9a187a8b5b89587959175))).map Grid.toRows)
private def box12117_2_gram40_run0 : Option (Grid 12) := box12117_2_gram40_run0Rows.map Grid.ofRows
private theorem box12117_2_gram40_run0_eq : (box12117_2_gram38_right.bind (run row12117Orientation.signs 17 0xa971a941a7b991a7a197a9b5a7b5a975917591a4a19475b9a187a8b5b89587959175)) = box12117_2_gram40_run0 := by decide +kernel

private theorem box12117_2_gram40_run : box12117_2_gram38_right.bind (run row12117Orientation.signs 17 0xa971a941a7b991a7a197a9b5a7b5a975917591a4a19475b9a187a8b5b89587959175) = box12117_2_gram40_run0 :=
  box12117_2_gram40_run0_eq

def box12117_2_gram40 : Tree 12 := .close 17 0xa971a941a7b991a7a197a9b5a7b5a975917591a4a19475b9a187a8b5b89587959175
private theorem box12117_2_gram40_checked : box12117_2_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram40_run (by decide +kernel)

def box12117_2_gram38 : Tree 12 := .split 9 0xa9769276a7b572959265517375b965b953b8 5 9 (-74860611466207) box12117_2_gram39 box12117_2_gram40
private theorem box12117_2_gram38_checked : box12117_2_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram38_run box12117_2_gram38_left_eq box12117_2_gram38_right_eq box12117_2_gram39_checked box12117_2_gram40_checked

def box12117_2_gram34 : Tree 12 := .split 1 0x7596 5 11 (-86682027774671) box12117_2_gram35 box12117_2_gram38
private theorem box12117_2_gram34_checked : box12117_2_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram34_run box12117_2_gram34_left_eq box12117_2_gram34_right_eq box12117_2_gram35_checked box12117_2_gram38_checked

def box12117_2_gram26 : Tree 12 := .split 0 0x0 5 9 (-86682027774671) box12117_2_gram27 box12117_2_gram34
private theorem box12117_2_gram26_checked : box12117_2_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram26_run box12117_2_gram26_left_eq box12117_2_gram26_right_eq box12117_2_gram27_checked box12117_2_gram34_checked

private def box12117_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram25_right.bind (run row12117Orientation.signs 2 0x756465b9))).map Grid.toRows)
private def box12117_2_gram41_run0 : Option (Grid 12) := box12117_2_gram41_run0Rows.map Grid.ofRows
private theorem box12117_2_gram41_run0_eq : (box12117_2_gram25_right.bind (run row12117Orientation.signs 2 0x756465b9)) = box12117_2_gram41_run0 := by decide +kernel

private theorem box12117_2_gram41_run : box12117_2_gram25_right.bind (run row12117Orientation.signs 2 0x756465b9) = box12117_2_gram41_run0 :=
  box12117_2_gram41_run0_eq

private def box12117_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram41_run0 0 0 5 11 (-39396362540815) false).map Grid.toRows)
private def box12117_2_gram41_left : Option (Grid 12) := box12117_2_gram41_leftRows.map Grid.ofRows
private theorem box12117_2_gram41_left_eq : splitChild? row12117Orientation.signs box12117_2_gram41_run0 0 0 5 11 (-39396362540815) false = box12117_2_gram41_left := by decide +kernel

private def box12117_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram41_run0 0 0 5 11 (-39396362540815) true).map Grid.toRows)
private def box12117_2_gram41_right : Option (Grid 12) := box12117_2_gram41_rightRows.map Grid.ofRows
private theorem box12117_2_gram41_right_eq : splitChild? row12117Orientation.signs box12117_2_gram41_run0 0 0 5 11 (-39396362540815) true = box12117_2_gram41_right := by decide +kernel

private def box12117_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram41_left.bind (run row12117Orientation.signs 2 0x928582b5))).map Grid.toRows)
private def box12117_2_gram42_run0 : Option (Grid 12) := box12117_2_gram42_run0Rows.map Grid.ofRows
private theorem box12117_2_gram42_run0_eq : (box12117_2_gram41_left.bind (run row12117Orientation.signs 2 0x928582b5)) = box12117_2_gram42_run0 := by decide +kernel

private theorem box12117_2_gram42_run : box12117_2_gram41_left.bind (run row12117Orientation.signs 2 0x928582b5) = box12117_2_gram42_run0 :=
  box12117_2_gram42_run0_eq

private def box12117_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram42_run0 0 0 5 9 (-86682027774671) false).map Grid.toRows)
private def box12117_2_gram42_left : Option (Grid 12) := box12117_2_gram42_leftRows.map Grid.ofRows
private theorem box12117_2_gram42_left_eq : splitChild? row12117Orientation.signs box12117_2_gram42_run0 0 0 5 9 (-86682027774671) false = box12117_2_gram42_left := by decide +kernel

private def box12117_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram42_run0 0 0 5 9 (-86682027774671) true).map Grid.toRows)
private def box12117_2_gram42_right : Option (Grid 12) := box12117_2_gram42_rightRows.map Grid.ofRows
private theorem box12117_2_gram42_right_eq : splitChild? row12117Orientation.signs box12117_2_gram42_run0 0 0 5 9 (-86682027774671) true = box12117_2_gram42_right := by decide +kernel

private def box12117_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram42_left.bind (run row12117Orientation.signs 11 0x9721213032102197927691a4a197a7b572b575b9a9b5))).map Grid.toRows)
private def box12117_2_gram43_run0 : Option (Grid 12) := box12117_2_gram43_run0Rows.map Grid.ofRows
private theorem box12117_2_gram43_run0_eq : (box12117_2_gram42_left.bind (run row12117Orientation.signs 11 0x9721213032102197927691a4a197a7b572b575b9a9b5)) = box12117_2_gram43_run0 := by decide +kernel

private theorem box12117_2_gram43_run : box12117_2_gram42_left.bind (run row12117Orientation.signs 11 0x9721213032102197927691a4a197a7b572b575b9a9b5) = box12117_2_gram43_run0 :=
  box12117_2_gram43_run0_eq

def box12117_2_gram43 : Tree 12 := .close 11 0x9721213032102197927691a4a197a7b572b575b9a9b5
private theorem box12117_2_gram43_checked : box12117_2_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram43_run (by decide +kernel)

private def box12117_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram42_right.bind (run row12117Orientation.signs 19 0x21977296927672957195517353b27592b3829271723121305120321075b92197729692b59285))).map Grid.toRows)
private def box12117_2_gram44_run0 : Option (Grid 12) := box12117_2_gram44_run0Rows.map Grid.ofRows
private theorem box12117_2_gram44_run0_eq : (box12117_2_gram42_right.bind (run row12117Orientation.signs 19 0x21977296927672957195517353b27592b3829271723121305120321075b92197729692b59285)) = box12117_2_gram44_run0 := by decide +kernel

private theorem box12117_2_gram44_run : box12117_2_gram42_right.bind (run row12117Orientation.signs 19 0x21977296927672957195517353b27592b3829271723121305120321075b92197729692b59285) = box12117_2_gram44_run0 :=
  box12117_2_gram44_run0_eq

def box12117_2_gram44 : Tree 12 := .close 19 0x21977296927672957195517353b27592b3829271723121305120321075b92197729692b59285
private theorem box12117_2_gram44_checked : box12117_2_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram44_run (by decide +kernel)

def box12117_2_gram42 : Tree 12 := .split 2 0x928582b5 5 9 (-86682027774671) box12117_2_gram43 box12117_2_gram44
private theorem box12117_2_gram42_checked : box12117_2_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram41_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram42_run box12117_2_gram42_left_eq box12117_2_gram42_right_eq box12117_2_gram43_checked box12117_2_gram44_checked

private def box12117_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram41_right.bind (run row12117Orientation.signs 14 0x8173879271928132927172312130812032102197729692b5928582b5))).map Grid.toRows)
private def box12117_2_gram45_run0 : Option (Grid 12) := box12117_2_gram45_run0Rows.map Grid.ofRows
private theorem box12117_2_gram45_run0_eq : (box12117_2_gram41_right.bind (run row12117Orientation.signs 14 0x8173879271928132927172312130812032102197729692b5928582b5)) = box12117_2_gram45_run0 := by decide +kernel

private theorem box12117_2_gram45_run : box12117_2_gram41_right.bind (run row12117Orientation.signs 14 0x8173879271928132927172312130812032102197729692b5928582b5) = box12117_2_gram45_run0 :=
  box12117_2_gram45_run0_eq

def box12117_2_gram45 : Tree 12 := .close 14 0x8173879271928132927172312130812032102197729692b5928582b5
private theorem box12117_2_gram45_checked : box12117_2_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram45_run (by decide +kernel)

def box12117_2_gram41 : Tree 12 := .split 2 0x756465b9 5 11 (-39396362540815) box12117_2_gram42 box12117_2_gram45
private theorem box12117_2_gram41_checked : box12117_2_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram25_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram41_run box12117_2_gram41_left_eq box12117_2_gram41_right_eq box12117_2_gram42_checked box12117_2_gram45_checked

def box12117_2_gram25 : Tree 12 := .split 0 0x0 5 11 (-63039195157743) box12117_2_gram26 box12117_2_gram41
private theorem box12117_2_gram25_checked : box12117_2_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram25_run box12117_2_gram25_left_eq box12117_2_gram25_right_eq box12117_2_gram26_checked box12117_2_gram41_checked

private def box12117_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram24_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_2_gram46_run0 : Option (Grid 12) := box12117_2_gram46_run0Rows.map Grid.ofRows
private theorem box12117_2_gram46_run0_eq : (box12117_2_gram24_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_2_gram46_run0 := by decide +kernel

private theorem box12117_2_gram46_run : box12117_2_gram24_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_2_gram46_run0 :=
  box12117_2_gram46_run0_eq

private def box12117_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram46_run0 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box12117_2_gram46_left : Option (Grid 12) := box12117_2_gram46_leftRows.map Grid.ofRows
private theorem box12117_2_gram46_left_eq : splitChild? row12117Orientation.signs box12117_2_gram46_run0 0 0 5 11 (-63039195157743) false = box12117_2_gram46_left := by decide +kernel

private def box12117_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram46_run0 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box12117_2_gram46_right : Option (Grid 12) := box12117_2_gram46_rightRows.map Grid.ofRows
private theorem box12117_2_gram46_right_eq : splitChild? row12117Orientation.signs box12117_2_gram46_run0 0 0 5 11 (-63039195157743) true = box12117_2_gram46_right := by decide +kernel

private def box12117_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram46_left.bind (run row12117Orientation.signs 1 0xa8b5))).map Grid.toRows)
private def box12117_2_gram47_run0 : Option (Grid 12) := box12117_2_gram47_run0Rows.map Grid.ofRows
private theorem box12117_2_gram47_run0_eq : (box12117_2_gram46_left.bind (run row12117Orientation.signs 1 0xa8b5)) = box12117_2_gram47_run0 := by decide +kernel

private theorem box12117_2_gram47_run : box12117_2_gram46_left.bind (run row12117Orientation.signs 1 0xa8b5) = box12117_2_gram47_run0 :=
  box12117_2_gram47_run0_eq

private def box12117_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram47_run0 0 0 5 9 (-39396362540815) false).map Grid.toRows)
private def box12117_2_gram47_left : Option (Grid 12) := box12117_2_gram47_leftRows.map Grid.ofRows
private theorem box12117_2_gram47_left_eq : splitChild? row12117Orientation.signs box12117_2_gram47_run0 0 0 5 9 (-39396362540815) false = box12117_2_gram47_left := by decide +kernel

private def box12117_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram47_run0 0 0 5 9 (-39396362540815) true).map Grid.toRows)
private def box12117_2_gram47_right : Option (Grid 12) := box12117_2_gram47_rightRows.map Grid.ofRows
private theorem box12117_2_gram47_right_eq : splitChild? row12117Orientation.signs box12117_2_gram47_run0 0 0 5 9 (-39396362540815) true = box12117_2_gram47_right := by decide +kernel

private theorem box12117_2_gram48_run : box12117_2_gram47_left.bind (run row12117Orientation.signs 0 0x0) = box12117_2_gram47_left :=
  run_from_zero row12117Orientation.signs 0 box12117_2_gram47_left

private def box12117_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram47_left 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box12117_2_gram48_left : Option (Grid 12) := box12117_2_gram48_leftRows.map Grid.ofRows
private theorem box12117_2_gram48_left_eq : splitChild? row12117Orientation.signs box12117_2_gram47_left 0 0 5 11 (-86682027774671) false = box12117_2_gram48_left := by decide +kernel

private def box12117_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_2_gram47_left 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box12117_2_gram48_right : Option (Grid 12) := box12117_2_gram48_rightRows.map Grid.ofRows
private theorem box12117_2_gram48_right_eq : splitChild? row12117Orientation.signs box12117_2_gram47_left 0 0 5 11 (-86682027774671) true = box12117_2_gram48_right := by decide +kernel

private def box12117_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram48_left.bind (run row12117Orientation.signs 21 0xa16461536152537151a7a197519791a451a4a194a187a976a7b59175517375b965b953b8a9b5a8b5b895))).map Grid.toRows)
private def box12117_2_gram49_run0 : Option (Grid 12) := box12117_2_gram49_run0Rows.map Grid.ofRows
private theorem box12117_2_gram49_run0_eq : (box12117_2_gram48_left.bind (run row12117Orientation.signs 21 0xa16461536152537151a7a197519791a451a4a194a187a976a7b59175517375b965b953b8a9b5a8b5b895)) = box12117_2_gram49_run0 := by decide +kernel

private theorem box12117_2_gram49_run : box12117_2_gram48_left.bind (run row12117Orientation.signs 21 0xa16461536152537151a7a197519791a451a4a194a187a976a7b59175517375b965b953b8a9b5a8b5b895) = box12117_2_gram49_run0 :=
  box12117_2_gram49_run0_eq

def box12117_2_gram49 : Tree 12 := .close 21 0xa16461536152537151a7a197519791a451a4a194a187a976a7b59175517375b965b953b8a9b5a8b5b895
private theorem box12117_2_gram49_checked : box12117_2_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram48_left = true :=
  Tree.checkToFrom_close_eq box12117_2_gram49_run (by decide +kernel)

private def box12117_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram48_right.bind (run row12117Orientation.signs 16 0x917591a451735362512032102197a187a9769276a7b587957295926575b965b9))).map Grid.toRows)
private def box12117_2_gram50_run0 : Option (Grid 12) := box12117_2_gram50_run0Rows.map Grid.ofRows
private theorem box12117_2_gram50_run0_eq : (box12117_2_gram48_right.bind (run row12117Orientation.signs 16 0x917591a451735362512032102197a187a9769276a7b587957295926575b965b9)) = box12117_2_gram50_run0 := by decide +kernel

private theorem box12117_2_gram50_run : box12117_2_gram48_right.bind (run row12117Orientation.signs 16 0x917591a451735362512032102197a187a9769276a7b587957295926575b965b9) = box12117_2_gram50_run0 :=
  box12117_2_gram50_run0_eq

def box12117_2_gram50 : Tree 12 := .close 16 0x917591a451735362512032102197a187a9769276a7b587957295926575b965b9
private theorem box12117_2_gram50_checked : box12117_2_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram48_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram50_run (by decide +kernel)

def box12117_2_gram48 : Tree 12 := .split 0 0x0 5 11 (-86682027774671) box12117_2_gram49 box12117_2_gram50
private theorem box12117_2_gram48_checked : box12117_2_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram47_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram48_run box12117_2_gram48_left_eq box12117_2_gram48_right_eq box12117_2_gram49_checked box12117_2_gram50_checked

private def box12117_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram47_right.bind (run row12117Orientation.signs 21 0x51b881b751b7b19751979175b1a491a451a4a19451735398a187a7b5879593759175517375b97598a985))).map Grid.toRows)
private def box12117_2_gram51_run0 : Option (Grid 12) := box12117_2_gram51_run0Rows.map Grid.ofRows
private theorem box12117_2_gram51_run0_eq : (box12117_2_gram47_right.bind (run row12117Orientation.signs 21 0x51b881b751b7b19751979175b1a491a451a4a19451735398a187a7b5879593759175517375b97598a985)) = box12117_2_gram51_run0 := by decide +kernel

private theorem box12117_2_gram51_run : box12117_2_gram47_right.bind (run row12117Orientation.signs 21 0x51b881b751b7b19751979175b1a491a451a4a19451735398a187a7b5879593759175517375b97598a985) = box12117_2_gram51_run0 :=
  box12117_2_gram51_run0_eq

def box12117_2_gram51 : Tree 12 := .close 21 0x51b881b751b7b19751979175b1a491a451a4a19451735398a187a7b5879593759175517375b97598a985
private theorem box12117_2_gram51_checked : box12117_2_gram51.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram51_run (by decide +kernel)

def box12117_2_gram47 : Tree 12 := .split 1 0xa8b5 5 9 (-39396362540815) box12117_2_gram48 box12117_2_gram51
private theorem box12117_2_gram47_checked : box12117_2_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram46_left = true :=
  Tree.checkToFrom_split_eq box12117_2_gram47_run box12117_2_gram47_left_eq box12117_2_gram47_right_eq box12117_2_gram48_checked box12117_2_gram51_checked

private def box12117_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_2_gram46_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5))).map Grid.toRows)
private def box12117_2_gram52_run0 : Option (Grid 12) := box12117_2_gram52_run0Rows.map Grid.ofRows
private theorem box12117_2_gram52_run0_eq : (box12117_2_gram46_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5)) = box12117_2_gram52_run0 := by decide +kernel

private theorem box12117_2_gram52_run : box12117_2_gram46_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5) = box12117_2_gram52_run0 :=
  box12117_2_gram52_run0_eq

def box12117_2_gram52 : Tree 12 := .close 6 0x31202197729692b5928582b5
private theorem box12117_2_gram52_checked : box12117_2_gram52.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box12117_2_gram52_run (by decide +kernel)

def box12117_2_gram46 : Tree 12 := .split 1 0x7596 5 11 (-63039195157743) box12117_2_gram47 box12117_2_gram52
private theorem box12117_2_gram46_checked : box12117_2_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram46_run box12117_2_gram46_left_eq box12117_2_gram46_right_eq box12117_2_gram47_checked box12117_2_gram52_checked

def box12117_2_gram24 : Tree 12 := .split 0 0x0 5 9 (-63039195157743) box12117_2_gram25 box12117_2_gram46
private theorem box12117_2_gram24_checked : box12117_2_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram24_run box12117_2_gram24_left_eq box12117_2_gram24_right_eq box12117_2_gram25_checked box12117_2_gram46_checked

def box12117_2_gram10 : Tree 12 := .split 4 0x4310403143104031 5 11 (-110324860391599) box12117_2_gram11 box12117_2_gram24
private theorem box12117_2_gram10_checked : box12117_2_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_2_gram10_run box12117_2_gram10_left_eq box12117_2_gram10_right_eq box12117_2_gram11_checked box12117_2_gram24_checked

def box12117_2_gram0 : Tree 12 := .split 11 0x63b787b3437121303210b387b4a67496a96421303210 5 9 (-110324860391599) box12117_2_gram1 box12117_2_gram10
private theorem box12117_2_gram0_checked : box12117_2_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_2_start = true :=
  Tree.checkToFrom_split_eq box12117_2_gram0_run box12117_2_gram0_left_eq box12117_2_gram0_right_eq box12117_2_gram1_checked box12117_2_gram10_checked

def box12117_2 : CoherenceTree 12 := .box box12117_2_gram0

theorem box12117_2_checked : box12117_2.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12117_2_gram0)
    box12117_2_start_eq box12117_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
