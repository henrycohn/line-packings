module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30378_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30378_5_start : Option (Grid 12) := box30378_5_startRows.map Grid.ofRows
private theorem box30378_5_start_eq : (some (angleStart row30378Pattern row30378Cuts (205635062673177, 206004498580110))) = box30378_5_start := by decide +kernel

private def box30378_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_start.bind (run row30378Orientation.signs 8 0x32606130b7a9a9b7b796b28621536082))).map Grid.toRows)
private def box30378_5_gram0_run0 : Option (Grid 12) := box30378_5_gram0_run0Rows.map Grid.ofRows
private theorem box30378_5_gram0_run0_eq : (box30378_5_start.bind (run row30378Orientation.signs 8 0x32606130b7a9a9b7b796b28621536082)) = box30378_5_gram0_run0 := by decide +kernel

private theorem box30378_5_gram0_run : box30378_5_start.bind (run row30378Orientation.signs 8 0x32606130b7a9a9b7b796b28621536082) = box30378_5_gram0_run0 :=
  box30378_5_gram0_run0_eq

private def box30378_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram0_run0 0 0 7 8 (120707926343589) false).map Grid.toRows)
private def box30378_5_gram0_left : Option (Grid 12) := box30378_5_gram0_leftRows.map Grid.ofRows
private theorem box30378_5_gram0_left_eq : splitChild? row30378Orientation.signs box30378_5_gram0_run0 0 0 7 8 (120707926343589) false = box30378_5_gram0_left := by decide +kernel

private def box30378_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram0_run0 0 0 7 8 (120707926343589) true).map Grid.toRows)
private def box30378_5_gram0_right : Option (Grid 12) := box30378_5_gram0_rightRows.map Grid.ofRows
private theorem box30378_5_gram0_right_eq : splitChild? row30378Orientation.signs box30378_5_gram0_run0 0 0 7 8 (120707926343589) true = box30378_5_gram0_right := by decide +kernel

private def box30378_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram0_left.bind (run row30378Orientation.signs 8 0x726087a998a7a3877086758370839873))).map Grid.toRows)
private def box30378_5_gram1_run0 : Option (Grid 12) := box30378_5_gram1_run0Rows.map Grid.ofRows
private theorem box30378_5_gram1_run0_eq : (box30378_5_gram0_left.bind (run row30378Orientation.signs 8 0x726087a998a7a3877086758370839873)) = box30378_5_gram1_run0 := by decide +kernel

private theorem box30378_5_gram1_run : box30378_5_gram0_left.bind (run row30378Orientation.signs 8 0x726087a998a7a3877086758370839873) = box30378_5_gram1_run0 :=
  box30378_5_gram1_run0_eq

private def box30378_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram1_run0 0 0 7 11 (62301855487219) false).map Grid.toRows)
private def box30378_5_gram1_left : Option (Grid 12) := box30378_5_gram1_leftRows.map Grid.ofRows
private theorem box30378_5_gram1_left_eq : splitChild? row30378Orientation.signs box30378_5_gram1_run0 0 0 7 11 (62301855487219) false = box30378_5_gram1_left := by decide +kernel

private def box30378_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram1_run0 0 0 7 11 (62301855487219) true).map Grid.toRows)
private def box30378_5_gram1_right : Option (Grid 12) := box30378_5_gram1_rightRows.map Grid.ofRows
private theorem box30378_5_gram1_right_eq : splitChild? row30378Orientation.signs box30378_5_gram1_run0 0 0 7 11 (62301855487219) true = box30378_5_gram1_right := by decide +kernel

private def box30378_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram1_left.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_5_gram2_run0 : Option (Grid 12) := box30378_5_gram2_run0Rows.map Grid.ofRows
private theorem box30378_5_gram2_run0_eq : (box30378_5_gram1_left.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_5_gram2_run0 := by decide +kernel

private theorem box30378_5_gram2_run : box30378_5_gram1_left.bind (run row30378Orientation.signs 1 0x98b7) = box30378_5_gram2_run0 :=
  box30378_5_gram2_run0_eq

private def box30378_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram2_run0 0 0 7 8 (82243302631300) false).map Grid.toRows)
private def box30378_5_gram2_left : Option (Grid 12) := box30378_5_gram2_leftRows.map Grid.ofRows
private theorem box30378_5_gram2_left_eq : splitChild? row30378Orientation.signs box30378_5_gram2_run0 0 0 7 8 (82243302631300) false = box30378_5_gram2_left := by decide +kernel

private def box30378_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram2_run0 0 0 7 8 (82243302631300) true).map Grid.toRows)
private def box30378_5_gram2_right : Option (Grid 12) := box30378_5_gram2_rightRows.map Grid.ofRows
private theorem box30378_5_gram2_right_eq : splitChild? row30378Orientation.signs box30378_5_gram2_run0 0 0 7 8 (82243302631300) true = box30378_5_gram2_right := by decide +kernel

private def box30378_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram2_left.bind (run row30378Orientation.signs 2 0x82767280))).map Grid.toRows)
private def box30378_5_gram3_run0 : Option (Grid 12) := box30378_5_gram3_run0Rows.map Grid.ofRows
private theorem box30378_5_gram3_run0_eq : (box30378_5_gram2_left.bind (run row30378Orientation.signs 2 0x82767280)) = box30378_5_gram3_run0 := by decide +kernel

private theorem box30378_5_gram3_run : box30378_5_gram2_left.bind (run row30378Orientation.signs 2 0x82767280) = box30378_5_gram3_run0 :=
  box30378_5_gram3_run0_eq

def box30378_5_gram3 : Tree 12 := .close 2 0x82767280
private theorem box30378_5_gram3_checked : box30378_5_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30378_5_gram3_run (by decide +kernel)

private def box30378_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram2_right.bind (run row30378Orientation.signs 3 0xa59775b87598))).map Grid.toRows)
private def box30378_5_gram4_run0 : Option (Grid 12) := box30378_5_gram4_run0Rows.map Grid.ofRows
private theorem box30378_5_gram4_run0_eq : (box30378_5_gram2_right.bind (run row30378Orientation.signs 3 0xa59775b87598)) = box30378_5_gram4_run0 := by decide +kernel

private theorem box30378_5_gram4_run : box30378_5_gram2_right.bind (run row30378Orientation.signs 3 0xa59775b87598) = box30378_5_gram4_run0 :=
  box30378_5_gram4_run0_eq

private def box30378_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram4_run0 0 0 7 11 (40642704862452) false).map Grid.toRows)
private def box30378_5_gram4_left : Option (Grid 12) := box30378_5_gram4_leftRows.map Grid.ofRows
private theorem box30378_5_gram4_left_eq : splitChild? row30378Orientation.signs box30378_5_gram4_run0 0 0 7 11 (40642704862452) false = box30378_5_gram4_left := by decide +kernel

private def box30378_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram4_run0 0 0 7 11 (40642704862452) true).map Grid.toRows)
private def box30378_5_gram4_right : Option (Grid 12) := box30378_5_gram4_rightRows.map Grid.ofRows
private theorem box30378_5_gram4_right_eq : splitChild? row30378Orientation.signs box30378_5_gram4_run0 0 0 7 11 (40642704862452) true = box30378_5_gram4_right := by decide +kernel

private def box30378_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram4_left.bind (run row30378Orientation.signs 17 0xb587759297529280923095b792869086927672b597837562728075b8659898b796b7))).map Grid.toRows)
private def box30378_5_gram5_run0 : Option (Grid 12) := box30378_5_gram5_run0Rows.map Grid.ofRows
private theorem box30378_5_gram5_run0_eq : (box30378_5_gram4_left.bind (run row30378Orientation.signs 17 0xb587759297529280923095b792869086927672b597837562728075b8659898b796b7)) = box30378_5_gram5_run0 := by decide +kernel

private theorem box30378_5_gram5_run : box30378_5_gram4_left.bind (run row30378Orientation.signs 17 0xb587759297529280923095b792869086927672b597837562728075b8659898b796b7) = box30378_5_gram5_run0 :=
  box30378_5_gram5_run0_eq

def box30378_5_gram5 : Tree 12 := .close 17 0xb587759297529280923095b792869086927672b597837562728075b8659898b796b7
private theorem box30378_5_gram5_checked : box30378_5_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_5_gram5_run (by decide +kernel)

private def box30378_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram4_right.bind (run row30378Orientation.signs 6 0xb58775b665a9a9b7a6b796b7))).map Grid.toRows)
private def box30378_5_gram6_run0 : Option (Grid 12) := box30378_5_gram6_run0Rows.map Grid.ofRows
private theorem box30378_5_gram6_run0_eq : (box30378_5_gram4_right.bind (run row30378Orientation.signs 6 0xb58775b665a9a9b7a6b796b7)) = box30378_5_gram6_run0 := by decide +kernel

private theorem box30378_5_gram6_run : box30378_5_gram4_right.bind (run row30378Orientation.signs 6 0xb58775b665a9a9b7a6b796b7) = box30378_5_gram6_run0 :=
  box30378_5_gram6_run0_eq

def box30378_5_gram6 : Tree 12 := .close 6 0xb58775b665a9a9b7a6b796b7
private theorem box30378_5_gram6_checked : box30378_5_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram6_run (by decide +kernel)

def box30378_5_gram4 : Tree 12 := .split 3 0xa59775b87598 7 11 (40642704862452) box30378_5_gram5 box30378_5_gram6
private theorem box30378_5_gram4_checked : box30378_5_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30378_5_gram4_run box30378_5_gram4_left_eq box30378_5_gram4_right_eq box30378_5_gram5_checked box30378_5_gram6_checked

def box30378_5_gram2 : Tree 12 := .split 1 0x98b7 7 8 (82243302631300) box30378_5_gram3 box30378_5_gram4
private theorem box30378_5_gram2_checked : box30378_5_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram2_run box30378_5_gram2_left_eq box30378_5_gram2_right_eq box30378_5_gram3_checked box30378_5_gram4_checked

private def box30378_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram1_right.bind (run row30378Orientation.signs 16 0xa0b9b0a9a0b7b0a7ba9790a6a096a086b076a0737062b7a9a9b7a6b796b772b6))).map Grid.toRows)
private def box30378_5_gram7_run0 : Option (Grid 12) := box30378_5_gram7_run0Rows.map Grid.ofRows
private theorem box30378_5_gram7_run0_eq : (box30378_5_gram1_right.bind (run row30378Orientation.signs 16 0xa0b9b0a9a0b7b0a7ba9790a6a096a086b076a0737062b7a9a9b7a6b796b772b6)) = box30378_5_gram7_run0 := by decide +kernel

private theorem box30378_5_gram7_run : box30378_5_gram1_right.bind (run row30378Orientation.signs 16 0xa0b9b0a9a0b7b0a7ba9790a6a096a086b076a0737062b7a9a9b7a6b796b772b6) = box30378_5_gram7_run0 :=
  box30378_5_gram7_run0_eq

def box30378_5_gram7 : Tree 12 := .close 16 0xa0b9b0a9a0b7b0a7ba9790a6a096a086b076a0737062b7a9a9b7a6b796b772b6
private theorem box30378_5_gram7_checked : box30378_5_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram7_run (by decide +kernel)

def box30378_5_gram1 : Tree 12 := .split 8 0x726087a998a7a3877086758370839873 7 11 (62301855487219) box30378_5_gram2 box30378_5_gram7
private theorem box30378_5_gram1_checked : box30378_5_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram1_run box30378_5_gram1_left_eq box30378_5_gram1_right_eq box30378_5_gram2_checked box30378_5_gram7_checked

private theorem box30378_5_gram8_run : box30378_5_gram0_right.bind (run row30378Orientation.signs 0 0x0) = box30378_5_gram0_right :=
  run_from_zero row30378Orientation.signs 0 box30378_5_gram0_right

private def box30378_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram0_right 0 0 7 11 (62301855487219) false).map Grid.toRows)
private def box30378_5_gram8_left : Option (Grid 12) := box30378_5_gram8_leftRows.map Grid.ofRows
private theorem box30378_5_gram8_left_eq : splitChild? row30378Orientation.signs box30378_5_gram0_right 0 0 7 11 (62301855487219) false = box30378_5_gram8_left := by decide +kernel

private def box30378_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram0_right 0 0 7 11 (62301855487219) true).map Grid.toRows)
private def box30378_5_gram8_right : Option (Grid 12) := box30378_5_gram8_rightRows.map Grid.ofRows
private theorem box30378_5_gram8_right_eq : splitChild? row30378Orientation.signs box30378_5_gram0_right 0 0 7 11 (62301855487219) true = box30378_5_gram8_right := by decide +kernel

private theorem box30378_5_gram9_run : box30378_5_gram8_left.bind (run row30378Orientation.signs 0 0x0) = box30378_5_gram8_left :=
  run_from_zero row30378Orientation.signs 0 box30378_5_gram8_left

private def box30378_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram8_left 0 0 7 8 (163356212461849) false).map Grid.toRows)
private def box30378_5_gram9_left : Option (Grid 12) := box30378_5_gram9_leftRows.map Grid.ofRows
private theorem box30378_5_gram9_left_eq : splitChild? row30378Orientation.signs box30378_5_gram8_left 0 0 7 8 (163356212461849) false = box30378_5_gram9_left := by decide +kernel

private def box30378_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram8_left 0 0 7 8 (163356212461849) true).map Grid.toRows)
private def box30378_5_gram9_right : Option (Grid 12) := box30378_5_gram9_rightRows.map Grid.ofRows
private theorem box30378_5_gram9_right_eq : splitChild? row30378Orientation.signs box30378_5_gram8_left 0 0 7 8 (163356212461849) true = box30378_5_gram9_right := by decide +kernel

private def box30378_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram9_left.bind (run row30378Orientation.signs 2 0x75b9a387))).map Grid.toRows)
private def box30378_5_gram10_run0 : Option (Grid 12) := box30378_5_gram10_run0Rows.map Grid.ofRows
private theorem box30378_5_gram10_run0_eq : (box30378_5_gram9_left.bind (run row30378Orientation.signs 2 0x75b9a387)) = box30378_5_gram10_run0 := by decide +kernel

private theorem box30378_5_gram10_run : box30378_5_gram9_left.bind (run row30378Orientation.signs 2 0x75b9a387) = box30378_5_gram10_run0 :=
  box30378_5_gram10_run0_eq

private def box30378_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram10_run0 0 0 7 11 (40642704862452) false).map Grid.toRows)
private def box30378_5_gram10_left : Option (Grid 12) := box30378_5_gram10_leftRows.map Grid.ofRows
private theorem box30378_5_gram10_left_eq : splitChild? row30378Orientation.signs box30378_5_gram10_run0 0 0 7 11 (40642704862452) false = box30378_5_gram10_left := by decide +kernel

private def box30378_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram10_run0 0 0 7 11 (40642704862452) true).map Grid.toRows)
private def box30378_5_gram10_right : Option (Grid 12) := box30378_5_gram10_rightRows.map Grid.ofRows
private theorem box30378_5_gram10_right_eq : splitChild? row30378Orientation.signs box30378_5_gram10_run0 0 0 7 11 (40642704862452) true = box30378_5_gram10_right := by decide +kernel

private def box30378_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram10_left.bind (run row30378Orientation.signs 2 0xa9b796b7))).map Grid.toRows)
private def box30378_5_gram11_run0 : Option (Grid 12) := box30378_5_gram11_run0Rows.map Grid.ofRows
private theorem box30378_5_gram11_run0_eq : (box30378_5_gram10_left.bind (run row30378Orientation.signs 2 0xa9b796b7)) = box30378_5_gram11_run0 := by decide +kernel

private theorem box30378_5_gram11_run : box30378_5_gram10_left.bind (run row30378Orientation.signs 2 0xa9b796b7) = box30378_5_gram11_run0 :=
  box30378_5_gram11_run0_eq

private def box30378_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram11_run0 0 0 7 8 (142032069402719) false).map Grid.toRows)
private def box30378_5_gram11_left : Option (Grid 12) := box30378_5_gram11_leftRows.map Grid.ofRows
private theorem box30378_5_gram11_left_eq : splitChild? row30378Orientation.signs box30378_5_gram11_run0 0 0 7 8 (142032069402719) false = box30378_5_gram11_left := by decide +kernel

private def box30378_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram11_run0 0 0 7 8 (142032069402719) true).map Grid.toRows)
private def box30378_5_gram11_right : Option (Grid 12) := box30378_5_gram11_rightRows.map Grid.ofRows
private theorem box30378_5_gram11_right_eq : splitChild? row30378Orientation.signs box30378_5_gram11_run0 0 0 7 8 (142032069402719) true = box30378_5_gram11_right := by decide +kernel

private def box30378_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram11_left.bind (run row30378Orientation.signs 12 0x509353b895b7b38792b69086715375b8759898b7b3a7a387))).map Grid.toRows)
private def box30378_5_gram12_run0 : Option (Grid 12) := box30378_5_gram12_run0Rows.map Grid.ofRows
private theorem box30378_5_gram12_run0_eq : (box30378_5_gram11_left.bind (run row30378Orientation.signs 12 0x509353b895b7b38792b69086715375b8759898b7b3a7a387)) = box30378_5_gram12_run0 := by decide +kernel

private theorem box30378_5_gram12_run : box30378_5_gram11_left.bind (run row30378Orientation.signs 12 0x509353b895b7b38792b69086715375b8759898b7b3a7a387) = box30378_5_gram12_run0 :=
  box30378_5_gram12_run0_eq

private def box30378_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram12_run0 0 0 7 11 (29813129550069) false).map Grid.toRows)
private def box30378_5_gram12_left : Option (Grid 12) := box30378_5_gram12_leftRows.map Grid.ofRows
private theorem box30378_5_gram12_left_eq : splitChild? row30378Orientation.signs box30378_5_gram12_run0 0 0 7 11 (29813129550069) false = box30378_5_gram12_left := by decide +kernel

private def box30378_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram12_run0 0 0 7 11 (29813129550069) true).map Grid.toRows)
private def box30378_5_gram12_right : Option (Grid 12) := box30378_5_gram12_rightRows.map Grid.ofRows
private theorem box30378_5_gram12_right_eq : splitChild? row30378Orientation.signs box30378_5_gram12_run0 0 0 7 11 (29813129550069) true = box30378_5_gram12_right := by decide +kernel

private def box30378_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram12_left.bind (run row30378Orientation.signs 32 0x521021baa2b7a1b7b297ba87b27687b572959275b175a1945093759292809860215050b898b796b795b792b791b79086b276b0767295b17580935093978397537592605271b0928098609230712070b850b898b796b795b792869086b07672b5b093809350939783706398536052968071ba75b853b8709898b796b795b765b763b7ba87b387))).map Grid.toRows)
private def box30378_5_gram13_run0 : Option (Grid 12) := box30378_5_gram13_run0Rows.map Grid.ofRows
private theorem box30378_5_gram13_run0_eq : (box30378_5_gram12_left.bind (run row30378Orientation.signs 32 0x521021baa2b7a1b7b297ba87b27687b572959275b175a1945093759292809860215050b898b796b795b792b791b79086b276b0767295b17580935093978397537592605271b0928098609230712070b850b898b796b795b792869086b07672b5b093809350939783706398536052968071ba75b853b8709898b796b795b765b763b7ba87b387)) = box30378_5_gram13_run0 := by decide +kernel

private def box30378_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram13_run0.bind (run row30378Orientation.signs 32 0x521021baa2b7a1b7b297ba87b27687b572959275b175a1945093759292809860215050b898b796b795b792b791b79086b276b0767295b17580935093978397537592605271b0))).map Grid.toRows)
private def box30378_5_gram13_run32 : Option (Grid 12) := box30378_5_gram13_run32Rows.map Grid.ofRows
private theorem box30378_5_gram13_run32_eq : (box30378_5_gram13_run0.bind (run row30378Orientation.signs 32 0x521021baa2b7a1b7b297ba87b27687b572959275b175a1945093759292809860215050b898b796b795b792b791b79086b276b0767295b17580935093978397537592605271b0)) = box30378_5_gram13_run32 := by decide +kernel

private def box30378_5_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram13_run32.bind (run row30378Orientation.signs 3 0x521021baa2b7))).map Grid.toRows)
private def box30378_5_gram13_run64 : Option (Grid 12) := box30378_5_gram13_run64Rows.map Grid.ofRows
private theorem box30378_5_gram13_run64_eq : (box30378_5_gram13_run32.bind (run row30378Orientation.signs 3 0x521021baa2b7)) = box30378_5_gram13_run64 := by decide +kernel

private theorem box30378_5_gram13_run : box30378_5_gram12_left.bind (run row30378Orientation.signs 67 0x521021baa2b7a1b7b297ba87b27687b572959275b175a1945093759292809860215050b898b796b795b792b791b79086b276b0767295b17580935093978397537592605271b0928098609230712070b850b898b796b795b792869086b07672b5b093809350939783706398536052968071ba75b853b8709898b796b795b765b763b7ba87b387) = box30378_5_gram13_run64 :=
  run_from_eq row30378Orientation.signs 32 35 0x521021baa2b7a1b7b297ba87b27687b572959275b175a1945093759292809860215050b898b796b795b792b791b79086b276b0767295b17580935093978397537592605271b0928098609230712070b850b898b796b795b792869086b07672b5b093809350939783706398536052968071ba75b853b8709898b796b795b765b763b7ba87b387 box30378_5_gram13_run0_eq (run_from_eq row30378Orientation.signs 32 3 0x521021baa2b7a1b7b297ba87b27687b572959275b175a1945093759292809860215050b898b796b795b792b791b79086b276b0767295b17580935093978397537592605271b0 box30378_5_gram13_run32_eq (box30378_5_gram13_run64_eq))

def box30378_5_gram13 : Tree 12 := .close 67 0x521021baa2b7a1b7b297ba87b27687b572959275b175a1945093759292809860215050b898b796b795b792b791b79086b276b0767295b17580935093978397537592605271b0928098609230712070b850b898b796b795b792869086b07672b5b093809350939783706398536052968071ba75b853b8709898b796b795b765b763b7ba87b387
private theorem box30378_5_gram13_checked : box30378_5_gram13.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box30378_5_gram13_run (by decide +kernel)

private def box30378_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram12_right.bind (run row30378Orientation.signs 19 0x6520609898b796b7659775b680935093978360529680986065b975b853b896b795b7b3a775b6))).map Grid.toRows)
private def box30378_5_gram14_run0 : Option (Grid 12) := box30378_5_gram14_run0Rows.map Grid.ofRows
private theorem box30378_5_gram14_run0_eq : (box30378_5_gram12_right.bind (run row30378Orientation.signs 19 0x6520609898b796b7659775b680935093978360529680986065b975b853b896b795b7b3a775b6)) = box30378_5_gram14_run0 := by decide +kernel

private theorem box30378_5_gram14_run : box30378_5_gram12_right.bind (run row30378Orientation.signs 19 0x6520609898b796b7659775b680935093978360529680986065b975b853b896b795b7b3a775b6) = box30378_5_gram14_run0 :=
  box30378_5_gram14_run0_eq

def box30378_5_gram14 : Tree 12 := .close 19 0x6520609898b796b7659775b680935093978360529680986065b975b853b896b795b7b3a775b6
private theorem box30378_5_gram14_checked : box30378_5_gram14.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram14_run (by decide +kernel)

def box30378_5_gram12 : Tree 12 := .split 12 0x509353b895b7b38792b69086715375b8759898b7b3a7a387 7 11 (29813129550069) box30378_5_gram13 box30378_5_gram14
private theorem box30378_5_gram12_checked : box30378_5_gram12.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram12_run box30378_5_gram12_left_eq box30378_5_gram12_right_eq box30378_5_gram13_checked box30378_5_gram14_checked

private def box30378_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram11_right.bind (run row30378Orientation.signs 10 0xa07375a89086708398a7a597978375b898b7a387))).map Grid.toRows)
private def box30378_5_gram15_run0 : Option (Grid 12) := box30378_5_gram15_run0Rows.map Grid.ofRows
private theorem box30378_5_gram15_run0_eq : (box30378_5_gram11_right.bind (run row30378Orientation.signs 10 0xa07375a89086708398a7a597978375b898b7a387)) = box30378_5_gram15_run0 := by decide +kernel

private theorem box30378_5_gram15_run : box30378_5_gram11_right.bind (run row30378Orientation.signs 10 0xa07375a89086708398a7a597978375b898b7a387) = box30378_5_gram15_run0 :=
  box30378_5_gram15_run0_eq

private def box30378_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram15_run0 0 0 7 11 (29813129550069) false).map Grid.toRows)
private def box30378_5_gram15_left : Option (Grid 12) := box30378_5_gram15_leftRows.map Grid.ofRows
private theorem box30378_5_gram15_left_eq : splitChild? row30378Orientation.signs box30378_5_gram15_run0 0 0 7 11 (29813129550069) false = box30378_5_gram15_left := by decide +kernel

private def box30378_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram15_run0 0 0 7 11 (29813129550069) true).map Grid.toRows)
private def box30378_5_gram15_right : Option (Grid 12) := box30378_5_gram15_rightRows.map Grid.ofRows
private theorem box30378_5_gram15_right_eq : splitChild? row30378Orientation.signs box30378_5_gram15_run0 0 0 7 11 (29813129550069) true = box30378_5_gram15_right := by decide +kernel

private def box30378_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram15_left.bind (run row30378Orientation.signs 32 0x7186a2953295a094405181b09280923061309086b076b09350937083a0637063615360823190328053b863b791b76597b38792869086b3958093923098b796b795b763a771869086809397837153613075b875a8a9b798b7a6b796b7a5b763b7b3a7))).map Grid.toRows)
private def box30378_5_gram16_run0 : Option (Grid 12) := box30378_5_gram16_run0Rows.map Grid.ofRows
private theorem box30378_5_gram16_run0_eq : (box30378_5_gram15_left.bind (run row30378Orientation.signs 32 0x7186a2953295a094405181b09280923061309086b076b09350937083a0637063615360823190328053b863b791b76597b38792869086b3958093923098b796b795b763a771869086809397837153613075b875a8a9b798b7a6b796b7a5b763b7b3a7)) = box30378_5_gram16_run0 := by decide +kernel

private def box30378_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram16_run0.bind (run row30378Orientation.signs 17 0x7186a2953295a094405181b09280923061309086b076b09350937083a06370636153))).map Grid.toRows)
private def box30378_5_gram16_run32 : Option (Grid 12) := box30378_5_gram16_run32Rows.map Grid.ofRows
private theorem box30378_5_gram16_run32_eq : (box30378_5_gram16_run0.bind (run row30378Orientation.signs 17 0x7186a2953295a094405181b09280923061309086b076b09350937083a06370636153)) = box30378_5_gram16_run32 := by decide +kernel

private theorem box30378_5_gram16_run : box30378_5_gram15_left.bind (run row30378Orientation.signs 49 0x7186a2953295a094405181b09280923061309086b076b09350937083a0637063615360823190328053b863b791b76597b38792869086b3958093923098b796b795b763a771869086809397837153613075b875a8a9b798b7a6b796b7a5b763b7b3a7) = box30378_5_gram16_run32 :=
  run_from_eq row30378Orientation.signs 32 17 0x7186a2953295a094405181b09280923061309086b076b09350937083a0637063615360823190328053b863b791b76597b38792869086b3958093923098b796b795b763a771869086809397837153613075b875a8a9b798b7a6b796b7a5b763b7b3a7 box30378_5_gram16_run0_eq (box30378_5_gram16_run32_eq)

private def box30378_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram16_run32 0 0 7 8 (152694140932284) false).map Grid.toRows)
private def box30378_5_gram16_left : Option (Grid 12) := box30378_5_gram16_leftRows.map Grid.ofRows
private theorem box30378_5_gram16_left_eq : splitChild? row30378Orientation.signs box30378_5_gram16_run32 0 0 7 8 (152694140932284) false = box30378_5_gram16_left := by decide +kernel

private def box30378_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram16_run32 0 0 7 8 (152694140932284) true).map Grid.toRows)
private def box30378_5_gram16_right : Option (Grid 12) := box30378_5_gram16_rightRows.map Grid.ofRows
private theorem box30378_5_gram16_right_eq : splitChild? row30378Orientation.signs box30378_5_gram16_run32 0 0 7 8 (152694140932284) true = box30378_5_gram16_right := by decide +kernel

private def box30378_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram16_left.bind (run row30378Orientation.signs 30 0xb1a7719591a4a194915371537592a1b071b09280316071306130312021ba75b853b8a9b798b795b763b7a1b7a297ba87b387b276b076729597837083))).map Grid.toRows)
private def box30378_5_gram17_run0 : Option (Grid 12) := box30378_5_gram17_run0Rows.map Grid.ofRows
private theorem box30378_5_gram17_run0_eq : (box30378_5_gram16_left.bind (run row30378Orientation.signs 30 0xb1a7719591a4a194915371537592a1b071b09280316071306130312021ba75b853b8a9b798b795b763b7a1b7a297ba87b387b276b076729597837083)) = box30378_5_gram17_run0 := by decide +kernel

private theorem box30378_5_gram17_run : box30378_5_gram16_left.bind (run row30378Orientation.signs 30 0xb1a7719591a4a194915371537592a1b071b09280316071306130312021ba75b853b8a9b798b795b763b7a1b7a297ba87b387b276b076729597837083) = box30378_5_gram17_run0 :=
  box30378_5_gram17_run0_eq

def box30378_5_gram17 : Tree 12 := .close 30 0xb1a7719591a4a194915371537592a1b071b09280316071306130312021ba75b853b8a9b798b795b763b7a1b7a297ba87b387b276b076729597837083
private theorem box30378_5_gram17_checked : box30378_5_gram17.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box30378_5_gram17_run (by decide +kernel)

private def box30378_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram16_right.bind (run row30378Orientation.signs 30 0x31a7a19771953195917591a4a1b071b03160312071ba21baa9b795b7a297b2767295b0939783a063a0b1a1b075b898b763b7a1b7b3a7b387a3877186))).map Grid.toRows)
private def box30378_5_gram18_run0 : Option (Grid 12) := box30378_5_gram18_run0Rows.map Grid.ofRows
private theorem box30378_5_gram18_run0_eq : (box30378_5_gram16_right.bind (run row30378Orientation.signs 30 0x31a7a19771953195917591a4a1b071b03160312071ba21baa9b795b7a297b2767295b0939783a063a0b1a1b075b898b763b7a1b7b3a7b387a3877186)) = box30378_5_gram18_run0 := by decide +kernel

private theorem box30378_5_gram18_run : box30378_5_gram16_right.bind (run row30378Orientation.signs 30 0x31a7a19771953195917591a4a1b071b03160312071ba21baa9b795b7a297b2767295b0939783a063a0b1a1b075b898b763b7a1b7b3a7b387a3877186) = box30378_5_gram18_run0 :=
  box30378_5_gram18_run0_eq

def box30378_5_gram18 : Tree 12 := .close 30 0x31a7a19771953195917591a4a1b071b03160312071ba21baa9b795b7a297b2767295b0939783a063a0b1a1b075b898b763b7a1b7b3a7b387a3877186
private theorem box30378_5_gram18_checked : box30378_5_gram18.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram18_run (by decide +kernel)

def box30378_5_gram16 : Tree 12 := .split 49 0x7186a2953295a094405181b09280923061309086b076b09350937083a0637063615360823190328053b863b791b76597b38792869086b3958093923098b796b795b763a771869086809397837153613075b875a8a9b798b7a6b796b7a5b763b7b3a7 7 8 (152694140932284) box30378_5_gram17 box30378_5_gram18
private theorem box30378_5_gram16_checked : box30378_5_gram16.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram16_run box30378_5_gram16_left_eq box30378_5_gram16_right_eq box30378_5_gram17_checked box30378_5_gram18_checked

private def box30378_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram15_right.bind (run row30378Orientation.signs 32 0xba10a1b7b097a196a096a09471b061b06130712070ba96b763b7b09770a6a0969086b07670832153608272803180726070a6a096a086b093809397839860a9b7a6b796b7b3a7))).map Grid.toRows)
private def box30378_5_gram19_run0 : Option (Grid 12) := box30378_5_gram19_run0Rows.map Grid.ofRows
private theorem box30378_5_gram19_run0_eq : (box30378_5_gram15_right.bind (run row30378Orientation.signs 32 0xba10a1b7b097a196a096a09471b061b06130712070ba96b763b7b09770a6a0969086b07670832153608272803180726070a6a096a086b093809397839860a9b7a6b796b7b3a7)) = box30378_5_gram19_run0 := by decide +kernel

private def box30378_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram19_run0.bind (run row30378Orientation.signs 3 0xba10a1b7b097))).map Grid.toRows)
private def box30378_5_gram19_run32 : Option (Grid 12) := box30378_5_gram19_run32Rows.map Grid.ofRows
private theorem box30378_5_gram19_run32_eq : (box30378_5_gram19_run0.bind (run row30378Orientation.signs 3 0xba10a1b7b097)) = box30378_5_gram19_run32 := by decide +kernel

private theorem box30378_5_gram19_run : box30378_5_gram15_right.bind (run row30378Orientation.signs 35 0xba10a1b7b097a196a096a09471b061b06130712070ba96b763b7b09770a6a0969086b07670832153608272803180726070a6a096a086b093809397839860a9b7a6b796b7b3a7) = box30378_5_gram19_run32 :=
  run_from_eq row30378Orientation.signs 32 3 0xba10a1b7b097a196a096a09471b061b06130712070ba96b763b7b09770a6a0969086b07670832153608272803180726070a6a096a086b093809397839860a9b7a6b796b7b3a7 box30378_5_gram19_run0_eq (box30378_5_gram19_run32_eq)

def box30378_5_gram19 : Tree 12 := .close 35 0xba10a1b7b097a196a096a09471b061b06130712070ba96b763b7b09770a6a0969086b07670832153608272803180726070a6a096a086b093809397839860a9b7a6b796b7b3a7
private theorem box30378_5_gram19_checked : box30378_5_gram19.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram19_run (by decide +kernel)

def box30378_5_gram15 : Tree 12 := .split 10 0xa07375a89086708398a7a597978375b898b7a387 7 11 (29813129550069) box30378_5_gram16 box30378_5_gram19
private theorem box30378_5_gram15_checked : box30378_5_gram15.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box30378_5_gram15_run box30378_5_gram15_left_eq box30378_5_gram15_right_eq box30378_5_gram16_checked box30378_5_gram19_checked

def box30378_5_gram11 : Tree 12 := .split 2 0xa9b796b7 7 8 (142032069402719) box30378_5_gram12 box30378_5_gram15
private theorem box30378_5_gram11_checked : box30378_5_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram11_run box30378_5_gram11_left_eq box30378_5_gram11_right_eq box30378_5_gram12_checked box30378_5_gram15_checked

private def box30378_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram10_right.bind (run row30378Orientation.signs 32 0xa041a1b040b7b09770a6a196a096a086b076a094b0937083a073706361536082613074a996b78093978370833190638098a7a6976597b39775b6908680939783986096b798a79086978391ba75b9b4a9a9b798b7a6b796b7))).map Grid.toRows)
private def box30378_5_gram20_run0 : Option (Grid 12) := box30378_5_gram20_run0Rows.map Grid.ofRows
private theorem box30378_5_gram20_run0_eq : (box30378_5_gram10_right.bind (run row30378Orientation.signs 32 0xa041a1b040b7b09770a6a196a096a086b076a094b0937083a073706361536082613074a996b78093978370833190638098a7a6976597b39775b6908680939783986096b798a79086978391ba75b9b4a9a9b798b7a6b796b7)) = box30378_5_gram20_run0 := by decide +kernel

private def box30378_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram20_run0.bind (run row30378Orientation.signs 12 0xa041a1b040b7b09770a6a196a096a086b076a094b0937083))).map Grid.toRows)
private def box30378_5_gram20_run32 : Option (Grid 12) := box30378_5_gram20_run32Rows.map Grid.ofRows
private theorem box30378_5_gram20_run32_eq : (box30378_5_gram20_run0.bind (run row30378Orientation.signs 12 0xa041a1b040b7b09770a6a196a096a086b076a094b0937083)) = box30378_5_gram20_run32 := by decide +kernel

private theorem box30378_5_gram20_run : box30378_5_gram10_right.bind (run row30378Orientation.signs 44 0xa041a1b040b7b09770a6a196a096a086b076a094b0937083a073706361536082613074a996b78093978370833190638098a7a6976597b39775b6908680939783986096b798a79086978391ba75b9b4a9a9b798b7a6b796b7) = box30378_5_gram20_run32 :=
  run_from_eq row30378Orientation.signs 32 12 0xa041a1b040b7b09770a6a196a096a086b076a094b0937083a073706361536082613074a996b78093978370833190638098a7a6976597b39775b6908680939783986096b798a79086978391ba75b9b4a9a9b798b7a6b796b7 box30378_5_gram20_run0_eq (box30378_5_gram20_run32_eq)

def box30378_5_gram20 : Tree 12 := .close 44 0xa041a1b040b7b09770a6a196a096a086b076a094b0937083a073706361536082613074a996b78093978370833190638098a7a6976597b39775b6908680939783986096b798a79086978391ba75b9b4a9a9b798b7a6b796b7
private theorem box30378_5_gram20_checked : box30378_5_gram20.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram20_run (by decide +kernel)

def box30378_5_gram10 : Tree 12 := .split 2 0x75b9a387 7 11 (40642704862452) box30378_5_gram11 box30378_5_gram20
private theorem box30378_5_gram10_checked : box30378_5_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram10_run box30378_5_gram10_left_eq box30378_5_gram10_right_eq box30378_5_gram11_checked box30378_5_gram20_checked

private def box30378_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram9_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_5_gram21_run0 : Option (Grid 12) := box30378_5_gram21_run0Rows.map Grid.ofRows
private theorem box30378_5_gram21_run0_eq : (box30378_5_gram9_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_5_gram21_run0 := by decide +kernel

private theorem box30378_5_gram21_run : box30378_5_gram9_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_5_gram21_run0 :=
  box30378_5_gram21_run0_eq

private def box30378_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram21_run0 0 0 7 11 (40642704862452) false).map Grid.toRows)
private def box30378_5_gram21_left : Option (Grid 12) := box30378_5_gram21_leftRows.map Grid.ofRows
private theorem box30378_5_gram21_left_eq : splitChild? row30378Orientation.signs box30378_5_gram21_run0 0 0 7 11 (40642704862452) false = box30378_5_gram21_left := by decide +kernel

private def box30378_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram21_run0 0 0 7 11 (40642704862452) true).map Grid.toRows)
private def box30378_5_gram21_right : Option (Grid 12) := box30378_5_gram21_rightRows.map Grid.ofRows
private theorem box30378_5_gram21_right_eq : splitChild? row30378Orientation.signs box30378_5_gram21_run0 0 0 7 11 (40642704862452) true = box30378_5_gram21_right := by decide +kernel

private def box30378_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram21_left.bind (run row30378Orientation.signs 2 0x75b8a9b7))).map Grid.toRows)
private def box30378_5_gram22_run0 : Option (Grid 12) := box30378_5_gram22_run0Rows.map Grid.ofRows
private theorem box30378_5_gram22_run0_eq : (box30378_5_gram21_left.bind (run row30378Orientation.signs 2 0x75b8a9b7)) = box30378_5_gram22_run0 := by decide +kernel

private theorem box30378_5_gram22_run : box30378_5_gram21_left.bind (run row30378Orientation.signs 2 0x75b8a9b7) = box30378_5_gram22_run0 :=
  box30378_5_gram22_run0_eq

private def box30378_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram22_run0 0 0 7 8 (184680355520979) false).map Grid.toRows)
private def box30378_5_gram22_left : Option (Grid 12) := box30378_5_gram22_leftRows.map Grid.ofRows
private theorem box30378_5_gram22_left_eq : splitChild? row30378Orientation.signs box30378_5_gram22_run0 0 0 7 8 (184680355520979) false = box30378_5_gram22_left := by decide +kernel

private def box30378_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram22_run0 0 0 7 8 (184680355520979) true).map Grid.toRows)
private def box30378_5_gram22_right : Option (Grid 12) := box30378_5_gram22_rightRows.map Grid.ofRows
private theorem box30378_5_gram22_right_eq : splitChild? row30378Orientation.signs box30378_5_gram22_run0 0 0 7 8 (184680355520979) true = box30378_5_gram22_right := by decide +kernel

private def box30378_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram22_left.bind (run row30378Orientation.signs 17 0xa083809398a79086975375a896b7a5b7a59775b853b875a8b3a8b3a7a597a3879783))).map Grid.toRows)
private def box30378_5_gram23_run0 : Option (Grid 12) := box30378_5_gram23_run0Rows.map Grid.ofRows
private theorem box30378_5_gram23_run0_eq : (box30378_5_gram22_left.bind (run row30378Orientation.signs 17 0xa083809398a79086975375a896b7a5b7a59775b853b875a8b3a8b3a7a597a3879783)) = box30378_5_gram23_run0 := by decide +kernel

private theorem box30378_5_gram23_run : box30378_5_gram22_left.bind (run row30378Orientation.signs 17 0xa083809398a79086975375a896b7a5b7a59775b853b875a8b3a8b3a7a597a3879783) = box30378_5_gram23_run0 :=
  box30378_5_gram23_run0_eq

private def box30378_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram23_run0 0 0 7 11 (29813129550069) false).map Grid.toRows)
private def box30378_5_gram23_left : Option (Grid 12) := box30378_5_gram23_leftRows.map Grid.ofRows
private theorem box30378_5_gram23_left_eq : splitChild? row30378Orientation.signs box30378_5_gram23_run0 0 0 7 11 (29813129550069) false = box30378_5_gram23_left := by decide +kernel

private def box30378_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram23_run0 0 0 7 11 (29813129550069) true).map Grid.toRows)
private def box30378_5_gram23_right : Option (Grid 12) := box30378_5_gram23_rightRows.map Grid.ofRows
private theorem box30378_5_gram23_right_eq : splitChild? row30378Orientation.signs box30378_5_gram23_run0 0 0 7 11 (29813129550069) true = box30378_5_gram23_right := by decide +kernel

private def box30378_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram23_left.bind (run row30378Orientation.signs 8 0x95b78093975395b798a7975375b8a6b7))).map Grid.toRows)
private def box30378_5_gram24_run0 : Option (Grid 12) := box30378_5_gram24_run0Rows.map Grid.ofRows
private theorem box30378_5_gram24_run0_eq : (box30378_5_gram23_left.bind (run row30378Orientation.signs 8 0x95b78093975395b798a7975375b8a6b7)) = box30378_5_gram24_run0 := by decide +kernel

private theorem box30378_5_gram24_run : box30378_5_gram23_left.bind (run row30378Orientation.signs 8 0x95b78093975395b798a7975375b8a6b7) = box30378_5_gram24_run0 :=
  box30378_5_gram24_run0_eq

private def box30378_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram24_run0 0 0 7 8 (174018283991414) false).map Grid.toRows)
private def box30378_5_gram24_left : Option (Grid 12) := box30378_5_gram24_leftRows.map Grid.ofRows
private theorem box30378_5_gram24_left_eq : splitChild? row30378Orientation.signs box30378_5_gram24_run0 0 0 7 8 (174018283991414) false = box30378_5_gram24_left := by decide +kernel

private def box30378_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_5_gram24_run0 0 0 7 8 (174018283991414) true).map Grid.toRows)
private def box30378_5_gram24_right : Option (Grid 12) := box30378_5_gram24_rightRows.map Grid.ofRows
private theorem box30378_5_gram24_right_eq : splitChild? row30378Orientation.signs box30378_5_gram24_run0 0 0 7 8 (174018283991414) true = box30378_5_gram24_right := by decide +kernel

private def box30378_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram24_left.bind (run row30378Orientation.signs 32 0x751071ba70b850b8b087b076b175a194807371536082705171b0316071ba50b8a1b791b761b7b09790867086b0768073705171baa1b771b07186613031207086b07650937083975371532153608232608093608295b763b798a79086b0938093975375b853b875a8b3a896b786b795b798a763a7b387a3879783))).map Grid.toRows)
private def box30378_5_gram25_run0 : Option (Grid 12) := box30378_5_gram25_run0Rows.map Grid.ofRows
private theorem box30378_5_gram25_run0_eq : (box30378_5_gram24_left.bind (run row30378Orientation.signs 32 0x751071ba70b850b8b087b076b175a194807371536082705171b0316071ba50b8a1b791b761b7b09790867086b0768073705171baa1b771b07186613031207086b07650937083975371532153608232608093608295b763b798a79086b0938093975375b853b875a8b3a896b786b795b798a763a7b387a3879783)) = box30378_5_gram25_run0 := by decide +kernel

private def box30378_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram25_run0.bind (run row30378Orientation.signs 29 0x751071ba70b850b8b087b076b175a194807371536082705171b0316071ba50b8a1b791b761b7b09790867086b0768073705171baa1b771b07186))).map Grid.toRows)
private def box30378_5_gram25_run32 : Option (Grid 12) := box30378_5_gram25_run32Rows.map Grid.ofRows
private theorem box30378_5_gram25_run32_eq : (box30378_5_gram25_run0.bind (run row30378Orientation.signs 29 0x751071ba70b850b8b087b076b175a194807371536082705171b0316071ba50b8a1b791b761b7b09790867086b0768073705171baa1b771b07186)) = box30378_5_gram25_run32 := by decide +kernel

private theorem box30378_5_gram25_run : box30378_5_gram24_left.bind (run row30378Orientation.signs 61 0x751071ba70b850b8b087b076b175a194807371536082705171b0316071ba50b8a1b791b761b7b09790867086b0768073705171baa1b771b07186613031207086b07650937083975371532153608232608093608295b763b798a79086b0938093975375b853b875a8b3a896b786b795b798a763a7b387a3879783) = box30378_5_gram25_run32 :=
  run_from_eq row30378Orientation.signs 32 29 0x751071ba70b850b8b087b076b175a194807371536082705171b0316071ba50b8a1b791b761b7b09790867086b0768073705171baa1b771b07186613031207086b07650937083975371532153608232608093608295b763b798a79086b0938093975375b853b875a8b3a896b786b795b798a763a7b387a3879783 box30378_5_gram25_run0_eq (box30378_5_gram25_run32_eq)

def box30378_5_gram25 : Tree 12 := .close 61 0x751071ba70b850b8b087b076b175a194807371536082705171b0316071ba50b8a1b791b761b7b09790867086b0768073705171baa1b771b07186613031207086b07650937083975371532153608232608093608295b763b798a79086b0938093975375b853b875a8b3a896b786b795b798a763a7b387a3879783
private theorem box30378_5_gram25_checked : box30378_5_gram25.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box30378_5_gram25_run (by decide +kernel)

private def box30378_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram24_right.bind (run row30378Orientation.signs 32 0x7051504171b071ba54b7a1b740b771867086b076b0938093709350939873975371536082613074ba31bab4a974a975b853b875a8b3a8a9b786b7a5b7ba87b387a3876387))).map Grid.toRows)
private def box30378_5_gram26_run0 : Option (Grid 12) := box30378_5_gram26_run0Rows.map Grid.ofRows
private theorem box30378_5_gram26_run0_eq : (box30378_5_gram24_right.bind (run row30378Orientation.signs 32 0x7051504171b071ba54b7a1b740b771867086b076b0938093709350939873975371536082613074ba31bab4a974a975b853b875a8b3a8a9b786b7a5b7ba87b387a3876387)) = box30378_5_gram26_run0 := by decide +kernel

private def box30378_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram26_run0.bind (run row30378Orientation.signs 2 0x70515041))).map Grid.toRows)
private def box30378_5_gram26_run32 : Option (Grid 12) := box30378_5_gram26_run32Rows.map Grid.ofRows
private theorem box30378_5_gram26_run32_eq : (box30378_5_gram26_run0.bind (run row30378Orientation.signs 2 0x70515041)) = box30378_5_gram26_run32 := by decide +kernel

private theorem box30378_5_gram26_run : box30378_5_gram24_right.bind (run row30378Orientation.signs 34 0x7051504171b071ba54b7a1b740b771867086b076b0938093709350939873975371536082613074ba31bab4a974a975b853b875a8b3a8a9b786b7a5b7ba87b387a3876387) = box30378_5_gram26_run32 :=
  run_from_eq row30378Orientation.signs 32 2 0x7051504171b071ba54b7a1b740b771867086b076b0938093709350939873975371536082613074ba31bab4a974a975b853b875a8b3a8a9b786b7a5b7ba87b387a3876387 box30378_5_gram26_run0_eq (box30378_5_gram26_run32_eq)

def box30378_5_gram26 : Tree 12 := .close 34 0x7051504171b071ba54b7a1b740b771867086b076b0938093709350939873975371536082613074ba31bab4a974a975b853b875a8b3a8a9b786b7a5b7ba87b387a3876387
private theorem box30378_5_gram26_checked : box30378_5_gram26.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram26_run (by decide +kernel)

def box30378_5_gram24 : Tree 12 := .split 8 0x95b78093975395b798a7975375b8a6b7 7 8 (174018283991414) box30378_5_gram25 box30378_5_gram26
private theorem box30378_5_gram24_checked : box30378_5_gram24.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram24_run box30378_5_gram24_left_eq box30378_5_gram24_right_eq box30378_5_gram25_checked box30378_5_gram26_checked

private def box30378_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram23_right.bind (run row30378Orientation.signs 32 0xa960a91060a991a690a691a4a0b1a1b06130a196a096b076a09461536052405161303120659750932153326096b795b763a770a6a096a0869086b0939753608275b853b8a9b798b7a6b796b786b763b7b387))).map Grid.toRows)
private def box30378_5_gram27_run0 : Option (Grid 12) := box30378_5_gram27_run0Rows.map Grid.ofRows
private theorem box30378_5_gram27_run0_eq : (box30378_5_gram23_right.bind (run row30378Orientation.signs 32 0xa960a91060a991a690a691a4a0b1a1b06130a196a096b076a09461536052405161303120659750932153326096b795b763a770a6a096a0869086b0939753608275b853b8a9b798b7a6b796b786b763b7b387)) = box30378_5_gram27_run0 := by decide +kernel

private def box30378_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram27_run0.bind (run row30378Orientation.signs 9 0xa960a91060a991a690a691a4a0b1a1b06130))).map Grid.toRows)
private def box30378_5_gram27_run32 : Option (Grid 12) := box30378_5_gram27_run32Rows.map Grid.ofRows
private theorem box30378_5_gram27_run32_eq : (box30378_5_gram27_run0.bind (run row30378Orientation.signs 9 0xa960a91060a991a690a691a4a0b1a1b06130)) = box30378_5_gram27_run32 := by decide +kernel

private theorem box30378_5_gram27_run : box30378_5_gram23_right.bind (run row30378Orientation.signs 41 0xa960a91060a991a690a691a4a0b1a1b06130a196a096b076a09461536052405161303120659750932153326096b795b763a770a6a096a0869086b0939753608275b853b8a9b798b7a6b796b786b763b7b387) = box30378_5_gram27_run32 :=
  run_from_eq row30378Orientation.signs 32 9 0xa960a91060a991a690a691a4a0b1a1b06130a196a096b076a09461536052405161303120659750932153326096b795b763a770a6a096a0869086b0939753608275b853b8a9b798b7a6b796b786b763b7b387 box30378_5_gram27_run0_eq (box30378_5_gram27_run32_eq)

def box30378_5_gram27 : Tree 12 := .close 41 0xa960a91060a991a690a691a4a0b1a1b06130a196a096b076a09461536052405161303120659750932153326096b795b763a770a6a096a0869086b0939753608275b853b8a9b798b7a6b796b786b763b7b387
private theorem box30378_5_gram27_checked : box30378_5_gram27.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram27_run (by decide +kernel)

def box30378_5_gram23 : Tree 12 := .split 17 0xa083809398a79086975375a896b7a5b7a59775b853b875a8b3a8b3a7a597a3879783 7 11 (29813129550069) box30378_5_gram24 box30378_5_gram27
private theorem box30378_5_gram23_checked : box30378_5_gram23.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram23_run box30378_5_gram23_left_eq box30378_5_gram23_right_eq box30378_5_gram24_checked box30378_5_gram27_checked

private def box30378_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram22_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_5_gram28_run0 : Option (Grid 12) := box30378_5_gram28_run0Rows.map Grid.ofRows
private theorem box30378_5_gram28_run0_eq : (box30378_5_gram22_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_5_gram28_run0 := by decide +kernel

private theorem box30378_5_gram28_run : box30378_5_gram22_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_5_gram28_run0 :=
  box30378_5_gram28_run0_eq

def box30378_5_gram28 : Tree 12 := .close 1 0x8076
private theorem box30378_5_gram28_checked : box30378_5_gram28.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram28_run (by decide +kernel)

def box30378_5_gram22 : Tree 12 := .split 2 0x75b8a9b7 7 8 (184680355520979) box30378_5_gram23 box30378_5_gram28
private theorem box30378_5_gram22_checked : box30378_5_gram22.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram22_run box30378_5_gram22_left_eq box30378_5_gram22_right_eq box30378_5_gram23_checked box30378_5_gram28_checked

private def box30378_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram21_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_5_gram29_run0 : Option (Grid 12) := box30378_5_gram29_run0Rows.map Grid.ofRows
private theorem box30378_5_gram29_run0_eq : (box30378_5_gram21_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_5_gram29_run0 := by decide +kernel

private theorem box30378_5_gram29_run : box30378_5_gram21_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_5_gram29_run0 :=
  box30378_5_gram29_run0_eq

def box30378_5_gram29 : Tree 12 := .close 1 0xb087
private theorem box30378_5_gram29_checked : box30378_5_gram29.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram29_run (by decide +kernel)

def box30378_5_gram21 : Tree 12 := .split 1 0x98b7 7 11 (40642704862452) box30378_5_gram22 box30378_5_gram29
private theorem box30378_5_gram21_checked : box30378_5_gram21.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box30378_5_gram21_run box30378_5_gram21_left_eq box30378_5_gram21_right_eq box30378_5_gram22_checked box30378_5_gram29_checked

def box30378_5_gram9 : Tree 12 := .split 0 0x0 7 8 (163356212461849) box30378_5_gram10 box30378_5_gram21
private theorem box30378_5_gram9_checked : box30378_5_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box30378_5_gram9_run box30378_5_gram9_left_eq box30378_5_gram9_right_eq box30378_5_gram10_checked box30378_5_gram21_checked

private def box30378_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram8_right.bind (run row30378Orientation.signs 32 0xa041a1b0b097a1b670a6a096a0869086408661949783b0837083a07396ba64baa6b796b7a0b798a7b3a7ba97a697a387b0769783706287ba91ba84b9b7a9b4a9a9b798b7ba97b49772b6))).map Grid.toRows)
private def box30378_5_gram30_run0 : Option (Grid 12) := box30378_5_gram30_run0Rows.map Grid.ofRows
private theorem box30378_5_gram30_run0_eq : (box30378_5_gram8_right.bind (run row30378Orientation.signs 32 0xa041a1b0b097a1b670a6a096a0869086408661949783b0837083a07396ba64baa6b796b7a0b798a7b3a7ba97a697a387b0769783706287ba91ba84b9b7a9b4a9a9b798b7ba97b49772b6)) = box30378_5_gram30_run0 := by decide +kernel

private def box30378_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_5_gram30_run0.bind (run row30378Orientation.signs 5 0xa041a1b0b097a1b670a6))).map Grid.toRows)
private def box30378_5_gram30_run32 : Option (Grid 12) := box30378_5_gram30_run32Rows.map Grid.ofRows
private theorem box30378_5_gram30_run32_eq : (box30378_5_gram30_run0.bind (run row30378Orientation.signs 5 0xa041a1b0b097a1b670a6)) = box30378_5_gram30_run32 := by decide +kernel

private theorem box30378_5_gram30_run : box30378_5_gram8_right.bind (run row30378Orientation.signs 37 0xa041a1b0b097a1b670a6a096a0869086408661949783b0837083a07396ba64baa6b796b7a0b798a7b3a7ba97a697a387b0769783706287ba91ba84b9b7a9b4a9a9b798b7ba97b49772b6) = box30378_5_gram30_run32 :=
  run_from_eq row30378Orientation.signs 32 5 0xa041a1b0b097a1b670a6a096a0869086408661949783b0837083a07396ba64baa6b796b7a0b798a7b3a7ba97a697a387b0769783706287ba91ba84b9b7a9b4a9a9b798b7ba97b49772b6 box30378_5_gram30_run0_eq (box30378_5_gram30_run32_eq)

def box30378_5_gram30 : Tree 12 := .close 37 0xa041a1b0b097a1b670a6a096a0869086408661949783b0837083a07396ba64baa6b796b7a0b798a7b3a7ba97a697a387b0769783706287ba91ba84b9b7a9b4a9a9b798b7ba97b49772b6
private theorem box30378_5_gram30_checked : box30378_5_gram30.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box30378_5_gram30_run (by decide +kernel)

def box30378_5_gram8 : Tree 12 := .split 0 0x0 7 11 (62301855487219) box30378_5_gram9 box30378_5_gram30
private theorem box30378_5_gram8_checked : box30378_5_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_5_gram8_run box30378_5_gram8_left_eq box30378_5_gram8_right_eq box30378_5_gram9_checked box30378_5_gram30_checked

def box30378_5_gram0 : Tree 12 := .split 8 0x32606130b7a9a9b7b796b28621536082 7 8 (120707926343589) box30378_5_gram1 box30378_5_gram8
private theorem box30378_5_gram0_checked : box30378_5_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_5_start = true :=
  Tree.checkToFrom_split_eq box30378_5_gram0_run box30378_5_gram0_left_eq box30378_5_gram0_right_eq box30378_5_gram1_checked box30378_5_gram8_checked

def box30378_5 : CoherenceTree 12 := .box box30378_5_gram0

theorem box30378_5_checked : box30378_5.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30378_5_gram0)
    box30378_5_start_eq box30378_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
