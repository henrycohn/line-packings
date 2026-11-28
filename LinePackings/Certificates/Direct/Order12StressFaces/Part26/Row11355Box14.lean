module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11355_14_start : Option (Grid 12) := box11355_14_startRows.map Grid.ofRows
private theorem box11355_14_start_eq : (some (angleStart row11355Pattern row11355Cuts (208959985835573, 209329421742506))) = box11355_14_start := by decide +kernel

private def box11355_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_start.bind (run row11355Orientation.signs 2 0xa3b763b4))).map Grid.toRows)
private def box11355_14_gram0_run0 : Option (Grid 12) := box11355_14_gram0_run0Rows.map Grid.ofRows
private theorem box11355_14_gram0_run0_eq : (box11355_14_start.bind (run row11355Orientation.signs 2 0xa3b763b4)) = box11355_14_gram0_run0 := by decide +kernel

private theorem box11355_14_gram0_run : box11355_14_start.bind (run row11355Orientation.signs 2 0xa3b763b4) = box11355_14_gram0_run0 :=
  box11355_14_gram0_run0_eq

private def box11355_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram0_run0 0 0 3 4 (105567968823889) false).map Grid.toRows)
private def box11355_14_gram0_left : Option (Grid 12) := box11355_14_gram0_leftRows.map Grid.ofRows
private theorem box11355_14_gram0_left_eq : splitChild? row11355Orientation.signs box11355_14_gram0_run0 0 0 3 4 (105567968823889) false = box11355_14_gram0_left := by decide +kernel

private def box11355_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram0_run0 0 0 3 4 (105567968823889) true).map Grid.toRows)
private def box11355_14_gram0_right : Option (Grid 12) := box11355_14_gram0_rightRows.map Grid.ofRows
private theorem box11355_14_gram0_right_eq : splitChild? row11355Orientation.signs box11355_14_gram0_run0 0 0 3 4 (105567968823889) true = box11355_14_gram0_right := by decide +kernel

private theorem box11355_14_gram1_run : box11355_14_gram0_left.bind (run row11355Orientation.signs 0 0x0) = box11355_14_gram0_left :=
  run_from_zero row11355Orientation.signs 0 box11355_14_gram0_left

private def box11355_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram0_left 0 0 3 10 (-104525540816842) false).map Grid.toRows)
private def box11355_14_gram1_left : Option (Grid 12) := box11355_14_gram1_leftRows.map Grid.ofRows
private theorem box11355_14_gram1_left_eq : splitChild? row11355Orientation.signs box11355_14_gram0_left 0 0 3 10 (-104525540816842) false = box11355_14_gram1_left := by decide +kernel

private def box11355_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram0_left 0 0 3 10 (-104525540816842) true).map Grid.toRows)
private def box11355_14_gram1_right : Option (Grid 12) := box11355_14_gram1_rightRows.map Grid.ofRows
private theorem box11355_14_gram1_right_eq : splitChild? row11355Orientation.signs box11355_14_gram0_left 0 0 3 10 (-104525540816842) true = box11355_14_gram1_right := by decide +kernel

private def box11355_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram1_left.bind (run row11355Orientation.signs 3 0x87b3b3a763a7))).map Grid.toRows)
private def box11355_14_gram2_run0 : Option (Grid 12) := box11355_14_gram2_run0Rows.map Grid.ofRows
private theorem box11355_14_gram2_run0_eq : (box11355_14_gram1_left.bind (run row11355Orientation.signs 3 0x87b3b3a763a7)) = box11355_14_gram2_run0 := by decide +kernel

private theorem box11355_14_gram2_run : box11355_14_gram1_left.bind (run row11355Orientation.signs 3 0x87b3b3a763a7) = box11355_14_gram2_run0 :=
  box11355_14_gram2_run0_eq

private def box11355_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram2_run0 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11355_14_gram2_left : Option (Grid 12) := box11355_14_gram2_leftRows.map Grid.ofRows
private theorem box11355_14_gram2_left_eq : splitChild? row11355Orientation.signs box11355_14_gram2_run0 0 0 3 4 (67173165541299) false = box11355_14_gram2_left := by decide +kernel

private def box11355_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram2_run0 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11355_14_gram2_right : Option (Grid 12) := box11355_14_gram2_rightRows.map Grid.ofRows
private theorem box11355_14_gram2_right_eq : splitChild? row11355Orientation.signs box11355_14_gram2_run0 0 0 3 4 (67173165541299) true = box11355_14_gram2_right := by decide +kernel

private def box11355_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram2_left.bind (run row11355Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11355_14_gram3_run0 : Option (Grid 12) := box11355_14_gram3_run0Rows.map Grid.ofRows
private theorem box11355_14_gram3_run0_eq : (box11355_14_gram2_left.bind (run row11355Orientation.signs 1 0x6341)) = box11355_14_gram3_run0 := by decide +kernel

private theorem box11355_14_gram3_run : box11355_14_gram2_left.bind (run row11355Orientation.signs 1 0x6341) = box11355_14_gram3_run0 :=
  box11355_14_gram3_run0_eq

private def box11355_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram3_run0 0 0 3 10 (-142399130095908) false).map Grid.toRows)
private def box11355_14_gram3_left : Option (Grid 12) := box11355_14_gram3_leftRows.map Grid.ofRows
private theorem box11355_14_gram3_left_eq : splitChild? row11355Orientation.signs box11355_14_gram3_run0 0 0 3 10 (-142399130095908) false = box11355_14_gram3_left := by decide +kernel

private def box11355_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram3_run0 0 0 3 10 (-142399130095908) true).map Grid.toRows)
private def box11355_14_gram3_right : Option (Grid 12) := box11355_14_gram3_rightRows.map Grid.ofRows
private theorem box11355_14_gram3_right_eq : splitChild? row11355Orientation.signs box11355_14_gram3_run0 0 0 3 10 (-142399130095908) true = box11355_14_gram3_right := by decide +kernel

private def box11355_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram3_left.bind (run row11355Orientation.signs 20 0xa198a1b491b4b9a4b164b183ba73a873a89181a9a3b7b3a7b6a4ba64a8b381a3ba73a873b64363a1))).map Grid.toRows)
private def box11355_14_gram4_run0 : Option (Grid 12) := box11355_14_gram4_run0Rows.map Grid.ofRows
private theorem box11355_14_gram4_run0_eq : (box11355_14_gram3_left.bind (run row11355Orientation.signs 20 0xa198a1b491b4b9a4b164b183ba73a873a89181a9a3b7b3a7b6a4ba64a8b381a3ba73a873b64363a1)) = box11355_14_gram4_run0 := by decide +kernel

private theorem box11355_14_gram4_run : box11355_14_gram3_left.bind (run row11355Orientation.signs 20 0xa198a1b491b4b9a4b164b183ba73a873a89181a9a3b7b3a7b6a4ba64a8b381a3ba73a873b64363a1) = box11355_14_gram4_run0 :=
  box11355_14_gram4_run0_eq

def box11355_14_gram4 : Tree 12 := .close 20 0xa198a1b491b4b9a4b164b183ba73a873a89181a9a3b7b3a7b6a4ba64a8b381a3ba73a873b64363a1
private theorem box11355_14_gram4_checked : box11355_14_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_14_gram4_run (by decide +kernel)

private theorem box11355_14_gram5_run : box11355_14_gram3_right.bind (run row11355Orientation.signs 0 0x0) = box11355_14_gram3_right :=
  run_from_zero row11355Orientation.signs 0 box11355_14_gram3_right

private def box11355_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram3_right 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11355_14_gram5_left : Option (Grid 12) := box11355_14_gram5_leftRows.map Grid.ofRows
private theorem box11355_14_gram5_left_eq : splitChild? row11355Orientation.signs box11355_14_gram3_right 0 0 3 4 (47975763900004) false = box11355_14_gram5_left := by decide +kernel

private def box11355_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram3_right 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11355_14_gram5_right : Option (Grid 12) := box11355_14_gram5_rightRows.map Grid.ofRows
private theorem box11355_14_gram5_right_eq : splitChild? row11355Orientation.signs box11355_14_gram3_right 0 0 3 4 (47975763900004) true = box11355_14_gram5_right := by decide +kernel

private def box11355_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram5_left.bind (run row11355Orientation.signs 7 0xba63ba43b643b3a993a663a46341))).map Grid.toRows)
private def box11355_14_gram6_run0 : Option (Grid 12) := box11355_14_gram6_run0Rows.map Grid.ofRows
private theorem box11355_14_gram6_run0_eq : (box11355_14_gram5_left.bind (run row11355Orientation.signs 7 0xba63ba43b643b3a993a663a46341)) = box11355_14_gram6_run0 := by decide +kernel

private theorem box11355_14_gram6_run : box11355_14_gram5_left.bind (run row11355Orientation.signs 7 0xba63ba43b643b3a993a663a46341) = box11355_14_gram6_run0 :=
  box11355_14_gram6_run0_eq

def box11355_14_gram6 : Tree 12 := .close 7 0xba63ba43b643b3a993a663a46341
private theorem box11355_14_gram6_checked : box11355_14_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box11355_14_gram6_run (by decide +kernel)

private def box11355_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram5_right.bind (run row11355Orientation.signs 24 0x81a9a873814387a1a891849091a4a873814380438490a1b4a8b387b384b3b1439043b3a7ba64936463b4b64390414031))).map Grid.toRows)
private def box11355_14_gram7_run0 : Option (Grid 12) := box11355_14_gram7_run0Rows.map Grid.ofRows
private theorem box11355_14_gram7_run0_eq : (box11355_14_gram5_right.bind (run row11355Orientation.signs 24 0x81a9a873814387a1a891849091a4a873814380438490a1b4a8b387b384b3b1439043b3a7ba64936463b4b64390414031)) = box11355_14_gram7_run0 := by decide +kernel

private theorem box11355_14_gram7_run : box11355_14_gram5_right.bind (run row11355Orientation.signs 24 0x81a9a873814387a1a891849091a4a873814380438490a1b4a8b387b384b3b1439043b3a7ba64936463b4b64390414031) = box11355_14_gram7_run0 :=
  box11355_14_gram7_run0_eq

def box11355_14_gram7 : Tree 12 := .close 24 0x81a9a873814387a1a891849091a4a873814380438490a1b4a8b387b384b3b1439043b3a7ba64936463b4b64390414031
private theorem box11355_14_gram7_checked : box11355_14_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box11355_14_gram7_run (by decide +kernel)

def box11355_14_gram5 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11355_14_gram6 box11355_14_gram7
private theorem box11355_14_gram5_checked : box11355_14_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11355_14_gram5_run box11355_14_gram5_left_eq box11355_14_gram5_right_eq box11355_14_gram6_checked box11355_14_gram7_checked

def box11355_14_gram3 : Tree 12 := .split 1 0x6341 3 10 (-142399130095908) box11355_14_gram4 box11355_14_gram5
private theorem box11355_14_gram3_checked : box11355_14_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_14_gram3_run box11355_14_gram3_left_eq box11355_14_gram3_right_eq box11355_14_gram4_checked box11355_14_gram5_checked

private def box11355_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram2_right.bind (run row11355Orientation.signs 17 0x978387b3b3a797b676a1a3b793b676b463b4a0b497b374b3ba43b0439341b0414031))).map Grid.toRows)
private def box11355_14_gram8_run0 : Option (Grid 12) := box11355_14_gram8_run0Rows.map Grid.ofRows
private theorem box11355_14_gram8_run0_eq : (box11355_14_gram2_right.bind (run row11355Orientation.signs 17 0x978387b3b3a797b676a1a3b793b676b463b4a0b497b374b3ba43b0439341b0414031)) = box11355_14_gram8_run0 := by decide +kernel

private theorem box11355_14_gram8_run : box11355_14_gram2_right.bind (run row11355Orientation.signs 17 0x978387b3b3a797b676a1a3b793b676b463b4a0b497b374b3ba43b0439341b0414031) = box11355_14_gram8_run0 :=
  box11355_14_gram8_run0_eq

private def box11355_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram8_run0 0 0 3 10 (-134000664417268) false).map Grid.toRows)
private def box11355_14_gram8_left : Option (Grid 12) := box11355_14_gram8_leftRows.map Grid.ofRows
private theorem box11355_14_gram8_left_eq : splitChild? row11355Orientation.signs box11355_14_gram8_run0 0 0 3 10 (-134000664417268) false = box11355_14_gram8_left := by decide +kernel

private def box11355_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram8_run0 0 0 3 10 (-134000664417268) true).map Grid.toRows)
private def box11355_14_gram8_right : Option (Grid 12) := box11355_14_gram8_rightRows.map Grid.ofRows
private theorem box11355_14_gram8_right_eq : splitChild? row11355Orientation.signs box11355_14_gram8_run0 0 0 3 10 (-134000664417268) true = box11355_14_gram8_right := by decide +kernel

private def box11355_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram8_left.bind (run row11355Orientation.signs 1 0xa043))).map Grid.toRows)
private def box11355_14_gram9_run0 : Option (Grid 12) := box11355_14_gram9_run0Rows.map Grid.ofRows
private theorem box11355_14_gram9_run0_eq : (box11355_14_gram8_left.bind (run row11355Orientation.signs 1 0xa043)) = box11355_14_gram9_run0 := by decide +kernel

private theorem box11355_14_gram9_run : box11355_14_gram8_left.bind (run row11355Orientation.signs 1 0xa043) = box11355_14_gram9_run0 :=
  box11355_14_gram9_run0_eq

def box11355_14_gram9 : Tree 12 := .close 1 0xa043
private theorem box11355_14_gram9_checked : box11355_14_gram9.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box11355_14_gram9_run (by decide +kernel)

private def box11355_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram8_right.bind (run row11355Orientation.signs 14 0x74b6a1b491a4b17676a1a1b4b17676a1a1b4b17676a1a1b4b176a873))).map Grid.toRows)
private def box11355_14_gram10_run0 : Option (Grid 12) := box11355_14_gram10_run0Rows.map Grid.ofRows
private theorem box11355_14_gram10_run0_eq : (box11355_14_gram8_right.bind (run row11355Orientation.signs 14 0x74b6a1b491a4b17676a1a1b4b17676a1a1b4b17676a1a1b4b176a873)) = box11355_14_gram10_run0 := by decide +kernel

private theorem box11355_14_gram10_run : box11355_14_gram8_right.bind (run row11355Orientation.signs 14 0x74b6a1b491a4b17676a1a1b4b17676a1a1b4b17676a1a1b4b176a873) = box11355_14_gram10_run0 :=
  box11355_14_gram10_run0_eq

private def box11355_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram10_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11355_14_gram10_left : Option (Grid 12) := box11355_14_gram10_leftRows.map Grid.ofRows
private theorem box11355_14_gram10_left_eq : splitChild? row11355Orientation.signs box11355_14_gram10_run0 0 0 3 4 (86370567182594) false = box11355_14_gram10_left := by decide +kernel

private def box11355_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram10_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11355_14_gram10_right : Option (Grid 12) := box11355_14_gram10_rightRows.map Grid.ofRows
private theorem box11355_14_gram10_right_eq : splitChild? row11355Orientation.signs box11355_14_gram10_run0 0 0 3 4 (86370567182594) true = box11355_14_gram10_right := by decide +kernel

private def box11355_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram10_left.bind (run row11355Orientation.signs 25 0xa87387a1a381a83181a991a881a3a873a84381438790849090b6a1b470a3b143b04390437043603297a19041a03140313240))).map Grid.toRows)
private def box11355_14_gram11_run0 : Option (Grid 12) := box11355_14_gram11_run0Rows.map Grid.ofRows
private theorem box11355_14_gram11_run0_eq : (box11355_14_gram10_left.bind (run row11355Orientation.signs 25 0xa87387a1a381a83181a991a881a3a873a84381438790849090b6a1b470a3b143b04390437043603297a19041a03140313240)) = box11355_14_gram11_run0 := by decide +kernel

private theorem box11355_14_gram11_run : box11355_14_gram10_left.bind (run row11355Orientation.signs 25 0xa87387a1a381a83181a991a881a3a873a84381438790849090b6a1b470a3b143b04390437043603297a19041a03140313240) = box11355_14_gram11_run0 :=
  box11355_14_gram11_run0_eq

def box11355_14_gram11 : Tree 12 := .close 25 0xa87387a1a381a83181a991a881a3a873a84381438790849090b6a1b470a3b143b04390437043603297a19041a03140313240
private theorem box11355_14_gram11_checked : box11355_14_gram11.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box11355_14_gram11_run (by decide +kernel)

private def box11355_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram10_right.bind (run row11355Orientation.signs 18 0x908484a3a8738790849097ba80a990a890b6a094a8b370a3ba43b0439043603290414031))).map Grid.toRows)
private def box11355_14_gram12_run0 : Option (Grid 12) := box11355_14_gram12_run0Rows.map Grid.ofRows
private theorem box11355_14_gram12_run0_eq : (box11355_14_gram10_right.bind (run row11355Orientation.signs 18 0x908484a3a8738790849097ba80a990a890b6a094a8b370a3ba43b0439043603290414031)) = box11355_14_gram12_run0 := by decide +kernel

private theorem box11355_14_gram12_run : box11355_14_gram10_right.bind (run row11355Orientation.signs 18 0x908484a3a8738790849097ba80a990a890b6a094a8b370a3ba43b0439043603290414031) = box11355_14_gram12_run0 :=
  box11355_14_gram12_run0_eq

def box11355_14_gram12 : Tree 12 := .close 18 0x908484a3a8738790849097ba80a990a890b6a094a8b370a3ba43b0439043603290414031
private theorem box11355_14_gram12_checked : box11355_14_gram12.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box11355_14_gram12_run (by decide +kernel)

def box11355_14_gram10 : Tree 12 := .split 14 0x74b6a1b491a4b17676a1a1b4b17676a1a1b4b17676a1a1b4b176a873 3 4 (86370567182594) box11355_14_gram11 box11355_14_gram12
private theorem box11355_14_gram10_checked : box11355_14_gram10.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box11355_14_gram10_run box11355_14_gram10_left_eq box11355_14_gram10_right_eq box11355_14_gram11_checked box11355_14_gram12_checked

def box11355_14_gram8 : Tree 12 := .split 17 0x978387b3b3a797b676a1a3b793b676b463b4a0b497b374b3ba43b0439341b0414031 3 10 (-134000664417268) box11355_14_gram9 box11355_14_gram10
private theorem box11355_14_gram8_checked : box11355_14_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11355_14_gram8_run box11355_14_gram8_left_eq box11355_14_gram8_right_eq box11355_14_gram9_checked box11355_14_gram10_checked

def box11355_14_gram2 : Tree 12 := .split 3 0x87b3b3a763a7 3 4 (67173165541299) box11355_14_gram3 box11355_14_gram8
private theorem box11355_14_gram2_checked : box11355_14_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_14_gram2_run box11355_14_gram2_left_eq box11355_14_gram2_right_eq box11355_14_gram3_checked box11355_14_gram8_checked

private theorem box11355_14_gram13_run : box11355_14_gram1_right.bind (run row11355Orientation.signs 0 0x0) = box11355_14_gram1_right :=
  run_from_zero row11355Orientation.signs 0 box11355_14_gram1_right

private def box11355_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram1_right 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11355_14_gram13_left : Option (Grid 12) := box11355_14_gram13_leftRows.map Grid.ofRows
private theorem box11355_14_gram13_left_eq : splitChild? row11355Orientation.signs box11355_14_gram1_right 0 0 3 4 (67173165541299) false = box11355_14_gram13_left := by decide +kernel

private def box11355_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram1_right 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11355_14_gram13_right : Option (Grid 12) := box11355_14_gram13_rightRows.map Grid.ofRows
private theorem box11355_14_gram13_right_eq : splitChild? row11355Orientation.signs box11355_14_gram1_right 0 0 3 4 (67173165541299) true = box11355_14_gram13_right := by decide +kernel

private def box11355_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram13_left.bind (run row11355Orientation.signs 5 0x43b643a663a4a3646341))).map Grid.toRows)
private def box11355_14_gram14_run0 : Option (Grid 12) := box11355_14_gram14_run0Rows.map Grid.ofRows
private theorem box11355_14_gram14_run0_eq : (box11355_14_gram13_left.bind (run row11355Orientation.signs 5 0x43b643a663a4a3646341)) = box11355_14_gram14_run0 := by decide +kernel

private theorem box11355_14_gram14_run : box11355_14_gram13_left.bind (run row11355Orientation.signs 5 0x43b643a663a4a3646341) = box11355_14_gram14_run0 :=
  box11355_14_gram14_run0_eq

def box11355_14_gram14 : Tree 12 := .close 5 0x43b643a663a4a3646341
private theorem box11355_14_gram14_checked : box11355_14_gram14.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box11355_14_gram14_run (by decide +kernel)

private def box11355_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram13_right.bind (run row11355Orientation.signs 3 0x63b46394b041))).map Grid.toRows)
private def box11355_14_gram15_run0 : Option (Grid 12) := box11355_14_gram15_run0Rows.map Grid.ofRows
private theorem box11355_14_gram15_run0_eq : (box11355_14_gram13_right.bind (run row11355Orientation.signs 3 0x63b46394b041)) = box11355_14_gram15_run0 := by decide +kernel

private theorem box11355_14_gram15_run : box11355_14_gram13_right.bind (run row11355Orientation.signs 3 0x63b46394b041) = box11355_14_gram15_run0 :=
  box11355_14_gram15_run0_eq

private def box11355_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram15_run0 0 0 3 10 (-70933924181188) false).map Grid.toRows)
private def box11355_14_gram15_left : Option (Grid 12) := box11355_14_gram15_leftRows.map Grid.ofRows
private theorem box11355_14_gram15_left_eq : splitChild? row11355Orientation.signs box11355_14_gram15_run0 0 0 3 10 (-70933924181188) false = box11355_14_gram15_left := by decide +kernel

private def box11355_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram15_run0 0 0 3 10 (-70933924181188) true).map Grid.toRows)
private def box11355_14_gram15_right : Option (Grid 12) := box11355_14_gram15_rightRows.map Grid.ofRows
private theorem box11355_14_gram15_right_eq : splitChild? row11355Orientation.signs box11355_14_gram15_run0 0 0 3 10 (-70933924181188) true = box11355_14_gram15_right := by decide +kernel

private theorem box11355_14_gram16_run : box11355_14_gram15_left.bind (run row11355Orientation.signs 0 0x0) = box11355_14_gram15_left :=
  run_from_zero row11355Orientation.signs 0 box11355_14_gram15_left

private def box11355_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram15_left 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11355_14_gram16_left : Option (Grid 12) := box11355_14_gram16_leftRows.map Grid.ofRows
private theorem box11355_14_gram16_left_eq : splitChild? row11355Orientation.signs box11355_14_gram15_left 0 0 3 4 (86370567182594) false = box11355_14_gram16_left := by decide +kernel

private def box11355_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_14_gram15_left 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11355_14_gram16_right : Option (Grid 12) := box11355_14_gram16_rightRows.map Grid.ofRows
private theorem box11355_14_gram16_right_eq : splitChild? row11355Orientation.signs box11355_14_gram15_left 0 0 3 4 (86370567182594) true = box11355_14_gram16_right := by decide +kernel

private def box11355_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram16_left.bind (run row11355Orientation.signs 6 0xa94343a9a364936463a46394))).map Grid.toRows)
private def box11355_14_gram17_run0 : Option (Grid 12) := box11355_14_gram17_run0Rows.map Grid.ofRows
private theorem box11355_14_gram17_run0_eq : (box11355_14_gram16_left.bind (run row11355Orientation.signs 6 0xa94343a9a364936463a46394)) = box11355_14_gram17_run0 := by decide +kernel

private theorem box11355_14_gram17_run : box11355_14_gram16_left.bind (run row11355Orientation.signs 6 0xa94343a9a364936463a46394) = box11355_14_gram17_run0 :=
  box11355_14_gram17_run0_eq

def box11355_14_gram17 : Tree 12 := .close 6 0xa94343a9a364936463a46394
private theorem box11355_14_gram17_checked : box11355_14_gram17.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box11355_14_gram17_run (by decide +kernel)

private def box11355_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram16_right.bind (run row11355Orientation.signs 25 0xb285b263b84384908240b3a990b6ba64b3649364b643804360328490b940324090b66394b04390436032b341934190414031))).map Grid.toRows)
private def box11355_14_gram18_run0 : Option (Grid 12) := box11355_14_gram18_run0Rows.map Grid.ofRows
private theorem box11355_14_gram18_run0_eq : (box11355_14_gram16_right.bind (run row11355Orientation.signs 25 0xb285b263b84384908240b3a990b6ba64b3649364b643804360328490b940324090b66394b04390436032b341934190414031)) = box11355_14_gram18_run0 := by decide +kernel

private theorem box11355_14_gram18_run : box11355_14_gram16_right.bind (run row11355Orientation.signs 25 0xb285b263b84384908240b3a990b6ba64b3649364b643804360328490b940324090b66394b04390436032b341934190414031) = box11355_14_gram18_run0 :=
  box11355_14_gram18_run0_eq

def box11355_14_gram18 : Tree 12 := .close 25 0xb285b263b84384908240b3a990b6ba64b3649364b643804360328490b940324090b66394b04390436032b341934190414031
private theorem box11355_14_gram18_checked : box11355_14_gram18.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box11355_14_gram18_run (by decide +kernel)

def box11355_14_gram16 : Tree 12 := .split 0 0x0 3 4 (86370567182594) box11355_14_gram17 box11355_14_gram18
private theorem box11355_14_gram16_checked : box11355_14_gram16.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box11355_14_gram16_run box11355_14_gram16_left_eq box11355_14_gram16_right_eq box11355_14_gram17_checked box11355_14_gram18_checked

private def box11355_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram15_right.bind (run row11355Orientation.signs 2 0x64a363a1))).map Grid.toRows)
private def box11355_14_gram19_run0 : Option (Grid 12) := box11355_14_gram19_run0Rows.map Grid.ofRows
private theorem box11355_14_gram19_run0_eq : (box11355_14_gram15_right.bind (run row11355Orientation.signs 2 0x64a363a1)) = box11355_14_gram19_run0 := by decide +kernel

private theorem box11355_14_gram19_run : box11355_14_gram15_right.bind (run row11355Orientation.signs 2 0x64a363a1) = box11355_14_gram19_run0 :=
  box11355_14_gram19_run0_eq

def box11355_14_gram19 : Tree 12 := .close 2 0x64a363a1
private theorem box11355_14_gram19_checked : box11355_14_gram19.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11355_14_gram19_run (by decide +kernel)

def box11355_14_gram15 : Tree 12 := .split 3 0x63b46394b041 3 10 (-70933924181188) box11355_14_gram16 box11355_14_gram19
private theorem box11355_14_gram15_checked : box11355_14_gram15.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box11355_14_gram15_run box11355_14_gram15_left_eq box11355_14_gram15_right_eq box11355_14_gram16_checked box11355_14_gram19_checked

def box11355_14_gram13 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11355_14_gram14 box11355_14_gram15
private theorem box11355_14_gram13_checked : box11355_14_gram13.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11355_14_gram13_run box11355_14_gram13_left_eq box11355_14_gram13_right_eq box11355_14_gram14_checked box11355_14_gram15_checked

def box11355_14_gram1 : Tree 12 := .split 0 0x0 3 10 (-104525540816842) box11355_14_gram2 box11355_14_gram13
private theorem box11355_14_gram1_checked : box11355_14_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_14_gram1_run box11355_14_gram1_left_eq box11355_14_gram1_right_eq box11355_14_gram2_checked box11355_14_gram13_checked

private def box11355_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_14_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_14_gram20_run0 : Option (Grid 12) := box11355_14_gram20_run0Rows.map Grid.ofRows
private theorem box11355_14_gram20_run0_eq : (box11355_14_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_14_gram20_run0 := by decide +kernel

private theorem box11355_14_gram20_run : box11355_14_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_14_gram20_run0 :=
  box11355_14_gram20_run0_eq

def box11355_14_gram20 : Tree 12 := .close 1 0x3041
private theorem box11355_14_gram20_checked : box11355_14_gram20.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_14_gram20_run (by decide +kernel)

def box11355_14_gram0 : Tree 12 := .split 2 0xa3b763b4 3 4 (105567968823889) box11355_14_gram1 box11355_14_gram20
private theorem box11355_14_gram0_checked : box11355_14_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_14_start = true :=
  Tree.checkToFrom_split_eq box11355_14_gram0_run box11355_14_gram0_left_eq box11355_14_gram0_right_eq box11355_14_gram1_checked box11355_14_gram20_checked

def box11355_14 : CoherenceTree 12 := .box box11355_14_gram0

theorem box11355_14_checked : box11355_14.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11355_14_gram0)
    box11355_14_start_eq box11355_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
