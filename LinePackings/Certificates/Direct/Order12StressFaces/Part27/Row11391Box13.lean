module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11391_13_start : Option (Grid 12) := box11391_13_startRows.map Grid.ofRows
private theorem box11391_13_start_eq : (some (angleStart row11391Pattern row11391Cuts (208590549928640, 208959985835573))) = box11391_13_start := by decide +kernel

private def box11391_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_start.bind (run row11391Orientation.signs 5 0x2130a3848143b3723270))).map Grid.toRows)
private def box11391_13_gram0_run0 : Option (Grid 12) := box11391_13_gram0_run0Rows.map Grid.ofRows
private theorem box11391_13_gram0_run0_eq : (box11391_13_start.bind (run row11391Orientation.signs 5 0x2130a3848143b3723270)) = box11391_13_gram0_run0 := by decide +kernel

private theorem box11391_13_gram0_run : box11391_13_start.bind (run row11391Orientation.signs 5 0x2130a3848143b3723270) = box11391_13_gram0_run0 :=
  box11391_13_gram0_run0_eq

private def box11391_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram0_run0 0 0 5 10 (118321138968950) false).map Grid.toRows)
private def box11391_13_gram0_left : Option (Grid 12) := box11391_13_gram0_leftRows.map Grid.ofRows
private theorem box11391_13_gram0_left_eq : splitChild? row11391Orientation.signs box11391_13_gram0_run0 0 0 5 10 (118321138968950) false = box11391_13_gram0_left := by decide +kernel

private def box11391_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram0_run0 0 0 5 10 (118321138968950) true).map Grid.toRows)
private def box11391_13_gram0_right : Option (Grid 12) := box11391_13_gram0_rightRows.map Grid.ofRows
private theorem box11391_13_gram0_right_eq : splitChild? row11391Orientation.signs box11391_13_gram0_run0 0 0 5 10 (118321138968950) true = box11391_13_gram0_right := by decide +kernel

private theorem box11391_13_gram1_run : box11391_13_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_13_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_13_gram0_left

private def box11391_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram0_left 0 0 5 11 (-108472532860172) false).map Grid.toRows)
private def box11391_13_gram1_left : Option (Grid 12) := box11391_13_gram1_leftRows.map Grid.ofRows
private theorem box11391_13_gram1_left_eq : splitChild? row11391Orientation.signs box11391_13_gram0_left 0 0 5 11 (-108472532860172) false = box11391_13_gram1_left := by decide +kernel

private def box11391_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram0_left 0 0 5 11 (-108472532860172) true).map Grid.toRows)
private def box11391_13_gram1_right : Option (Grid 12) := box11391_13_gram1_rightRows.map Grid.ofRows
private theorem box11391_13_gram1_right_eq : splitChild? row11391Orientation.signs box11391_13_gram0_left 0 0 5 11 (-108472532860172) true = box11391_13_gram1_right := by decide +kernel

private def box11391_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7))).map Grid.toRows)
private def box11391_13_gram2_run0 : Option (Grid 12) := box11391_13_gram2_run0Rows.map Grid.ofRows
private theorem box11391_13_gram2_run0_eq : (box11391_13_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7)) = box11391_13_gram2_run0 := by decide +kernel

private theorem box11391_13_gram2_run : box11391_13_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7) = box11391_13_gram2_run0 :=
  box11391_13_gram2_run0_eq

private def box11391_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram2_run0 0 0 5 10 (73001715535639) false).map Grid.toRows)
private def box11391_13_gram2_left : Option (Grid 12) := box11391_13_gram2_leftRows.map Grid.ofRows
private theorem box11391_13_gram2_left_eq : splitChild? row11391Orientation.signs box11391_13_gram2_run0 0 0 5 10 (73001715535639) false = box11391_13_gram2_left := by decide +kernel

private def box11391_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram2_run0 0 0 5 10 (73001715535639) true).map Grid.toRows)
private def box11391_13_gram2_right : Option (Grid 12) := box11391_13_gram2_rightRows.map Grid.ofRows
private theorem box11391_13_gram2_right_eq : splitChild? row11391Orientation.signs box11391_13_gram2_run0 0 0 5 10 (73001715535639) true = box11391_13_gram2_right := by decide +kernel

private def box11391_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram2_left.bind (run row11391Orientation.signs 4 0x86a5746565bab5a6))).map Grid.toRows)
private def box11391_13_gram3_run0 : Option (Grid 12) := box11391_13_gram3_run0Rows.map Grid.ofRows
private theorem box11391_13_gram3_run0_eq : (box11391_13_gram2_left.bind (run row11391Orientation.signs 4 0x86a5746565bab5a6)) = box11391_13_gram3_run0 := by decide +kernel

private theorem box11391_13_gram3_run : box11391_13_gram2_left.bind (run row11391Orientation.signs 4 0x86a5746565bab5a6) = box11391_13_gram3_run0 :=
  box11391_13_gram3_run0_eq

private def box11391_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram3_run0 0 0 5 11 (-134257400544973) false).map Grid.toRows)
private def box11391_13_gram3_left : Option (Grid 12) := box11391_13_gram3_leftRows.map Grid.ofRows
private theorem box11391_13_gram3_left_eq : splitChild? row11391Orientation.signs box11391_13_gram3_run0 0 0 5 11 (-134257400544973) false = box11391_13_gram3_left := by decide +kernel

private def box11391_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram3_run0 0 0 5 11 (-134257400544973) true).map Grid.toRows)
private def box11391_13_gram3_right : Option (Grid 12) := box11391_13_gram3_rightRows.map Grid.ofRows
private theorem box11391_13_gram3_right_eq : splitChild? row11391Orientation.signs box11391_13_gram3_run0 0 0 5 11 (-134257400544973) true = box11391_13_gram3_right := by decide +kernel

private def box11391_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram3_left.bind (run row11391Orientation.signs 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6))).map Grid.toRows)
private def box11391_13_gram4_run0 : Option (Grid 12) := box11391_13_gram4_run0Rows.map Grid.ofRows
private theorem box11391_13_gram4_run0_eq : (box11391_13_gram3_left.bind (run row11391Orientation.signs 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6)) = box11391_13_gram4_run0 := by decide +kernel

private theorem box11391_13_gram4_run : box11391_13_gram3_left.bind (run row11391Orientation.signs 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6) = box11391_13_gram4_run0 :=
  box11391_13_gram4_run0_eq

def box11391_13_gram4 : Tree 12 := .close 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6
private theorem box11391_13_gram4_checked : box11391_13_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram4_run (by decide +kernel)

private def box11391_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram3_right.bind (run row11391Orientation.signs 10 0x86a998a686a998a674b5b49595ba86a998a6b875))).map Grid.toRows)
private def box11391_13_gram5_run0 : Option (Grid 12) := box11391_13_gram5_run0Rows.map Grid.ofRows
private theorem box11391_13_gram5_run0_eq : (box11391_13_gram3_right.bind (run row11391Orientation.signs 10 0x86a998a686a998a674b5b49595ba86a998a6b875)) = box11391_13_gram5_run0 := by decide +kernel

private theorem box11391_13_gram5_run : box11391_13_gram3_right.bind (run row11391Orientation.signs 10 0x86a998a686a998a674b5b49595ba86a998a6b875) = box11391_13_gram5_run0 :=
  box11391_13_gram5_run0_eq

private def box11391_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram5_run0 0 0 5 10 (50342003818983) false).map Grid.toRows)
private def box11391_13_gram5_left : Option (Grid 12) := box11391_13_gram5_leftRows.map Grid.ofRows
private theorem box11391_13_gram5_left_eq : splitChild? row11391Orientation.signs box11391_13_gram5_run0 0 0 5 10 (50342003818983) false = box11391_13_gram5_left := by decide +kernel

private def box11391_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram5_run0 0 0 5 10 (50342003818983) true).map Grid.toRows)
private def box11391_13_gram5_right : Option (Grid 12) := box11391_13_gram5_rightRows.map Grid.ofRows
private theorem box11391_13_gram5_right_eq : splitChild? row11391Orientation.signs box11391_13_gram5_run0 0 0 5 10 (50342003818983) true = box11391_13_gram5_right := by decide +kernel

private def box11391_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram5_left.bind (run row11391Orientation.signs 9 0x86ba86a998a6b89686a565ba86a998a686a5))).map Grid.toRows)
private def box11391_13_gram6_run0 : Option (Grid 12) := box11391_13_gram6_run0Rows.map Grid.ofRows
private theorem box11391_13_gram6_run0_eq : (box11391_13_gram5_left.bind (run row11391Orientation.signs 9 0x86ba86a998a6b89686a565ba86a998a686a5)) = box11391_13_gram6_run0 := by decide +kernel

private theorem box11391_13_gram6_run : box11391_13_gram5_left.bind (run row11391Orientation.signs 9 0x86ba86a998a6b89686a565ba86a998a686a5) = box11391_13_gram6_run0 :=
  box11391_13_gram6_run0_eq

def box11391_13_gram6 : Tree 12 := .close 9 0x86ba86a998a6b89686a565ba86a998a686a5
private theorem box11391_13_gram6_checked : box11391_13_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram6_run (by decide +kernel)

private def box11391_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram5_right.bind (run row11391Orientation.signs 10 0xa498a4b798b698a6b896b486a7b5b8a586a5a785))).map Grid.toRows)
private def box11391_13_gram7_run0 : Option (Grid 12) := box11391_13_gram7_run0Rows.map Grid.ofRows
private theorem box11391_13_gram7_run0_eq : (box11391_13_gram5_right.bind (run row11391Orientation.signs 10 0xa498a4b798b698a6b896b486a7b5b8a586a5a785)) = box11391_13_gram7_run0 := by decide +kernel

private theorem box11391_13_gram7_run : box11391_13_gram5_right.bind (run row11391Orientation.signs 10 0xa498a4b798b698a6b896b486a7b5b8a586a5a785) = box11391_13_gram7_run0 :=
  box11391_13_gram7_run0_eq

def box11391_13_gram7 : Tree 12 := .close 10 0xa498a4b798b698a6b896b486a7b5b8a586a5a785
private theorem box11391_13_gram7_checked : box11391_13_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram7_run (by decide +kernel)

def box11391_13_gram5 : Tree 12 := .split 10 0x86a998a686a998a674b5b49595ba86a998a6b875 5 10 (50342003818983) box11391_13_gram6 box11391_13_gram7
private theorem box11391_13_gram5_checked : box11391_13_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram5_run box11391_13_gram5_left_eq box11391_13_gram5_right_eq box11391_13_gram6_checked box11391_13_gram7_checked

def box11391_13_gram3 : Tree 12 := .split 4 0x86a5746565bab5a6 5 11 (-134257400544973) box11391_13_gram4 box11391_13_gram5
private theorem box11391_13_gram3_checked : box11391_13_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram3_run box11391_13_gram3_left_eq box11391_13_gram3_right_eq box11391_13_gram4_checked box11391_13_gram5_checked

private def box11391_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6))).map Grid.toRows)
private def box11391_13_gram8_run0 : Option (Grid 12) := box11391_13_gram8_run0Rows.map Grid.ofRows
private theorem box11391_13_gram8_run0_eq : (box11391_13_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6)) = box11391_13_gram8_run0 := by decide +kernel

private theorem box11391_13_gram8_run : box11391_13_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6) = box11391_13_gram8_run0 :=
  box11391_13_gram8_run0_eq

private def box11391_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram8_run0 0 0 5 11 (-146702665551991) false).map Grid.toRows)
private def box11391_13_gram8_left : Option (Grid 12) := box11391_13_gram8_leftRows.map Grid.ofRows
private theorem box11391_13_gram8_left_eq : splitChild? row11391Orientation.signs box11391_13_gram8_run0 0 0 5 11 (-146702665551991) false = box11391_13_gram8_left := by decide +kernel

private def box11391_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram8_run0 0 0 5 11 (-146702665551991) true).map Grid.toRows)
private def box11391_13_gram8_right : Option (Grid 12) := box11391_13_gram8_rightRows.map Grid.ofRows
private theorem box11391_13_gram8_right_eq : splitChild? row11391Orientation.signs box11391_13_gram8_run0 0 0 5 11 (-146702665551991) true = box11391_13_gram8_right := by decide +kernel

private def box11391_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram8_left.bind (run row11391Orientation.signs 28 0x812082baa2b7b2a7b2a6a7967685a28576b282baa2b7b2a7a79686a5a785a285b875875397b276b265ba82ba53b7a2b697b582b5b875b275))).map Grid.toRows)
private def box11391_13_gram9_run0 : Option (Grid 12) := box11391_13_gram9_run0Rows.map Grid.ofRows
private theorem box11391_13_gram9_run0_eq : (box11391_13_gram8_left.bind (run row11391Orientation.signs 28 0x812082baa2b7b2a7b2a6a7967685a28576b282baa2b7b2a7a79686a5a785a285b875875397b276b265ba82ba53b7a2b697b582b5b875b275)) = box11391_13_gram9_run0 := by decide +kernel

private theorem box11391_13_gram9_run : box11391_13_gram8_left.bind (run row11391Orientation.signs 28 0x812082baa2b7b2a7b2a6a7967685a28576b282baa2b7b2a7a79686a5a785a285b875875397b276b265ba82ba53b7a2b697b582b5b875b275) = box11391_13_gram9_run0 :=
  box11391_13_gram9_run0_eq

def box11391_13_gram9 : Tree 12 := .close 28 0x812082baa2b7b2a7b2a6a7967685a28576b282baa2b7b2a7a79686a5a785a285b875875397b276b265ba82ba53b7a2b697b582b5b875b275
private theorem box11391_13_gram9_checked : box11391_13_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram9_run (by decide +kernel)

private def box11391_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram8_right.bind (run row11391Orientation.signs 1 0xb875))).map Grid.toRows)
private def box11391_13_gram10_run0 : Option (Grid 12) := box11391_13_gram10_run0Rows.map Grid.ofRows
private theorem box11391_13_gram10_run0_eq : (box11391_13_gram8_right.bind (run row11391Orientation.signs 1 0xb875)) = box11391_13_gram10_run0 := by decide +kernel

private theorem box11391_13_gram10_run : box11391_13_gram8_right.bind (run row11391Orientation.signs 1 0xb875) = box11391_13_gram10_run0 :=
  box11391_13_gram10_run0_eq

private def box11391_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram10_run0 0 0 5 10 (95661427252294) false).map Grid.toRows)
private def box11391_13_gram10_left : Option (Grid 12) := box11391_13_gram10_leftRows.map Grid.ofRows
private theorem box11391_13_gram10_left_eq : splitChild? row11391Orientation.signs box11391_13_gram10_run0 0 0 5 10 (95661427252294) false = box11391_13_gram10_left := by decide +kernel

private def box11391_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram10_run0 0 0 5 10 (95661427252294) true).map Grid.toRows)
private def box11391_13_gram10_right : Option (Grid 12) := box11391_13_gram10_rightRows.map Grid.ofRows
private theorem box11391_13_gram10_right_eq : splitChild? row11391Orientation.signs box11391_13_gram10_run0 0 0 5 10 (95661427252294) true = box11391_13_gram10_right := by decide +kernel

private def box11391_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram10_left.bind (run row11391Orientation.signs 5 0x857387baa7b5b8a5a785))).map Grid.toRows)
private def box11391_13_gram11_run0 : Option (Grid 12) := box11391_13_gram11_run0Rows.map Grid.ofRows
private theorem box11391_13_gram11_run0_eq : (box11391_13_gram10_left.bind (run row11391Orientation.signs 5 0x857387baa7b5b8a5a785)) = box11391_13_gram11_run0 := by decide +kernel

private theorem box11391_13_gram11_run : box11391_13_gram10_left.bind (run row11391Orientation.signs 5 0x857387baa7b5b8a5a785) = box11391_13_gram11_run0 :=
  box11391_13_gram11_run0_eq

def box11391_13_gram11 : Tree 12 := .close 5 0x857387baa7b5b8a5a785
private theorem box11391_13_gram11_checked : box11391_13_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram11_run (by decide +kernel)

private def box11391_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5))).map Grid.toRows)
private def box11391_13_gram12_run0 : Option (Grid 12) := box11391_13_gram12_run0Rows.map Grid.ofRows
private theorem box11391_13_gram12_run0_eq : (box11391_13_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5)) = box11391_13_gram12_run0 := by decide +kernel

private theorem box11391_13_gram12_run : box11391_13_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5) = box11391_13_gram12_run0 :=
  box11391_13_gram12_run0_eq

def box11391_13_gram12 : Tree 12 := .close 4 0x84a998b6b8a586a5
private theorem box11391_13_gram12_checked : box11391_13_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram12_run (by decide +kernel)

def box11391_13_gram10 : Tree 12 := .split 1 0xb875 5 10 (95661427252294) box11391_13_gram11 box11391_13_gram12
private theorem box11391_13_gram10_checked : box11391_13_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram10_run box11391_13_gram10_left_eq box11391_13_gram10_right_eq box11391_13_gram11_checked box11391_13_gram12_checked

def box11391_13_gram8 : Tree 12 := .split 3 0x95a665bab5a6 5 11 (-146702665551991) box11391_13_gram9 box11391_13_gram10
private theorem box11391_13_gram8_checked : box11391_13_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram8_run box11391_13_gram8_left_eq box11391_13_gram8_right_eq box11391_13_gram9_checked box11391_13_gram10_checked

def box11391_13_gram2 : Tree 12 := .split 2 0x875353b7 5 10 (73001715535639) box11391_13_gram3 box11391_13_gram8
private theorem box11391_13_gram2_checked : box11391_13_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram2_run box11391_13_gram2_left_eq box11391_13_gram2_right_eq box11391_13_gram3_checked box11391_13_gram8_checked

private theorem box11391_13_gram13_run : box11391_13_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_13_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_13_gram1_right

private def box11391_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram1_right 0 0 5 10 (73001715535639) false).map Grid.toRows)
private def box11391_13_gram13_left : Option (Grid 12) := box11391_13_gram13_leftRows.map Grid.ofRows
private theorem box11391_13_gram13_left_eq : splitChild? row11391Orientation.signs box11391_13_gram1_right 0 0 5 10 (73001715535639) false = box11391_13_gram13_left := by decide +kernel

private def box11391_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram1_right 0 0 5 10 (73001715535639) true).map Grid.toRows)
private def box11391_13_gram13_right : Option (Grid 12) := box11391_13_gram13_rightRows.map Grid.ofRows
private theorem box11391_13_gram13_right_eq : splitChild? row11391Orientation.signs box11391_13_gram1_right 0 0 5 10 (73001715535639) true = box11391_13_gram13_right := by decide +kernel

private def box11391_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram13_left.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_13_gram14_run0 : Option (Grid 12) := box11391_13_gram14_run0Rows.map Grid.ofRows
private theorem box11391_13_gram14_run0_eq : (box11391_13_gram13_left.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_13_gram14_run0 := by decide +kernel

private theorem box11391_13_gram14_run : box11391_13_gram13_left.bind (run row11391Orientation.signs 1 0x95ba) = box11391_13_gram14_run0 :=
  box11391_13_gram14_run0_eq

private def box11391_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram14_run0 0 0 5 11 (-68077412481250) false).map Grid.toRows)
private def box11391_13_gram14_left : Option (Grid 12) := box11391_13_gram14_leftRows.map Grid.ofRows
private theorem box11391_13_gram14_left_eq : splitChild? row11391Orientation.signs box11391_13_gram14_run0 0 0 5 11 (-68077412481250) false = box11391_13_gram14_left := by decide +kernel

private def box11391_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram14_run0 0 0 5 11 (-68077412481250) true).map Grid.toRows)
private def box11391_13_gram14_right : Option (Grid 12) := box11391_13_gram14_rightRows.map Grid.ofRows
private theorem box11391_13_gram14_right_eq : splitChild? row11391Orientation.signs box11391_13_gram14_run0 0 0 5 11 (-68077412481250) true = box11391_13_gram14_right := by decide +kernel

private def box11391_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba))).map Grid.toRows)
private def box11391_13_gram15_run0 : Option (Grid 12) := box11391_13_gram15_run0Rows.map Grid.ofRows
private theorem box11391_13_gram15_run0_eq : (box11391_13_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba)) = box11391_13_gram15_run0 := by decide +kernel

private theorem box11391_13_gram15_run : box11391_13_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba) = box11391_13_gram15_run0 :=
  box11391_13_gram15_run0_eq

private def box11391_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram15_run0 0 0 5 10 (50342003818983) false).map Grid.toRows)
private def box11391_13_gram15_left : Option (Grid 12) := box11391_13_gram15_leftRows.map Grid.ofRows
private theorem box11391_13_gram15_left_eq : splitChild? row11391Orientation.signs box11391_13_gram15_run0 0 0 5 10 (50342003818983) false = box11391_13_gram15_left := by decide +kernel

private def box11391_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram15_run0 0 0 5 10 (50342003818983) true).map Grid.toRows)
private def box11391_13_gram15_right : Option (Grid 12) := box11391_13_gram15_rightRows.map Grid.ofRows
private theorem box11391_13_gram15_right_eq : splitChild? row11391Orientation.signs box11391_13_gram15_run0 0 0 5 10 (50342003818983) true = box11391_13_gram15_right := by decide +kernel

private def box11391_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram15_left.bind (run row11391Orientation.signs 14 0x96a898a686bab8a6b89686a5b875873265ba86a998a6b8a586a582a5))).map Grid.toRows)
private def box11391_13_gram16_run0 : Option (Grid 12) := box11391_13_gram16_run0Rows.map Grid.ofRows
private theorem box11391_13_gram16_run0_eq : (box11391_13_gram15_left.bind (run row11391Orientation.signs 14 0x96a898a686bab8a6b89686a5b875873265ba86a998a6b8a586a582a5)) = box11391_13_gram16_run0 := by decide +kernel

private theorem box11391_13_gram16_run : box11391_13_gram15_left.bind (run row11391Orientation.signs 14 0x96a898a686bab8a6b89686a5b875873265ba86a998a6b8a586a582a5) = box11391_13_gram16_run0 :=
  box11391_13_gram16_run0_eq

def box11391_13_gram16 : Tree 12 := .close 14 0x96a898a686bab8a6b89686a5b875873265ba86a998a6b8a586a582a5
private theorem box11391_13_gram16_checked : box11391_13_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram16_run (by decide +kernel)

private def box11391_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram15_right.bind (run row11391Orientation.signs 32 0xb986b875879298ba86ba86a9b5a8b8a5b87598bab5a8b8a6b89698ba86a9b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5))).map Grid.toRows)
private def box11391_13_gram17_run0 : Option (Grid 12) := box11391_13_gram17_run0Rows.map Grid.ofRows
private theorem box11391_13_gram17_run0_eq : (box11391_13_gram15_right.bind (run row11391Orientation.signs 32 0xb986b875879298ba86ba86a9b5a8b8a5b87598bab5a8b8a6b89698ba86a9b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5)) = box11391_13_gram17_run0 := by decide +kernel

private def box11391_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram17_run0.bind (run row11391Orientation.signs 7 0xb986b875879298ba86ba86a9b5a8))).map Grid.toRows)
private def box11391_13_gram17_run32 : Option (Grid 12) := box11391_13_gram17_run32Rows.map Grid.ofRows
private theorem box11391_13_gram17_run32_eq : (box11391_13_gram17_run0.bind (run row11391Orientation.signs 7 0xb986b875879298ba86ba86a9b5a8)) = box11391_13_gram17_run32 := by decide +kernel

private theorem box11391_13_gram17_run : box11391_13_gram15_right.bind (run row11391Orientation.signs 39 0xb986b875879298ba86ba86a9b5a8b8a5b87598bab5a8b8a6b89698ba86a9b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5) = box11391_13_gram17_run32 :=
  run_from_eq row11391Orientation.signs 32 7 0xb986b875879298ba86ba86a9b5a8b8a5b87598bab5a8b8a6b89698ba86a9b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5 box11391_13_gram17_run0_eq (box11391_13_gram17_run32_eq)

def box11391_13_gram17 : Tree 12 := .close 39 0xb986b875879298ba86ba86a9b5a8b8a5b87598bab5a8b8a6b89698ba86a9b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5
private theorem box11391_13_gram17_checked : box11391_13_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram17_run (by decide +kernel)

def box11391_13_gram15 : Tree 12 := .split 3 0xa2b6b27665ba 5 10 (50342003818983) box11391_13_gram16 box11391_13_gram17
private theorem box11391_13_gram15_checked : box11391_13_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram15_run box11391_13_gram15_left_eq box11391_13_gram15_right_eq box11391_13_gram16_checked box11391_13_gram17_checked

private def box11391_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram14_right.bind (run row11391Orientation.signs 32 0x76b986a9b4a9a49897b698a682a576b986a997b6a2b698a6b27676b986a997b698a676b986a997b698a676b986a997b698a676b986a998a6a79686a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5))).map Grid.toRows)
private def box11391_13_gram18_run0 : Option (Grid 12) := box11391_13_gram18_run0Rows.map Grid.ofRows
private theorem box11391_13_gram18_run0_eq : (box11391_13_gram14_right.bind (run row11391Orientation.signs 32 0x76b986a9b4a9a49897b698a682a576b986a997b6a2b698a6b27676b986a997b698a676b986a997b698a676b986a997b698a676b986a998a6a79686a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5)) = box11391_13_gram18_run0 := by decide +kernel

private def box11391_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram18_run0.bind (run row11391Orientation.signs 15 0x76b986a9b4a9a49897b698a682a576b986a997b6a2b698a6b27676b986a9))).map Grid.toRows)
private def box11391_13_gram18_run32 : Option (Grid 12) := box11391_13_gram18_run32Rows.map Grid.ofRows
private theorem box11391_13_gram18_run32_eq : (box11391_13_gram18_run0.bind (run row11391Orientation.signs 15 0x76b986a9b4a9a49897b698a682a576b986a997b6a2b698a6b27676b986a9)) = box11391_13_gram18_run32 := by decide +kernel

private theorem box11391_13_gram18_run : box11391_13_gram14_right.bind (run row11391Orientation.signs 47 0x76b986a9b4a9a49897b698a682a576b986a997b6a2b698a6b27676b986a997b698a676b986a997b698a676b986a997b698a676b986a998a6a79686a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5) = box11391_13_gram18_run32 :=
  run_from_eq row11391Orientation.signs 32 15 0x76b986a9b4a9a49897b698a682a576b986a997b6a2b698a6b27676b986a997b698a676b986a997b698a676b986a997b698a676b986a998a6a79686a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5 box11391_13_gram18_run0_eq (box11391_13_gram18_run32_eq)

private def box11391_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram18_run32 0 0 5 10 (50342003818983) false).map Grid.toRows)
private def box11391_13_gram18_left : Option (Grid 12) := box11391_13_gram18_leftRows.map Grid.ofRows
private theorem box11391_13_gram18_left_eq : splitChild? row11391Orientation.signs box11391_13_gram18_run32 0 0 5 10 (50342003818983) false = box11391_13_gram18_left := by decide +kernel

private def box11391_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram18_run32 0 0 5 10 (50342003818983) true).map Grid.toRows)
private def box11391_13_gram18_right : Option (Grid 12) := box11391_13_gram18_rightRows.map Grid.ofRows
private theorem box11391_13_gram18_right_eq : splitChild? row11391Orientation.signs box11391_13_gram18_run32 0 0 5 10 (50342003818983) true = box11391_13_gram18_right := by decide +kernel

private def box11391_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram18_left.bind (run row11391Orientation.signs 15 0x92a8a2b698a6b285826586ba65ba86a965a8b8a698a6b896b8a586a582a5))).map Grid.toRows)
private def box11391_13_gram19_run0 : Option (Grid 12) := box11391_13_gram19_run0Rows.map Grid.ofRows
private theorem box11391_13_gram19_run0_eq : (box11391_13_gram18_left.bind (run row11391Orientation.signs 15 0x92a8a2b698a6b285826586ba65ba86a965a8b8a698a6b896b8a586a582a5)) = box11391_13_gram19_run0 := by decide +kernel

private theorem box11391_13_gram19_run : box11391_13_gram18_left.bind (run row11391Orientation.signs 15 0x92a8a2b698a6b285826586ba65ba86a965a8b8a698a6b896b8a586a582a5) = box11391_13_gram19_run0 :=
  box11391_13_gram19_run0_eq

def box11391_13_gram19 : Tree 12 := .close 15 0x92a8a2b698a6b285826586ba65ba86a965a8b8a698a6b896b8a586a582a5
private theorem box11391_13_gram19_checked : box11391_13_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram19_run (by decide +kernel)

private def box11391_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram18_right.bind (run row11391Orientation.signs 27 0xa8758765a5b265a276baa7b986a997b6a2b698a6b27686a5b2a5a785a265876497ba76ba65baa7b986a997b698a674b586a5a7858732))).map Grid.toRows)
private def box11391_13_gram20_run0 : Option (Grid 12) := box11391_13_gram20_run0Rows.map Grid.ofRows
private theorem box11391_13_gram20_run0_eq : (box11391_13_gram18_right.bind (run row11391Orientation.signs 27 0xa8758765a5b265a276baa7b986a997b6a2b698a6b27686a5b2a5a785a265876497ba76ba65baa7b986a997b698a674b586a5a7858732)) = box11391_13_gram20_run0 := by decide +kernel

private theorem box11391_13_gram20_run : box11391_13_gram18_right.bind (run row11391Orientation.signs 27 0xa8758765a5b265a276baa7b986a997b6a2b698a6b27686a5b2a5a785a265876497ba76ba65baa7b986a997b698a674b586a5a7858732) = box11391_13_gram20_run0 :=
  box11391_13_gram20_run0_eq

def box11391_13_gram20 : Tree 12 := .close 27 0xa8758765a5b265a276baa7b986a997b6a2b698a6b27686a5b2a5a785a265876497ba76ba65baa7b986a997b698a674b586a5a7858732
private theorem box11391_13_gram20_checked : box11391_13_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram20_run (by decide +kernel)

def box11391_13_gram18 : Tree 12 := .split 47 0x76b986a9b4a9a49897b698a682a576b986a997b6a2b698a6b27676b986a997b698a676b986a997b698a676b986a997b698a676b986a998a6a79686a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5 5 10 (50342003818983) box11391_13_gram19 box11391_13_gram20
private theorem box11391_13_gram18_checked : box11391_13_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram18_run box11391_13_gram18_left_eq box11391_13_gram18_right_eq box11391_13_gram19_checked box11391_13_gram20_checked

def box11391_13_gram14 : Tree 12 := .split 1 0x95ba 5 11 (-68077412481250) box11391_13_gram15 box11391_13_gram18
private theorem box11391_13_gram14_checked : box11391_13_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram14_run box11391_13_gram14_left_eq box11391_13_gram14_right_eq box11391_13_gram15_checked box11391_13_gram18_checked

private theorem box11391_13_gram21_run : box11391_13_gram13_right.bind (run row11391Orientation.signs 0 0x0) = box11391_13_gram13_right :=
  run_from_zero row11391Orientation.signs 0 box11391_13_gram13_right

private def box11391_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram13_right 0 0 5 11 (-68077412481250) false).map Grid.toRows)
private def box11391_13_gram21_left : Option (Grid 12) := box11391_13_gram21_leftRows.map Grid.ofRows
private theorem box11391_13_gram21_left_eq : splitChild? row11391Orientation.signs box11391_13_gram13_right 0 0 5 11 (-68077412481250) false = box11391_13_gram21_left := by decide +kernel

private def box11391_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram13_right 0 0 5 11 (-68077412481250) true).map Grid.toRows)
private def box11391_13_gram21_right : Option (Grid 12) := box11391_13_gram21_rightRows.map Grid.ofRows
private theorem box11391_13_gram21_right_eq : splitChild? row11391Orientation.signs box11391_13_gram13_right 0 0 5 11 (-68077412481250) true = box11391_13_gram21_right := by decide +kernel

private theorem box11391_13_gram22_run : box11391_13_gram21_left.bind (run row11391Orientation.signs 0 0x0) = box11391_13_gram21_left :=
  run_from_zero row11391Orientation.signs 0 box11391_13_gram21_left

private def box11391_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram21_left 0 0 5 10 (95661427252294) false).map Grid.toRows)
private def box11391_13_gram22_left : Option (Grid 12) := box11391_13_gram22_leftRows.map Grid.ofRows
private theorem box11391_13_gram22_left_eq : splitChild? row11391Orientation.signs box11391_13_gram21_left 0 0 5 10 (95661427252294) false = box11391_13_gram22_left := by decide +kernel

private def box11391_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram21_left 0 0 5 10 (95661427252294) true).map Grid.toRows)
private def box11391_13_gram22_right : Option (Grid 12) := box11391_13_gram22_rightRows.map Grid.ofRows
private theorem box11391_13_gram22_right_eq : splitChild? row11391Orientation.signs box11391_13_gram21_left 0 0 5 10 (95661427252294) true = box11391_13_gram22_right := by decide +kernel

private def box11391_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram22_left.bind (run row11391Orientation.signs 7 0xb37298a6b2a686a5a26595ba65ba))).map Grid.toRows)
private def box11391_13_gram23_run0 : Option (Grid 12) := box11391_13_gram23_run0Rows.map Grid.ofRows
private theorem box11391_13_gram23_run0_eq : (box11391_13_gram22_left.bind (run row11391Orientation.signs 7 0xb37298a6b2a686a5a26595ba65ba)) = box11391_13_gram23_run0 := by decide +kernel

private theorem box11391_13_gram23_run : box11391_13_gram22_left.bind (run row11391Orientation.signs 7 0xb37298a6b2a686a5a26595ba65ba) = box11391_13_gram23_run0 :=
  box11391_13_gram23_run0_eq

private def box11391_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram23_run0 0 0 5 11 (-88274972670711) false).map Grid.toRows)
private def box11391_13_gram23_left : Option (Grid 12) := box11391_13_gram23_leftRows.map Grid.ofRows
private theorem box11391_13_gram23_left_eq : splitChild? row11391Orientation.signs box11391_13_gram23_run0 0 0 5 11 (-88274972670711) false = box11391_13_gram23_left := by decide +kernel

private def box11391_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram23_run0 0 0 5 11 (-88274972670711) true).map Grid.toRows)
private def box11391_13_gram23_right : Option (Grid 12) := box11391_13_gram23_rightRows.map Grid.ofRows
private theorem box11391_13_gram23_right_eq : splitChild? row11391Orientation.signs box11391_13_gram23_run0 0 0 5 11 (-88274972670711) true = box11391_13_gram23_right := by decide +kernel

private def box11391_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram23_left.bind (run row11391Orientation.signs 8 0xb98686b5b8a586a5b875875365ba53b7))).map Grid.toRows)
private def box11391_13_gram24_run0 : Option (Grid 12) := box11391_13_gram24_run0Rows.map Grid.ofRows
private theorem box11391_13_gram24_run0_eq : (box11391_13_gram23_left.bind (run row11391Orientation.signs 8 0xb98686b5b8a586a5b875875365ba53b7)) = box11391_13_gram24_run0 := by decide +kernel

private theorem box11391_13_gram24_run : box11391_13_gram23_left.bind (run row11391Orientation.signs 8 0xb98686b5b8a586a5b875875365ba53b7) = box11391_13_gram24_run0 :=
  box11391_13_gram24_run0_eq

def box11391_13_gram24 : Tree 12 := .close 8 0xb98686b5b8a586a5b875875365ba53b7
private theorem box11391_13_gram24_checked : box11391_13_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram24_run (by decide +kernel)

private def box11391_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram23_right.bind (run row11391Orientation.signs 9 0xa5b7a796a785876476b9a7b597b574b5b495))).map Grid.toRows)
private def box11391_13_gram25_run0 : Option (Grid 12) := box11391_13_gram25_run0Rows.map Grid.ofRows
private theorem box11391_13_gram25_run0_eq : (box11391_13_gram23_right.bind (run row11391Orientation.signs 9 0xa5b7a796a785876476b9a7b597b574b5b495)) = box11391_13_gram25_run0 := by decide +kernel

private theorem box11391_13_gram25_run : box11391_13_gram23_right.bind (run row11391Orientation.signs 9 0xa5b7a796a785876476b9a7b597b574b5b495) = box11391_13_gram25_run0 :=
  box11391_13_gram25_run0_eq

def box11391_13_gram25 : Tree 12 := .close 9 0xa5b7a796a785876476b9a7b597b574b5b495
private theorem box11391_13_gram25_checked : box11391_13_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram25_run (by decide +kernel)

def box11391_13_gram23 : Tree 12 := .split 7 0xb37298a6b2a686a5a26595ba65ba 5 11 (-88274972670711) box11391_13_gram24 box11391_13_gram25
private theorem box11391_13_gram23_checked : box11391_13_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram23_run box11391_13_gram23_left_eq box11391_13_gram23_right_eq box11391_13_gram24_checked box11391_13_gram25_checked

private def box11391_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram22_right.bind (run row11391Orientation.signs 5 0x98a686a5875365ba53a8))).map Grid.toRows)
private def box11391_13_gram26_run0 : Option (Grid 12) := box11391_13_gram26_run0Rows.map Grid.ofRows
private theorem box11391_13_gram26_run0_eq : (box11391_13_gram22_right.bind (run row11391Orientation.signs 5 0x98a686a5875365ba53a8)) = box11391_13_gram26_run0 := by decide +kernel

private theorem box11391_13_gram26_run : box11391_13_gram22_right.bind (run row11391Orientation.signs 5 0x98a686a5875365ba53a8) = box11391_13_gram26_run0 :=
  box11391_13_gram26_run0_eq

private def box11391_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram26_run0 0 0 5 11 (-88274972670711) false).map Grid.toRows)
private def box11391_13_gram26_left : Option (Grid 12) := box11391_13_gram26_leftRows.map Grid.ofRows
private theorem box11391_13_gram26_left_eq : splitChild? row11391Orientation.signs box11391_13_gram26_run0 0 0 5 11 (-88274972670711) false = box11391_13_gram26_left := by decide +kernel

private def box11391_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram26_run0 0 0 5 11 (-88274972670711) true).map Grid.toRows)
private def box11391_13_gram26_right : Option (Grid 12) := box11391_13_gram26_rightRows.map Grid.ofRows
private theorem box11391_13_gram26_right_eq : splitChild? row11391Orientation.signs box11391_13_gram26_run0 0 0 5 11 (-88274972670711) true = box11391_13_gram26_right := by decide +kernel

private def box11391_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram26_left.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875))).map Grid.toRows)
private def box11391_13_gram27_run0 : Option (Grid 12) := box11391_13_gram27_run0Rows.map Grid.ofRows
private theorem box11391_13_gram27_run0_eq : (box11391_13_gram26_left.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875)) = box11391_13_gram27_run0 := by decide +kernel

private theorem box11391_13_gram27_run : box11391_13_gram26_left.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875) = box11391_13_gram27_run0 :=
  box11391_13_gram27_run0_eq

def box11391_13_gram27 : Tree 12 := .close 4 0xb89686b5b8a5b875
private theorem box11391_13_gram27_checked : box11391_13_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram27_run (by decide +kernel)

private def box11391_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram26_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_13_gram28_run0 : Option (Grid 12) := box11391_13_gram28_run0Rows.map Grid.ofRows
private theorem box11391_13_gram28_run0_eq : (box11391_13_gram26_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_13_gram28_run0 := by decide +kernel

private theorem box11391_13_gram28_run : box11391_13_gram26_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_13_gram28_run0 :=
  box11391_13_gram28_run0_eq

def box11391_13_gram28 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_13_gram28_checked : box11391_13_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram28_run (by decide +kernel)

def box11391_13_gram26 : Tree 12 := .split 5 0x98a686a5875365ba53a8 5 11 (-88274972670711) box11391_13_gram27 box11391_13_gram28
private theorem box11391_13_gram26_checked : box11391_13_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram26_run box11391_13_gram26_left_eq box11391_13_gram26_right_eq box11391_13_gram27_checked box11391_13_gram28_checked

def box11391_13_gram22 : Tree 12 := .split 0 0x0 5 10 (95661427252294) box11391_13_gram23 box11391_13_gram26
private theorem box11391_13_gram22_checked : box11391_13_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram22_run box11391_13_gram22_left_eq box11391_13_gram22_right_eq box11391_13_gram23_checked box11391_13_gram26_checked

private def box11391_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram21_right.bind (run row11391Orientation.signs 13 0xa2b6b27676b997b676b997b676b997b676b997b676b997b595ba))).map Grid.toRows)
private def box11391_13_gram29_run0 : Option (Grid 12) := box11391_13_gram29_run0Rows.map Grid.ofRows
private theorem box11391_13_gram29_run0_eq : (box11391_13_gram21_right.bind (run row11391Orientation.signs 13 0xa2b6b27676b997b676b997b676b997b676b997b676b997b595ba)) = box11391_13_gram29_run0 := by decide +kernel

private theorem box11391_13_gram29_run : box11391_13_gram21_right.bind (run row11391Orientation.signs 13 0xa2b6b27676b997b676b997b676b997b676b997b676b997b595ba) = box11391_13_gram29_run0 :=
  box11391_13_gram29_run0_eq

private def box11391_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram29_run0 0 0 5 10 (95661427252294) false).map Grid.toRows)
private def box11391_13_gram29_left : Option (Grid 12) := box11391_13_gram29_leftRows.map Grid.ofRows
private theorem box11391_13_gram29_left_eq : splitChild? row11391Orientation.signs box11391_13_gram29_run0 0 0 5 10 (95661427252294) false = box11391_13_gram29_left := by decide +kernel

private def box11391_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram29_run0 0 0 5 10 (95661427252294) true).map Grid.toRows)
private def box11391_13_gram29_right : Option (Grid 12) := box11391_13_gram29_rightRows.map Grid.ofRows
private theorem box11391_13_gram29_right_eq : splitChild? row11391Orientation.signs box11391_13_gram29_run0 0 0 5 10 (95661427252294) true = box11391_13_gram29_right := by decide +kernel

private def box11391_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram29_left.bind (run row11391Orientation.signs 31 0xa2b7b27672a5a78587a276baa7b976b997b6a2b6b276b2a582a597a2a79276b997b6a2b692b6b27697b5b2a5a785a265873295ba65ba76b997b6a7b582a5))).map Grid.toRows)
private def box11391_13_gram30_run0 : Option (Grid 12) := box11391_13_gram30_run0Rows.map Grid.ofRows
private theorem box11391_13_gram30_run0_eq : (box11391_13_gram29_left.bind (run row11391Orientation.signs 31 0xa2b7b27672a5a78587a276baa7b976b997b6a2b6b276b2a582a597a2a79276b997b6a2b692b6b27697b5b2a5a785a265873295ba65ba76b997b6a7b582a5)) = box11391_13_gram30_run0 := by decide +kernel

private theorem box11391_13_gram30_run : box11391_13_gram29_left.bind (run row11391Orientation.signs 31 0xa2b7b27672a5a78587a276baa7b976b997b6a2b6b276b2a582a597a2a79276b997b6a2b692b6b27697b5b2a5a785a265873295ba65ba76b997b6a7b582a5) = box11391_13_gram30_run0 :=
  box11391_13_gram30_run0_eq

def box11391_13_gram30 : Tree 12 := .close 31 0xa2b7b27672a5a78587a276baa7b976b997b6a2b6b276b2a582a597a2a79276b997b6a2b692b6b27697b5b2a5a785a265873295ba65ba76b997b6a7b582a5
private theorem box11391_13_gram30_checked : box11391_13_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram30_run (by decide +kernel)

private def box11391_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram29_right.bind (run row11391Orientation.signs 27 0x97b697ba76baa7b997b6a78597a287a2a79276b997b6a2b6b2a582a597a2a792a2b692b697b5b2a5a785a265875395ba65ba53a8a7b5))).map Grid.toRows)
private def box11391_13_gram31_run0 : Option (Grid 12) := box11391_13_gram31_run0Rows.map Grid.ofRows
private theorem box11391_13_gram31_run0_eq : (box11391_13_gram29_right.bind (run row11391Orientation.signs 27 0x97b697ba76baa7b997b6a78597a287a2a79276b997b6a2b6b2a582a597a2a792a2b692b697b5b2a5a785a265875395ba65ba53a8a7b5)) = box11391_13_gram31_run0 := by decide +kernel

private theorem box11391_13_gram31_run : box11391_13_gram29_right.bind (run row11391Orientation.signs 27 0x97b697ba76baa7b997b6a78597a287a2a79276b997b6a2b6b2a582a597a2a792a2b692b697b5b2a5a785a265875395ba65ba53a8a7b5) = box11391_13_gram31_run0 :=
  box11391_13_gram31_run0_eq

def box11391_13_gram31 : Tree 12 := .close 27 0x97b697ba76baa7b997b6a78597a287a2a79276b997b6a2b6b2a582a597a2a792a2b692b697b5b2a5a785a265875395ba65ba53a8a7b5
private theorem box11391_13_gram31_checked : box11391_13_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram31_run (by decide +kernel)

def box11391_13_gram29 : Tree 12 := .split 13 0xa2b6b27676b997b676b997b676b997b676b997b676b997b595ba 5 10 (95661427252294) box11391_13_gram30 box11391_13_gram31
private theorem box11391_13_gram29_checked : box11391_13_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram29_run box11391_13_gram29_left_eq box11391_13_gram29_right_eq box11391_13_gram30_checked box11391_13_gram31_checked

def box11391_13_gram21 : Tree 12 := .split 0 0x0 5 11 (-68077412481250) box11391_13_gram22 box11391_13_gram29
private theorem box11391_13_gram21_checked : box11391_13_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram21_run box11391_13_gram21_left_eq box11391_13_gram21_right_eq box11391_13_gram22_checked box11391_13_gram29_checked

def box11391_13_gram13 : Tree 12 := .split 0 0x0 5 10 (73001715535639) box11391_13_gram14 box11391_13_gram21
private theorem box11391_13_gram13_checked : box11391_13_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram13_run box11391_13_gram13_left_eq box11391_13_gram13_right_eq box11391_13_gram14_checked box11391_13_gram21_checked

def box11391_13_gram1 : Tree 12 := .split 0 0x0 5 11 (-108472532860172) box11391_13_gram2 box11391_13_gram13
private theorem box11391_13_gram1_checked : box11391_13_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram1_run box11391_13_gram1_left_eq box11391_13_gram1_right_eq box11391_13_gram2_checked box11391_13_gram13_checked

private def box11391_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8))).map Grid.toRows)
private def box11391_13_gram32_run0 : Option (Grid 12) := box11391_13_gram32_run0Rows.map Grid.ofRows
private theorem box11391_13_gram32_run0_eq : (box11391_13_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8)) = box11391_13_gram32_run0 := by decide +kernel

private theorem box11391_13_gram32_run : box11391_13_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8) = box11391_13_gram32_run0 :=
  box11391_13_gram32_run0_eq

private def box11391_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram32_run0 0 0 5 11 (-118321138968951) false).map Grid.toRows)
private def box11391_13_gram32_left : Option (Grid 12) := box11391_13_gram32_leftRows.map Grid.ofRows
private theorem box11391_13_gram32_left_eq : splitChild? row11391Orientation.signs box11391_13_gram32_run0 0 0 5 11 (-118321138968951) false = box11391_13_gram32_left := by decide +kernel

private def box11391_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram32_run0 0 0 5 11 (-118321138968951) true).map Grid.toRows)
private def box11391_13_gram32_right : Option (Grid 12) := box11391_13_gram32_rightRows.map Grid.ofRows
private theorem box11391_13_gram32_right_eq : splitChild? row11391Orientation.signs box11391_13_gram32_run0 0 0 5 11 (-118321138968951) true = box11391_13_gram32_right := by decide +kernel

private theorem box11391_13_gram33_run : box11391_13_gram32_left.bind (run row11391Orientation.signs 0 0x0) = box11391_13_gram32_left :=
  run_from_zero row11391Orientation.signs 0 box11391_13_gram32_left

private def box11391_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram32_left 0 0 5 10 (163640562402261) false).map Grid.toRows)
private def box11391_13_gram33_left : Option (Grid 12) := box11391_13_gram33_leftRows.map Grid.ofRows
private theorem box11391_13_gram33_left_eq : splitChild? row11391Orientation.signs box11391_13_gram32_left 0 0 5 10 (163640562402261) false = box11391_13_gram33_left := by decide +kernel

private def box11391_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram32_left 0 0 5 10 (163640562402261) true).map Grid.toRows)
private def box11391_13_gram33_right : Option (Grid 12) := box11391_13_gram33_rightRows.map Grid.ofRows
private theorem box11391_13_gram33_right_eq : splitChild? row11391Orientation.signs box11391_13_gram32_left 0 0 5 10 (163640562402261) true = box11391_13_gram33_right := by decide +kernel

private def box11391_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram33_left.bind (run row11391Orientation.signs 2 0xb5a682a5))).map Grid.toRows)
private def box11391_13_gram34_run0 : Option (Grid 12) := box11391_13_gram34_run0Rows.map Grid.ofRows
private theorem box11391_13_gram34_run0_eq : (box11391_13_gram33_left.bind (run row11391Orientation.signs 2 0xb5a682a5)) = box11391_13_gram34_run0 := by decide +kernel

private theorem box11391_13_gram34_run : box11391_13_gram33_left.bind (run row11391Orientation.signs 2 0xb5a682a5) = box11391_13_gram34_run0 :=
  box11391_13_gram34_run0_eq

private def box11391_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram34_run0 0 0 5 11 (-161930420181425) false).map Grid.toRows)
private def box11391_13_gram34_left : Option (Grid 12) := box11391_13_gram34_leftRows.map Grid.ofRows
private theorem box11391_13_gram34_left_eq : splitChild? row11391Orientation.signs box11391_13_gram34_run0 0 0 5 11 (-161930420181425) false = box11391_13_gram34_left := by decide +kernel

private def box11391_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram34_run0 0 0 5 11 (-161930420181425) true).map Grid.toRows)
private def box11391_13_gram34_right : Option (Grid 12) := box11391_13_gram34_rightRows.map Grid.ofRows
private theorem box11391_13_gram34_right_eq : splitChild? row11391Orientation.signs box11391_13_gram34_run0 0 0 5 11 (-161930420181425) true = box11391_13_gram34_right := by decide +kernel

private def box11391_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram34_left.bind (run row11391Orientation.signs 6 0xb2a8b2a6a2b582b5b875b275))).map Grid.toRows)
private def box11391_13_gram35_run0 : Option (Grid 12) := box11391_13_gram35_run0Rows.map Grid.ofRows
private theorem box11391_13_gram35_run0_eq : (box11391_13_gram34_left.bind (run row11391Orientation.signs 6 0xb2a8b2a6a2b582b5b875b275)) = box11391_13_gram35_run0 := by decide +kernel

private theorem box11391_13_gram35_run : box11391_13_gram34_left.bind (run row11391Orientation.signs 6 0xb2a8b2a6a2b582b5b875b275) = box11391_13_gram35_run0 :=
  box11391_13_gram35_run0_eq

def box11391_13_gram35 : Tree 12 := .close 6 0xb2a8b2a6a2b582b5b875b275
private theorem box11391_13_gram35_checked : box11391_13_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram35_run (by decide +kernel)

private def box11391_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram34_right.bind (run row11391Orientation.signs 4 0x74b582b5b285b875))).map Grid.toRows)
private def box11391_13_gram36_run0 : Option (Grid 12) := box11391_13_gram36_run0Rows.map Grid.ofRows
private theorem box11391_13_gram36_run0_eq : (box11391_13_gram34_right.bind (run row11391Orientation.signs 4 0x74b582b5b285b875)) = box11391_13_gram36_run0 := by decide +kernel

private theorem box11391_13_gram36_run : box11391_13_gram34_right.bind (run row11391Orientation.signs 4 0x74b582b5b285b875) = box11391_13_gram36_run0 :=
  box11391_13_gram36_run0_eq

private def box11391_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram36_run0 0 0 5 10 (140980850685605) false).map Grid.toRows)
private def box11391_13_gram36_left : Option (Grid 12) := box11391_13_gram36_leftRows.map Grid.ofRows
private theorem box11391_13_gram36_left_eq : splitChild? row11391Orientation.signs box11391_13_gram36_run0 0 0 5 10 (140980850685605) false = box11391_13_gram36_left := by decide +kernel

private def box11391_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram36_run0 0 0 5 10 (140980850685605) true).map Grid.toRows)
private def box11391_13_gram36_right : Option (Grid 12) := box11391_13_gram36_rightRows.map Grid.ofRows
private theorem box11391_13_gram36_right_eq : splitChild? row11391Orientation.signs box11391_13_gram36_run0 0 0 5 10 (140980850685605) true = box11391_13_gram36_right := by decide +kernel

private def box11391_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram36_left.bind (run row11391Orientation.signs 7 0xa4b7b4a7b475a475a7b574a5a785))).map Grid.toRows)
private def box11391_13_gram37_run0 : Option (Grid 12) := box11391_13_gram37_run0Rows.map Grid.ofRows
private theorem box11391_13_gram37_run0_eq : (box11391_13_gram36_left.bind (run row11391Orientation.signs 7 0xa4b7b4a7b475a475a7b574a5a785)) = box11391_13_gram37_run0 := by decide +kernel

private theorem box11391_13_gram37_run : box11391_13_gram36_left.bind (run row11391Orientation.signs 7 0xa4b7b4a7b475a475a7b574a5a785) = box11391_13_gram37_run0 :=
  box11391_13_gram37_run0_eq

def box11391_13_gram37 : Tree 12 := .close 7 0xa4b7b4a7b475a475a7b574a5a785
private theorem box11391_13_gram37_checked : box11391_13_gram37.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram37_run (by decide +kernel)

private def box11391_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram36_right.bind (run row11391Orientation.signs 7 0x7281218082baa2b8b2a682a5a285))).map Grid.toRows)
private def box11391_13_gram38_run0 : Option (Grid 12) := box11391_13_gram38_run0Rows.map Grid.ofRows
private theorem box11391_13_gram38_run0_eq : (box11391_13_gram36_right.bind (run row11391Orientation.signs 7 0x7281218082baa2b8b2a682a5a285)) = box11391_13_gram38_run0 := by decide +kernel

private theorem box11391_13_gram38_run : box11391_13_gram36_right.bind (run row11391Orientation.signs 7 0x7281218082baa2b8b2a682a5a285) = box11391_13_gram38_run0 :=
  box11391_13_gram38_run0_eq

def box11391_13_gram38 : Tree 12 := .close 7 0x7281218082baa2b8b2a682a5a285
private theorem box11391_13_gram38_checked : box11391_13_gram38.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram38_run (by decide +kernel)

def box11391_13_gram36 : Tree 12 := .split 4 0x74b582b5b285b875 5 10 (140980850685605) box11391_13_gram37 box11391_13_gram38
private theorem box11391_13_gram36_checked : box11391_13_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram36_run box11391_13_gram36_left_eq box11391_13_gram36_right_eq box11391_13_gram37_checked box11391_13_gram38_checked

def box11391_13_gram34 : Tree 12 := .split 2 0xb5a682a5 5 11 (-161930420181425) box11391_13_gram35 box11391_13_gram36
private theorem box11391_13_gram34_checked : box11391_13_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram34_run box11391_13_gram34_left_eq box11391_13_gram34_right_eq box11391_13_gram35_checked box11391_13_gram36_checked

private def box11391_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram33_right.bind (run row11391Orientation.signs 6 0x704174baa4b6b4a574a5a785))).map Grid.toRows)
private def box11391_13_gram39_run0 : Option (Grid 12) := box11391_13_gram39_run0Rows.map Grid.ofRows
private theorem box11391_13_gram39_run0_eq : (box11391_13_gram33_right.bind (run row11391Orientation.signs 6 0x704174baa4b6b4a574a5a785)) = box11391_13_gram39_run0 := by decide +kernel

private theorem box11391_13_gram39_run : box11391_13_gram33_right.bind (run row11391Orientation.signs 6 0x704174baa4b6b4a574a5a785) = box11391_13_gram39_run0 :=
  box11391_13_gram39_run0_eq

def box11391_13_gram39 : Tree 12 := .close 6 0x704174baa4b6b4a574a5a785
private theorem box11391_13_gram39_checked : box11391_13_gram39.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram39_run (by decide +kernel)

def box11391_13_gram33 : Tree 12 := .split 0 0x0 5 10 (163640562402261) box11391_13_gram34 box11391_13_gram39
private theorem box11391_13_gram33_checked : box11391_13_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram33_run box11391_13_gram33_left_eq box11391_13_gram33_right_eq box11391_13_gram34_checked box11391_13_gram39_checked

private theorem box11391_13_gram40_run : box11391_13_gram32_right.bind (run row11391Orientation.signs 0 0x0) = box11391_13_gram32_right :=
  run_from_zero row11391Orientation.signs 0 box11391_13_gram32_right

private def box11391_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram32_right 0 0 5 11 (-73001715535640) false).map Grid.toRows)
private def box11391_13_gram40_left : Option (Grid 12) := box11391_13_gram40_leftRows.map Grid.ofRows
private theorem box11391_13_gram40_left_eq : splitChild? row11391Orientation.signs box11391_13_gram32_right 0 0 5 11 (-73001715535640) false = box11391_13_gram40_left := by decide +kernel

private def box11391_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram32_right 0 0 5 11 (-73001715535640) true).map Grid.toRows)
private def box11391_13_gram40_right : Option (Grid 12) := box11391_13_gram40_rightRows.map Grid.ofRows
private theorem box11391_13_gram40_right_eq : splitChild? row11391Orientation.signs box11391_13_gram32_right 0 0 5 11 (-73001715535640) true = box11391_13_gram40_right := by decide +kernel

private def box11391_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram40_left.bind (run row11391Orientation.signs 5 0xb27697b595baa5b965b9))).map Grid.toRows)
private def box11391_13_gram41_run0 : Option (Grid 12) := box11391_13_gram41_run0Rows.map Grid.ofRows
private theorem box11391_13_gram41_run0_eq : (box11391_13_gram40_left.bind (run row11391Orientation.signs 5 0xb27697b595baa5b965b9)) = box11391_13_gram41_run0 := by decide +kernel

private theorem box11391_13_gram41_run : box11391_13_gram40_left.bind (run row11391Orientation.signs 5 0xb27697b595baa5b965b9) = box11391_13_gram41_run0 :=
  box11391_13_gram41_run0_eq

private def box11391_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram41_run0 0 0 5 10 (151626968606380) false).map Grid.toRows)
private def box11391_13_gram41_left : Option (Grid 12) := box11391_13_gram41_leftRows.map Grid.ofRows
private theorem box11391_13_gram41_left_eq : splitChild? row11391Orientation.signs box11391_13_gram41_run0 0 0 5 10 (151626968606380) false = box11391_13_gram41_left := by decide +kernel

private def box11391_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram41_run0 0 0 5 10 (151626968606380) true).map Grid.toRows)
private def box11391_13_gram41_right : Option (Grid 12) := box11391_13_gram41_rightRows.map Grid.ofRows
private theorem box11391_13_gram41_right_eq : splitChild? row11391Orientation.signs box11391_13_gram41_run0 0 0 5 10 (151626968606380) true = box11391_13_gram41_right := by decide +kernel

private def box11391_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram41_left.bind (run row11391Orientation.signs 2 0x86a565ba))).map Grid.toRows)
private def box11391_13_gram42_run0 : Option (Grid 12) := box11391_13_gram42_run0Rows.map Grid.ofRows
private theorem box11391_13_gram42_run0_eq : (box11391_13_gram41_left.bind (run row11391Orientation.signs 2 0x86a565ba)) = box11391_13_gram42_run0 := by decide +kernel

private theorem box11391_13_gram42_run : box11391_13_gram41_left.bind (run row11391Orientation.signs 2 0x86a565ba) = box11391_13_gram42_run0 :=
  box11391_13_gram42_run0_eq

private def box11391_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram42_run0 0 0 5 11 (-95661427252296) false).map Grid.toRows)
private def box11391_13_gram42_left : Option (Grid 12) := box11391_13_gram42_leftRows.map Grid.ofRows
private theorem box11391_13_gram42_left_eq : splitChild? row11391Orientation.signs box11391_13_gram42_run0 0 0 5 11 (-95661427252296) false = box11391_13_gram42_left := by decide +kernel

private def box11391_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram42_run0 0 0 5 11 (-95661427252296) true).map Grid.toRows)
private def box11391_13_gram42_right : Option (Grid 12) := box11391_13_gram42_rightRows.map Grid.ofRows
private theorem box11391_13_gram42_right_eq : splitChild? row11391Orientation.signs box11391_13_gram42_run0 0 0 5 11 (-95661427252296) true = box11391_13_gram42_right := by decide +kernel

private def box11391_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram42_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_13_gram43_run0 : Option (Grid 12) := box11391_13_gram43_run0Rows.map Grid.ofRows
private theorem box11391_13_gram43_run0_eq : (box11391_13_gram42_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_13_gram43_run0 := by decide +kernel

private theorem box11391_13_gram43_run : box11391_13_gram42_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_13_gram43_run0 :=
  box11391_13_gram43_run0_eq

def box11391_13_gram43 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_13_gram43_checked : box11391_13_gram43.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram43_run (by decide +kernel)

private def box11391_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram42_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_13_gram44_run0 : Option (Grid 12) := box11391_13_gram44_run0Rows.map Grid.ofRows
private theorem box11391_13_gram44_run0_eq : (box11391_13_gram42_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_13_gram44_run0 := by decide +kernel

private theorem box11391_13_gram44_run : box11391_13_gram42_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_13_gram44_run0 :=
  box11391_13_gram44_run0_eq

def box11391_13_gram44 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_13_gram44_checked : box11391_13_gram44.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram44_run (by decide +kernel)

def box11391_13_gram42 : Tree 12 := .split 2 0x86a565ba 5 11 (-95661427252296) box11391_13_gram43 box11391_13_gram44
private theorem box11391_13_gram42_checked : box11391_13_gram42.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram42_run box11391_13_gram42_left_eq box11391_13_gram42_right_eq box11391_13_gram43_checked box11391_13_gram44_checked

private def box11391_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram41_right.bind (run row11391Orientation.signs 20 0x54bab5a9b4a9a5b8a4b8b4a8b896b8759875b47598a486a497b295bab2a686a574a5a295a785a485))).map Grid.toRows)
private def box11391_13_gram45_run0 : Option (Grid 12) := box11391_13_gram45_run0Rows.map Grid.ofRows
private theorem box11391_13_gram45_run0_eq : (box11391_13_gram41_right.bind (run row11391Orientation.signs 20 0x54bab5a9b4a9a5b8a4b8b4a8b896b8759875b47598a486a497b295bab2a686a574a5a295a785a485)) = box11391_13_gram45_run0 := by decide +kernel

private theorem box11391_13_gram45_run : box11391_13_gram41_right.bind (run row11391Orientation.signs 20 0x54bab5a9b4a9a5b8a4b8b4a8b896b8759875b47598a486a497b295bab2a686a574a5a295a785a485) = box11391_13_gram45_run0 :=
  box11391_13_gram45_run0_eq

def box11391_13_gram45 : Tree 12 := .close 20 0x54bab5a9b4a9a5b8a4b8b4a8b896b8759875b47598a486a497b295bab2a686a574a5a295a785a485
private theorem box11391_13_gram45_checked : box11391_13_gram45.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram45_run (by decide +kernel)

def box11391_13_gram41 : Tree 12 := .split 5 0xb27697b595baa5b965b9 5 10 (151626968606380) box11391_13_gram42 box11391_13_gram45
private theorem box11391_13_gram41_checked : box11391_13_gram41.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box11391_13_gram41_run box11391_13_gram41_left_eq box11391_13_gram41_right_eq box11391_13_gram42_checked box11391_13_gram45_checked

private def box11391_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram40_right.bind (run row11391Orientation.signs 8 0xa2b692b6b276b295768595ba65baa5b9))).map Grid.toRows)
private def box11391_13_gram46_run0 : Option (Grid 12) := box11391_13_gram46_run0Rows.map Grid.ofRows
private theorem box11391_13_gram46_run0_eq : (box11391_13_gram40_right.bind (run row11391Orientation.signs 8 0xa2b692b6b276b295768595ba65baa5b9)) = box11391_13_gram46_run0 := by decide +kernel

private theorem box11391_13_gram46_run : box11391_13_gram40_right.bind (run row11391Orientation.signs 8 0xa2b692b6b276b295768595ba65baa5b9) = box11391_13_gram46_run0 :=
  box11391_13_gram46_run0_eq

private def box11391_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram46_run0 0 0 5 11 (-50342003818984) false).map Grid.toRows)
private def box11391_13_gram46_left : Option (Grid 12) := box11391_13_gram46_leftRows.map Grid.ofRows
private theorem box11391_13_gram46_left_eq : splitChild? row11391Orientation.signs box11391_13_gram46_run0 0 0 5 11 (-50342003818984) false = box11391_13_gram46_left := by decide +kernel

private def box11391_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_13_gram46_run0 0 0 5 11 (-50342003818984) true).map Grid.toRows)
private def box11391_13_gram46_right : Option (Grid 12) := box11391_13_gram46_rightRows.map Grid.ofRows
private theorem box11391_13_gram46_right_eq : splitChild? row11391Orientation.signs box11391_13_gram46_run0 0 0 5 11 (-50342003818984) true = box11391_13_gram46_right := by decide +kernel

private def box11391_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram46_left.bind (run row11391Orientation.signs 6 0xba85b8a2b852b2a882a5b875))).map Grid.toRows)
private def box11391_13_gram47_run0 : Option (Grid 12) := box11391_13_gram47_run0Rows.map Grid.ofRows
private theorem box11391_13_gram47_run0_eq : (box11391_13_gram46_left.bind (run row11391Orientation.signs 6 0xba85b8a2b852b2a882a5b875)) = box11391_13_gram47_run0 := by decide +kernel

private theorem box11391_13_gram47_run : box11391_13_gram46_left.bind (run row11391Orientation.signs 6 0xba85b8a2b852b2a882a5b875) = box11391_13_gram47_run0 :=
  box11391_13_gram47_run0_eq

def box11391_13_gram47 : Tree 12 := .close 6 0xba85b8a2b852b2a882a5b875
private theorem box11391_13_gram47_checked : box11391_13_gram47.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box11391_13_gram47_run (by decide +kernel)

private def box11391_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram46_right.bind (run row11391Orientation.signs 32 0x72812130321072baa7b93298218797b6a2b692b672b6b27698b5b8a587a582a5b2958295a78593548143b8a29372437195baa7b976b9a5b997b6a2b692b6b276a7b597b576b574b582a5b495b295b875))).map Grid.toRows)
private def box11391_13_gram48_run0 : Option (Grid 12) := box11391_13_gram48_run0Rows.map Grid.ofRows
private theorem box11391_13_gram48_run0_eq : (box11391_13_gram46_right.bind (run row11391Orientation.signs 32 0x72812130321072baa7b93298218797b6a2b692b672b6b27698b5b8a587a582a5b2958295a78593548143b8a29372437195baa7b976b9a5b997b6a2b692b6b276a7b597b576b574b582a5b495b295b875)) = box11391_13_gram48_run0 := by decide +kernel

private def box11391_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_13_gram48_run0.bind (run row11391Orientation.signs 8 0x72812130321072baa7b93298218797b6))).map Grid.toRows)
private def box11391_13_gram48_run32 : Option (Grid 12) := box11391_13_gram48_run32Rows.map Grid.ofRows
private theorem box11391_13_gram48_run32_eq : (box11391_13_gram48_run0.bind (run row11391Orientation.signs 8 0x72812130321072baa7b93298218797b6)) = box11391_13_gram48_run32 := by decide +kernel

private theorem box11391_13_gram48_run : box11391_13_gram46_right.bind (run row11391Orientation.signs 40 0x72812130321072baa7b93298218797b6a2b692b672b6b27698b5b8a587a582a5b2958295a78593548143b8a29372437195baa7b976b9a5b997b6a2b692b6b276a7b597b576b574b582a5b495b295b875) = box11391_13_gram48_run32 :=
  run_from_eq row11391Orientation.signs 32 8 0x72812130321072baa7b93298218797b6a2b692b672b6b27698b5b8a587a582a5b2958295a78593548143b8a29372437195baa7b976b9a5b997b6a2b692b6b276a7b597b576b574b582a5b495b295b875 box11391_13_gram48_run0_eq (box11391_13_gram48_run32_eq)

def box11391_13_gram48 : Tree 12 := .close 40 0x72812130321072baa7b93298218797b6a2b692b672b6b27698b5b8a587a582a5b2958295a78593548143b8a29372437195baa7b976b9a5b997b6a2b692b6b276a7b597b576b574b582a5b495b295b875
private theorem box11391_13_gram48_checked : box11391_13_gram48.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box11391_13_gram48_run (by decide +kernel)

def box11391_13_gram46 : Tree 12 := .split 8 0xa2b692b6b276b295768595ba65baa5b9 5 11 (-50342003818984) box11391_13_gram47 box11391_13_gram48
private theorem box11391_13_gram46_checked : box11391_13_gram46.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram46_run box11391_13_gram46_left_eq box11391_13_gram46_right_eq box11391_13_gram47_checked box11391_13_gram48_checked

def box11391_13_gram40 : Tree 12 := .split 0 0x0 5 11 (-73001715535640) box11391_13_gram41 box11391_13_gram46
private theorem box11391_13_gram40_checked : box11391_13_gram40.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram40_run box11391_13_gram40_left_eq box11391_13_gram40_right_eq box11391_13_gram41_checked box11391_13_gram46_checked

def box11391_13_gram32 : Tree 12 := .split 2 0x875353a8 5 11 (-118321138968951) box11391_13_gram33 box11391_13_gram40
private theorem box11391_13_gram32_checked : box11391_13_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_13_gram32_run box11391_13_gram32_left_eq box11391_13_gram32_right_eq box11391_13_gram33_checked box11391_13_gram40_checked

def box11391_13_gram0 : Tree 12 := .split 5 0x2130a3848143b3723270 5 10 (118321138968950) box11391_13_gram1 box11391_13_gram32
private theorem box11391_13_gram0_checked : box11391_13_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_13_start = true :=
  Tree.checkToFrom_split_eq box11391_13_gram0_run box11391_13_gram0_left_eq box11391_13_gram0_right_eq box11391_13_gram1_checked box11391_13_gram32_checked

def box11391_13 : CoherenceTree 12 := .box box11391_13_gram0

theorem box11391_13_checked : box11391_13.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11391_13_gram0)
    box11391_13_start_eq box11391_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
