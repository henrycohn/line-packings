module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11391_14_start : Option (Grid 12) := box11391_14_startRows.map Grid.ofRows
private theorem box11391_14_start_eq : (some (angleStart row11391Pattern row11391Cuts (208959985835573, 209329421742506))) = box11391_14_start := by decide +kernel

private def box11391_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_start.bind (run row11391Orientation.signs 4 0x81433270a384b372))).map Grid.toRows)
private def box11391_14_gram0_run0 : Option (Grid 12) := box11391_14_gram0_run0Rows.map Grid.ofRows
private theorem box11391_14_gram0_run0_eq : (box11391_14_start.bind (run row11391Orientation.signs 4 0x81433270a384b372)) = box11391_14_gram0_run0 := by decide +kernel

private theorem box11391_14_gram0_run : box11391_14_start.bind (run row11391Orientation.signs 4 0x81433270a384b372) = box11391_14_gram0_run0 :=
  box11391_14_gram0_run0_eq

private def box11391_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram0_run0 0 0 5 10 (119053892000608) false).map Grid.toRows)
private def box11391_14_gram0_left : Option (Grid 12) := box11391_14_gram0_leftRows.map Grid.ofRows
private theorem box11391_14_gram0_left_eq : splitChild? row11391Orientation.signs box11391_14_gram0_run0 0 0 5 10 (119053892000608) false = box11391_14_gram0_left := by decide +kernel

private def box11391_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram0_run0 0 0 5 10 (119053892000608) true).map Grid.toRows)
private def box11391_14_gram0_right : Option (Grid 12) := box11391_14_gram0_rightRows.map Grid.ofRows
private theorem box11391_14_gram0_right_eq : splitChild? row11391Orientation.signs box11391_14_gram0_run0 0 0 5 10 (119053892000608) true = box11391_14_gram0_right := by decide +kernel

private def box11391_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram0_left.bind (run row11391Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box11391_14_gram1_run0 : Option (Grid 12) := box11391_14_gram1_run0Rows.map Grid.ofRows
private theorem box11391_14_gram1_run0_eq : (box11391_14_gram0_left.bind (run row11391Orientation.signs 1 0xb5a6)) = box11391_14_gram1_run0 := by decide +kernel

private theorem box11391_14_gram1_run : box11391_14_gram0_left.bind (run row11391Orientation.signs 1 0xb5a6) = box11391_14_gram1_run0 :=
  box11391_14_gram1_run0_eq

private def box11391_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram1_run0 0 0 5 11 (-108397485035406) false).map Grid.toRows)
private def box11391_14_gram1_left : Option (Grid 12) := box11391_14_gram1_leftRows.map Grid.ofRows
private theorem box11391_14_gram1_left_eq : splitChild? row11391Orientation.signs box11391_14_gram1_run0 0 0 5 11 (-108397485035406) false = box11391_14_gram1_left := by decide +kernel

private def box11391_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram1_run0 0 0 5 11 (-108397485035406) true).map Grid.toRows)
private def box11391_14_gram1_right : Option (Grid 12) := box11391_14_gram1_rightRows.map Grid.ofRows
private theorem box11391_14_gram1_right_eq : splitChild? row11391Orientation.signs box11391_14_gram1_run0 0 0 5 11 (-108397485035406) true = box11391_14_gram1_right := by decide +kernel

private def box11391_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7))).map Grid.toRows)
private def box11391_14_gram2_run0 : Option (Grid 12) := box11391_14_gram2_run0Rows.map Grid.ofRows
private theorem box11391_14_gram2_run0_eq : (box11391_14_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7)) = box11391_14_gram2_run0 := by decide +kernel

private theorem box11391_14_gram2_run : box11391_14_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7) = box11391_14_gram2_run0 :=
  box11391_14_gram2_run0_eq

private def box11391_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram2_run0 0 0 5 10 (73916127129659) false).map Grid.toRows)
private def box11391_14_gram2_left : Option (Grid 12) := box11391_14_gram2_leftRows.map Grid.ofRows
private theorem box11391_14_gram2_left_eq : splitChild? row11391Orientation.signs box11391_14_gram2_run0 0 0 5 10 (73916127129659) false = box11391_14_gram2_left := by decide +kernel

private def box11391_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram2_run0 0 0 5 10 (73916127129659) true).map Grid.toRows)
private def box11391_14_gram2_right : Option (Grid 12) := box11391_14_gram2_rightRows.map Grid.ofRows
private theorem box11391_14_gram2_right_eq : splitChild? row11391Orientation.signs box11391_14_gram2_run0 0 0 5 10 (73916127129659) true = box11391_14_gram2_right := by decide +kernel

private def box11391_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram2_left.bind (run row11391Orientation.signs 3 0x86a565bab5a6))).map Grid.toRows)
private def box11391_14_gram3_run0 : Option (Grid 12) := box11391_14_gram3_run0Rows.map Grid.ofRows
private theorem box11391_14_gram3_run0_eq : (box11391_14_gram2_left.bind (run row11391Orientation.signs 3 0x86a565bab5a6)) = box11391_14_gram3_run0 := by decide +kernel

private theorem box11391_14_gram3_run : box11391_14_gram2_left.bind (run row11391Orientation.signs 3 0x86a565bab5a6) = box11391_14_gram3_run0 :=
  box11391_14_gram3_run0_eq

private def box11391_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram3_run0 0 0 5 11 (-133671078708946) false).map Grid.toRows)
private def box11391_14_gram3_left : Option (Grid 12) := box11391_14_gram3_leftRows.map Grid.ofRows
private theorem box11391_14_gram3_left_eq : splitChild? row11391Orientation.signs box11391_14_gram3_run0 0 0 5 11 (-133671078708946) false = box11391_14_gram3_left := by decide +kernel

private def box11391_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram3_run0 0 0 5 11 (-133671078708946) true).map Grid.toRows)
private def box11391_14_gram3_right : Option (Grid 12) := box11391_14_gram3_rightRows.map Grid.ofRows
private theorem box11391_14_gram3_right_eq : splitChild? row11391Orientation.signs box11391_14_gram3_run0 0 0 5 11 (-133671078708946) true = box11391_14_gram3_right := by decide +kernel

private def box11391_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram3_left.bind (run row11391Orientation.signs 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6))).map Grid.toRows)
private def box11391_14_gram4_run0 : Option (Grid 12) := box11391_14_gram4_run0Rows.map Grid.ofRows
private theorem box11391_14_gram4_run0_eq : (box11391_14_gram3_left.bind (run row11391Orientation.signs 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6)) = box11391_14_gram4_run0 := by decide +kernel

private theorem box11391_14_gram4_run : box11391_14_gram3_left.bind (run row11391Orientation.signs 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6) = box11391_14_gram4_run0 :=
  box11391_14_gram4_run0_eq

def box11391_14_gram4 : Tree 12 := .close 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6
private theorem box11391_14_gram4_checked : box11391_14_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram4_run (by decide +kernel)

private def box11391_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram3_right.bind (run row11391Orientation.signs 5 0x86a998a686a998a6b875))).map Grid.toRows)
private def box11391_14_gram5_run0 : Option (Grid 12) := box11391_14_gram5_run0Rows.map Grid.ofRows
private theorem box11391_14_gram5_run0_eq : (box11391_14_gram3_right.bind (run row11391Orientation.signs 5 0x86a998a686a998a6b875)) = box11391_14_gram5_run0 := by decide +kernel

private theorem box11391_14_gram5_run : box11391_14_gram3_right.bind (run row11391Orientation.signs 5 0x86a998a686a998a6b875) = box11391_14_gram5_run0 :=
  box11391_14_gram5_run0_eq

private def box11391_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram5_run0 0 0 5 10 (51347244694184) false).map Grid.toRows)
private def box11391_14_gram5_left : Option (Grid 12) := box11391_14_gram5_leftRows.map Grid.ofRows
private theorem box11391_14_gram5_left_eq : splitChild? row11391Orientation.signs box11391_14_gram5_run0 0 0 5 10 (51347244694184) false = box11391_14_gram5_left := by decide +kernel

private def box11391_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram5_run0 0 0 5 10 (51347244694184) true).map Grid.toRows)
private def box11391_14_gram5_right : Option (Grid 12) := box11391_14_gram5_rightRows.map Grid.ofRows
private theorem box11391_14_gram5_right_eq : splitChild? row11391Orientation.signs box11391_14_gram5_run0 0 0 5 10 (51347244694184) true = box11391_14_gram5_right := by decide +kernel

private def box11391_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram5_left.bind (run row11391Orientation.signs 9 0x86ba86a998a6b89686a565ba86a998a686a5))).map Grid.toRows)
private def box11391_14_gram6_run0 : Option (Grid 12) := box11391_14_gram6_run0Rows.map Grid.ofRows
private theorem box11391_14_gram6_run0_eq : (box11391_14_gram5_left.bind (run row11391Orientation.signs 9 0x86ba86a998a6b89686a565ba86a998a686a5)) = box11391_14_gram6_run0 := by decide +kernel

private theorem box11391_14_gram6_run : box11391_14_gram5_left.bind (run row11391Orientation.signs 9 0x86ba86a998a6b89686a565ba86a998a686a5) = box11391_14_gram6_run0 :=
  box11391_14_gram6_run0_eq

def box11391_14_gram6 : Tree 12 := .close 9 0x86ba86a998a6b89686a565ba86a998a686a5
private theorem box11391_14_gram6_checked : box11391_14_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram6_run (by decide +kernel)

private def box11391_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram5_right.bind (run row11391Orientation.signs 4 0xba87a7b5b8a5a785))).map Grid.toRows)
private def box11391_14_gram7_run0 : Option (Grid 12) := box11391_14_gram7_run0Rows.map Grid.ofRows
private theorem box11391_14_gram7_run0_eq : (box11391_14_gram5_right.bind (run row11391Orientation.signs 4 0xba87a7b5b8a5a785)) = box11391_14_gram7_run0 := by decide +kernel

private theorem box11391_14_gram7_run : box11391_14_gram5_right.bind (run row11391Orientation.signs 4 0xba87a7b5b8a5a785) = box11391_14_gram7_run0 :=
  box11391_14_gram7_run0_eq

def box11391_14_gram7 : Tree 12 := .close 4 0xba87a7b5b8a5a785
private theorem box11391_14_gram7_checked : box11391_14_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram7_run (by decide +kernel)

def box11391_14_gram5 : Tree 12 := .split 5 0x86a998a686a998a6b875 5 10 (51347244694184) box11391_14_gram6 box11391_14_gram7
private theorem box11391_14_gram5_checked : box11391_14_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram5_run box11391_14_gram5_left_eq box11391_14_gram5_right_eq box11391_14_gram6_checked box11391_14_gram7_checked

def box11391_14_gram3 : Tree 12 := .split 3 0x86a565bab5a6 5 11 (-133671078708946) box11391_14_gram4 box11391_14_gram5
private theorem box11391_14_gram3_checked : box11391_14_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram3_run box11391_14_gram3_left_eq box11391_14_gram3_right_eq box11391_14_gram4_checked box11391_14_gram5_checked

private def box11391_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6))).map Grid.toRows)
private def box11391_14_gram8_run0 : Option (Grid 12) := box11391_14_gram8_run0Rows.map Grid.ofRows
private theorem box11391_14_gram8_run0_eq : (box11391_14_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6)) = box11391_14_gram8_run0 := by decide +kernel

private theorem box11391_14_gram8_run : box11391_14_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6) = box11391_14_gram8_run0 :=
  box11391_14_gram8_run0_eq

private def box11391_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram8_run0 0 0 5 11 (-146009173259699) false).map Grid.toRows)
private def box11391_14_gram8_left : Option (Grid 12) := box11391_14_gram8_leftRows.map Grid.ofRows
private theorem box11391_14_gram8_left_eq : splitChild? row11391Orientation.signs box11391_14_gram8_run0 0 0 5 11 (-146009173259699) false = box11391_14_gram8_left := by decide +kernel

private def box11391_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram8_run0 0 0 5 11 (-146009173259699) true).map Grid.toRows)
private def box11391_14_gram8_right : Option (Grid 12) := box11391_14_gram8_rightRows.map Grid.ofRows
private theorem box11391_14_gram8_right_eq : splitChild? row11391Orientation.signs box11391_14_gram8_run0 0 0 5 11 (-146009173259699) true = box11391_14_gram8_right := by decide +kernel

private def box11391_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram8_left.bind (run row11391Orientation.signs 32 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796a785a28597b276b282baa5b7b2a7b2a6a796a28597b276b282bab2a67685a28582baa2b7a79686a5a785b875875397b276b265ba53b7a2b697b582b5b875b275))).map Grid.toRows)
private def box11391_14_gram9_run0 : Option (Grid 12) := box11391_14_gram9_run0Rows.map Grid.ofRows
private theorem box11391_14_gram9_run0_eq : (box11391_14_gram8_left.bind (run row11391Orientation.signs 32 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796a785a28597b276b282baa5b7b2a7b2a6a796a28597b276b282bab2a67685a28582baa2b7a79686a5a785b875875397b276b265ba53b7a2b697b582b5b875b275)) = box11391_14_gram9_run0 := by decide +kernel

private def box11391_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram9_run0.bind (run row11391Orientation.signs 9 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796))).map Grid.toRows)
private def box11391_14_gram9_run32 : Option (Grid 12) := box11391_14_gram9_run32Rows.map Grid.ofRows
private theorem box11391_14_gram9_run32_eq : (box11391_14_gram9_run0.bind (run row11391Orientation.signs 9 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796)) = box11391_14_gram9_run32 := by decide +kernel

private theorem box11391_14_gram9_run : box11391_14_gram8_left.bind (run row11391Orientation.signs 41 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796a785a28597b276b282baa5b7b2a7b2a6a796a28597b276b282bab2a67685a28582baa2b7a79686a5a785b875875397b276b265ba53b7a2b697b582b5b875b275) = box11391_14_gram9_run32 :=
  run_from_eq row11391Orientation.signs 32 9 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796a785a28597b276b282baa5b7b2a7b2a6a796a28597b276b282bab2a67685a28582baa2b7a79686a5a785b875875397b276b265ba53b7a2b697b582b5b875b275 box11391_14_gram9_run0_eq (box11391_14_gram9_run32_eq)

def box11391_14_gram9 : Tree 12 := .close 41 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796a785a28597b276b282baa5b7b2a7b2a6a796a28597b276b282bab2a67685a28582baa2b7a79686a5a785b875875397b276b265ba53b7a2b697b582b5b875b275
private theorem box11391_14_gram9_checked : box11391_14_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram9_run (by decide +kernel)

private def box11391_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram8_right.bind (run row11391Orientation.signs 1 0xb875))).map Grid.toRows)
private def box11391_14_gram10_run0 : Option (Grid 12) := box11391_14_gram10_run0Rows.map Grid.ofRows
private theorem box11391_14_gram10_run0_eq : (box11391_14_gram8_right.bind (run row11391Orientation.signs 1 0xb875)) = box11391_14_gram10_run0 := by decide +kernel

private theorem box11391_14_gram10_run : box11391_14_gram8_right.bind (run row11391Orientation.signs 1 0xb875) = box11391_14_gram10_run0 :=
  box11391_14_gram10_run0_eq

private def box11391_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram10_run0 0 0 5 10 (96485009565133) false).map Grid.toRows)
private def box11391_14_gram10_left : Option (Grid 12) := box11391_14_gram10_leftRows.map Grid.ofRows
private theorem box11391_14_gram10_left_eq : splitChild? row11391Orientation.signs box11391_14_gram10_run0 0 0 5 10 (96485009565133) false = box11391_14_gram10_left := by decide +kernel

private def box11391_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram10_run0 0 0 5 10 (96485009565133) true).map Grid.toRows)
private def box11391_14_gram10_right : Option (Grid 12) := box11391_14_gram10_rightRows.map Grid.ofRows
private theorem box11391_14_gram10_right_eq : splitChild? row11391Orientation.signs box11391_14_gram10_run0 0 0 5 10 (96485009565133) true = box11391_14_gram10_right := by decide +kernel

private def box11391_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram10_left.bind (run row11391Orientation.signs 5 0x857387baa7b5b8a5a785))).map Grid.toRows)
private def box11391_14_gram11_run0 : Option (Grid 12) := box11391_14_gram11_run0Rows.map Grid.ofRows
private theorem box11391_14_gram11_run0_eq : (box11391_14_gram10_left.bind (run row11391Orientation.signs 5 0x857387baa7b5b8a5a785)) = box11391_14_gram11_run0 := by decide +kernel

private theorem box11391_14_gram11_run : box11391_14_gram10_left.bind (run row11391Orientation.signs 5 0x857387baa7b5b8a5a785) = box11391_14_gram11_run0 :=
  box11391_14_gram11_run0_eq

def box11391_14_gram11 : Tree 12 := .close 5 0x857387baa7b5b8a5a785
private theorem box11391_14_gram11_checked : box11391_14_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram11_run (by decide +kernel)

private def box11391_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5))).map Grid.toRows)
private def box11391_14_gram12_run0 : Option (Grid 12) := box11391_14_gram12_run0Rows.map Grid.ofRows
private theorem box11391_14_gram12_run0_eq : (box11391_14_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5)) = box11391_14_gram12_run0 := by decide +kernel

private theorem box11391_14_gram12_run : box11391_14_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5) = box11391_14_gram12_run0 :=
  box11391_14_gram12_run0_eq

def box11391_14_gram12 : Tree 12 := .close 4 0x84a998b6b8a586a5
private theorem box11391_14_gram12_checked : box11391_14_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram12_run (by decide +kernel)

def box11391_14_gram10 : Tree 12 := .split 1 0xb875 5 10 (96485009565133) box11391_14_gram11 box11391_14_gram12
private theorem box11391_14_gram10_checked : box11391_14_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram10_run box11391_14_gram10_left_eq box11391_14_gram10_right_eq box11391_14_gram11_checked box11391_14_gram12_checked

def box11391_14_gram8 : Tree 12 := .split 3 0x95a665bab5a6 5 11 (-146009173259699) box11391_14_gram9 box11391_14_gram10
private theorem box11391_14_gram8_checked : box11391_14_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram8_run box11391_14_gram8_left_eq box11391_14_gram8_right_eq box11391_14_gram9_checked box11391_14_gram10_checked

def box11391_14_gram2 : Tree 12 := .split 2 0x875353b7 5 10 (73916127129659) box11391_14_gram3 box11391_14_gram8
private theorem box11391_14_gram2_checked : box11391_14_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram2_run box11391_14_gram2_left_eq box11391_14_gram2_right_eq box11391_14_gram3_checked box11391_14_gram8_checked

private theorem box11391_14_gram13_run : box11391_14_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_14_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_14_gram1_right

private def box11391_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram1_right 0 0 5 10 (73916127129659) false).map Grid.toRows)
private def box11391_14_gram13_left : Option (Grid 12) := box11391_14_gram13_leftRows.map Grid.ofRows
private theorem box11391_14_gram13_left_eq : splitChild? row11391Orientation.signs box11391_14_gram1_right 0 0 5 10 (73916127129659) false = box11391_14_gram13_left := by decide +kernel

private def box11391_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram1_right 0 0 5 10 (73916127129659) true).map Grid.toRows)
private def box11391_14_gram13_right : Option (Grid 12) := box11391_14_gram13_rightRows.map Grid.ofRows
private theorem box11391_14_gram13_right_eq : splitChild? row11391Orientation.signs box11391_14_gram1_right 0 0 5 10 (73916127129659) true = box11391_14_gram13_right := by decide +kernel

private def box11391_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram13_left.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_14_gram14_run0 : Option (Grid 12) := box11391_14_gram14_run0Rows.map Grid.ofRows
private theorem box11391_14_gram14_run0_eq : (box11391_14_gram13_left.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_14_gram14_run0 := by decide +kernel

private theorem box11391_14_gram14_run : box11391_14_gram13_left.bind (run row11391Orientation.signs 1 0x95ba) = box11391_14_gram14_run0 :=
  box11391_14_gram14_run0_eq

private def box11391_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram14_run0 0 0 5 11 (-68587923647058) false).map Grid.toRows)
private def box11391_14_gram14_left : Option (Grid 12) := box11391_14_gram14_leftRows.map Grid.ofRows
private theorem box11391_14_gram14_left_eq : splitChild? row11391Orientation.signs box11391_14_gram14_run0 0 0 5 11 (-68587923647058) false = box11391_14_gram14_left := by decide +kernel

private def box11391_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram14_run0 0 0 5 11 (-68587923647058) true).map Grid.toRows)
private def box11391_14_gram14_right : Option (Grid 12) := box11391_14_gram14_rightRows.map Grid.ofRows
private theorem box11391_14_gram14_right_eq : splitChild? row11391Orientation.signs box11391_14_gram14_run0 0 0 5 11 (-68587923647058) true = box11391_14_gram14_right := by decide +kernel

private def box11391_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba))).map Grid.toRows)
private def box11391_14_gram15_run0 : Option (Grid 12) := box11391_14_gram15_run0Rows.map Grid.ofRows
private theorem box11391_14_gram15_run0_eq : (box11391_14_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba)) = box11391_14_gram15_run0 := by decide +kernel

private theorem box11391_14_gram15_run : box11391_14_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba) = box11391_14_gram15_run0 :=
  box11391_14_gram15_run0_eq

private def box11391_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram15_run0 0 0 5 10 (51347244694184) false).map Grid.toRows)
private def box11391_14_gram15_left : Option (Grid 12) := box11391_14_gram15_leftRows.map Grid.ofRows
private theorem box11391_14_gram15_left_eq : splitChild? row11391Orientation.signs box11391_14_gram15_run0 0 0 5 10 (51347244694184) false = box11391_14_gram15_left := by decide +kernel

private def box11391_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram15_run0 0 0 5 10 (51347244694184) true).map Grid.toRows)
private def box11391_14_gram15_right : Option (Grid 12) := box11391_14_gram15_rightRows.map Grid.ofRows
private theorem box11391_14_gram15_right_eq : splitChild? row11391Orientation.signs box11391_14_gram15_run0 0 0 5 10 (51347244694184) true = box11391_14_gram15_right := by decide +kernel

private def box11391_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram15_left.bind (run row11391Orientation.signs 16 0x96a898a686ba86a9b8a698a6b89686a5b875873265ba86a998a6b8a586a582a5))).map Grid.toRows)
private def box11391_14_gram16_run0 : Option (Grid 12) := box11391_14_gram16_run0Rows.map Grid.ofRows
private theorem box11391_14_gram16_run0_eq : (box11391_14_gram15_left.bind (run row11391Orientation.signs 16 0x96a898a686ba86a9b8a698a6b89686a5b875873265ba86a998a6b8a586a582a5)) = box11391_14_gram16_run0 := by decide +kernel

private theorem box11391_14_gram16_run : box11391_14_gram15_left.bind (run row11391Orientation.signs 16 0x96a898a686ba86a9b8a698a6b89686a5b875873265ba86a998a6b8a586a582a5) = box11391_14_gram16_run0 :=
  box11391_14_gram16_run0_eq

def box11391_14_gram16 : Tree 12 := .close 16 0x96a898a686ba86a9b8a698a6b89686a5b875873265ba86a998a6b8a586a582a5
private theorem box11391_14_gram16_checked : box11391_14_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram16_run (by decide +kernel)

private def box11391_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram15_right.bind (run row11391Orientation.signs 25 0x96a898a686ba86a9b8a598bab89698ba86a9b89698ba86a9b89698ba86a998a6b896b8a986a998a686a5b875873265ba82a5))).map Grid.toRows)
private def box11391_14_gram17_run0 : Option (Grid 12) := box11391_14_gram17_run0Rows.map Grid.ofRows
private theorem box11391_14_gram17_run0_eq : (box11391_14_gram15_right.bind (run row11391Orientation.signs 25 0x96a898a686ba86a9b8a598bab89698ba86a9b89698ba86a9b89698ba86a998a6b896b8a986a998a686a5b875873265ba82a5)) = box11391_14_gram17_run0 := by decide +kernel

private theorem box11391_14_gram17_run : box11391_14_gram15_right.bind (run row11391Orientation.signs 25 0x96a898a686ba86a9b8a598bab89698ba86a9b89698ba86a9b89698ba86a998a6b896b8a986a998a686a5b875873265ba82a5) = box11391_14_gram17_run0 :=
  box11391_14_gram17_run0_eq

def box11391_14_gram17 : Tree 12 := .close 25 0x96a898a686ba86a9b8a598bab89698ba86a9b89698ba86a9b89698ba86a998a6b896b8a986a998a686a5b875873265ba82a5
private theorem box11391_14_gram17_checked : box11391_14_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram17_run (by decide +kernel)

def box11391_14_gram15 : Tree 12 := .split 3 0xa2b6b27665ba 5 10 (51347244694184) box11391_14_gram16 box11391_14_gram17
private theorem box11391_14_gram15_checked : box11391_14_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram15_run box11391_14_gram15_left_eq box11391_14_gram15_right_eq box11391_14_gram16_checked box11391_14_gram17_checked

private def box11391_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram14_right.bind (run row11391Orientation.signs 25 0x76b986a997b676b997b698a6a79682a576b986a997b6a2b698a6b27676b9a7b697b676b997b697b586a595ba65ba76b997b5))).map Grid.toRows)
private def box11391_14_gram18_run0 : Option (Grid 12) := box11391_14_gram18_run0Rows.map Grid.ofRows
private theorem box11391_14_gram18_run0_eq : (box11391_14_gram14_right.bind (run row11391Orientation.signs 25 0x76b986a997b676b997b698a6a79682a576b986a997b6a2b698a6b27676b9a7b697b676b997b697b586a595ba65ba76b997b5)) = box11391_14_gram18_run0 := by decide +kernel

private theorem box11391_14_gram18_run : box11391_14_gram14_right.bind (run row11391Orientation.signs 25 0x76b986a997b676b997b698a6a79682a576b986a997b6a2b698a6b27676b9a7b697b676b997b697b586a595ba65ba76b997b5) = box11391_14_gram18_run0 :=
  box11391_14_gram18_run0_eq

private def box11391_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram18_run0 0 0 5 10 (51347244694184) false).map Grid.toRows)
private def box11391_14_gram18_left : Option (Grid 12) := box11391_14_gram18_leftRows.map Grid.ofRows
private theorem box11391_14_gram18_left_eq : splitChild? row11391Orientation.signs box11391_14_gram18_run0 0 0 5 10 (51347244694184) false = box11391_14_gram18_left := by decide +kernel

private def box11391_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram18_run0 0 0 5 10 (51347244694184) true).map Grid.toRows)
private def box11391_14_gram18_right : Option (Grid 12) := box11391_14_gram18_rightRows.map Grid.ofRows
private theorem box11391_14_gram18_right_eq : splitChild? row11391Orientation.signs box11391_14_gram18_run0 0 0 5 10 (51347244694184) true = box11391_14_gram18_right := by decide +kernel

private def box11391_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram18_left.bind (run row11391Orientation.signs 9 0x96a898a686ba86a9b8a698a6b896b8a586a5))).map Grid.toRows)
private def box11391_14_gram19_run0 : Option (Grid 12) := box11391_14_gram19_run0Rows.map Grid.ofRows
private theorem box11391_14_gram19_run0_eq : (box11391_14_gram18_left.bind (run row11391Orientation.signs 9 0x96a898a686ba86a9b8a698a6b896b8a586a5)) = box11391_14_gram19_run0 := by decide +kernel

private theorem box11391_14_gram19_run : box11391_14_gram18_left.bind (run row11391Orientation.signs 9 0x96a898a686ba86a9b8a698a6b896b8a586a5) = box11391_14_gram19_run0 :=
  box11391_14_gram19_run0_eq

def box11391_14_gram19 : Tree 12 := .close 9 0x96a898a686ba86a9b8a698a6b896b8a586a5
private theorem box11391_14_gram19_checked : box11391_14_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram19_run (by decide +kernel)

private def box11391_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram18_right.bind (run row11391Orientation.signs 19 0xa785a5b287a2a7b997b6a2b6b276b2a582a5a26597ba76ba65baa7b997b6a2b6b276a7858732))).map Grid.toRows)
private def box11391_14_gram20_run0 : Option (Grid 12) := box11391_14_gram20_run0Rows.map Grid.ofRows
private theorem box11391_14_gram20_run0_eq : (box11391_14_gram18_right.bind (run row11391Orientation.signs 19 0xa785a5b287a2a7b997b6a2b6b276b2a582a5a26597ba76ba65baa7b997b6a2b6b276a7858732)) = box11391_14_gram20_run0 := by decide +kernel

private theorem box11391_14_gram20_run : box11391_14_gram18_right.bind (run row11391Orientation.signs 19 0xa785a5b287a2a7b997b6a2b6b276b2a582a5a26597ba76ba65baa7b997b6a2b6b276a7858732) = box11391_14_gram20_run0 :=
  box11391_14_gram20_run0_eq

def box11391_14_gram20 : Tree 12 := .close 19 0xa785a5b287a2a7b997b6a2b6b276b2a582a5a26597ba76ba65baa7b997b6a2b6b276a7858732
private theorem box11391_14_gram20_checked : box11391_14_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram20_run (by decide +kernel)

def box11391_14_gram18 : Tree 12 := .split 25 0x76b986a997b676b997b698a6a79682a576b986a997b6a2b698a6b27676b9a7b697b676b997b697b586a595ba65ba76b997b5 5 10 (51347244694184) box11391_14_gram19 box11391_14_gram20
private theorem box11391_14_gram18_checked : box11391_14_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram18_run box11391_14_gram18_left_eq box11391_14_gram18_right_eq box11391_14_gram19_checked box11391_14_gram20_checked

def box11391_14_gram14 : Tree 12 := .split 1 0x95ba 5 11 (-68587923647058) box11391_14_gram15 box11391_14_gram18
private theorem box11391_14_gram14_checked : box11391_14_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram14_run box11391_14_gram14_left_eq box11391_14_gram14_right_eq box11391_14_gram15_checked box11391_14_gram18_checked

private theorem box11391_14_gram21_run : box11391_14_gram13_right.bind (run row11391Orientation.signs 0 0x0) = box11391_14_gram13_right :=
  run_from_zero row11391Orientation.signs 0 box11391_14_gram13_right

private def box11391_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram13_right 0 0 5 11 (-68587923647058) false).map Grid.toRows)
private def box11391_14_gram21_left : Option (Grid 12) := box11391_14_gram21_leftRows.map Grid.ofRows
private theorem box11391_14_gram21_left_eq : splitChild? row11391Orientation.signs box11391_14_gram13_right 0 0 5 11 (-68587923647058) false = box11391_14_gram21_left := by decide +kernel

private def box11391_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram13_right 0 0 5 11 (-68587923647058) true).map Grid.toRows)
private def box11391_14_gram21_right : Option (Grid 12) := box11391_14_gram21_rightRows.map Grid.ofRows
private theorem box11391_14_gram21_right_eq : splitChild? row11391Orientation.signs box11391_14_gram13_right 0 0 5 11 (-68587923647058) true = box11391_14_gram21_right := by decide +kernel

private theorem box11391_14_gram22_run : box11391_14_gram21_left.bind (run row11391Orientation.signs 0 0x0) = box11391_14_gram21_left :=
  run_from_zero row11391Orientation.signs 0 box11391_14_gram21_left

private def box11391_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram21_left 0 0 5 10 (96485009565133) false).map Grid.toRows)
private def box11391_14_gram22_left : Option (Grid 12) := box11391_14_gram22_leftRows.map Grid.ofRows
private theorem box11391_14_gram22_left_eq : splitChild? row11391Orientation.signs box11391_14_gram21_left 0 0 5 10 (96485009565133) false = box11391_14_gram22_left := by decide +kernel

private def box11391_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram21_left 0 0 5 10 (96485009565133) true).map Grid.toRows)
private def box11391_14_gram22_right : Option (Grid 12) := box11391_14_gram22_rightRows.map Grid.ofRows
private theorem box11391_14_gram22_right_eq : splitChild? row11391Orientation.signs box11391_14_gram21_left 0 0 5 10 (96485009565133) true = box11391_14_gram22_right := by decide +kernel

private def box11391_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram22_left.bind (run row11391Orientation.signs 10 0xa7858732b37298a6b2a686a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_14_gram23_run0 : Option (Grid 12) := box11391_14_gram23_run0Rows.map Grid.ofRows
private theorem box11391_14_gram23_run0_eq : (box11391_14_gram22_left.bind (run row11391Orientation.signs 10 0xa7858732b37298a6b2a686a582a5a26595ba65ba)) = box11391_14_gram23_run0 := by decide +kernel

private theorem box11391_14_gram23_run : box11391_14_gram22_left.bind (run row11391Orientation.signs 10 0xa7858732b37298a6b2a686a582a5a26595ba65ba) = box11391_14_gram23_run0 :=
  box11391_14_gram23_run0_eq

private def box11391_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram23_run0 0 0 5 11 (-88492704341232) false).map Grid.toRows)
private def box11391_14_gram23_left : Option (Grid 12) := box11391_14_gram23_leftRows.map Grid.ofRows
private theorem box11391_14_gram23_left_eq : splitChild? row11391Orientation.signs box11391_14_gram23_run0 0 0 5 11 (-88492704341232) false = box11391_14_gram23_left := by decide +kernel

private def box11391_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram23_run0 0 0 5 11 (-88492704341232) true).map Grid.toRows)
private def box11391_14_gram23_right : Option (Grid 12) := box11391_14_gram23_rightRows.map Grid.ofRows
private theorem box11391_14_gram23_right_eq : splitChild? row11391Orientation.signs box11391_14_gram23_run0 0 0 5 11 (-88492704341232) true = box11391_14_gram23_right := by decide +kernel

private def box11391_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram23_left.bind (run row11391Orientation.signs 8 0xb98686b5b8a586a5b875875365ba53b7))).map Grid.toRows)
private def box11391_14_gram24_run0 : Option (Grid 12) := box11391_14_gram24_run0Rows.map Grid.ofRows
private theorem box11391_14_gram24_run0_eq : (box11391_14_gram23_left.bind (run row11391Orientation.signs 8 0xb98686b5b8a586a5b875875365ba53b7)) = box11391_14_gram24_run0 := by decide +kernel

private theorem box11391_14_gram24_run : box11391_14_gram23_left.bind (run row11391Orientation.signs 8 0xb98686b5b8a586a5b875875365ba53b7) = box11391_14_gram24_run0 :=
  box11391_14_gram24_run0_eq

def box11391_14_gram24 : Tree 12 := .close 8 0xb98686b5b8a586a5b875875365ba53b7
private theorem box11391_14_gram24_checked : box11391_14_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram24_run (by decide +kernel)

private def box11391_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram23_right.bind (run row11391Orientation.signs 7 0xa5b7a79697b595ba76b9a7b597b5))).map Grid.toRows)
private def box11391_14_gram25_run0 : Option (Grid 12) := box11391_14_gram25_run0Rows.map Grid.ofRows
private theorem box11391_14_gram25_run0_eq : (box11391_14_gram23_right.bind (run row11391Orientation.signs 7 0xa5b7a79697b595ba76b9a7b597b5)) = box11391_14_gram25_run0 := by decide +kernel

private theorem box11391_14_gram25_run : box11391_14_gram23_right.bind (run row11391Orientation.signs 7 0xa5b7a79697b595ba76b9a7b597b5) = box11391_14_gram25_run0 :=
  box11391_14_gram25_run0_eq

def box11391_14_gram25 : Tree 12 := .close 7 0xa5b7a79697b595ba76b9a7b597b5
private theorem box11391_14_gram25_checked : box11391_14_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram25_run (by decide +kernel)

def box11391_14_gram23 : Tree 12 := .split 10 0xa7858732b37298a6b2a686a582a5a26595ba65ba 5 11 (-88492704341232) box11391_14_gram24 box11391_14_gram25
private theorem box11391_14_gram23_checked : box11391_14_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram23_run box11391_14_gram23_left_eq box11391_14_gram23_right_eq box11391_14_gram24_checked box11391_14_gram25_checked

private def box11391_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram22_right.bind (run row11391Orientation.signs 5 0x98a686a5875365ba53a8))).map Grid.toRows)
private def box11391_14_gram26_run0 : Option (Grid 12) := box11391_14_gram26_run0Rows.map Grid.ofRows
private theorem box11391_14_gram26_run0_eq : (box11391_14_gram22_right.bind (run row11391Orientation.signs 5 0x98a686a5875365ba53a8)) = box11391_14_gram26_run0 := by decide +kernel

private theorem box11391_14_gram26_run : box11391_14_gram22_right.bind (run row11391Orientation.signs 5 0x98a686a5875365ba53a8) = box11391_14_gram26_run0 :=
  box11391_14_gram26_run0_eq

private def box11391_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram26_run0 0 0 5 11 (-88492704341232) false).map Grid.toRows)
private def box11391_14_gram26_left : Option (Grid 12) := box11391_14_gram26_leftRows.map Grid.ofRows
private theorem box11391_14_gram26_left_eq : splitChild? row11391Orientation.signs box11391_14_gram26_run0 0 0 5 11 (-88492704341232) false = box11391_14_gram26_left := by decide +kernel

private def box11391_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram26_run0 0 0 5 11 (-88492704341232) true).map Grid.toRows)
private def box11391_14_gram26_right : Option (Grid 12) := box11391_14_gram26_rightRows.map Grid.ofRows
private theorem box11391_14_gram26_right_eq : splitChild? row11391Orientation.signs box11391_14_gram26_run0 0 0 5 11 (-88492704341232) true = box11391_14_gram26_right := by decide +kernel

private def box11391_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram26_left.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875))).map Grid.toRows)
private def box11391_14_gram27_run0 : Option (Grid 12) := box11391_14_gram27_run0Rows.map Grid.ofRows
private theorem box11391_14_gram27_run0_eq : (box11391_14_gram26_left.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875)) = box11391_14_gram27_run0 := by decide +kernel

private theorem box11391_14_gram27_run : box11391_14_gram26_left.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875) = box11391_14_gram27_run0 :=
  box11391_14_gram27_run0_eq

def box11391_14_gram27 : Tree 12 := .close 4 0xb89686b5b8a5b875
private theorem box11391_14_gram27_checked : box11391_14_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram27_run (by decide +kernel)

private def box11391_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram26_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_14_gram28_run0 : Option (Grid 12) := box11391_14_gram28_run0Rows.map Grid.ofRows
private theorem box11391_14_gram28_run0_eq : (box11391_14_gram26_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_14_gram28_run0 := by decide +kernel

private theorem box11391_14_gram28_run : box11391_14_gram26_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_14_gram28_run0 :=
  box11391_14_gram28_run0_eq

def box11391_14_gram28 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_14_gram28_checked : box11391_14_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram28_run (by decide +kernel)

def box11391_14_gram26 : Tree 12 := .split 5 0x98a686a5875365ba53a8 5 11 (-88492704341232) box11391_14_gram27 box11391_14_gram28
private theorem box11391_14_gram26_checked : box11391_14_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram26_run box11391_14_gram26_left_eq box11391_14_gram26_right_eq box11391_14_gram27_checked box11391_14_gram28_checked

def box11391_14_gram22 : Tree 12 := .split 0 0x0 5 10 (96485009565133) box11391_14_gram23 box11391_14_gram26
private theorem box11391_14_gram22_checked : box11391_14_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram22_run box11391_14_gram22_left_eq box11391_14_gram22_right_eq box11391_14_gram23_checked box11391_14_gram26_checked

private def box11391_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram21_right.bind (run row11391Orientation.signs 13 0x76b997b676b997b6a2b6b27676b997b676b997b676b997b595ba))).map Grid.toRows)
private def box11391_14_gram29_run0 : Option (Grid 12) := box11391_14_gram29_run0Rows.map Grid.ofRows
private theorem box11391_14_gram29_run0_eq : (box11391_14_gram21_right.bind (run row11391Orientation.signs 13 0x76b997b676b997b6a2b6b27676b997b676b997b676b997b595ba)) = box11391_14_gram29_run0 := by decide +kernel

private theorem box11391_14_gram29_run : box11391_14_gram21_right.bind (run row11391Orientation.signs 13 0x76b997b676b997b6a2b6b27676b997b676b997b676b997b595ba) = box11391_14_gram29_run0 :=
  box11391_14_gram29_run0_eq

private def box11391_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram29_run0 0 0 5 10 (96485009565133) false).map Grid.toRows)
private def box11391_14_gram29_left : Option (Grid 12) := box11391_14_gram29_leftRows.map Grid.ofRows
private theorem box11391_14_gram29_left_eq : splitChild? row11391Orientation.signs box11391_14_gram29_run0 0 0 5 10 (96485009565133) false = box11391_14_gram29_left := by decide +kernel

private def box11391_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram29_run0 0 0 5 10 (96485009565133) true).map Grid.toRows)
private def box11391_14_gram29_right : Option (Grid 12) := box11391_14_gram29_rightRows.map Grid.ofRows
private theorem box11391_14_gram29_right_eq : splitChild? row11391Orientation.signs box11391_14_gram29_run0 0 0 5 10 (96485009565133) true = box11391_14_gram29_right := by decide +kernel

private def box11391_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram29_left.bind (run row11391Orientation.signs 32 0xa27572baa7b9b2a9a2b797b6a2b6b27672a5a78597a287a2a79276b997b6a2b692b672b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5))).map Grid.toRows)
private def box11391_14_gram30_run0 : Option (Grid 12) := box11391_14_gram30_run0Rows.map Grid.ofRows
private theorem box11391_14_gram30_run0_eq : (box11391_14_gram29_left.bind (run row11391Orientation.signs 32 0xa27572baa7b9b2a9a2b797b6a2b6b27672a5a78597a287a2a79276b997b6a2b692b672b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5)) = box11391_14_gram30_run0 := by decide +kernel

private def box11391_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram30_run0.bind (run row11391Orientation.signs 10 0xa27572baa7b9b2a9a2b797b6a2b6b27672a5a785))).map Grid.toRows)
private def box11391_14_gram30_run32 : Option (Grid 12) := box11391_14_gram30_run32Rows.map Grid.ofRows
private theorem box11391_14_gram30_run32_eq : (box11391_14_gram30_run0.bind (run row11391Orientation.signs 10 0xa27572baa7b9b2a9a2b797b6a2b6b27672a5a785)) = box11391_14_gram30_run32 := by decide +kernel

private theorem box11391_14_gram30_run : box11391_14_gram29_left.bind (run row11391Orientation.signs 42 0xa27572baa7b9b2a9a2b797b6a2b6b27672a5a78597a287a2a79276b997b6a2b692b672b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5) = box11391_14_gram30_run32 :=
  run_from_eq row11391Orientation.signs 32 10 0xa27572baa7b9b2a9a2b797b6a2b6b27672a5a78597a287a2a79276b997b6a2b692b672b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5 box11391_14_gram30_run0_eq (box11391_14_gram30_run32_eq)

def box11391_14_gram30 : Tree 12 := .close 42 0xa27572baa7b9b2a9a2b797b6a2b6b27672a5a78597a287a2a79276b997b6a2b692b672b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5
private theorem box11391_14_gram30_checked : box11391_14_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram30_run (by decide +kernel)

private def box11391_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram29_right.bind (run row11391Orientation.signs 29 0x96b797b697ba76baa7b997b6a78597a287a2a79276b997b6a2b692b6b276b2a582a576b997b6a2b697b5b2a5a785a265875395ba65ba53a8a7b5))).map Grid.toRows)
private def box11391_14_gram31_run0 : Option (Grid 12) := box11391_14_gram31_run0Rows.map Grid.ofRows
private theorem box11391_14_gram31_run0_eq : (box11391_14_gram29_right.bind (run row11391Orientation.signs 29 0x96b797b697ba76baa7b997b6a78597a287a2a79276b997b6a2b692b6b276b2a582a576b997b6a2b697b5b2a5a785a265875395ba65ba53a8a7b5)) = box11391_14_gram31_run0 := by decide +kernel

private theorem box11391_14_gram31_run : box11391_14_gram29_right.bind (run row11391Orientation.signs 29 0x96b797b697ba76baa7b997b6a78597a287a2a79276b997b6a2b692b6b276b2a582a576b997b6a2b697b5b2a5a785a265875395ba65ba53a8a7b5) = box11391_14_gram31_run0 :=
  box11391_14_gram31_run0_eq

def box11391_14_gram31 : Tree 12 := .close 29 0x96b797b697ba76baa7b997b6a78597a287a2a79276b997b6a2b692b6b276b2a582a576b997b6a2b697b5b2a5a785a265875395ba65ba53a8a7b5
private theorem box11391_14_gram31_checked : box11391_14_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram31_run (by decide +kernel)

def box11391_14_gram29 : Tree 12 := .split 13 0x76b997b676b997b6a2b6b27676b997b676b997b676b997b595ba 5 10 (96485009565133) box11391_14_gram30 box11391_14_gram31
private theorem box11391_14_gram29_checked : box11391_14_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram29_run box11391_14_gram29_left_eq box11391_14_gram29_right_eq box11391_14_gram30_checked box11391_14_gram31_checked

def box11391_14_gram21 : Tree 12 := .split 0 0x0 5 11 (-68587923647058) box11391_14_gram22 box11391_14_gram29
private theorem box11391_14_gram21_checked : box11391_14_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram21_run box11391_14_gram21_left_eq box11391_14_gram21_right_eq box11391_14_gram22_checked box11391_14_gram29_checked

def box11391_14_gram13 : Tree 12 := .split 0 0x0 5 10 (73916127129659) box11391_14_gram14 box11391_14_gram21
private theorem box11391_14_gram13_checked : box11391_14_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram13_run box11391_14_gram13_left_eq box11391_14_gram13_right_eq box11391_14_gram14_checked box11391_14_gram21_checked

def box11391_14_gram1 : Tree 12 := .split 1 0xb5a6 5 11 (-108397485035406) box11391_14_gram2 box11391_14_gram13
private theorem box11391_14_gram1_checked : box11391_14_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram1_run box11391_14_gram1_left_eq box11391_14_gram1_right_eq box11391_14_gram2_checked box11391_14_gram13_checked

private def box11391_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram0_right.bind (run row11391Orientation.signs 1 0x2130))).map Grid.toRows)
private def box11391_14_gram32_run0 : Option (Grid 12) := box11391_14_gram32_run0Rows.map Grid.ofRows
private theorem box11391_14_gram32_run0_eq : (box11391_14_gram0_right.bind (run row11391Orientation.signs 1 0x2130)) = box11391_14_gram32_run0 := by decide +kernel

private theorem box11391_14_gram32_run : box11391_14_gram0_right.bind (run row11391Orientation.signs 1 0x2130) = box11391_14_gram32_run0 :=
  box11391_14_gram32_run0_eq

private def box11391_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram32_run0 0 0 5 11 (-119053892000608) false).map Grid.toRows)
private def box11391_14_gram32_left : Option (Grid 12) := box11391_14_gram32_leftRows.map Grid.ofRows
private theorem box11391_14_gram32_left_eq : splitChild? row11391Orientation.signs box11391_14_gram32_run0 0 0 5 11 (-119053892000608) false = box11391_14_gram32_left := by decide +kernel

private def box11391_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram32_run0 0 0 5 11 (-119053892000608) true).map Grid.toRows)
private def box11391_14_gram32_right : Option (Grid 12) := box11391_14_gram32_rightRows.map Grid.ofRows
private theorem box11391_14_gram32_right_eq : splitChild? row11391Orientation.signs box11391_14_gram32_run0 0 0 5 11 (-119053892000608) true = box11391_14_gram32_right := by decide +kernel

private theorem box11391_14_gram33_run : box11391_14_gram32_left.bind (run row11391Orientation.signs 0 0x0) = box11391_14_gram32_left :=
  run_from_zero row11391Orientation.signs 0 box11391_14_gram32_left

private def box11391_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram32_left 0 0 5 10 (164191656871557) false).map Grid.toRows)
private def box11391_14_gram33_left : Option (Grid 12) := box11391_14_gram33_leftRows.map Grid.ofRows
private theorem box11391_14_gram33_left_eq : splitChild? row11391Orientation.signs box11391_14_gram32_left 0 0 5 10 (164191656871557) false = box11391_14_gram33_left := by decide +kernel

private def box11391_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram32_left 0 0 5 10 (164191656871557) true).map Grid.toRows)
private def box11391_14_gram33_right : Option (Grid 12) := box11391_14_gram33_rightRows.map Grid.ofRows
private theorem box11391_14_gram33_right_eq : splitChild? row11391Orientation.signs box11391_14_gram32_left 0 0 5 10 (164191656871557) true = box11391_14_gram33_right := by decide +kernel

private def box11391_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram33_left.bind (run row11391Orientation.signs 3 0x875353a882a5))).map Grid.toRows)
private def box11391_14_gram34_run0 : Option (Grid 12) := box11391_14_gram34_run0Rows.map Grid.ofRows
private theorem box11391_14_gram34_run0_eq : (box11391_14_gram33_left.bind (run row11391Orientation.signs 3 0x875353a882a5)) = box11391_14_gram34_run0 := by decide +kernel

private theorem box11391_14_gram34_run : box11391_14_gram33_left.bind (run row11391Orientation.signs 3 0x875353a882a5) = box11391_14_gram34_run0 :=
  box11391_14_gram34_run0_eq

private def box11391_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram34_run0 0 0 5 11 (-161547793876715) false).map Grid.toRows)
private def box11391_14_gram34_left : Option (Grid 12) := box11391_14_gram34_leftRows.map Grid.ofRows
private theorem box11391_14_gram34_left_eq : splitChild? row11391Orientation.signs box11391_14_gram34_run0 0 0 5 11 (-161547793876715) false = box11391_14_gram34_left := by decide +kernel

private def box11391_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram34_run0 0 0 5 11 (-161547793876715) true).map Grid.toRows)
private def box11391_14_gram34_right : Option (Grid 12) := box11391_14_gram34_rightRows.map Grid.ofRows
private theorem box11391_14_gram34_right_eq : splitChild? row11391Orientation.signs box11391_14_gram34_run0 0 0 5 11 (-161547793876715) true = box11391_14_gram34_right := by decide +kernel

private def box11391_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram34_left.bind (run row11391Orientation.signs 6 0xb2a8b2a6a2b582b5b875b275))).map Grid.toRows)
private def box11391_14_gram35_run0 : Option (Grid 12) := box11391_14_gram35_run0Rows.map Grid.ofRows
private theorem box11391_14_gram35_run0_eq : (box11391_14_gram34_left.bind (run row11391Orientation.signs 6 0xb2a8b2a6a2b582b5b875b275)) = box11391_14_gram35_run0 := by decide +kernel

private theorem box11391_14_gram35_run : box11391_14_gram34_left.bind (run row11391Orientation.signs 6 0xb2a8b2a6a2b582b5b875b275) = box11391_14_gram35_run0 :=
  box11391_14_gram35_run0_eq

def box11391_14_gram35 : Tree 12 := .close 6 0xb2a8b2a6a2b582b5b875b275
private theorem box11391_14_gram35_checked : box11391_14_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram35_run (by decide +kernel)

private def box11391_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram34_right.bind (run row11391Orientation.signs 4 0x74b582b5b285b875))).map Grid.toRows)
private def box11391_14_gram36_run0 : Option (Grid 12) := box11391_14_gram36_run0Rows.map Grid.ofRows
private theorem box11391_14_gram36_run0_eq : (box11391_14_gram34_right.bind (run row11391Orientation.signs 4 0x74b582b5b285b875)) = box11391_14_gram36_run0 := by decide +kernel

private theorem box11391_14_gram36_run : box11391_14_gram34_right.bind (run row11391Orientation.signs 4 0x74b582b5b285b875) = box11391_14_gram36_run0 :=
  box11391_14_gram36_run0_eq

private def box11391_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram36_run0 0 0 5 10 (141622774436082) false).map Grid.toRows)
private def box11391_14_gram36_left : Option (Grid 12) := box11391_14_gram36_leftRows.map Grid.ofRows
private theorem box11391_14_gram36_left_eq : splitChild? row11391Orientation.signs box11391_14_gram36_run0 0 0 5 10 (141622774436082) false = box11391_14_gram36_left := by decide +kernel

private def box11391_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram36_run0 0 0 5 10 (141622774436082) true).map Grid.toRows)
private def box11391_14_gram36_right : Option (Grid 12) := box11391_14_gram36_rightRows.map Grid.ofRows
private theorem box11391_14_gram36_right_eq : splitChild? row11391Orientation.signs box11391_14_gram36_run0 0 0 5 10 (141622774436082) true = box11391_14_gram36_right := by decide +kernel

private def box11391_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram36_left.bind (run row11391Orientation.signs 7 0xa4b7b4a7b475a475a7b574a5a785))).map Grid.toRows)
private def box11391_14_gram37_run0 : Option (Grid 12) := box11391_14_gram37_run0Rows.map Grid.ofRows
private theorem box11391_14_gram37_run0_eq : (box11391_14_gram36_left.bind (run row11391Orientation.signs 7 0xa4b7b4a7b475a475a7b574a5a785)) = box11391_14_gram37_run0 := by decide +kernel

private theorem box11391_14_gram37_run : box11391_14_gram36_left.bind (run row11391Orientation.signs 7 0xa4b7b4a7b475a475a7b574a5a785) = box11391_14_gram37_run0 :=
  box11391_14_gram37_run0_eq

def box11391_14_gram37 : Tree 12 := .close 7 0xa4b7b4a7b475a475a7b574a5a785
private theorem box11391_14_gram37_checked : box11391_14_gram37.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram37_run (by decide +kernel)

private def box11391_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram36_right.bind (run row11391Orientation.signs 7 0x7281218082baa2b8b2a682a5a285))).map Grid.toRows)
private def box11391_14_gram38_run0 : Option (Grid 12) := box11391_14_gram38_run0Rows.map Grid.ofRows
private theorem box11391_14_gram38_run0_eq : (box11391_14_gram36_right.bind (run row11391Orientation.signs 7 0x7281218082baa2b8b2a682a5a285)) = box11391_14_gram38_run0 := by decide +kernel

private theorem box11391_14_gram38_run : box11391_14_gram36_right.bind (run row11391Orientation.signs 7 0x7281218082baa2b8b2a682a5a285) = box11391_14_gram38_run0 :=
  box11391_14_gram38_run0_eq

def box11391_14_gram38 : Tree 12 := .close 7 0x7281218082baa2b8b2a682a5a285
private theorem box11391_14_gram38_checked : box11391_14_gram38.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram38_run (by decide +kernel)

def box11391_14_gram36 : Tree 12 := .split 4 0x74b582b5b285b875 5 10 (141622774436082) box11391_14_gram37 box11391_14_gram38
private theorem box11391_14_gram36_checked : box11391_14_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram36_run box11391_14_gram36_left_eq box11391_14_gram36_right_eq box11391_14_gram37_checked box11391_14_gram38_checked

def box11391_14_gram34 : Tree 12 := .split 3 0x875353a882a5 5 11 (-161547793876715) box11391_14_gram35 box11391_14_gram36
private theorem box11391_14_gram34_checked : box11391_14_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram34_run box11391_14_gram34_left_eq box11391_14_gram34_right_eq box11391_14_gram35_checked box11391_14_gram36_checked

private def box11391_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram33_right.bind (run row11391Orientation.signs 1 0xa054))).map Grid.toRows)
private def box11391_14_gram39_run0 : Option (Grid 12) := box11391_14_gram39_run0Rows.map Grid.ofRows
private theorem box11391_14_gram39_run0_eq : (box11391_14_gram33_right.bind (run row11391Orientation.signs 1 0xa054)) = box11391_14_gram39_run0 := by decide +kernel

private theorem box11391_14_gram39_run : box11391_14_gram33_right.bind (run row11391Orientation.signs 1 0xa054) = box11391_14_gram39_run0 :=
  box11391_14_gram39_run0_eq

def box11391_14_gram39 : Tree 12 := .close 1 0xa054
private theorem box11391_14_gram39_checked : box11391_14_gram39.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram39_run (by decide +kernel)

def box11391_14_gram33 : Tree 12 := .split 0 0x0 5 10 (164191656871557) box11391_14_gram34 box11391_14_gram39
private theorem box11391_14_gram33_checked : box11391_14_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram33_run box11391_14_gram33_left_eq box11391_14_gram33_right_eq box11391_14_gram34_checked box11391_14_gram39_checked

private def box11391_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram32_right.bind (run row11391Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box11391_14_gram40_run0 : Option (Grid 12) := box11391_14_gram40_run0Rows.map Grid.ofRows
private theorem box11391_14_gram40_run0_eq : (box11391_14_gram32_right.bind (run row11391Orientation.signs 1 0x53a8)) = box11391_14_gram40_run0 := by decide +kernel

private theorem box11391_14_gram40_run : box11391_14_gram32_right.bind (run row11391Orientation.signs 1 0x53a8) = box11391_14_gram40_run0 :=
  box11391_14_gram40_run0_eq

private def box11391_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram40_run0 0 0 5 11 (-73916127129659) false).map Grid.toRows)
private def box11391_14_gram40_left : Option (Grid 12) := box11391_14_gram40_leftRows.map Grid.ofRows
private theorem box11391_14_gram40_left_eq : splitChild? row11391Orientation.signs box11391_14_gram40_run0 0 0 5 11 (-73916127129659) false = box11391_14_gram40_left := by decide +kernel

private def box11391_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram40_run0 0 0 5 11 (-73916127129659) true).map Grid.toRows)
private def box11391_14_gram40_right : Option (Grid 12) := box11391_14_gram40_rightRows.map Grid.ofRows
private theorem box11391_14_gram40_right_eq : splitChild? row11391Orientation.signs box11391_14_gram40_run0 0 0 5 11 (-73916127129659) true = box11391_14_gram40_right := by decide +kernel

private def box11391_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram40_left.bind (run row11391Orientation.signs 2 0xa5b965b9))).map Grid.toRows)
private def box11391_14_gram41_run0 : Option (Grid 12) := box11391_14_gram41_run0Rows.map Grid.ofRows
private theorem box11391_14_gram41_run0_eq : (box11391_14_gram40_left.bind (run row11391Orientation.signs 2 0xa5b965b9)) = box11391_14_gram41_run0 := by decide +kernel

private theorem box11391_14_gram41_run : box11391_14_gram40_left.bind (run row11391Orientation.signs 2 0xa5b965b9) = box11391_14_gram41_run0 :=
  box11391_14_gram41_run0_eq

private def box11391_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram41_run0 0 0 5 10 (151337376742300) false).map Grid.toRows)
private def box11391_14_gram41_left : Option (Grid 12) := box11391_14_gram41_leftRows.map Grid.ofRows
private theorem box11391_14_gram41_left_eq : splitChild? row11391Orientation.signs box11391_14_gram41_run0 0 0 5 10 (151337376742300) false = box11391_14_gram41_left := by decide +kernel

private def box11391_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram41_run0 0 0 5 10 (151337376742300) true).map Grid.toRows)
private def box11391_14_gram41_right : Option (Grid 12) := box11391_14_gram41_rightRows.map Grid.ofRows
private theorem box11391_14_gram41_right_eq : splitChild? row11391Orientation.signs box11391_14_gram41_run0 0 0 5 10 (151337376742300) true = box11391_14_gram41_right := by decide +kernel

private def box11391_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram41_left.bind (run row11391Orientation.signs 3 0x86a5875365ba))).map Grid.toRows)
private def box11391_14_gram42_run0 : Option (Grid 12) := box11391_14_gram42_run0Rows.map Grid.ofRows
private theorem box11391_14_gram42_run0_eq : (box11391_14_gram41_left.bind (run row11391Orientation.signs 3 0x86a5875365ba)) = box11391_14_gram42_run0 := by decide +kernel

private theorem box11391_14_gram42_run : box11391_14_gram41_left.bind (run row11391Orientation.signs 3 0x86a5875365ba) = box11391_14_gram42_run0 :=
  box11391_14_gram42_run0_eq

private def box11391_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram42_run0 0 0 5 11 (-96485009565134) false).map Grid.toRows)
private def box11391_14_gram42_left : Option (Grid 12) := box11391_14_gram42_leftRows.map Grid.ofRows
private theorem box11391_14_gram42_left_eq : splitChild? row11391Orientation.signs box11391_14_gram42_run0 0 0 5 11 (-96485009565134) false = box11391_14_gram42_left := by decide +kernel

private def box11391_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram42_run0 0 0 5 11 (-96485009565134) true).map Grid.toRows)
private def box11391_14_gram42_right : Option (Grid 12) := box11391_14_gram42_rightRows.map Grid.ofRows
private theorem box11391_14_gram42_right_eq : splitChild? row11391Orientation.signs box11391_14_gram42_run0 0 0 5 11 (-96485009565134) true = box11391_14_gram42_right := by decide +kernel

private def box11391_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram42_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_14_gram43_run0 : Option (Grid 12) := box11391_14_gram43_run0Rows.map Grid.ofRows
private theorem box11391_14_gram43_run0_eq : (box11391_14_gram42_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_14_gram43_run0 := by decide +kernel

private theorem box11391_14_gram43_run : box11391_14_gram42_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_14_gram43_run0 :=
  box11391_14_gram43_run0_eq

def box11391_14_gram43 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_14_gram43_checked : box11391_14_gram43.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram43_run (by decide +kernel)

private def box11391_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram42_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_14_gram44_run0 : Option (Grid 12) := box11391_14_gram44_run0Rows.map Grid.ofRows
private theorem box11391_14_gram44_run0_eq : (box11391_14_gram42_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_14_gram44_run0 := by decide +kernel

private theorem box11391_14_gram44_run : box11391_14_gram42_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_14_gram44_run0 :=
  box11391_14_gram44_run0_eq

def box11391_14_gram44 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_14_gram44_checked : box11391_14_gram44.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram44_run (by decide +kernel)

def box11391_14_gram42 : Tree 12 := .split 3 0x86a5875365ba 5 11 (-96485009565134) box11391_14_gram43 box11391_14_gram44
private theorem box11391_14_gram42_checked : box11391_14_gram42.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram42_run box11391_14_gram42_left_eq box11391_14_gram42_right_eq box11391_14_gram43_checked box11391_14_gram44_checked

private def box11391_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram41_right.bind (run row11391Orientation.signs 13 0x84baa4b9b4a9a4b8b4a8b896b87598a486a4875386a5b4a5a485))).map Grid.toRows)
private def box11391_14_gram45_run0 : Option (Grid 12) := box11391_14_gram45_run0Rows.map Grid.ofRows
private theorem box11391_14_gram45_run0_eq : (box11391_14_gram41_right.bind (run row11391Orientation.signs 13 0x84baa4b9b4a9a4b8b4a8b896b87598a486a4875386a5b4a5a485)) = box11391_14_gram45_run0 := by decide +kernel

private theorem box11391_14_gram45_run : box11391_14_gram41_right.bind (run row11391Orientation.signs 13 0x84baa4b9b4a9a4b8b4a8b896b87598a486a4875386a5b4a5a485) = box11391_14_gram45_run0 :=
  box11391_14_gram45_run0_eq

def box11391_14_gram45 : Tree 12 := .close 13 0x84baa4b9b4a9a4b8b4a8b896b87598a486a4875386a5b4a5a485
private theorem box11391_14_gram45_checked : box11391_14_gram45.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram45_run (by decide +kernel)

def box11391_14_gram41 : Tree 12 := .split 2 0xa5b965b9 5 10 (151337376742300) box11391_14_gram42 box11391_14_gram45
private theorem box11391_14_gram41_checked : box11391_14_gram41.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box11391_14_gram41_run box11391_14_gram41_left_eq box11391_14_gram41_right_eq box11391_14_gram42_checked box11391_14_gram45_checked

private def box11391_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram40_right.bind (run row11391Orientation.signs 24 0x70327081a2b692b6b276b295a78576b997b692b6b276b29587538143438176b992b6b27697b5b295765495ba65baa5b9))).map Grid.toRows)
private def box11391_14_gram46_run0 : Option (Grid 12) := box11391_14_gram46_run0Rows.map Grid.ofRows
private theorem box11391_14_gram46_run0_eq : (box11391_14_gram40_right.bind (run row11391Orientation.signs 24 0x70327081a2b692b6b276b295a78576b997b692b6b276b29587538143438176b992b6b27697b5b295765495ba65baa5b9)) = box11391_14_gram46_run0 := by decide +kernel

private theorem box11391_14_gram46_run : box11391_14_gram40_right.bind (run row11391Orientation.signs 24 0x70327081a2b692b6b276b295a78576b997b692b6b276b29587538143438176b992b6b27697b5b295765495ba65baa5b9) = box11391_14_gram46_run0 :=
  box11391_14_gram46_run0_eq

private def box11391_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram46_run0 0 0 5 11 (-51347244694185) false).map Grid.toRows)
private def box11391_14_gram46_left : Option (Grid 12) := box11391_14_gram46_leftRows.map Grid.ofRows
private theorem box11391_14_gram46_left_eq : splitChild? row11391Orientation.signs box11391_14_gram46_run0 0 0 5 11 (-51347244694185) false = box11391_14_gram46_left := by decide +kernel

private def box11391_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_14_gram46_run0 0 0 5 11 (-51347244694185) true).map Grid.toRows)
private def box11391_14_gram46_right : Option (Grid 12) := box11391_14_gram46_rightRows.map Grid.ofRows
private theorem box11391_14_gram46_right_eq : splitChild? row11391Orientation.signs box11391_14_gram46_run0 0 0 5 11 (-51347244694185) true = box11391_14_gram46_right := by decide +kernel

private def box11391_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram46_left.bind (run row11391Orientation.signs 6 0xba85b8a2b852b2a882a5b875))).map Grid.toRows)
private def box11391_14_gram47_run0 : Option (Grid 12) := box11391_14_gram47_run0Rows.map Grid.ofRows
private theorem box11391_14_gram47_run0_eq : (box11391_14_gram46_left.bind (run row11391Orientation.signs 6 0xba85b8a2b852b2a882a5b875)) = box11391_14_gram47_run0 := by decide +kernel

private theorem box11391_14_gram47_run : box11391_14_gram46_left.bind (run row11391Orientation.signs 6 0xba85b8a2b852b2a882a5b875) = box11391_14_gram47_run0 :=
  box11391_14_gram47_run0_eq

def box11391_14_gram47 : Tree 12 := .close 6 0xba85b8a2b852b2a882a5b875
private theorem box11391_14_gram47_checked : box11391_14_gram47.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box11391_14_gram47_run (by decide +kernel)

private def box11391_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram46_right.bind (run row11391Orientation.signs 32 0x827187212130321072baa7b93298218797b6a2b692b672b6b27698b597b5b8a587a582a5b2958295a78593548143b8a2937281724371213076ba95baa7b976b9a5b953a797b6a2b692b6b276a7b597b576b574b582a5b495b295b8753270))).map Grid.toRows)
private def box11391_14_gram48_run0 : Option (Grid 12) := box11391_14_gram48_run0Rows.map Grid.ofRows
private theorem box11391_14_gram48_run0_eq : (box11391_14_gram46_right.bind (run row11391Orientation.signs 32 0x827187212130321072baa7b93298218797b6a2b692b672b6b27698b597b5b8a587a582a5b2958295a78593548143b8a2937281724371213076ba95baa7b976b9a5b953a797b6a2b692b6b276a7b597b576b574b582a5b495b295b8753270)) = box11391_14_gram48_run0 := by decide +kernel

private def box11391_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_14_gram48_run0.bind (run row11391Orientation.signs 15 0x827187212130321072baa7b93298218797b6a2b692b672b6b27698b597b5))).map Grid.toRows)
private def box11391_14_gram48_run32 : Option (Grid 12) := box11391_14_gram48_run32Rows.map Grid.ofRows
private theorem box11391_14_gram48_run32_eq : (box11391_14_gram48_run0.bind (run row11391Orientation.signs 15 0x827187212130321072baa7b93298218797b6a2b692b672b6b27698b597b5)) = box11391_14_gram48_run32 := by decide +kernel

private theorem box11391_14_gram48_run : box11391_14_gram46_right.bind (run row11391Orientation.signs 47 0x827187212130321072baa7b93298218797b6a2b692b672b6b27698b597b5b8a587a582a5b2958295a78593548143b8a2937281724371213076ba95baa7b976b9a5b953a797b6a2b692b6b276a7b597b576b574b582a5b495b295b8753270) = box11391_14_gram48_run32 :=
  run_from_eq row11391Orientation.signs 32 15 0x827187212130321072baa7b93298218797b6a2b692b672b6b27698b597b5b8a587a582a5b2958295a78593548143b8a2937281724371213076ba95baa7b976b9a5b953a797b6a2b692b6b276a7b597b576b574b582a5b495b295b8753270 box11391_14_gram48_run0_eq (box11391_14_gram48_run32_eq)

def box11391_14_gram48 : Tree 12 := .close 47 0x827187212130321072baa7b93298218797b6a2b692b672b6b27698b597b5b8a587a582a5b2958295a78593548143b8a2937281724371213076ba95baa7b976b9a5b953a797b6a2b692b6b276a7b597b576b574b582a5b495b295b8753270
private theorem box11391_14_gram48_checked : box11391_14_gram48.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box11391_14_gram48_run (by decide +kernel)

def box11391_14_gram46 : Tree 12 := .split 24 0x70327081a2b692b6b276b295a78576b997b692b6b276b29587538143438176b992b6b27697b5b295765495ba65baa5b9 5 11 (-51347244694185) box11391_14_gram47 box11391_14_gram48
private theorem box11391_14_gram46_checked : box11391_14_gram46.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram46_run box11391_14_gram46_left_eq box11391_14_gram46_right_eq box11391_14_gram47_checked box11391_14_gram48_checked

def box11391_14_gram40 : Tree 12 := .split 1 0x53a8 5 11 (-73916127129659) box11391_14_gram41 box11391_14_gram46
private theorem box11391_14_gram40_checked : box11391_14_gram40.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram40_run box11391_14_gram40_left_eq box11391_14_gram40_right_eq box11391_14_gram41_checked box11391_14_gram46_checked

def box11391_14_gram32 : Tree 12 := .split 1 0x2130 5 11 (-119053892000608) box11391_14_gram33 box11391_14_gram40
private theorem box11391_14_gram32_checked : box11391_14_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_14_gram32_run box11391_14_gram32_left_eq box11391_14_gram32_right_eq box11391_14_gram33_checked box11391_14_gram40_checked

def box11391_14_gram0 : Tree 12 := .split 4 0x81433270a384b372 5 10 (119053892000608) box11391_14_gram1 box11391_14_gram32
private theorem box11391_14_gram0_checked : box11391_14_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_14_start = true :=
  Tree.checkToFrom_split_eq box11391_14_gram0_run box11391_14_gram0_left_eq box11391_14_gram0_right_eq box11391_14_gram1_checked box11391_14_gram32_checked

def box11391_14 : CoherenceTree 12 := .box box11391_14_gram0

theorem box11391_14_checked : box11391_14.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11391_14_gram0)
    box11391_14_start_eq box11391_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
