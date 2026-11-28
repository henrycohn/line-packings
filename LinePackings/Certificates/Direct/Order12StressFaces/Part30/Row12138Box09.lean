module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12138_9_start : Option (Grid 12) := box12138_9_startRows.map Grid.ofRows
private theorem box12138_9_start_eq : (some (angleStart row12138Pattern row12138Cuts (208590549928640, 208959985835573))) = box12138_9_start := by decide +kernel

private def box12138_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_start.bind (run row12138Orientation.signs 11 0x4031213064a76497a8b596b586b582b5a974b0834371))).map Grid.toRows)
private def box12138_9_gram0_run0 : Option (Grid 12) := box12138_9_gram0_run0Rows.map Grid.ofRows
private theorem box12138_9_gram0_run0_eq : (box12138_9_start.bind (run row12138Orientation.signs 11 0x4031213064a76497a8b596b586b582b5a974b0834371)) = box12138_9_gram0_run0 := by decide +kernel

private theorem box12138_9_gram0_run : box12138_9_start.bind (run row12138Orientation.signs 11 0x4031213064a76497a8b596b586b582b5a974b0834371) = box12138_9_gram0_run0 :=
  box12138_9_gram0_run0_eq

private def box12138_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram0_run0 0 0 8 10 (-115210183657350) false).map Grid.toRows)
private def box12138_9_gram0_left : Option (Grid 12) := box12138_9_gram0_leftRows.map Grid.ofRows
private theorem box12138_9_gram0_left_eq : splitChild? row12138Orientation.signs box12138_9_gram0_run0 0 0 8 10 (-115210183657350) false = box12138_9_gram0_left := by decide +kernel

private def box12138_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram0_run0 0 0 8 10 (-115210183657350) true).map Grid.toRows)
private def box12138_9_gram0_right : Option (Grid 12) := box12138_9_gram0_rightRows.map Grid.ofRows
private theorem box12138_9_gram0_right_eq : splitChild? row12138Orientation.signs box12138_9_gram0_run0 0 0 8 10 (-115210183657350) true = box12138_9_gram0_right := by decide +kernel

private def box12138_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram0_left.bind (run row12138Orientation.signs 32 0x612021b8b8a787b6b286b176b1846184608486748174807487648491408187418640612064a8b8a761a7a19784a686a481946084a8648764849140818741864084a686a48194a9846084408186ba84a686a4b19481949174a86486ba74ba64bab4a884a682a5))).map Grid.toRows)
private def box12138_9_gram1_run0 : Option (Grid 12) := box12138_9_gram1_run0Rows.map Grid.ofRows
private theorem box12138_9_gram1_run0_eq : (box12138_9_gram0_left.bind (run row12138Orientation.signs 32 0x612021b8b8a787b6b286b176b1846184608486748174807487648491408187418640612064a8b8a761a7a19784a686a481946084a8648764849140818741864084a686a48194a9846084408186ba84a686a4b19481949174a86486ba74ba64bab4a884a682a5)) = box12138_9_gram1_run0 := by decide +kernel

private def box12138_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram1_run0.bind (run row12138Orientation.signs 19 0x612021b8b8a787b6b286b176b1846184608486748174807487648491408187418640612064a8))).map Grid.toRows)
private def box12138_9_gram1_run32 : Option (Grid 12) := box12138_9_gram1_run32Rows.map Grid.ofRows
private theorem box12138_9_gram1_run32_eq : (box12138_9_gram1_run0.bind (run row12138Orientation.signs 19 0x612021b8b8a787b6b286b176b1846184608486748174807487648491408187418640612064a8)) = box12138_9_gram1_run32 := by decide +kernel

private theorem box12138_9_gram1_run : box12138_9_gram0_left.bind (run row12138Orientation.signs 51 0x612021b8b8a787b6b286b176b1846184608486748174807487648491408187418640612064a8b8a761a7a19784a686a481946084a8648764849140818741864084a686a48194a9846084408186ba84a686a4b19481949174a86486ba74ba64bab4a884a682a5) = box12138_9_gram1_run32 :=
  run_from_eq row12138Orientation.signs 32 19 0x612021b8b8a787b6b286b176b1846184608486748174807487648491408187418640612064a8b8a761a7a19784a686a481946084a8648764849140818741864084a686a48194a9846084408186ba84a686a4b19481949174a86486ba74ba64bab4a884a682a5 box12138_9_gram1_run0_eq (box12138_9_gram1_run32_eq)

def box12138_9_gram1 : Tree 12 := .close 51 0x612021b8b8a787b6b286b176b1846184608486748174807487648491408187418640612064a8b8a761a7a19784a686a481946084a8648764849140818741864084a686a48194a9846084408186ba84a686a4b19481949174a86486ba74ba64bab4a884a682a5
private theorem box12138_9_gram1_checked : box12138_9_gram1.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram1_run (by decide +kernel)

private theorem box12138_9_gram2_run : box12138_9_gram0_right.bind (run row12138Orientation.signs 0 0x0) = box12138_9_gram0_right :=
  run_from_zero row12138Orientation.signs 0 box12138_9_gram0_right

private def box12138_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram0_right 0 0 8 11 (-114058343259799) false).map Grid.toRows)
private def box12138_9_gram2_left : Option (Grid 12) := box12138_9_gram2_leftRows.map Grid.ofRows
private theorem box12138_9_gram2_left_eq : splitChild? row12138Orientation.signs box12138_9_gram0_right 0 0 8 11 (-114058343259799) false = box12138_9_gram2_left := by decide +kernel

private def box12138_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram0_right 0 0 8 11 (-114058343259799) true).map Grid.toRows)
private def box12138_9_gram2_right : Option (Grid 12) := box12138_9_gram2_rightRows.map Grid.ofRows
private theorem box12138_9_gram2_right_eq : splitChild? row12138Orientation.signs box12138_9_gram0_right 0 0 8 11 (-114058343259799) true = box12138_9_gram2_right := by decide +kernel

private def box12138_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram2_left.bind (run row12138Orientation.signs 7 0x719491848174817384b9b4a887b3))).map Grid.toRows)
private def box12138_9_gram3_run0 : Option (Grid 12) := box12138_9_gram3_run0Rows.map Grid.ofRows
private theorem box12138_9_gram3_run0_eq : (box12138_9_gram2_left.bind (run row12138Orientation.signs 7 0x719491848174817384b9b4a887b3)) = box12138_9_gram3_run0 := by decide +kernel

private theorem box12138_9_gram3_run : box12138_9_gram2_left.bind (run row12138Orientation.signs 7 0x719491848174817384b9b4a887b3) = box12138_9_gram3_run0 :=
  box12138_9_gram3_run0_eq

def box12138_9_gram3 : Tree 12 := .close 7 0x719491848174817384b9b4a887b3
private theorem box12138_9_gram3_checked : box12138_9_gram3.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram3_run (by decide +kernel)

private theorem box12138_9_gram4_run : box12138_9_gram2_right.bind (run row12138Orientation.signs 0 0x0) = box12138_9_gram2_right :=
  run_from_zero row12138Orientation.signs 0 box12138_9_gram2_right

private def box12138_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram2_right 0 0 8 10 (-71446237879839) false).map Grid.toRows)
private def box12138_9_gram4_left : Option (Grid 12) := box12138_9_gram4_leftRows.map Grid.ofRows
private theorem box12138_9_gram4_left_eq : splitChild? row12138Orientation.signs box12138_9_gram2_right 0 0 8 10 (-71446237879839) false = box12138_9_gram4_left := by decide +kernel

private def box12138_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram2_right 0 0 8 10 (-71446237879839) true).map Grid.toRows)
private def box12138_9_gram4_right : Option (Grid 12) := box12138_9_gram4_rightRows.map Grid.ofRows
private theorem box12138_9_gram4_right_eq : splitChild? row12138Orientation.signs box12138_9_gram2_right 0 0 8 10 (-71446237879839) true = box12138_9_gram4_right := by decide +kernel

private theorem box12138_9_gram5_run : box12138_9_gram4_left.bind (run row12138Orientation.signs 0 0x0) = box12138_9_gram4_left :=
  run_from_zero row12138Orientation.signs 0 box12138_9_gram4_left

private def box12138_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram4_left 0 0 8 11 (-70870317681064) false).map Grid.toRows)
private def box12138_9_gram5_left : Option (Grid 12) := box12138_9_gram5_leftRows.map Grid.ofRows
private theorem box12138_9_gram5_left_eq : splitChild? row12138Orientation.signs box12138_9_gram4_left 0 0 8 11 (-70870317681064) false = box12138_9_gram5_left := by decide +kernel

private def box12138_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram4_left 0 0 8 11 (-70870317681064) true).map Grid.toRows)
private def box12138_9_gram5_right : Option (Grid 12) := box12138_9_gram5_rightRows.map Grid.ofRows
private theorem box12138_9_gram5_right_eq : splitChild? row12138Orientation.signs box12138_9_gram4_left 0 0 8 11 (-70870317681064) true = box12138_9_gram5_right := by decide +kernel

private def box12138_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram5_left.bind (run row12138Orientation.signs 2 0x84b9b4a8))).map Grid.toRows)
private def box12138_9_gram6_run0 : Option (Grid 12) := box12138_9_gram6_run0Rows.map Grid.ofRows
private theorem box12138_9_gram6_run0_eq : (box12138_9_gram5_left.bind (run row12138Orientation.signs 2 0x84b9b4a8)) = box12138_9_gram6_run0 := by decide +kernel

private theorem box12138_9_gram6_run : box12138_9_gram5_left.bind (run row12138Orientation.signs 2 0x84b9b4a8) = box12138_9_gram6_run0 :=
  box12138_9_gram6_run0_eq

private def box12138_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram6_run0 0 0 8 10 (-93328210768595) false).map Grid.toRows)
private def box12138_9_gram6_left : Option (Grid 12) := box12138_9_gram6_leftRows.map Grid.ofRows
private theorem box12138_9_gram6_left_eq : splitChild? row12138Orientation.signs box12138_9_gram6_run0 0 0 8 10 (-93328210768595) false = box12138_9_gram6_left := by decide +kernel

private def box12138_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram6_run0 0 0 8 10 (-93328210768595) true).map Grid.toRows)
private def box12138_9_gram6_right : Option (Grid 12) := box12138_9_gram6_rightRows.map Grid.ofRows
private theorem box12138_9_gram6_right_eq : splitChild? row12138Orientation.signs box12138_9_gram6_run0 0 0 8 10 (-93328210768595) true = box12138_9_gram6_right := by decide +kernel

private def box12138_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram6_left.bind (run row12138Orientation.signs 7 0x91849174817487ba74ba84b9b4a8))).map Grid.toRows)
private def box12138_9_gram7_run0 : Option (Grid 12) := box12138_9_gram7_run0Rows.map Grid.ofRows
private theorem box12138_9_gram7_run0_eq : (box12138_9_gram6_left.bind (run row12138Orientation.signs 7 0x91849174817487ba74ba84b9b4a8)) = box12138_9_gram7_run0 := by decide +kernel

private theorem box12138_9_gram7_run : box12138_9_gram6_left.bind (run row12138Orientation.signs 7 0x91849174817487ba74ba84b9b4a8) = box12138_9_gram7_run0 :=
  box12138_9_gram7_run0_eq

def box12138_9_gram7 : Tree 12 := .close 7 0x91849174817487ba74ba84b9b4a8
private theorem box12138_9_gram7_checked : box12138_9_gram7.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram7_run (by decide +kernel)

private def box12138_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram6_right.bind (run row12138Orientation.signs 11 0x819491749741719491848174719491848174817387ba))).map Grid.toRows)
private def box12138_9_gram8_run0 : Option (Grid 12) := box12138_9_gram8_run0Rows.map Grid.ofRows
private theorem box12138_9_gram8_run0_eq : (box12138_9_gram6_right.bind (run row12138Orientation.signs 11 0x819491749741719491848174719491848174817387ba)) = box12138_9_gram8_run0 := by decide +kernel

private theorem box12138_9_gram8_run : box12138_9_gram6_right.bind (run row12138Orientation.signs 11 0x819491749741719491848174719491848174817387ba) = box12138_9_gram8_run0 :=
  box12138_9_gram8_run0_eq

def box12138_9_gram8 : Tree 12 := .close 11 0x819491749741719491848174719491848174817387ba
private theorem box12138_9_gram8_checked : box12138_9_gram8.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram8_run (by decide +kernel)

def box12138_9_gram6 : Tree 12 := .split 2 0x84b9b4a8 8 10 (-93328210768595) box12138_9_gram7 box12138_9_gram8
private theorem box12138_9_gram6_checked : box12138_9_gram6.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram6_run box12138_9_gram6_left_eq box12138_9_gram6_right_eq box12138_9_gram7_checked box12138_9_gram8_checked

private theorem box12138_9_gram9_run : box12138_9_gram5_right.bind (run row12138Orientation.signs 0 0x0) = box12138_9_gram5_right :=
  run_from_zero row12138Orientation.signs 0 box12138_9_gram5_right

private def box12138_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram5_right 0 0 8 10 (-93328210768595) false).map Grid.toRows)
private def box12138_9_gram9_left : Option (Grid 12) := box12138_9_gram9_leftRows.map Grid.ofRows
private theorem box12138_9_gram9_left_eq : splitChild? row12138Orientation.signs box12138_9_gram5_right 0 0 8 10 (-93328210768595) false = box12138_9_gram9_left := by decide +kernel

private def box12138_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram5_right 0 0 8 10 (-93328210768595) true).map Grid.toRows)
private def box12138_9_gram9_right : Option (Grid 12) := box12138_9_gram9_rightRows.map Grid.ofRows
private theorem box12138_9_gram9_right_eq : splitChild? row12138Orientation.signs box12138_9_gram5_right 0 0 8 10 (-93328210768595) true = box12138_9_gram9_right := by decide +kernel

private def box12138_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram9_left.bind (run row12138Orientation.signs 4 0x84a686ba86a787ba))).map Grid.toRows)
private def box12138_9_gram10_run0 : Option (Grid 12) := box12138_9_gram10_run0Rows.map Grid.ofRows
private theorem box12138_9_gram10_run0_eq : (box12138_9_gram9_left.bind (run row12138Orientation.signs 4 0x84a686ba86a787ba)) = box12138_9_gram10_run0 := by decide +kernel

private theorem box12138_9_gram10_run : box12138_9_gram9_left.bind (run row12138Orientation.signs 4 0x84a686ba86a787ba) = box12138_9_gram10_run0 :=
  box12138_9_gram10_run0_eq

private def box12138_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram10_run0 0 0 8 11 (-49276304891696) false).map Grid.toRows)
private def box12138_9_gram10_left : Option (Grid 12) := box12138_9_gram10_leftRows.map Grid.ofRows
private theorem box12138_9_gram10_left_eq : splitChild? row12138Orientation.signs box12138_9_gram10_run0 0 0 8 11 (-49276304891696) false = box12138_9_gram10_left := by decide +kernel

private def box12138_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram10_run0 0 0 8 11 (-49276304891696) true).map Grid.toRows)
private def box12138_9_gram10_right : Option (Grid 12) := box12138_9_gram10_rightRows.map Grid.ofRows
private theorem box12138_9_gram10_right_eq : splitChild? row12138Orientation.signs box12138_9_gram10_run0 0 0 8 11 (-49276304891696) true = box12138_9_gram10_right := by decide +kernel

private def box12138_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram10_left.bind (run row12138Orientation.signs 4 0x86ba64baa3b8b4a8))).map Grid.toRows)
private def box12138_9_gram11_run0 : Option (Grid 12) := box12138_9_gram11_run0Rows.map Grid.ofRows
private theorem box12138_9_gram11_run0_eq : (box12138_9_gram10_left.bind (run row12138Orientation.signs 4 0x86ba64baa3b8b4a8)) = box12138_9_gram11_run0 := by decide +kernel

private theorem box12138_9_gram11_run : box12138_9_gram10_left.bind (run row12138Orientation.signs 4 0x86ba64baa3b8b4a8) = box12138_9_gram11_run0 :=
  box12138_9_gram11_run0_eq

private def box12138_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram11_run0 0 0 8 10 (-104269197212973) false).map Grid.toRows)
private def box12138_9_gram11_left : Option (Grid 12) := box12138_9_gram11_leftRows.map Grid.ofRows
private theorem box12138_9_gram11_left_eq : splitChild? row12138Orientation.signs box12138_9_gram11_run0 0 0 8 10 (-104269197212973) false = box12138_9_gram11_left := by decide +kernel

private def box12138_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram11_run0 0 0 8 10 (-104269197212973) true).map Grid.toRows)
private def box12138_9_gram11_right : Option (Grid 12) := box12138_9_gram11_rightRows.map Grid.ofRows
private theorem box12138_9_gram11_right_eq : splitChild? row12138Orientation.signs box12138_9_gram11_run0 0 0 8 10 (-104269197212973) true = box12138_9_gram11_right := by decide +kernel

private def box12138_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram11_left.bind (run row12138Orientation.signs 12 0x81b9b1a8b198a19481949174817387ba74baa9b8b4a884a6))).map Grid.toRows)
private def box12138_9_gram12_run0 : Option (Grid 12) := box12138_9_gram12_run0Rows.map Grid.ofRows
private theorem box12138_9_gram12_run0_eq : (box12138_9_gram11_left.bind (run row12138Orientation.signs 12 0x81b9b1a8b198a19481949174817387ba74baa9b8b4a884a6)) = box12138_9_gram12_run0 := by decide +kernel

private theorem box12138_9_gram12_run : box12138_9_gram11_left.bind (run row12138Orientation.signs 12 0x81b9b1a8b198a19481949174817387ba74baa9b8b4a884a6) = box12138_9_gram12_run0 :=
  box12138_9_gram12_run0_eq

def box12138_9_gram12 : Tree 12 := .close 12 0x81b9b1a8b198a19481949174817387ba74baa9b8b4a884a6
private theorem box12138_9_gram12_checked : box12138_9_gram12.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram12_run (by decide +kernel)

private def box12138_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram11_right.bind (run row12138Orientation.signs 10 0xa0866084403143ba64a8a38784a687ba86baa085))).map Grid.toRows)
private def box12138_9_gram13_run0 : Option (Grid 12) := box12138_9_gram13_run0Rows.map Grid.ofRows
private theorem box12138_9_gram13_run0_eq : (box12138_9_gram11_right.bind (run row12138Orientation.signs 10 0xa0866084403143ba64a8a38784a687ba86baa085)) = box12138_9_gram13_run0 := by decide +kernel

private theorem box12138_9_gram13_run : box12138_9_gram11_right.bind (run row12138Orientation.signs 10 0xa0866084403143ba64a8a38784a687ba86baa085) = box12138_9_gram13_run0 :=
  box12138_9_gram13_run0_eq

private def box12138_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram13_run0 0 0 8 11 (-60073311286380) false).map Grid.toRows)
private def box12138_9_gram13_left : Option (Grid 12) := box12138_9_gram13_leftRows.map Grid.ofRows
private theorem box12138_9_gram13_left_eq : splitChild? row12138Orientation.signs box12138_9_gram13_run0 0 0 8 11 (-60073311286380) false = box12138_9_gram13_left := by decide +kernel

private def box12138_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram13_run0 0 0 8 11 (-60073311286380) true).map Grid.toRows)
private def box12138_9_gram13_right : Option (Grid 12) := box12138_9_gram13_rightRows.map Grid.ofRows
private theorem box12138_9_gram13_right_eq : splitChild? row12138Orientation.signs box12138_9_gram13_run0 0 0 8 11 (-60073311286380) true = box12138_9_gram13_right := by decide +kernel

private def box12138_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram13_left.bind (run row12138Orientation.signs 9 0x918491748174817397ba87ba84b9a9b8b4a8))).map Grid.toRows)
private def box12138_9_gram14_run0 : Option (Grid 12) := box12138_9_gram14_run0Rows.map Grid.ofRows
private theorem box12138_9_gram14_run0_eq : (box12138_9_gram13_left.bind (run row12138Orientation.signs 9 0x918491748174817397ba87ba84b9a9b8b4a8)) = box12138_9_gram14_run0 := by decide +kernel

private theorem box12138_9_gram14_run : box12138_9_gram13_left.bind (run row12138Orientation.signs 9 0x918491748174817397ba87ba84b9a9b8b4a8) = box12138_9_gram14_run0 :=
  box12138_9_gram14_run0_eq

def box12138_9_gram14 : Tree 12 := .close 9 0x918491748174817397ba87ba84b9a9b8b4a8
private theorem box12138_9_gram14_checked : box12138_9_gram14.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram14_run (by decide +kernel)

private def box12138_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram13_right.bind (run row12138Orientation.signs 18 0x10b8b1a8b198a197b0868194b08460849174403197ba86ba64ba43bab4a9a9b8a3b8b0a8))).map Grid.toRows)
private def box12138_9_gram15_run0 : Option (Grid 12) := box12138_9_gram15_run0Rows.map Grid.ofRows
private theorem box12138_9_gram15_run0_eq : (box12138_9_gram13_right.bind (run row12138Orientation.signs 18 0x10b8b1a8b198a197b0868194b08460849174403197ba86ba64ba43bab4a9a9b8a3b8b0a8)) = box12138_9_gram15_run0 := by decide +kernel

private theorem box12138_9_gram15_run : box12138_9_gram13_right.bind (run row12138Orientation.signs 18 0x10b8b1a8b198a197b0868194b08460849174403197ba86ba64ba43bab4a9a9b8a3b8b0a8) = box12138_9_gram15_run0 :=
  box12138_9_gram15_run0_eq

def box12138_9_gram15 : Tree 12 := .close 18 0x10b8b1a8b198a197b0868194b08460849174403197ba86ba64ba43bab4a9a9b8a3b8b0a8
private theorem box12138_9_gram15_checked : box12138_9_gram15.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram15_run (by decide +kernel)

def box12138_9_gram13 : Tree 12 := .split 10 0xa0866084403143ba64a8a38784a687ba86baa085 8 11 (-60073311286380) box12138_9_gram14 box12138_9_gram15
private theorem box12138_9_gram13_checked : box12138_9_gram13.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box12138_9_gram13_run box12138_9_gram13_left_eq box12138_9_gram13_right_eq box12138_9_gram14_checked box12138_9_gram15_checked

def box12138_9_gram11 : Tree 12 := .split 4 0x86ba64baa3b8b4a8 8 10 (-104269197212973) box12138_9_gram12 box12138_9_gram13
private theorem box12138_9_gram11_checked : box12138_9_gram11.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram11_run box12138_9_gram11_left_eq box12138_9_gram11_right_eq box12138_9_gram12_checked box12138_9_gram13_checked

private def box12138_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram10_right.bind (run row12138Orientation.signs 10 0x304143baa3b8a387408687ba86ba64bab4a9a9b8))).map Grid.toRows)
private def box12138_9_gram16_run0 : Option (Grid 12) := box12138_9_gram16_run0Rows.map Grid.ofRows
private theorem box12138_9_gram16_run0_eq : (box12138_9_gram10_right.bind (run row12138Orientation.signs 10 0x304143baa3b8a387408687ba86ba64bab4a9a9b8)) = box12138_9_gram16_run0 := by decide +kernel

private theorem box12138_9_gram16_run : box12138_9_gram10_right.bind (run row12138Orientation.signs 10 0x304143baa3b8a387408687ba86ba64bab4a9a9b8) = box12138_9_gram16_run0 :=
  box12138_9_gram16_run0_eq

def box12138_9_gram16 : Tree 12 := .close 10 0x304143baa3b8a387408687ba86ba64bab4a9a9b8
private theorem box12138_9_gram16_checked : box12138_9_gram16.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram16_run (by decide +kernel)

def box12138_9_gram10 : Tree 12 := .split 4 0x84a686ba86a787ba 8 11 (-49276304891696) box12138_9_gram11 box12138_9_gram16
private theorem box12138_9_gram10_checked : box12138_9_gram10.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram10_run box12138_9_gram10_left_eq box12138_9_gram10_right_eq box12138_9_gram11_checked box12138_9_gram16_checked

private def box12138_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram9_right.bind (run row12138Orientation.signs 2 0x86a7a085))).map Grid.toRows)
private def box12138_9_gram17_run0 : Option (Grid 12) := box12138_9_gram17_run0Rows.map Grid.ofRows
private theorem box12138_9_gram17_run0_eq : (box12138_9_gram9_right.bind (run row12138Orientation.signs 2 0x86a7a085)) = box12138_9_gram17_run0 := by decide +kernel

private theorem box12138_9_gram17_run : box12138_9_gram9_right.bind (run row12138Orientation.signs 2 0x86a7a085) = box12138_9_gram17_run0 :=
  box12138_9_gram17_run0_eq

private def box12138_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram17_run0 0 0 8 11 (-49276304891696) false).map Grid.toRows)
private def box12138_9_gram17_left : Option (Grid 12) := box12138_9_gram17_leftRows.map Grid.ofRows
private theorem box12138_9_gram17_left_eq : splitChild? row12138Orientation.signs box12138_9_gram17_run0 0 0 8 11 (-49276304891696) false = box12138_9_gram17_left := by decide +kernel

private def box12138_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram17_run0 0 0 8 11 (-49276304891696) true).map Grid.toRows)
private def box12138_9_gram17_right : Option (Grid 12) := box12138_9_gram17_rightRows.map Grid.ofRows
private theorem box12138_9_gram17_right_eq : splitChild? row12138Orientation.signs box12138_9_gram17_run0 0 0 8 11 (-49276304891696) true = box12138_9_gram17_right := by decide +kernel

private def box12138_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram17_left.bind (run row12138Orientation.signs 3 0x84b9b4a8b083))).map Grid.toRows)
private def box12138_9_gram18_run0 : Option (Grid 12) := box12138_9_gram18_run0Rows.map Grid.ofRows
private theorem box12138_9_gram18_run0_eq : (box12138_9_gram17_left.bind (run row12138Orientation.signs 3 0x84b9b4a8b083)) = box12138_9_gram18_run0 := by decide +kernel

private theorem box12138_9_gram18_run : box12138_9_gram17_left.bind (run row12138Orientation.signs 3 0x84b9b4a8b083) = box12138_9_gram18_run0 :=
  box12138_9_gram18_run0_eq

private def box12138_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram18_run0 0 0 8 10 (-82387224324217) false).map Grid.toRows)
private def box12138_9_gram18_left : Option (Grid 12) := box12138_9_gram18_leftRows.map Grid.ofRows
private theorem box12138_9_gram18_left_eq : splitChild? row12138Orientation.signs box12138_9_gram18_run0 0 0 8 10 (-82387224324217) false = box12138_9_gram18_left := by decide +kernel

private def box12138_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram18_run0 0 0 8 10 (-82387224324217) true).map Grid.toRows)
private def box12138_9_gram18_right : Option (Grid 12) := box12138_9_gram18_rightRows.map Grid.ofRows
private theorem box12138_9_gram18_right_eq : splitChild? row12138Orientation.signs box12138_9_gram18_run0 0 0 8 10 (-82387224324217) true = box12138_9_gram18_right := by decide +kernel

private def box12138_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram18_left.bind (run row12138Orientation.signs 14 0x304140b8b0866084403143ba64a8b0a8a38784a6a08687ba86bab4a8))).map Grid.toRows)
private def box12138_9_gram19_run0 : Option (Grid 12) := box12138_9_gram19_run0Rows.map Grid.ofRows
private theorem box12138_9_gram19_run0_eq : (box12138_9_gram18_left.bind (run row12138Orientation.signs 14 0x304140b8b0866084403143ba64a8b0a8a38784a6a08687ba86bab4a8)) = box12138_9_gram19_run0 := by decide +kernel

private theorem box12138_9_gram19_run : box12138_9_gram18_left.bind (run row12138Orientation.signs 14 0x304140b8b0866084403143ba64a8b0a8a38784a6a08687ba86bab4a8) = box12138_9_gram19_run0 :=
  box12138_9_gram19_run0_eq

def box12138_9_gram19 : Tree 12 := .close 14 0x304140b8b0866084403143ba64a8b0a8a38784a6a08687ba86bab4a8
private theorem box12138_9_gram19_checked : box12138_9_gram19.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram19_run (by decide +kernel)

private def box12138_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram18_right.bind (run row12138Orientation.signs 11 0x304140b8b08643ba60b8b0a8a387a086b08487ba86ba))).map Grid.toRows)
private def box12138_9_gram20_run0 : Option (Grid 12) := box12138_9_gram20_run0Rows.map Grid.ofRows
private theorem box12138_9_gram20_run0_eq : (box12138_9_gram18_right.bind (run row12138Orientation.signs 11 0x304140b8b08643ba60b8b0a8a387a086b08487ba86ba)) = box12138_9_gram20_run0 := by decide +kernel

private theorem box12138_9_gram20_run : box12138_9_gram18_right.bind (run row12138Orientation.signs 11 0x304140b8b08643ba60b8b0a8a387a086b08487ba86ba) = box12138_9_gram20_run0 :=
  box12138_9_gram20_run0_eq

def box12138_9_gram20 : Tree 12 := .close 11 0x304140b8b08643ba60b8b0a8a387a086b08487ba86ba
private theorem box12138_9_gram20_checked : box12138_9_gram20.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram20_run (by decide +kernel)

def box12138_9_gram18 : Tree 12 := .split 3 0x84b9b4a8b083 8 10 (-82387224324217) box12138_9_gram19 box12138_9_gram20
private theorem box12138_9_gram18_checked : box12138_9_gram18.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram18_run box12138_9_gram18_left_eq box12138_9_gram18_right_eq box12138_9_gram19_checked box12138_9_gram20_checked

private def box12138_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram17_right.bind (run row12138Orientation.signs 20 0x80b4b084403184b0b480431040b8b0866084403143baa3b8b0a8a387a08687ba86ba84bab4a9a9b8))).map Grid.toRows)
private def box12138_9_gram21_run0 : Option (Grid 12) := box12138_9_gram21_run0Rows.map Grid.ofRows
private theorem box12138_9_gram21_run0_eq : (box12138_9_gram17_right.bind (run row12138Orientation.signs 20 0x80b4b084403184b0b480431040b8b0866084403143baa3b8b0a8a387a08687ba86ba84bab4a9a9b8)) = box12138_9_gram21_run0 := by decide +kernel

private theorem box12138_9_gram21_run : box12138_9_gram17_right.bind (run row12138Orientation.signs 20 0x80b4b084403184b0b480431040b8b0866084403143baa3b8b0a8a387a08687ba86ba84bab4a9a9b8) = box12138_9_gram21_run0 :=
  box12138_9_gram21_run0_eq

def box12138_9_gram21 : Tree 12 := .close 20 0x80b4b084403184b0b480431040b8b0866084403143baa3b8b0a8a387a08687ba86ba84bab4a9a9b8
private theorem box12138_9_gram21_checked : box12138_9_gram21.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram21_run (by decide +kernel)

def box12138_9_gram17 : Tree 12 := .split 2 0x86a7a085 8 11 (-49276304891696) box12138_9_gram18 box12138_9_gram21
private theorem box12138_9_gram17_checked : box12138_9_gram17.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box12138_9_gram17_run box12138_9_gram17_left_eq box12138_9_gram17_right_eq box12138_9_gram18_checked box12138_9_gram21_checked

def box12138_9_gram9 : Tree 12 := .split 0 0x0 8 10 (-93328210768595) box12138_9_gram10 box12138_9_gram17
private theorem box12138_9_gram9_checked : box12138_9_gram9.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12138_9_gram9_run box12138_9_gram9_left_eq box12138_9_gram9_right_eq box12138_9_gram10_checked box12138_9_gram17_checked

def box12138_9_gram5 : Tree 12 := .split 0 0x0 8 11 (-70870317681064) box12138_9_gram6 box12138_9_gram9
private theorem box12138_9_gram5_checked : box12138_9_gram5.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram5_run box12138_9_gram5_left_eq box12138_9_gram5_right_eq box12138_9_gram6_checked box12138_9_gram9_checked

private def box12138_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085))).map Grid.toRows)
private def box12138_9_gram22_run0 : Option (Grid 12) := box12138_9_gram22_run0Rows.map Grid.ofRows
private theorem box12138_9_gram22_run0_eq : (box12138_9_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085)) = box12138_9_gram22_run0 := by decide +kernel

private theorem box12138_9_gram22_run : box12138_9_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085) = box12138_9_gram22_run0 :=
  box12138_9_gram22_run0_eq

private def box12138_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram22_run0 0 0 8 11 (-70870317681064) false).map Grid.toRows)
private def box12138_9_gram22_left : Option (Grid 12) := box12138_9_gram22_leftRows.map Grid.ofRows
private theorem box12138_9_gram22_left_eq : splitChild? row12138Orientation.signs box12138_9_gram22_run0 0 0 8 11 (-70870317681064) false = box12138_9_gram22_left := by decide +kernel

private def box12138_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram22_run0 0 0 8 11 (-70870317681064) true).map Grid.toRows)
private def box12138_9_gram22_right : Option (Grid 12) := box12138_9_gram22_rightRows.map Grid.ofRows
private theorem box12138_9_gram22_right_eq : splitChild? row12138Orientation.signs box12138_9_gram22_run0 0 0 8 11 (-70870317681064) true = box12138_9_gram22_right := by decide +kernel

private theorem box12138_9_gram23_run : box12138_9_gram22_left.bind (run row12138Orientation.signs 0 0x0) = box12138_9_gram22_left :=
  run_from_zero row12138Orientation.signs 0 box12138_9_gram22_left

private def box12138_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram22_left 0 0 8 10 (-49564264991084) false).map Grid.toRows)
private def box12138_9_gram23_left : Option (Grid 12) := box12138_9_gram23_leftRows.map Grid.ofRows
private theorem box12138_9_gram23_left_eq : splitChild? row12138Orientation.signs box12138_9_gram22_left 0 0 8 10 (-49564264991084) false = box12138_9_gram23_left := by decide +kernel

private def box12138_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram22_left 0 0 8 10 (-49564264991084) true).map Grid.toRows)
private def box12138_9_gram23_right : Option (Grid 12) := box12138_9_gram23_rightRows.map Grid.ofRows
private theorem box12138_9_gram23_right_eq : splitChild? row12138Orientation.signs box12138_9_gram22_left 0 0 8 10 (-49564264991084) true = box12138_9_gram23_right := by decide +kernel

private def box12138_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram23_left.bind (run row12138Orientation.signs 3 0x84b9b4a886a7))).map Grid.toRows)
private def box12138_9_gram24_run0 : Option (Grid 12) := box12138_9_gram24_run0Rows.map Grid.ofRows
private theorem box12138_9_gram24_run0_eq : (box12138_9_gram23_left.bind (run row12138Orientation.signs 3 0x84b9b4a886a7)) = box12138_9_gram24_run0 := by decide +kernel

private theorem box12138_9_gram24_run : box12138_9_gram23_left.bind (run row12138Orientation.signs 3 0x84b9b4a886a7) = box12138_9_gram24_run0 :=
  box12138_9_gram24_run0_eq

private def box12138_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram24_run0 0 0 8 11 (-92464330470432) false).map Grid.toRows)
private def box12138_9_gram24_left : Option (Grid 12) := box12138_9_gram24_leftRows.map Grid.ofRows
private theorem box12138_9_gram24_left_eq : splitChild? row12138Orientation.signs box12138_9_gram24_run0 0 0 8 11 (-92464330470432) false = box12138_9_gram24_left := by decide +kernel

private def box12138_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram24_run0 0 0 8 11 (-92464330470432) true).map Grid.toRows)
private def box12138_9_gram24_right : Option (Grid 12) := box12138_9_gram24_rightRows.map Grid.ofRows
private theorem box12138_9_gram24_right_eq : splitChild? row12138Orientation.signs box12138_9_gram24_run0 0 0 8 11 (-92464330470432) true = box12138_9_gram24_right := by decide +kernel

private def box12138_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram24_left.bind (run row12138Orientation.signs 6 0x71949184817487ba84b9b4a8))).map Grid.toRows)
private def box12138_9_gram25_run0 : Option (Grid 12) := box12138_9_gram25_run0Rows.map Grid.ofRows
private theorem box12138_9_gram25_run0_eq : (box12138_9_gram24_left.bind (run row12138Orientation.signs 6 0x71949184817487ba84b9b4a8)) = box12138_9_gram25_run0 := by decide +kernel

private theorem box12138_9_gram25_run : box12138_9_gram24_left.bind (run row12138Orientation.signs 6 0x71949184817487ba84b9b4a8) = box12138_9_gram25_run0 :=
  box12138_9_gram25_run0_eq

def box12138_9_gram25 : Tree 12 := .close 6 0x71949184817487ba84b9b4a8
private theorem box12138_9_gram25_checked : box12138_9_gram25.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram25_run (by decide +kernel)

private theorem box12138_9_gram26_run : box12138_9_gram24_right.bind (run row12138Orientation.signs 0 0x0) = box12138_9_gram24_right :=
  run_from_zero row12138Orientation.signs 0 box12138_9_gram24_right

private def box12138_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram24_right 0 0 8 10 (-60505251435462) false).map Grid.toRows)
private def box12138_9_gram26_left : Option (Grid 12) := box12138_9_gram26_leftRows.map Grid.ofRows
private theorem box12138_9_gram26_left_eq : splitChild? row12138Orientation.signs box12138_9_gram24_right 0 0 8 10 (-60505251435462) false = box12138_9_gram26_left := by decide +kernel

private def box12138_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram24_right 0 0 8 10 (-60505251435462) true).map Grid.toRows)
private def box12138_9_gram26_right : Option (Grid 12) := box12138_9_gram26_rightRows.map Grid.ofRows
private theorem box12138_9_gram26_right_eq : splitChild? row12138Orientation.signs box12138_9_gram24_right 0 0 8 10 (-60505251435462) true = box12138_9_gram26_right := by decide +kernel

private def box12138_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram26_left.bind (run row12138Orientation.signs 7 0x93b553a8a387817387ba95b8b5a8))).map Grid.toRows)
private def box12138_9_gram27_run0 : Option (Grid 12) := box12138_9_gram27_run0Rows.map Grid.ofRows
private theorem box12138_9_gram27_run0_eq : (box12138_9_gram26_left.bind (run row12138Orientation.signs 7 0x93b553a8a387817387ba95b8b5a8)) = box12138_9_gram27_run0 := by decide +kernel

private theorem box12138_9_gram27_run : box12138_9_gram26_left.bind (run row12138Orientation.signs 7 0x93b553a8a387817387ba95b8b5a8) = box12138_9_gram27_run0 :=
  box12138_9_gram27_run0_eq

private def box12138_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram27_run0 0 0 8 11 (-81667324075748) false).map Grid.toRows)
private def box12138_9_gram27_left : Option (Grid 12) := box12138_9_gram27_leftRows.map Grid.ofRows
private theorem box12138_9_gram27_left_eq : splitChild? row12138Orientation.signs box12138_9_gram27_run0 0 0 8 11 (-81667324075748) false = box12138_9_gram27_left := by decide +kernel

private def box12138_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram27_run0 0 0 8 11 (-81667324075748) true).map Grid.toRows)
private def box12138_9_gram27_right : Option (Grid 12) := box12138_9_gram27_rightRows.map Grid.ofRows
private theorem box12138_9_gram27_right_eq : splitChild? row12138Orientation.signs box12138_9_gram27_run0 0 0 8 11 (-81667324075748) true = box12138_9_gram27_right := by decide +kernel

private def box12138_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram27_left.bind (run row12138Orientation.signs 7 0x9174918374bab4a9a9b893b8b4a8))).map Grid.toRows)
private def box12138_9_gram28_run0 : Option (Grid 12) := box12138_9_gram28_run0Rows.map Grid.ofRows
private theorem box12138_9_gram28_run0_eq : (box12138_9_gram27_left.bind (run row12138Orientation.signs 7 0x9174918374bab4a9a9b893b8b4a8)) = box12138_9_gram28_run0 := by decide +kernel

private theorem box12138_9_gram28_run : box12138_9_gram27_left.bind (run row12138Orientation.signs 7 0x9174918374bab4a9a9b893b8b4a8) = box12138_9_gram28_run0 :=
  box12138_9_gram28_run0_eq

def box12138_9_gram28 : Tree 12 := .close 7 0x9174918374bab4a9a9b893b8b4a8
private theorem box12138_9_gram28_checked : box12138_9_gram28.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram28_run (by decide +kernel)

private def box12138_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram27_right.bind (run row12138Orientation.signs 8 0x81949174817474ba84b9b4a9a9b8b4a8))).map Grid.toRows)
private def box12138_9_gram29_run0 : Option (Grid 12) := box12138_9_gram29_run0Rows.map Grid.ofRows
private theorem box12138_9_gram29_run0_eq : (box12138_9_gram27_right.bind (run row12138Orientation.signs 8 0x81949174817474ba84b9b4a9a9b8b4a8)) = box12138_9_gram29_run0 := by decide +kernel

private theorem box12138_9_gram29_run : box12138_9_gram27_right.bind (run row12138Orientation.signs 8 0x81949174817474ba84b9b4a9a9b8b4a8) = box12138_9_gram29_run0 :=
  box12138_9_gram29_run0_eq

def box12138_9_gram29 : Tree 12 := .close 8 0x81949174817474ba84b9b4a9a9b8b4a8
private theorem box12138_9_gram29_checked : box12138_9_gram29.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram29_run (by decide +kernel)

def box12138_9_gram27 : Tree 12 := .split 7 0x93b553a8a387817387ba95b8b5a8 8 11 (-81667324075748) box12138_9_gram28 box12138_9_gram29
private theorem box12138_9_gram27_checked : box12138_9_gram27.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram27_run box12138_9_gram27_left_eq box12138_9_gram27_right_eq box12138_9_gram28_checked box12138_9_gram29_checked

private def box12138_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram26_right.bind (run row12138Orientation.signs 29 0x906590a4a07450b390a34031431096baa9b840b8a986b08693b5b084403143ba96b865a853a8b0a860a8a387a086708387ba86ba95b8b5a8a083))).map Grid.toRows)
private def box12138_9_gram30_run0 : Option (Grid 12) := box12138_9_gram30_run0Rows.map Grid.ofRows
private theorem box12138_9_gram30_run0_eq : (box12138_9_gram26_right.bind (run row12138Orientation.signs 29 0x906590a4a07450b390a34031431096baa9b840b8a986b08693b5b084403143ba96b865a853a8b0a860a8a387a086708387ba86ba95b8b5a8a083)) = box12138_9_gram30_run0 := by decide +kernel

private theorem box12138_9_gram30_run : box12138_9_gram26_right.bind (run row12138Orientation.signs 29 0x906590a4a07450b390a34031431096baa9b840b8a986b08693b5b084403143ba96b865a853a8b0a860a8a387a086708387ba86ba95b8b5a8a083) = box12138_9_gram30_run0 :=
  box12138_9_gram30_run0_eq

def box12138_9_gram30 : Tree 12 := .close 29 0x906590a4a07450b390a34031431096baa9b840b8a986b08693b5b084403143ba96b865a853a8b0a860a8a387a086708387ba86ba95b8b5a8a083
private theorem box12138_9_gram30_checked : box12138_9_gram30.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram30_run (by decide +kernel)

def box12138_9_gram26 : Tree 12 := .split 0 0x0 8 10 (-60505251435462) box12138_9_gram27 box12138_9_gram30
private theorem box12138_9_gram26_checked : box12138_9_gram26.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box12138_9_gram26_run box12138_9_gram26_left_eq box12138_9_gram26_right_eq box12138_9_gram27_checked box12138_9_gram30_checked

def box12138_9_gram24 : Tree 12 := .split 3 0x84b9b4a886a7 8 11 (-92464330470432) box12138_9_gram25 box12138_9_gram26
private theorem box12138_9_gram24_checked : box12138_9_gram24.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram24_run box12138_9_gram24_left_eq box12138_9_gram24_right_eq box12138_9_gram25_checked box12138_9_gram26_checked

private def box12138_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram23_right.bind (run row12138Orientation.signs 6 0x817387ba86ba86a786a5a083))).map Grid.toRows)
private def box12138_9_gram31_run0 : Option (Grid 12) := box12138_9_gram31_run0Rows.map Grid.ofRows
private theorem box12138_9_gram31_run0_eq : (box12138_9_gram23_right.bind (run row12138Orientation.signs 6 0x817387ba86ba86a786a5a083)) = box12138_9_gram31_run0 := by decide +kernel

private theorem box12138_9_gram31_run : box12138_9_gram23_right.bind (run row12138Orientation.signs 6 0x817387ba86ba86a786a5a083) = box12138_9_gram31_run0 :=
  box12138_9_gram31_run0_eq

private def box12138_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram31_run0 0 0 8 11 (-92464330470432) false).map Grid.toRows)
private def box12138_9_gram31_left : Option (Grid 12) := box12138_9_gram31_leftRows.map Grid.ofRows
private theorem box12138_9_gram31_left_eq : splitChild? row12138Orientation.signs box12138_9_gram31_run0 0 0 8 11 (-92464330470432) false = box12138_9_gram31_left := by decide +kernel

private def box12138_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram31_run0 0 0 8 11 (-92464330470432) true).map Grid.toRows)
private def box12138_9_gram31_right : Option (Grid 12) := box12138_9_gram31_rightRows.map Grid.ofRows
private theorem box12138_9_gram31_right_eq : splitChild? row12138Orientation.signs box12138_9_gram31_run0 0 0 8 11 (-92464330470432) true = box12138_9_gram31_right := by decide +kernel

private def box12138_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram31_left.bind (run row12138Orientation.signs 13 0x304140a8a0877031a0867194918481747083817387ba84b9b4a8))).map Grid.toRows)
private def box12138_9_gram32_run0 : Option (Grid 12) := box12138_9_gram32_run0Rows.map Grid.ofRows
private theorem box12138_9_gram32_run0_eq : (box12138_9_gram31_left.bind (run row12138Orientation.signs 13 0x304140a8a0877031a0867194918481747083817387ba84b9b4a8)) = box12138_9_gram32_run0 := by decide +kernel

private theorem box12138_9_gram32_run : box12138_9_gram31_left.bind (run row12138Orientation.signs 13 0x304140a8a0877031a0867194918481747083817387ba84b9b4a8) = box12138_9_gram32_run0 :=
  box12138_9_gram32_run0_eq

def box12138_9_gram32 : Tree 12 := .close 13 0x304140a8a0877031a0867194918481747083817387ba84b9b4a8
private theorem box12138_9_gram32_checked : box12138_9_gram32.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram32_run (by decide +kernel)

private def box12138_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram31_right.bind (run row12138Orientation.signs 28 0x9130931090b8b098b08690869176b076907691a490a490a37083613096baa9b870a860a863a7a387a18787a6a986a08687ba86ba96b893b8))).map Grid.toRows)
private def box12138_9_gram33_run0 : Option (Grid 12) := box12138_9_gram33_run0Rows.map Grid.ofRows
private theorem box12138_9_gram33_run0_eq : (box12138_9_gram31_right.bind (run row12138Orientation.signs 28 0x9130931090b8b098b08690869176b076907691a490a490a37083613096baa9b870a860a863a7a387a18787a6a986a08687ba86ba96b893b8)) = box12138_9_gram33_run0 := by decide +kernel

private theorem box12138_9_gram33_run : box12138_9_gram31_right.bind (run row12138Orientation.signs 28 0x9130931090b8b098b08690869176b076907691a490a490a37083613096baa9b870a860a863a7a387a18787a6a986a08687ba86ba96b893b8) = box12138_9_gram33_run0 :=
  box12138_9_gram33_run0_eq

def box12138_9_gram33 : Tree 12 := .close 28 0x9130931090b8b098b08690869176b076907691a490a490a37083613096baa9b870a860a863a7a387a18787a6a986a08687ba86ba96b893b8
private theorem box12138_9_gram33_checked : box12138_9_gram33.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram33_run (by decide +kernel)

def box12138_9_gram31 : Tree 12 := .split 6 0x817387ba86ba86a786a5a083 8 11 (-92464330470432) box12138_9_gram32 box12138_9_gram33
private theorem box12138_9_gram31_checked : box12138_9_gram31.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box12138_9_gram31_run box12138_9_gram31_left_eq box12138_9_gram31_right_eq box12138_9_gram32_checked box12138_9_gram33_checked

def box12138_9_gram23 : Tree 12 := .split 0 0x0 8 10 (-49564264991084) box12138_9_gram24 box12138_9_gram31
private theorem box12138_9_gram23_checked : box12138_9_gram23.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram23_run box12138_9_gram23_left_eq box12138_9_gram23_right_eq box12138_9_gram24_checked box12138_9_gram31_checked

private def box12138_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram22_right.bind (run row12138Orientation.signs 2 0x86a787ba))).map Grid.toRows)
private def box12138_9_gram34_run0 : Option (Grid 12) := box12138_9_gram34_run0Rows.map Grid.ofRows
private theorem box12138_9_gram34_run0_eq : (box12138_9_gram22_right.bind (run row12138Orientation.signs 2 0x86a787ba)) = box12138_9_gram34_run0 := by decide +kernel

private theorem box12138_9_gram34_run : box12138_9_gram22_right.bind (run row12138Orientation.signs 2 0x86a787ba) = box12138_9_gram34_run0 :=
  box12138_9_gram34_run0_eq

private def box12138_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram34_run0 0 0 8 10 (-49564264991084) false).map Grid.toRows)
private def box12138_9_gram34_left : Option (Grid 12) := box12138_9_gram34_leftRows.map Grid.ofRows
private theorem box12138_9_gram34_left_eq : splitChild? row12138Orientation.signs box12138_9_gram34_run0 0 0 8 10 (-49564264991084) false = box12138_9_gram34_left := by decide +kernel

private def box12138_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram34_run0 0 0 8 10 (-49564264991084) true).map Grid.toRows)
private def box12138_9_gram34_right : Option (Grid 12) := box12138_9_gram34_rightRows.map Grid.ofRows
private theorem box12138_9_gram34_right_eq : splitChild? row12138Orientation.signs box12138_9_gram34_run0 0 0 8 10 (-49564264991084) true = box12138_9_gram34_right := by decide +kernel

private def box12138_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram34_left.bind (run row12138Orientation.signs 10 0xb086a3b8b0a860a8a387a08687ba86ba84a6a083))).map Grid.toRows)
private def box12138_9_gram35_run0 : Option (Grid 12) := box12138_9_gram35_run0Rows.map Grid.ofRows
private theorem box12138_9_gram35_run0_eq : (box12138_9_gram34_left.bind (run row12138Orientation.signs 10 0xb086a3b8b0a860a8a387a08687ba86ba84a6a083)) = box12138_9_gram35_run0 := by decide +kernel

private theorem box12138_9_gram35_run : box12138_9_gram34_left.bind (run row12138Orientation.signs 10 0xb086a3b8b0a860a8a387a08687ba86ba84a6a083) = box12138_9_gram35_run0 :=
  box12138_9_gram35_run0_eq

private def box12138_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram35_run0 0 0 8 11 (-49276304891696) false).map Grid.toRows)
private def box12138_9_gram35_left : Option (Grid 12) := box12138_9_gram35_leftRows.map Grid.ofRows
private theorem box12138_9_gram35_left_eq : splitChild? row12138Orientation.signs box12138_9_gram35_run0 0 0 8 11 (-49276304891696) false = box12138_9_gram35_left := by decide +kernel

private def box12138_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram35_run0 0 0 8 11 (-49276304891696) true).map Grid.toRows)
private def box12138_9_gram35_right : Option (Grid 12) := box12138_9_gram35_rightRows.map Grid.ofRows
private theorem box12138_9_gram35_right_eq : splitChild? row12138Orientation.signs box12138_9_gram35_run0 0 0 8 11 (-49276304891696) true = box12138_9_gram35_right := by decide +kernel

private def box12138_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram35_left.bind (run row12138Orientation.signs 4 0x403143bab4a8b083))).map Grid.toRows)
private def box12138_9_gram36_run0 : Option (Grid 12) := box12138_9_gram36_run0Rows.map Grid.ofRows
private theorem box12138_9_gram36_run0_eq : (box12138_9_gram35_left.bind (run row12138Orientation.signs 4 0x403143bab4a8b083)) = box12138_9_gram36_run0 := by decide +kernel

private theorem box12138_9_gram36_run : box12138_9_gram35_left.bind (run row12138Orientation.signs 4 0x403143bab4a8b083) = box12138_9_gram36_run0 :=
  box12138_9_gram36_run0_eq

private def box12138_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram36_run0 0 0 8 10 (-60505251435462) false).map Grid.toRows)
private def box12138_9_gram36_left : Option (Grid 12) := box12138_9_gram36_leftRows.map Grid.ofRows
private theorem box12138_9_gram36_left_eq : splitChild? row12138Orientation.signs box12138_9_gram36_run0 0 0 8 10 (-60505251435462) false = box12138_9_gram36_left := by decide +kernel

private def box12138_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_9_gram36_run0 0 0 8 10 (-60505251435462) true).map Grid.toRows)
private def box12138_9_gram36_right : Option (Grid 12) := box12138_9_gram36_rightRows.map Grid.ofRows
private theorem box12138_9_gram36_right_eq : splitChild? row12138Orientation.signs box12138_9_gram36_run0 0 0 8 10 (-60505251435462) true = box12138_9_gram36_right := by decide +kernel

private def box12138_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram36_left.bind (run row12138Orientation.signs 32 0x1097709690b5b0956095908580b490a49174a07450b374834031b4808460431043ba96b860b850b840b853a870a8a38784a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6))).map Grid.toRows)
private def box12138_9_gram37_run0 : Option (Grid 12) := box12138_9_gram37_run0Rows.map Grid.ofRows
private theorem box12138_9_gram37_run0_eq : (box12138_9_gram36_left.bind (run row12138Orientation.signs 32 0x1097709690b5b0956095908580b490a49174a07450b374834031b4808460431043ba96b860b850b840b853a870a8a38784a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6)) = box12138_9_gram37_run0 := by decide +kernel

private def box12138_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram37_run0.bind (run row12138Orientation.signs 8 0x1097709690b5b0956095908580b490a4))).map Grid.toRows)
private def box12138_9_gram37_run32 : Option (Grid 12) := box12138_9_gram37_run32Rows.map Grid.ofRows
private theorem box12138_9_gram37_run32_eq : (box12138_9_gram37_run0.bind (run row12138Orientation.signs 8 0x1097709690b5b0956095908580b490a4)) = box12138_9_gram37_run32 := by decide +kernel

private theorem box12138_9_gram37_run : box12138_9_gram36_left.bind (run row12138Orientation.signs 40 0x1097709690b5b0956095908580b490a49174a07450b374834031b4808460431043ba96b860b850b840b853a870a8a38784a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6) = box12138_9_gram37_run32 :=
  run_from_eq row12138Orientation.signs 32 8 0x1097709690b5b0956095908580b490a49174a07450b374834031b4808460431043ba96b860b850b840b853a870a8a38784a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6 box12138_9_gram37_run0_eq (box12138_9_gram37_run32_eq)

def box12138_9_gram37 : Tree 12 := .close 40 0x1097709690b5b0956095908580b490a49174a07450b374834031b4808460431043ba96b860b850b840b853a870a8a38784a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6
private theorem box12138_9_gram37_checked : box12138_9_gram37.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box12138_9_gram37_run (by decide +kernel)

private def box12138_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram36_right.bind (run row12138Orientation.signs 12 0x431043ba40864031b480431086ba43baa3b840b884a686a5))).map Grid.toRows)
private def box12138_9_gram38_run0 : Option (Grid 12) := box12138_9_gram38_run0Rows.map Grid.ofRows
private theorem box12138_9_gram38_run0_eq : (box12138_9_gram36_right.bind (run row12138Orientation.signs 12 0x431043ba40864031b480431086ba43baa3b840b884a686a5)) = box12138_9_gram38_run0 := by decide +kernel

private theorem box12138_9_gram38_run : box12138_9_gram36_right.bind (run row12138Orientation.signs 12 0x431043ba40864031b480431086ba43baa3b840b884a686a5) = box12138_9_gram38_run0 :=
  box12138_9_gram38_run0_eq

def box12138_9_gram38 : Tree 12 := .close 12 0x431043ba40864031b480431086ba43baa3b840b884a686a5
private theorem box12138_9_gram38_checked : box12138_9_gram38.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram38_run (by decide +kernel)

def box12138_9_gram36 : Tree 12 := .split 4 0x403143bab4a8b083 8 10 (-60505251435462) box12138_9_gram37 box12138_9_gram38
private theorem box12138_9_gram36_checked : box12138_9_gram36.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram36_run box12138_9_gram36_left_eq box12138_9_gram36_right_eq box12138_9_gram37_checked box12138_9_gram38_checked

private def box12138_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram35_right.bind (run row12138Orientation.signs 22 0xb094b084907440a34031b480431043ba90b8b086a08690a470a34031b48086ba43baa3b8b3a8b0a8b086b480))).map Grid.toRows)
private def box12138_9_gram39_run0 : Option (Grid 12) := box12138_9_gram39_run0Rows.map Grid.ofRows
private theorem box12138_9_gram39_run0_eq : (box12138_9_gram35_right.bind (run row12138Orientation.signs 22 0xb094b084907440a34031b480431043ba90b8b086a08690a470a34031b48086ba43baa3b8b3a8b0a8b086b480)) = box12138_9_gram39_run0 := by decide +kernel

private theorem box12138_9_gram39_run : box12138_9_gram35_right.bind (run row12138Orientation.signs 22 0xb094b084907440a34031b480431043ba90b8b086a08690a470a34031b48086ba43baa3b8b3a8b0a8b086b480) = box12138_9_gram39_run0 :=
  box12138_9_gram39_run0_eq

def box12138_9_gram39 : Tree 12 := .close 22 0xb094b084907440a34031b480431043ba90b8b086a08690a470a34031b48086ba43baa3b8b3a8b0a8b086b480
private theorem box12138_9_gram39_checked : box12138_9_gram39.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram39_run (by decide +kernel)

def box12138_9_gram35 : Tree 12 := .split 10 0xb086a3b8b0a860a8a387a08687ba86ba84a6a083 8 11 (-49276304891696) box12138_9_gram36 box12138_9_gram39
private theorem box12138_9_gram35_checked : box12138_9_gram35.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box12138_9_gram35_run box12138_9_gram35_left_eq box12138_9_gram35_right_eq box12138_9_gram36_checked box12138_9_gram39_checked

private def box12138_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_9_gram34_right.bind (run row12138Orientation.signs 3 0xa6b8b8a686a5))).map Grid.toRows)
private def box12138_9_gram40_run0 : Option (Grid 12) := box12138_9_gram40_run0Rows.map Grid.ofRows
private theorem box12138_9_gram40_run0_eq : (box12138_9_gram34_right.bind (run row12138Orientation.signs 3 0xa6b8b8a686a5)) = box12138_9_gram40_run0 := by decide +kernel

private theorem box12138_9_gram40_run : box12138_9_gram34_right.bind (run row12138Orientation.signs 3 0xa6b8b8a686a5) = box12138_9_gram40_run0 :=
  box12138_9_gram40_run0_eq

def box12138_9_gram40 : Tree 12 := .close 3 0xa6b8b8a686a5
private theorem box12138_9_gram40_checked : box12138_9_gram40.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box12138_9_gram40_run (by decide +kernel)

def box12138_9_gram34 : Tree 12 := .split 2 0x86a787ba 8 10 (-49564264991084) box12138_9_gram35 box12138_9_gram40
private theorem box12138_9_gram34_checked : box12138_9_gram34.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box12138_9_gram34_run box12138_9_gram34_left_eq box12138_9_gram34_right_eq box12138_9_gram35_checked box12138_9_gram40_checked

def box12138_9_gram22 : Tree 12 := .split 2 0x86a5a085 8 11 (-70870317681064) box12138_9_gram23 box12138_9_gram34
private theorem box12138_9_gram22_checked : box12138_9_gram22.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box12138_9_gram22_run box12138_9_gram22_left_eq box12138_9_gram22_right_eq box12138_9_gram23_checked box12138_9_gram34_checked

def box12138_9_gram4 : Tree 12 := .split 0 0x0 8 10 (-71446237879839) box12138_9_gram5 box12138_9_gram22
private theorem box12138_9_gram4_checked : box12138_9_gram4.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12138_9_gram4_run box12138_9_gram4_left_eq box12138_9_gram4_right_eq box12138_9_gram5_checked box12138_9_gram22_checked

def box12138_9_gram2 : Tree 12 := .split 0 0x0 8 11 (-114058343259799) box12138_9_gram3 box12138_9_gram4
private theorem box12138_9_gram2_checked : box12138_9_gram2.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12138_9_gram2_run box12138_9_gram2_left_eq box12138_9_gram2_right_eq box12138_9_gram3_checked box12138_9_gram4_checked

def box12138_9_gram0 : Tree 12 := .split 11 0x4031213064a76497a8b596b586b582b5a974b0834371 8 10 (-115210183657350) box12138_9_gram1 box12138_9_gram2
private theorem box12138_9_gram0_checked : box12138_9_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_9_start = true :=
  Tree.checkToFrom_split_eq box12138_9_gram0_run box12138_9_gram0_left_eq box12138_9_gram0_right_eq box12138_9_gram1_checked box12138_9_gram2_checked

def box12138_9 : CoherenceTree 12 := .box box12138_9_gram0

theorem box12138_9_checked : box12138_9.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12138_9_gram0)
    box12138_9_start_eq box12138_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
