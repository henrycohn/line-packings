module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27662_1_start : Option (Grid 12) := box27662_1_startRows.map Grid.ofRows
private theorem box27662_1_start_eq : (some (angleStart row27662Pattern row27662Cuts (204157319045446, 204526754952379))) = box27662_1_start := by decide +kernel

private def box27662_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_start.bind (run row27662Orientation.signs 8 0xb27697b476b2a0525021439021509240))).map Grid.toRows)
private def box27662_1_gram0_run0 : Option (Grid 12) := box27662_1_gram0_run0Rows.map Grid.ofRows
private theorem box27662_1_gram0_run0_eq : (box27662_1_start.bind (run row27662Orientation.signs 8 0xb27697b476b2a0525021439021509240)) = box27662_1_gram0_run0 := by decide +kernel

private theorem box27662_1_gram0_run : box27662_1_start.bind (run row27662Orientation.signs 8 0xb27697b476b2a0525021439021509240) = box27662_1_gram0_run0 :=
  box27662_1_gram0_run0_eq

private def box27662_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram0_run0 0 0 1 7 (-109603744591010) false).map Grid.toRows)
private def box27662_1_gram0_left : Option (Grid 12) := box27662_1_gram0_leftRows.map Grid.ofRows
private theorem box27662_1_gram0_left_eq : splitChild? row27662Orientation.signs box27662_1_gram0_run0 0 0 1 7 (-109603744591010) false = box27662_1_gram0_left := by decide +kernel

private def box27662_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram0_run0 0 0 1 7 (-109603744591010) true).map Grid.toRows)
private def box27662_1_gram0_right : Option (Grid 12) := box27662_1_gram0_rightRows.map Grid.ofRows
private theorem box27662_1_gram0_right_eq : splitChild? row27662Orientation.signs box27662_1_gram0_run0 0 0 1 7 (-109603744591010) true = box27662_1_gram0_right := by decide +kernel

private theorem box27662_1_gram1_run : box27662_1_gram0_left.bind (run row27662Orientation.signs 0 0x0) = box27662_1_gram0_left :=
  run_from_zero row27662Orientation.signs 0 box27662_1_gram0_left

private def box27662_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram0_left 0 0 3 7 (84515233052346) false).map Grid.toRows)
private def box27662_1_gram1_left : Option (Grid 12) := box27662_1_gram1_leftRows.map Grid.ofRows
private theorem box27662_1_gram1_left_eq : splitChild? row27662Orientation.signs box27662_1_gram0_left 0 0 3 7 (84515233052346) false = box27662_1_gram1_left := by decide +kernel

private def box27662_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram0_left 0 0 3 7 (84515233052346) true).map Grid.toRows)
private def box27662_1_gram1_right : Option (Grid 12) := box27662_1_gram1_rightRows.map Grid.ofRows
private theorem box27662_1_gram1_right_eq : splitChild? row27662Orientation.signs box27662_1_gram0_left 0 0 3 7 (84515233052346) true = box27662_1_gram1_right := by decide +kernel

private def box27662_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram1_left.bind (run row27662Orientation.signs 10 0xb193917373a8b1a8b3a7b187a175a783ba73a753))).map Grid.toRows)
private def box27662_1_gram2_run0 : Option (Grid 12) := box27662_1_gram2_run0Rows.map Grid.ofRows
private theorem box27662_1_gram2_run0_eq : (box27662_1_gram1_left.bind (run row27662Orientation.signs 10 0xb193917373a8b1a8b3a7b187a175a783ba73a753)) = box27662_1_gram2_run0 := by decide +kernel

private theorem box27662_1_gram2_run : box27662_1_gram1_left.bind (run row27662Orientation.signs 10 0xb193917373a8b1a8b3a7b187a175a783ba73a753) = box27662_1_gram2_run0 :=
  box27662_1_gram2_run0_eq

def box27662_1_gram2 : Tree 12 := .close 10 0xb193917373a8b1a8b3a7b187a175a783ba73a753
private theorem box27662_1_gram2_checked : box27662_1_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27662_1_gram2_run (by decide +kernel)

private def box27662_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram1_right.bind (run row27662Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27662_1_gram3_run0 : Option (Grid 12) := box27662_1_gram3_run0Rows.map Grid.ofRows
private theorem box27662_1_gram3_run0_eq : (box27662_1_gram1_right.bind (run row27662Orientation.signs 2 0x31203271)) = box27662_1_gram3_run0 := by decide +kernel

private theorem box27662_1_gram3_run : box27662_1_gram1_right.bind (run row27662Orientation.signs 2 0x31203271) = box27662_1_gram3_run0 :=
  box27662_1_gram3_run0_eq

def box27662_1_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27662_1_gram3_checked : box27662_1_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27662_1_gram3_run (by decide +kernel)

def box27662_1_gram1 : Tree 12 := .split 0 0x0 3 7 (84515233052346) box27662_1_gram2 box27662_1_gram3
private theorem box27662_1_gram1_checked : box27662_1_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27662_1_gram1_run box27662_1_gram1_left_eq box27662_1_gram1_right_eq box27662_1_gram2_checked box27662_1_gram3_checked

private def box27662_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_1_gram4_run0 : Option (Grid 12) := box27662_1_gram4_run0Rows.map Grid.ofRows
private theorem box27662_1_gram4_run0_eq : (box27662_1_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_1_gram4_run0 := by decide +kernel

private theorem box27662_1_gram4_run : box27662_1_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_1_gram4_run0 :=
  box27662_1_gram4_run0_eq

private def box27662_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram4_run0 0 0 3 7 (112005162850217) false).map Grid.toRows)
private def box27662_1_gram4_left : Option (Grid 12) := box27662_1_gram4_leftRows.map Grid.ofRows
private theorem box27662_1_gram4_left_eq : splitChild? row27662Orientation.signs box27662_1_gram4_run0 0 0 3 7 (112005162850217) false = box27662_1_gram4_left := by decide +kernel

private def box27662_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram4_run0 0 0 3 7 (112005162850217) true).map Grid.toRows)
private def box27662_1_gram4_right : Option (Grid 12) := box27662_1_gram4_rightRows.map Grid.ofRows
private theorem box27662_1_gram4_right_eq : splitChild? row27662Orientation.signs box27662_1_gram4_run0 0 0 3 7 (112005162850217) true = box27662_1_gram4_right := by decide +kernel

private def box27662_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram4_left.bind (run row27662Orientation.signs 7 0xb3a7a783ba7373a8b3a7a783a753))).map Grid.toRows)
private def box27662_1_gram5_run0 : Option (Grid 12) := box27662_1_gram5_run0Rows.map Grid.ofRows
private theorem box27662_1_gram5_run0_eq : (box27662_1_gram4_left.bind (run row27662Orientation.signs 7 0xb3a7a783ba7373a8b3a7a783a753)) = box27662_1_gram5_run0 := by decide +kernel

private theorem box27662_1_gram5_run : box27662_1_gram4_left.bind (run row27662Orientation.signs 7 0xb3a7a783ba7373a8b3a7a783a753) = box27662_1_gram5_run0 :=
  box27662_1_gram5_run0_eq

private def box27662_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram5_run0 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27662_1_gram5_left : Option (Grid 12) := box27662_1_gram5_leftRows.map Grid.ofRows
private theorem box27662_1_gram5_left_eq : splitChild? row27662Orientation.signs box27662_1_gram5_run0 0 0 1 7 (-62142239410325) false = box27662_1_gram5_left := by decide +kernel

private def box27662_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram5_run0 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27662_1_gram5_right : Option (Grid 12) := box27662_1_gram5_rightRows.map Grid.ofRows
private theorem box27662_1_gram5_right_eq : splitChild? row27662Orientation.signs box27662_1_gram5_run0 0 0 1 7 (-62142239410325) true = box27662_1_gram5_right := by decide +kernel

private def box27662_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram5_left.bind (run row27662Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27662_1_gram6_run0 : Option (Grid 12) := box27662_1_gram6_run0Rows.map Grid.ofRows
private theorem box27662_1_gram6_run0_eq : (box27662_1_gram5_left.bind (run row27662Orientation.signs 1 0x5471)) = box27662_1_gram6_run0 := by decide +kernel

private theorem box27662_1_gram6_run : box27662_1_gram5_left.bind (run row27662Orientation.signs 1 0x5471) = box27662_1_gram6_run0 :=
  box27662_1_gram6_run0_eq

private def box27662_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram6_run0 0 0 3 7 (76078411895914) false).map Grid.toRows)
private def box27662_1_gram6_left : Option (Grid 12) := box27662_1_gram6_leftRows.map Grid.ofRows
private theorem box27662_1_gram6_left_eq : splitChild? row27662Orientation.signs box27662_1_gram6_run0 0 0 3 7 (76078411895914) false = box27662_1_gram6_left := by decide +kernel

private def box27662_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram6_run0 0 0 3 7 (76078411895914) true).map Grid.toRows)
private def box27662_1_gram6_right : Option (Grid 12) := box27662_1_gram6_rightRows.map Grid.ofRows
private theorem box27662_1_gram6_right_eq : splitChild? row27662Orientation.signs box27662_1_gram6_run0 0 0 3 7 (76078411895914) true = box27662_1_gram6_right := by decide +kernel

private def box27662_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram6_left.bind (run row27662Orientation.signs 10 0x5043503143b9b4a853a773a5a475a783ba73a753))).map Grid.toRows)
private def box27662_1_gram7_run0 : Option (Grid 12) := box27662_1_gram7_run0Rows.map Grid.ofRows
private theorem box27662_1_gram7_run0_eq : (box27662_1_gram6_left.bind (run row27662Orientation.signs 10 0x5043503143b9b4a853a773a5a475a783ba73a753)) = box27662_1_gram7_run0 := by decide +kernel

private theorem box27662_1_gram7_run : box27662_1_gram6_left.bind (run row27662Orientation.signs 10 0x5043503143b9b4a853a773a5a475a783ba73a753) = box27662_1_gram7_run0 :=
  box27662_1_gram7_run0_eq

def box27662_1_gram7 : Tree 12 := .close 10 0x5043503143b9b4a853a773a5a475a783ba73a753
private theorem box27662_1_gram7_checked : box27662_1_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27662_1_gram7_run (by decide +kernel)

private def box27662_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram6_right.bind (run row27662Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box27662_1_gram8_run0 : Option (Grid 12) := box27662_1_gram8_run0Rows.map Grid.ofRows
private theorem box27662_1_gram8_run0_eq : (box27662_1_gram6_right.bind (run row27662Orientation.signs 1 0xb3a7)) = box27662_1_gram8_run0 := by decide +kernel

private theorem box27662_1_gram8_run : box27662_1_gram6_right.bind (run row27662Orientation.signs 1 0xb3a7) = box27662_1_gram8_run0 :=
  box27662_1_gram8_run0_eq

private def box27662_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram8_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27662_1_gram8_left : Option (Grid 12) := box27662_1_gram8_leftRows.map Grid.ofRows
private theorem box27662_1_gram8_left_eq : splitChild? row27662Orientation.signs box27662_1_gram8_run0 0 0 1 7 (-85872992000668) false = box27662_1_gram8_left := by decide +kernel

private def box27662_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram8_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27662_1_gram8_right : Option (Grid 12) := box27662_1_gram8_rightRows.map Grid.ofRows
private theorem box27662_1_gram8_right_eq : splitChild? row27662Orientation.signs box27662_1_gram8_run0 0 0 1 7 (-85872992000668) true = box27662_1_gram8_right := by decide +kernel

private def box27662_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram8_left.bind (run row27662Orientation.signs 32 0xb395b39495a3b593a953a971b471b541954143b9a9b891b8b5a8b4a8b1a8b3a7b497a475a175a781a481ba718571a751974185419840a1b8b1a7b187a175b1939173807354717031))).map Grid.toRows)
private def box27662_1_gram9_run0 : Option (Grid 12) := box27662_1_gram9_run0Rows.map Grid.ofRows
private theorem box27662_1_gram9_run0_eq : (box27662_1_gram8_left.bind (run row27662Orientation.signs 32 0xb395b39495a3b593a953a971b471b541954143b9a9b891b8b5a8b4a8b1a8b3a7b497a475a175a781a481ba718571a751974185419840a1b8b1a7b187a175b1939173807354717031)) = box27662_1_gram9_run0 := by decide +kernel

private def box27662_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram9_run0.bind (run row27662Orientation.signs 4 0xb395b39495a3b593))).map Grid.toRows)
private def box27662_1_gram9_run32 : Option (Grid 12) := box27662_1_gram9_run32Rows.map Grid.ofRows
private theorem box27662_1_gram9_run32_eq : (box27662_1_gram9_run0.bind (run row27662Orientation.signs 4 0xb395b39495a3b593)) = box27662_1_gram9_run32 := by decide +kernel

private theorem box27662_1_gram9_run : box27662_1_gram8_left.bind (run row27662Orientation.signs 36 0xb395b39495a3b593a953a971b471b541954143b9a9b891b8b5a8b4a8b1a8b3a7b497a475a175a781a481ba718571a751974185419840a1b8b1a7b187a175b1939173807354717031) = box27662_1_gram9_run32 :=
  run_from_eq row27662Orientation.signs 32 4 0xb395b39495a3b593a953a971b471b541954143b9a9b891b8b5a8b4a8b1a8b3a7b497a475a175a781a481ba718571a751974185419840a1b8b1a7b187a175b1939173807354717031 box27662_1_gram9_run0_eq (box27662_1_gram9_run32_eq)

def box27662_1_gram9 : Tree 12 := .close 36 0xb395b39495a3b593a953a971b471b541954143b9a9b891b8b5a8b4a8b1a8b3a7b497a475a175a781a481ba718571a751974185419840a1b8b1a7b187a175b1939173807354717031
private theorem box27662_1_gram9_checked : box27662_1_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27662_1_gram9_run (by decide +kernel)

private def box27662_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram8_right.bind (run row27662Orientation.signs 5 0xb187b083807354717031))).map Grid.toRows)
private def box27662_1_gram10_run0 : Option (Grid 12) := box27662_1_gram10_run0Rows.map Grid.ofRows
private theorem box27662_1_gram10_run0_eq : (box27662_1_gram8_right.bind (run row27662Orientation.signs 5 0xb187b083807354717031)) = box27662_1_gram10_run0 := by decide +kernel

private theorem box27662_1_gram10_run : box27662_1_gram8_right.bind (run row27662Orientation.signs 5 0xb187b083807354717031) = box27662_1_gram10_run0 :=
  box27662_1_gram10_run0_eq

private def box27662_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram10_run0 0 0 3 7 (94041787373065) false).map Grid.toRows)
private def box27662_1_gram10_left : Option (Grid 12) := box27662_1_gram10_leftRows.map Grid.ofRows
private theorem box27662_1_gram10_left_eq : splitChild? row27662Orientation.signs box27662_1_gram10_run0 0 0 3 7 (94041787373065) false = box27662_1_gram10_left := by decide +kernel

private def box27662_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram10_run0 0 0 3 7 (94041787373065) true).map Grid.toRows)
private def box27662_1_gram10_right : Option (Grid 12) := box27662_1_gram10_rightRows.map Grid.ofRows
private theorem box27662_1_gram10_right_eq : splitChild? row27662Orientation.signs box27662_1_gram10_run0 0 0 3 7 (94041787373065) true = box27662_1_gram10_right := by decide +kernel

private def box27662_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram10_left.bind (run row27662Orientation.signs 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371))).map Grid.toRows)
private def box27662_1_gram11_run0 : Option (Grid 12) := box27662_1_gram11_run0Rows.map Grid.ofRows
private theorem box27662_1_gram11_run0_eq : (box27662_1_gram10_left.bind (run row27662Orientation.signs 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371)) = box27662_1_gram11_run0 := by decide +kernel

private theorem box27662_1_gram11_run : box27662_1_gram10_left.bind (run row27662Orientation.signs 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371) = box27662_1_gram11_run0 :=
  box27662_1_gram11_run0_eq

def box27662_1_gram11 : Tree 12 := .close 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371
private theorem box27662_1_gram11_checked : box27662_1_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_1_gram11_run (by decide +kernel)

private def box27662_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram10_right.bind (run row27662Orientation.signs 32 0x704370b2b07243b9b4a8b3a7b497b2a6a795b094975495a3ba93a953a253a490a940a084a27340319540321043a9b4a8a475a781a481a971a7515021a175a094a193a781a481a971a1939753a971954021303210a9b8a1b8b1a7a984b193b073975350219840954021303210a1b8b3a7a475a175b193a783ba73987395739173817380735043437132717031))).map Grid.toRows)
private def box27662_1_gram12_run0 : Option (Grid 12) := box27662_1_gram12_run0Rows.map Grid.ofRows
private theorem box27662_1_gram12_run0_eq : (box27662_1_gram10_right.bind (run row27662Orientation.signs 32 0x704370b2b07243b9b4a8b3a7b497b2a6a795b094975495a3ba93a953a253a490a940a084a27340319540321043a9b4a8a475a781a481a971a7515021a175a094a193a781a481a971a1939753a971954021303210a9b8a1b8b1a7a984b193b073975350219840954021303210a1b8b3a7a475a175b193a783ba73987395739173817380735043437132717031)) = box27662_1_gram12_run0 := by decide +kernel

private def box27662_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram12_run0.bind (run row27662Orientation.signs 32 0x704370b2b07243b9b4a8b3a7b497b2a6a795b094975495a3ba93a953a253a490a940a084a27340319540321043a9b4a8a475a781a481a971a7515021a175a094a193a781a481a971a1939753))).map Grid.toRows)
private def box27662_1_gram12_run32 : Option (Grid 12) := box27662_1_gram12_run32Rows.map Grid.ofRows
private theorem box27662_1_gram12_run32_eq : (box27662_1_gram12_run0.bind (run row27662Orientation.signs 32 0x704370b2b07243b9b4a8b3a7b497b2a6a795b094975495a3ba93a953a253a490a940a084a27340319540321043a9b4a8a475a781a481a971a7515021a175a094a193a781a481a971a1939753)) = box27662_1_gram12_run32 := by decide +kernel

private def box27662_1_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram12_run32.bind (run row27662Orientation.signs 6 0x704370b2b07243b9b4a8b3a7))).map Grid.toRows)
private def box27662_1_gram12_run64 : Option (Grid 12) := box27662_1_gram12_run64Rows.map Grid.ofRows
private theorem box27662_1_gram12_run64_eq : (box27662_1_gram12_run32.bind (run row27662Orientation.signs 6 0x704370b2b07243b9b4a8b3a7)) = box27662_1_gram12_run64 := by decide +kernel

private theorem box27662_1_gram12_run : box27662_1_gram10_right.bind (run row27662Orientation.signs 70 0x704370b2b07243b9b4a8b3a7b497b2a6a795b094975495a3ba93a953a253a490a940a084a27340319540321043a9b4a8a475a781a481a971a7515021a175a094a193a781a481a971a1939753a971954021303210a9b8a1b8b1a7a984b193b073975350219840954021303210a1b8b3a7a475a175b193a783ba73987395739173817380735043437132717031) = box27662_1_gram12_run64 :=
  run_from_eq row27662Orientation.signs 32 38 0x704370b2b07243b9b4a8b3a7b497b2a6a795b094975495a3ba93a953a253a490a940a084a27340319540321043a9b4a8a475a781a481a971a7515021a175a094a193a781a481a971a1939753a971954021303210a9b8a1b8b1a7a984b193b073975350219840954021303210a1b8b3a7a475a175b193a783ba73987395739173817380735043437132717031 box27662_1_gram12_run0_eq (run_from_eq row27662Orientation.signs 32 6 0x704370b2b07243b9b4a8b3a7b497b2a6a795b094975495a3ba93a953a253a490a940a084a27340319540321043a9b4a8a475a781a481a971a7515021a175a094a193a781a481a971a1939753 box27662_1_gram12_run32_eq (box27662_1_gram12_run64_eq))

def box27662_1_gram12 : Tree 12 := .close 70 0x704370b2b07243b9b4a8b3a7b497b2a6a795b094975495a3ba93a953a253a490a940a084a27340319540321043a9b4a8a475a781a481a971a7515021a175a094a193a781a481a971a1939753a971954021303210a9b8a1b8b1a7a984b193b073975350219840954021303210a1b8b3a7a475a175b193a783ba73987395739173817380735043437132717031
private theorem box27662_1_gram12_checked : box27662_1_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27662_1_gram12_run (by decide +kernel)

def box27662_1_gram10 : Tree 12 := .split 5 0xb187b083807354717031 3 7 (94041787373065) box27662_1_gram11 box27662_1_gram12
private theorem box27662_1_gram10_checked : box27662_1_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27662_1_gram10_run box27662_1_gram10_left_eq box27662_1_gram10_right_eq box27662_1_gram11_checked box27662_1_gram12_checked

def box27662_1_gram8 : Tree 12 := .split 1 0xb3a7 1 7 (-85872992000668) box27662_1_gram9 box27662_1_gram10
private theorem box27662_1_gram8_checked : box27662_1_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_1_gram8_run box27662_1_gram8_left_eq box27662_1_gram8_right_eq box27662_1_gram9_checked box27662_1_gram10_checked

def box27662_1_gram6 : Tree 12 := .split 1 0x5471 3 7 (76078411895914) box27662_1_gram7 box27662_1_gram8
private theorem box27662_1_gram6_checked : box27662_1_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27662_1_gram6_run box27662_1_gram6_left_eq box27662_1_gram6_right_eq box27662_1_gram7_checked box27662_1_gram8_checked

private def box27662_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram5_right.bind (run row27662Orientation.signs 30 0xb3a773b5b395b394b593a783a753954353719541734143b9b5a8b4a8b3a7a4757154ba73a75391438571547185417341534143b9b4a8a47571545471))).map Grid.toRows)
private def box27662_1_gram13_run0 : Option (Grid 12) := box27662_1_gram13_run0Rows.map Grid.ofRows
private theorem box27662_1_gram13_run0_eq : (box27662_1_gram5_right.bind (run row27662Orientation.signs 30 0xb3a773b5b395b394b593a783a753954353719541734143b9b5a8b4a8b3a7a4757154ba73a75391438571547185417341534143b9b4a8a47571545471)) = box27662_1_gram13_run0 := by decide +kernel

private theorem box27662_1_gram13_run : box27662_1_gram5_right.bind (run row27662Orientation.signs 30 0xb3a773b5b395b394b593a783a753954353719541734143b9b5a8b4a8b3a7a4757154ba73a75391438571547185417341534143b9b4a8a47571545471) = box27662_1_gram13_run0 :=
  box27662_1_gram13_run0_eq

def box27662_1_gram13 : Tree 12 := .close 30 0xb3a773b5b395b394b593a783a753954353719541734143b9b5a8b4a8b3a7a4757154ba73a75391438571547185417341534143b9b4a8a47571545471
private theorem box27662_1_gram13_checked : box27662_1_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27662_1_gram13_run (by decide +kernel)

def box27662_1_gram5 : Tree 12 := .split 7 0xb3a7a783ba7373a8b3a7a783a753 1 7 (-62142239410325) box27662_1_gram6 box27662_1_gram13
private theorem box27662_1_gram5_checked : box27662_1_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27662_1_gram5_run box27662_1_gram5_left_eq box27662_1_gram5_right_eq box27662_1_gram6_checked box27662_1_gram13_checked

private def box27662_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram4_right.bind (run row27662Orientation.signs 2 0xb397a753))).map Grid.toRows)
private def box27662_1_gram14_run0 : Option (Grid 12) := box27662_1_gram14_run0Rows.map Grid.ofRows
private theorem box27662_1_gram14_run0_eq : (box27662_1_gram4_right.bind (run row27662Orientation.signs 2 0xb397a753)) = box27662_1_gram14_run0 := by decide +kernel

private theorem box27662_1_gram14_run : box27662_1_gram4_right.bind (run row27662Orientation.signs 2 0xb397a753) = box27662_1_gram14_run0 :=
  box27662_1_gram14_run0_eq

private def box27662_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram14_run0 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27662_1_gram14_left : Option (Grid 12) := box27662_1_gram14_leftRows.map Grid.ofRows
private theorem box27662_1_gram14_left_eq : splitChild? row27662Orientation.signs box27662_1_gram14_run0 0 0 1 7 (-62142239410325) false = box27662_1_gram14_left := by decide +kernel

private def box27662_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_1_gram14_run0 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27662_1_gram14_right : Option (Grid 12) := box27662_1_gram14_rightRows.map Grid.ofRows
private theorem box27662_1_gram14_right_eq : splitChild? row27662Orientation.signs box27662_1_gram14_run0 0 0 1 7 (-62142239410325) true = box27662_1_gram14_right := by decide +kernel

private def box27662_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram14_left.bind (run row27662Orientation.signs 32 0x52b9b5a892b7b2a6ba75b593a2539253b3529541b5a8b5749573ba2185217321532121303210b497827391739753a253ba827321532121303210954021303210b187a175b1939173547182713271))).map Grid.toRows)
private def box27662_1_gram15_run0 : Option (Grid 12) := box27662_1_gram15_run0Rows.map Grid.ofRows
private theorem box27662_1_gram15_run0_eq : (box27662_1_gram14_left.bind (run row27662Orientation.signs 32 0x52b9b5a892b7b2a6ba75b593a2539253b3529541b5a8b5749573ba2185217321532121303210b497827391739753a253ba827321532121303210954021303210b187a175b1939173547182713271)) = box27662_1_gram15_run0 := by decide +kernel

private def box27662_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram15_run0.bind (run row27662Orientation.signs 7 0x52b9b5a892b7b2a6ba75b593a253))).map Grid.toRows)
private def box27662_1_gram15_run32 : Option (Grid 12) := box27662_1_gram15_run32Rows.map Grid.ofRows
private theorem box27662_1_gram15_run32_eq : (box27662_1_gram15_run0.bind (run row27662Orientation.signs 7 0x52b9b5a892b7b2a6ba75b593a253)) = box27662_1_gram15_run32 := by decide +kernel

private theorem box27662_1_gram15_run : box27662_1_gram14_left.bind (run row27662Orientation.signs 39 0x52b9b5a892b7b2a6ba75b593a2539253b3529541b5a8b5749573ba2185217321532121303210b497827391739753a253ba827321532121303210954021303210b187a175b1939173547182713271) = box27662_1_gram15_run32 :=
  run_from_eq row27662Orientation.signs 32 7 0x52b9b5a892b7b2a6ba75b593a2539253b3529541b5a8b5749573ba2185217321532121303210b497827391739753a253ba827321532121303210954021303210b187a175b1939173547182713271 box27662_1_gram15_run0_eq (box27662_1_gram15_run32_eq)

def box27662_1_gram15 : Tree 12 := .close 39 0x52b9b5a892b7b2a6ba75b593a2539253b3529541b5a8b5749573ba2185217321532121303210b497827391739753a253ba827321532121303210954021303210b187a175b1939173547182713271
private theorem box27662_1_gram15_checked : box27662_1_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27662_1_gram15_run (by decide +kernel)

private def box27662_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram14_right.bind (run row27662Orientation.signs 32 0xb975975495a3b593b352a94095403210a9b8b5a8a475a084a043ba71547140515021984021303210b197b187a785a175a9547154a453804350438571547143713271405195419731a4757154b1939143504354714371854171545471))).map Grid.toRows)
private def box27662_1_gram16_run0 : Option (Grid 12) := box27662_1_gram16_run0Rows.map Grid.ofRows
private theorem box27662_1_gram16_run0_eq : (box27662_1_gram14_right.bind (run row27662Orientation.signs 32 0xb975975495a3b593b352a94095403210a9b8b5a8a475a084a043ba71547140515021984021303210b197b187a785a175a9547154a453804350438571547143713271405195419731a4757154b1939143504354714371854171545471)) = box27662_1_gram16_run0 := by decide +kernel

private def box27662_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_1_gram16_run0.bind (run row27662Orientation.signs 14 0xb975975495a3b593b352a94095403210a9b8b5a8a475a084a043ba71))).map Grid.toRows)
private def box27662_1_gram16_run32 : Option (Grid 12) := box27662_1_gram16_run32Rows.map Grid.ofRows
private theorem box27662_1_gram16_run32_eq : (box27662_1_gram16_run0.bind (run row27662Orientation.signs 14 0xb975975495a3b593b352a94095403210a9b8b5a8a475a084a043ba71)) = box27662_1_gram16_run32 := by decide +kernel

private theorem box27662_1_gram16_run : box27662_1_gram14_right.bind (run row27662Orientation.signs 46 0xb975975495a3b593b352a94095403210a9b8b5a8a475a084a043ba71547140515021984021303210b197b187a785a175a9547154a453804350438571547143713271405195419731a4757154b1939143504354714371854171545471) = box27662_1_gram16_run32 :=
  run_from_eq row27662Orientation.signs 32 14 0xb975975495a3b593b352a94095403210a9b8b5a8a475a084a043ba71547140515021984021303210b197b187a785a175a9547154a453804350438571547143713271405195419731a4757154b1939143504354714371854171545471 box27662_1_gram16_run0_eq (box27662_1_gram16_run32_eq)

def box27662_1_gram16 : Tree 12 := .close 46 0xb975975495a3b593b352a94095403210a9b8b5a8a475a084a043ba71547140515021984021303210b197b187a785a175a9547154a453804350438571547143713271405195419731a4757154b1939143504354714371854171545471
private theorem box27662_1_gram16_checked : box27662_1_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27662_1_gram16_run (by decide +kernel)

def box27662_1_gram14 : Tree 12 := .split 2 0xb397a753 1 7 (-62142239410325) box27662_1_gram15 box27662_1_gram16
private theorem box27662_1_gram14_checked : box27662_1_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_1_gram14_run box27662_1_gram14_left_eq box27662_1_gram14_right_eq box27662_1_gram15_checked box27662_1_gram16_checked

def box27662_1_gram4 : Tree 12 := .split 1 0x9574 3 7 (112005162850217) box27662_1_gram5 box27662_1_gram14
private theorem box27662_1_gram4_checked : box27662_1_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_1_gram4_run box27662_1_gram4_left_eq box27662_1_gram4_right_eq box27662_1_gram5_checked box27662_1_gram14_checked

def box27662_1_gram0 : Tree 12 := .split 8 0xb27697b476b2a0525021439021509240 1 7 (-109603744591010) box27662_1_gram1 box27662_1_gram4
private theorem box27662_1_gram0_checked : box27662_1_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_1_start = true :=
  Tree.checkToFrom_split_eq box27662_1_gram0_run box27662_1_gram0_left_eq box27662_1_gram0_right_eq box27662_1_gram1_checked box27662_1_gram4_checked

def box27662_1 : CoherenceTree 12 := .box box27662_1_gram0

theorem box27662_1_checked : box27662_1.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27662_1_gram0)
    box27662_1_start_eq box27662_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
