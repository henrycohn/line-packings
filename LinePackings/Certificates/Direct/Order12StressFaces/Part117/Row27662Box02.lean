module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27662_2_start : Option (Grid 12) := box27662_2_startRows.map Grid.ofRows
private theorem box27662_2_start_eq : (some (angleStart row27662Pattern row27662Cuts (204526754952379, 204896190859312))) = box27662_2_start := by decide +kernel

private def box27662_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_start.bind (run row27662Orientation.signs 6 0xb27676b2a152a05243909240))).map Grid.toRows)
private def box27662_2_gram0_run0 : Option (Grid 12) := box27662_2_gram0_run0Rows.map Grid.ofRows
private theorem box27662_2_gram0_run0_eq : (box27662_2_start.bind (run row27662Orientation.signs 6 0xb27676b2a152a05243909240)) = box27662_2_gram0_run0 := by decide +kernel

private theorem box27662_2_gram0_run : box27662_2_start.bind (run row27662Orientation.signs 6 0xb27676b2a152a05243909240) = box27662_2_gram0_run0 :=
  box27662_2_gram0_run0_eq

private def box27662_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram0_run0 0 0 1 7 (-110324860391599) false).map Grid.toRows)
private def box27662_2_gram0_left : Option (Grid 12) := box27662_2_gram0_leftRows.map Grid.ofRows
private theorem box27662_2_gram0_left_eq : splitChild? row27662Orientation.signs box27662_2_gram0_run0 0 0 1 7 (-110324860391599) false = box27662_2_gram0_left := by decide +kernel

private def box27662_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram0_run0 0 0 1 7 (-110324860391599) true).map Grid.toRows)
private def box27662_2_gram0_right : Option (Grid 12) := box27662_2_gram0_rightRows.map Grid.ofRows
private theorem box27662_2_gram0_right_eq : splitChild? row27662Orientation.signs box27662_2_gram0_run0 0 0 1 7 (-110324860391599) true = box27662_2_gram0_right := by decide +kernel

private theorem box27662_2_gram1_run : box27662_2_gram0_left.bind (run row27662Orientation.signs 0 0x0) = box27662_2_gram0_left :=
  run_from_zero row27662Orientation.signs 0 box27662_2_gram0_left

private def box27662_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram0_left 0 0 3 7 (84372071608004) false).map Grid.toRows)
private def box27662_2_gram1_left : Option (Grid 12) := box27662_2_gram1_leftRows.map Grid.ofRows
private theorem box27662_2_gram1_left_eq : splitChild? row27662Orientation.signs box27662_2_gram0_left 0 0 3 7 (84372071608004) false = box27662_2_gram1_left := by decide +kernel

private def box27662_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram0_left 0 0 3 7 (84372071608004) true).map Grid.toRows)
private def box27662_2_gram1_right : Option (Grid 12) := box27662_2_gram1_rightRows.map Grid.ofRows
private theorem box27662_2_gram1_right_eq : splitChild? row27662Orientation.signs box27662_2_gram0_left 0 0 3 7 (84372071608004) true = box27662_2_gram1_right := by decide +kernel

private def box27662_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram1_left.bind (run row27662Orientation.signs 10 0xb193917373a8b1a8b3a7b187a175a783ba73a753))).map Grid.toRows)
private def box27662_2_gram2_run0 : Option (Grid 12) := box27662_2_gram2_run0Rows.map Grid.ofRows
private theorem box27662_2_gram2_run0_eq : (box27662_2_gram1_left.bind (run row27662Orientation.signs 10 0xb193917373a8b1a8b3a7b187a175a783ba73a753)) = box27662_2_gram2_run0 := by decide +kernel

private theorem box27662_2_gram2_run : box27662_2_gram1_left.bind (run row27662Orientation.signs 10 0xb193917373a8b1a8b3a7b187a175a783ba73a753) = box27662_2_gram2_run0 :=
  box27662_2_gram2_run0_eq

def box27662_2_gram2 : Tree 12 := .close 10 0xb193917373a8b1a8b3a7b187a175a783ba73a753
private theorem box27662_2_gram2_checked : box27662_2_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27662_2_gram2_run (by decide +kernel)

private def box27662_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram1_right.bind (run row27662Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27662_2_gram3_run0 : Option (Grid 12) := box27662_2_gram3_run0Rows.map Grid.ofRows
private theorem box27662_2_gram3_run0_eq : (box27662_2_gram1_right.bind (run row27662Orientation.signs 2 0x31203271)) = box27662_2_gram3_run0 := by decide +kernel

private theorem box27662_2_gram3_run : box27662_2_gram1_right.bind (run row27662Orientation.signs 2 0x31203271) = box27662_2_gram3_run0 :=
  box27662_2_gram3_run0_eq

def box27662_2_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27662_2_gram3_checked : box27662_2_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27662_2_gram3_run (by decide +kernel)

def box27662_2_gram1 : Tree 12 := .split 0 0x0 3 7 (84372071608004) box27662_2_gram2 box27662_2_gram3
private theorem box27662_2_gram1_checked : box27662_2_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27662_2_gram1_run box27662_2_gram1_left_eq box27662_2_gram1_right_eq box27662_2_gram2_checked box27662_2_gram3_checked

private def box27662_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram0_right.bind (run row27662Orientation.signs 2 0x95745471))).map Grid.toRows)
private def box27662_2_gram4_run0 : Option (Grid 12) := box27662_2_gram4_run0Rows.map Grid.ofRows
private theorem box27662_2_gram4_run0_eq : (box27662_2_gram0_right.bind (run row27662Orientation.signs 2 0x95745471)) = box27662_2_gram4_run0 := by decide +kernel

private theorem box27662_2_gram4_run : box27662_2_gram0_right.bind (run row27662Orientation.signs 2 0x95745471) = box27662_2_gram4_run0 :=
  box27662_2_gram4_run0_eq

private def box27662_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram4_run0 0 0 3 7 (112426216521425) false).map Grid.toRows)
private def box27662_2_gram4_left : Option (Grid 12) := box27662_2_gram4_leftRows.map Grid.ofRows
private theorem box27662_2_gram4_left_eq : splitChild? row27662Orientation.signs box27662_2_gram4_run0 0 0 3 7 (112426216521425) false = box27662_2_gram4_left := by decide +kernel

private def box27662_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram4_run0 0 0 3 7 (112426216521425) true).map Grid.toRows)
private def box27662_2_gram4_right : Option (Grid 12) := box27662_2_gram4_rightRows.map Grid.ofRows
private theorem box27662_2_gram4_right_eq : splitChild? row27662Orientation.signs box27662_2_gram4_run0 0 0 3 7 (112426216521425) true = box27662_2_gram4_right := by decide +kernel

private def box27662_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram4_left.bind (run row27662Orientation.signs 4 0xa78373a8b3a7a753))).map Grid.toRows)
private def box27662_2_gram5_run0 : Option (Grid 12) := box27662_2_gram5_run0Rows.map Grid.ofRows
private theorem box27662_2_gram5_run0_eq : (box27662_2_gram4_left.bind (run row27662Orientation.signs 4 0xa78373a8b3a7a753)) = box27662_2_gram5_run0 := by decide +kernel

private theorem box27662_2_gram5_run : box27662_2_gram4_left.bind (run row27662Orientation.signs 4 0xa78373a8b3a7a753) = box27662_2_gram5_run0 :=
  box27662_2_gram5_run0_eq

private def box27662_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram5_run0 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27662_2_gram5_left : Option (Grid 12) := box27662_2_gram5_leftRows.map Grid.ofRows
private theorem box27662_2_gram5_left_eq : splitChild? row27662Orientation.signs box27662_2_gram5_run0 0 0 1 7 (-63039195157743) false = box27662_2_gram5_left := by decide +kernel

private def box27662_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram5_run0 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27662_2_gram5_right : Option (Grid 12) := box27662_2_gram5_rightRows.map Grid.ofRows
private theorem box27662_2_gram5_right_eq : splitChild? row27662Orientation.signs box27662_2_gram5_run0 0 0 1 7 (-63039195157743) true = box27662_2_gram5_right := by decide +kernel

private theorem box27662_2_gram6_run : box27662_2_gram5_left.bind (run row27662Orientation.signs 0 0x0) = box27662_2_gram5_left :=
  run_from_zero row27662Orientation.signs 0 box27662_2_gram5_left

private def box27662_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram5_left 0 0 3 7 (74726821735462) false).map Grid.toRows)
private def box27662_2_gram6_left : Option (Grid 12) := box27662_2_gram6_leftRows.map Grid.ofRows
private theorem box27662_2_gram6_left_eq : splitChild? row27662Orientation.signs box27662_2_gram5_left 0 0 3 7 (74726821735462) false = box27662_2_gram6_left := by decide +kernel

private def box27662_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram5_left 0 0 3 7 (74726821735462) true).map Grid.toRows)
private def box27662_2_gram6_right : Option (Grid 12) := box27662_2_gram6_rightRows.map Grid.ofRows
private theorem box27662_2_gram6_right_eq : splitChild? row27662Orientation.signs box27662_2_gram5_left 0 0 3 7 (74726821735462) true = box27662_2_gram6_right := by decide +kernel

private def box27662_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram6_left.bind (run row27662Orientation.signs 11 0xa051a0315031502153a773a5a175a783a073a7537031))).map Grid.toRows)
private def box27662_2_gram7_run0 : Option (Grid 12) := box27662_2_gram7_run0Rows.map Grid.ofRows
private theorem box27662_2_gram7_run0_eq : (box27662_2_gram6_left.bind (run row27662Orientation.signs 11 0xa051a0315031502153a773a5a175a783a073a7537031)) = box27662_2_gram7_run0 := by decide +kernel

private theorem box27662_2_gram7_run : box27662_2_gram6_left.bind (run row27662Orientation.signs 11 0xa051a0315031502153a773a5a175a783a073a7537031) = box27662_2_gram7_run0 :=
  box27662_2_gram7_run0_eq

def box27662_2_gram7 : Tree 12 := .close 11 0xa051a0315031502153a773a5a175a783a073a7537031
private theorem box27662_2_gram7_checked : box27662_2_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27662_2_gram7_run (by decide +kernel)

private def box27662_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram6_right.bind (run row27662Orientation.signs 3 0xb3a7a783ba73))).map Grid.toRows)
private def box27662_2_gram8_run0 : Option (Grid 12) := box27662_2_gram8_run0Rows.map Grid.ofRows
private theorem box27662_2_gram8_run0_eq : (box27662_2_gram6_right.bind (run row27662Orientation.signs 3 0xb3a7a783ba73)) = box27662_2_gram8_run0 := by decide +kernel

private theorem box27662_2_gram8_run : box27662_2_gram6_right.bind (run row27662Orientation.signs 3 0xb3a7a783ba73) = box27662_2_gram8_run0 :=
  box27662_2_gram8_run0_eq

private def box27662_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram8_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27662_2_gram8_left : Option (Grid 12) := box27662_2_gram8_leftRows.map Grid.ofRows
private theorem box27662_2_gram8_left_eq : splitChild? row27662Orientation.signs box27662_2_gram8_run0 0 0 1 7 (-86682027774671) false = box27662_2_gram8_left := by decide +kernel

private def box27662_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram8_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27662_2_gram8_right : Option (Grid 12) := box27662_2_gram8_rightRows.map Grid.ofRows
private theorem box27662_2_gram8_right_eq : splitChild? row27662Orientation.signs box27662_2_gram8_run0 0 0 1 7 (-86682027774671) true = box27662_2_gram8_right := by decide +kernel

private def box27662_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram8_left.bind (run row27662Orientation.signs 32 0x905495a3a9715471a751534043b971b9a1b8b4a8b197b17591a3b593a493ba81a971a4519741b54195415021435021303210a9b891b8b5a8b4a8b1a8b3a7b1a7b497a175a984a781a481ba718571a751a451974185415021984021303210a1b8b1a7b187a175b1939173217380735471437132717031))).map Grid.toRows)
private def box27662_2_gram9_run0 : Option (Grid 12) := box27662_2_gram9_run0Rows.map Grid.ofRows
private theorem box27662_2_gram9_run0_eq : (box27662_2_gram8_left.bind (run row27662Orientation.signs 32 0x905495a3a9715471a751534043b971b9a1b8b4a8b197b17591a3b593a493ba81a971a4519741b54195415021435021303210a9b891b8b5a8b4a8b1a8b3a7b1a7b497a175a984a781a481ba718571a751a451974185415021984021303210a1b8b1a7b187a175b1939173217380735471437132717031)) = box27662_2_gram9_run0 := by decide +kernel

private def box27662_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram9_run0.bind (run row27662Orientation.signs 27 0x905495a3a9715471a751534043b971b9a1b8b4a8b197b17591a3b593a493ba81a971a4519741b54195415021435021303210a9b891b8))).map Grid.toRows)
private def box27662_2_gram9_run32 : Option (Grid 12) := box27662_2_gram9_run32Rows.map Grid.ofRows
private theorem box27662_2_gram9_run32_eq : (box27662_2_gram9_run0.bind (run row27662Orientation.signs 27 0x905495a3a9715471a751534043b971b9a1b8b4a8b197b17591a3b593a493ba81a971a4519741b54195415021435021303210a9b891b8)) = box27662_2_gram9_run32 := by decide +kernel

private theorem box27662_2_gram9_run : box27662_2_gram8_left.bind (run row27662Orientation.signs 59 0x905495a3a9715471a751534043b971b9a1b8b4a8b197b17591a3b593a493ba81a971a4519741b54195415021435021303210a9b891b8b5a8b4a8b1a8b3a7b1a7b497a175a984a781a481ba718571a751a451974185415021984021303210a1b8b1a7b187a175b1939173217380735471437132717031) = box27662_2_gram9_run32 :=
  run_from_eq row27662Orientation.signs 32 27 0x905495a3a9715471a751534043b971b9a1b8b4a8b197b17591a3b593a493ba81a971a4519741b54195415021435021303210a9b891b8b5a8b4a8b1a8b3a7b1a7b497a175a984a781a481ba718571a751a451974185415021984021303210a1b8b1a7b187a175b1939173217380735471437132717031 box27662_2_gram9_run0_eq (box27662_2_gram9_run32_eq)

def box27662_2_gram9 : Tree 12 := .close 59 0x905495a3a9715471a751534043b971b9a1b8b4a8b197b17591a3b593a493ba81a971a4519741b54195415021435021303210a9b891b8b5a8b4a8b1a8b3a7b1a7b497a175a984a781a481ba718571a751a451974185415021984021303210a1b8b1a7b187a175b1939173217380735471437132717031
private theorem box27662_2_gram9_checked : box27662_2_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27662_2_gram9_run (by decide +kernel)

private def box27662_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram8_right.bind (run row27662Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27662_2_gram10_run0 : Option (Grid 12) := box27662_2_gram10_run0Rows.map Grid.ofRows
private theorem box27662_2_gram10_run0_eq : (box27662_2_gram8_right.bind (run row27662Orientation.signs 2 0x85415471)) = box27662_2_gram10_run0 := by decide +kernel

private theorem box27662_2_gram10_run : box27662_2_gram8_right.bind (run row27662Orientation.signs 2 0x85415471) = box27662_2_gram10_run0 :=
  box27662_2_gram10_run0_eq

private def box27662_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram10_run0 0 0 3 7 (93576519128443) false).map Grid.toRows)
private def box27662_2_gram10_left : Option (Grid 12) := box27662_2_gram10_leftRows.map Grid.ofRows
private theorem box27662_2_gram10_left_eq : splitChild? row27662Orientation.signs box27662_2_gram10_run0 0 0 3 7 (93576519128443) false = box27662_2_gram10_left := by decide +kernel

private def box27662_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram10_run0 0 0 3 7 (93576519128443) true).map Grid.toRows)
private def box27662_2_gram10_right : Option (Grid 12) := box27662_2_gram10_rightRows.map Grid.ofRows
private theorem box27662_2_gram10_right_eq : splitChild? row27662Orientation.signs box27662_2_gram10_run0 0 0 3 7 (93576519128443) true = box27662_2_gram10_right := by decide +kernel

private def box27662_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram10_left.bind (run row27662Orientation.signs 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371))).map Grid.toRows)
private def box27662_2_gram11_run0 : Option (Grid 12) := box27662_2_gram11_run0Rows.map Grid.ofRows
private theorem box27662_2_gram11_run0_eq : (box27662_2_gram10_left.bind (run row27662Orientation.signs 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371)) = box27662_2_gram11_run0 := by decide +kernel

private theorem box27662_2_gram11_run : box27662_2_gram10_left.bind (run row27662Orientation.signs 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371) = box27662_2_gram11_run0 :=
  box27662_2_gram11_run0_eq

def box27662_2_gram11 : Tree 12 := .close 11 0x4371734143b9b4a8b3a7a4754375a783ba73a7535371
private theorem box27662_2_gram11_checked : box27662_2_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_2_gram11_run (by decide +kernel)

private def box27662_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram10_right.bind (run row27662Orientation.signs 17 0x321021303210a9b8b5a8954150219840213032109873957391738173807332717031))).map Grid.toRows)
private def box27662_2_gram12_run0 : Option (Grid 12) := box27662_2_gram12_run0Rows.map Grid.ofRows
private theorem box27662_2_gram12_run0_eq : (box27662_2_gram10_right.bind (run row27662Orientation.signs 17 0x321021303210a9b8b5a8954150219840213032109873957391738173807332717031)) = box27662_2_gram12_run0 := by decide +kernel

private theorem box27662_2_gram12_run : box27662_2_gram10_right.bind (run row27662Orientation.signs 17 0x321021303210a9b8b5a8954150219840213032109873957391738173807332717031) = box27662_2_gram12_run0 :=
  box27662_2_gram12_run0_eq

private def box27662_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram12_run0 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27662_2_gram12_left : Option (Grid 12) := box27662_2_gram12_leftRows.map Grid.ofRows
private theorem box27662_2_gram12_left_eq : splitChild? row27662Orientation.signs box27662_2_gram12_run0 0 0 1 7 (-74860611466207) false = box27662_2_gram12_left := by decide +kernel

private def box27662_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram12_run0 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27662_2_gram12_right : Option (Grid 12) := box27662_2_gram12_rightRows.map Grid.ofRows
private theorem box27662_2_gram12_right_eq : splitChild? row27662Orientation.signs box27662_2_gram12_run0 0 0 1 7 (-74860611466207) true = box27662_2_gram12_right := by decide +kernel

private def box27662_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram12_left.bind (run row27662Orientation.signs 30 0xb29595a3b5939253b352b281a971527195402130a1b8b5a892b7b1a7b187b2a6a175b193ba738273a753a2535043b352857154715371437132719741))).map Grid.toRows)
private def box27662_2_gram13_run0 : Option (Grid 12) := box27662_2_gram13_run0Rows.map Grid.ofRows
private theorem box27662_2_gram13_run0_eq : (box27662_2_gram12_left.bind (run row27662Orientation.signs 30 0xb29595a3b5939253b352b281a971527195402130a1b8b5a892b7b1a7b187b2a6a175b193ba738273a753a2535043b352857154715371437132719741)) = box27662_2_gram13_run0 := by decide +kernel

private theorem box27662_2_gram13_run : box27662_2_gram12_left.bind (run row27662Orientation.signs 30 0xb29595a3b5939253b352b281a971527195402130a1b8b5a892b7b1a7b187b2a6a175b193ba738273a753a2535043b352857154715371437132719741) = box27662_2_gram13_run0 :=
  box27662_2_gram13_run0_eq

def box27662_2_gram13 : Tree 12 := .close 30 0xb29595a3b5939253b352b281a971527195402130a1b8b5a892b7b1a7b187b2a6a175b193ba738273a753a2535043b352857154715371437132719741
private theorem box27662_2_gram13_checked : box27662_2_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_2_gram13_run (by decide +kernel)

private def box27662_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram12_right.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475ba73a753547153714371))).map Grid.toRows)
private def box27662_2_gram14_run0 : Option (Grid 12) := box27662_2_gram14_run0Rows.map Grid.ofRows
private theorem box27662_2_gram14_run0_eq : (box27662_2_gram12_right.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475ba73a753547153714371)) = box27662_2_gram14_run0 := by decide +kernel

private theorem box27662_2_gram14_run : box27662_2_gram12_right.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475ba73a753547153714371) = box27662_2_gram14_run0 :=
  box27662_2_gram14_run0_eq

def box27662_2_gram14 : Tree 12 := .close 9 0x43b9b4a8b3a7a475ba73a753547153714371
private theorem box27662_2_gram14_checked : box27662_2_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27662_2_gram14_run (by decide +kernel)

def box27662_2_gram12 : Tree 12 := .split 17 0x321021303210a9b8b5a8954150219840213032109873957391738173807332717031 1 7 (-74860611466207) box27662_2_gram13 box27662_2_gram14
private theorem box27662_2_gram12_checked : box27662_2_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box27662_2_gram12_run box27662_2_gram12_left_eq box27662_2_gram12_right_eq box27662_2_gram13_checked box27662_2_gram14_checked

def box27662_2_gram10 : Tree 12 := .split 2 0x85415471 3 7 (93576519128443) box27662_2_gram11 box27662_2_gram12
private theorem box27662_2_gram10_checked : box27662_2_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27662_2_gram10_run box27662_2_gram10_left_eq box27662_2_gram10_right_eq box27662_2_gram11_checked box27662_2_gram12_checked

def box27662_2_gram8 : Tree 12 := .split 3 0xb3a7a783ba73 1 7 (-86682027774671) box27662_2_gram9 box27662_2_gram10
private theorem box27662_2_gram8_checked : box27662_2_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_2_gram8_run box27662_2_gram8_left_eq box27662_2_gram8_right_eq box27662_2_gram9_checked box27662_2_gram10_checked

def box27662_2_gram6 : Tree 12 := .split 0 0x0 3 7 (74726821735462) box27662_2_gram7 box27662_2_gram8
private theorem box27662_2_gram6_checked : box27662_2_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27662_2_gram6_run box27662_2_gram6_left_eq box27662_2_gram6_right_eq box27662_2_gram7_checked box27662_2_gram8_checked

private def box27662_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram5_right.bind (run row27662Orientation.signs 32 0xa3b7b3a7b395b394b593a7539543b47153719541734143b9b5a8b4a8b3a7a475b1947154ba73a7539143857154715371734143b9b4a8b3a7a4757154ba735471854171545471))).map Grid.toRows)
private def box27662_2_gram15_run0 : Option (Grid 12) := box27662_2_gram15_run0Rows.map Grid.ofRows
private theorem box27662_2_gram15_run0_eq : (box27662_2_gram5_right.bind (run row27662Orientation.signs 32 0xa3b7b3a7b395b394b593a7539543b47153719541734143b9b5a8b4a8b3a7a475b1947154ba73a7539143857154715371734143b9b4a8b3a7a4757154ba735471854171545471)) = box27662_2_gram15_run0 := by decide +kernel

private def box27662_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram15_run0.bind (run row27662Orientation.signs 3 0xa3b7b3a7b395))).map Grid.toRows)
private def box27662_2_gram15_run32 : Option (Grid 12) := box27662_2_gram15_run32Rows.map Grid.ofRows
private theorem box27662_2_gram15_run32_eq : (box27662_2_gram15_run0.bind (run row27662Orientation.signs 3 0xa3b7b3a7b395)) = box27662_2_gram15_run32 := by decide +kernel

private theorem box27662_2_gram15_run : box27662_2_gram5_right.bind (run row27662Orientation.signs 35 0xa3b7b3a7b395b394b593a7539543b47153719541734143b9b5a8b4a8b3a7a475b1947154ba73a7539143857154715371734143b9b4a8b3a7a4757154ba735471854171545471) = box27662_2_gram15_run32 :=
  run_from_eq row27662Orientation.signs 32 3 0xa3b7b3a7b395b394b593a7539543b47153719541734143b9b5a8b4a8b3a7a475b1947154ba73a7539143857154715371734143b9b4a8b3a7a4757154ba735471854171545471 box27662_2_gram15_run0_eq (box27662_2_gram15_run32_eq)

def box27662_2_gram15 : Tree 12 := .close 35 0xa3b7b3a7b395b394b593a7539543b47153719541734143b9b5a8b4a8b3a7a475b1947154ba73a7539143857154715371734143b9b4a8b3a7a4757154ba735471854171545471
private theorem box27662_2_gram15_checked : box27662_2_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27662_2_gram15_run (by decide +kernel)

def box27662_2_gram5 : Tree 12 := .split 4 0xa78373a8b3a7a753 1 7 (-63039195157743) box27662_2_gram6 box27662_2_gram15
private theorem box27662_2_gram5_checked : box27662_2_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27662_2_gram5_run box27662_2_gram5_left_eq box27662_2_gram5_right_eq box27662_2_gram6_checked box27662_2_gram15_checked

private def box27662_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram4_right.bind (run row27662Orientation.signs 10 0x2130321050212130321021303210b3973275a753))).map Grid.toRows)
private def box27662_2_gram16_run0 : Option (Grid 12) := box27662_2_gram16_run0Rows.map Grid.ofRows
private theorem box27662_2_gram16_run0_eq : (box27662_2_gram4_right.bind (run row27662Orientation.signs 10 0x2130321050212130321021303210b3973275a753)) = box27662_2_gram16_run0 := by decide +kernel

private theorem box27662_2_gram16_run : box27662_2_gram4_right.bind (run row27662Orientation.signs 10 0x2130321050212130321021303210b3973275a753) = box27662_2_gram16_run0 :=
  box27662_2_gram16_run0_eq

private def box27662_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram16_run0 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27662_2_gram16_left : Option (Grid 12) := box27662_2_gram16_leftRows.map Grid.ofRows
private theorem box27662_2_gram16_left_eq : splitChild? row27662Orientation.signs box27662_2_gram16_run0 0 0 1 7 (-63039195157743) false = box27662_2_gram16_left := by decide +kernel

private def box27662_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_2_gram16_run0 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27662_2_gram16_right : Option (Grid 12) := box27662_2_gram16_rightRows.map Grid.ofRows
private theorem box27662_2_gram16_right_eq : splitChild? row27662Orientation.signs box27662_2_gram16_run0 0 0 1 7 (-63039195157743) true = box27662_2_gram16_right := by decide +kernel

private def box27662_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram16_left.bind (run row27662Orientation.signs 32 0x52b9b5a892b7b2a695739753a25392538532b2719541ba217321532121303210b197b1879573827391739753a2537132954173215321213032109173732121303210a175b193917382713271))).map Grid.toRows)
private def box27662_2_gram17_run0 : Option (Grid 12) := box27662_2_gram17_run0Rows.map Grid.ofRows
private theorem box27662_2_gram17_run0_eq : (box27662_2_gram16_left.bind (run row27662Orientation.signs 32 0x52b9b5a892b7b2a695739753a25392538532b2719541ba217321532121303210b197b1879573827391739753a2537132954173215321213032109173732121303210a175b193917382713271)) = box27662_2_gram17_run0 := by decide +kernel

private def box27662_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram17_run0.bind (run row27662Orientation.signs 6 0x52b9b5a892b7b2a695739753))).map Grid.toRows)
private def box27662_2_gram17_run32 : Option (Grid 12) := box27662_2_gram17_run32Rows.map Grid.ofRows
private theorem box27662_2_gram17_run32_eq : (box27662_2_gram17_run0.bind (run row27662Orientation.signs 6 0x52b9b5a892b7b2a695739753)) = box27662_2_gram17_run32 := by decide +kernel

private theorem box27662_2_gram17_run : box27662_2_gram16_left.bind (run row27662Orientation.signs 38 0x52b9b5a892b7b2a695739753a25392538532b2719541ba217321532121303210b197b1879573827391739753a2537132954173215321213032109173732121303210a175b193917382713271) = box27662_2_gram17_run32 :=
  run_from_eq row27662Orientation.signs 32 6 0x52b9b5a892b7b2a695739753a25392538532b2719541ba217321532121303210b197b1879573827391739753a2537132954173215321213032109173732121303210a175b193917382713271 box27662_2_gram17_run0_eq (box27662_2_gram17_run32_eq)

def box27662_2_gram17 : Tree 12 := .close 38 0x52b9b5a892b7b2a695739753a25392538532b2719541ba217321532121303210b197b1879573827391739753a2537132954173215321213032109173732121303210a175b193917382713271
private theorem box27662_2_gram17_checked : box27662_2_gram17.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27662_2_gram17_run (by decide +kernel)

private def box27662_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram16_right.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6ba75a475b175a175a08471547054b593b0839573a453a04380435043b062b3526052b58154714371b271327140519741534143909840954021303210b5a8b197a9547154914380435043ba71857154714371327140519541973150212130b197b187a1757154b1939753a4539143504354714371327185419540a47571545471))).map Grid.toRows)
private def box27662_2_gram18_run0 : Option (Grid 12) := box27662_2_gram18_run0Rows.map Grid.ofRows
private theorem box27662_2_gram18_run0_eq : (box27662_2_gram16_right.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6ba75a475b175a175a08471547054b593b0839573a453a04380435043b062b3526052b58154714371b271327140519741534143909840954021303210b5a8b197a9547154914380435043ba71857154714371327140519541973150212130b197b187a1757154b1939753a4539143504354714371327185419540a47571545471)) = box27662_2_gram18_run0 := by decide +kernel

private def box27662_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram18_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6ba75a475b175a175a08471547054b593b0839573a453a04380435043b062b3526052b58154714371b271327140519741534143909840954021303210b5a8b197))).map Grid.toRows)
private def box27662_2_gram18_run32 : Option (Grid 12) := box27662_2_gram18_run32Rows.map Grid.ofRows
private theorem box27662_2_gram18_run32_eq : (box27662_2_gram18_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6ba75a475b175a175a08471547054b593b0839573a453a04380435043b062b3526052b58154714371b271327140519741534143909840954021303210b5a8b197)) = box27662_2_gram18_run32 := by decide +kernel

private def box27662_2_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram18_run32.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6))).map Grid.toRows)
private def box27662_2_gram18_run64 : Option (Grid 12) := box27662_2_gram18_run64Rows.map Grid.ofRows
private theorem box27662_2_gram18_run64_eq : (box27662_2_gram18_run32.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6)) = box27662_2_gram18_run64 := by decide +kernel

private def box27662_2_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_2_gram18_run64.bind (run row27662Orientation.signs 2 0xb0a4b094))).map Grid.toRows)
private def box27662_2_gram18_run96 : Option (Grid 12) := box27662_2_gram18_run96Rows.map Grid.ofRows
private theorem box27662_2_gram18_run96_eq : (box27662_2_gram18_run64.bind (run row27662Orientation.signs 2 0xb0a4b094)) = box27662_2_gram18_run96 := by decide +kernel

private theorem box27662_2_gram18_run : box27662_2_gram16_right.bind (run row27662Orientation.signs 98 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6ba75a475b175a175a08471547054b593b0839573a453a04380435043b062b3526052b58154714371b271327140519741534143909840954021303210b5a8b197a9547154914380435043ba71857154714371327140519541973150212130b197b187a1757154b1939753a4539143504354714371327185419540a47571545471) = box27662_2_gram18_run96 :=
  run_from_eq row27662Orientation.signs 32 66 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6ba75a475b175a175a08471547054b593b0839573a453a04380435043b062b3526052b58154714371b271327140519741534143909840954021303210b5a8b197a9547154914380435043ba71857154714371327140519541973150212130b197b187a1757154b1939753a4539143504354714371327185419540a47571545471 box27662_2_gram18_run0_eq (run_from_eq row27662Orientation.signs 32 34 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6ba75a475b175a175a08471547054b593b0839573a453a04380435043b062b3526052b58154714371b271327140519741534143909840954021303210b5a8b197 box27662_2_gram18_run32_eq (run_from_eq row27662Orientation.signs 32 2 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6 box27662_2_gram18_run64_eq (box27662_2_gram18_run96_eq)))

def box27662_2_gram18 : Tree 12 := .close 98 0xb0a4b094a094ba93a953a453ba62b062b3526052b281a27182715271a751405153215021b490a4904390a94095402130321043b9a9b8a1b8b5a8b4a8b497b197b097a2b6ba75a475b175a175a08471547054b593b0839573a453a04380435043b062b3526052b58154714371b271327140519741534143909840954021303210b5a8b197a9547154914380435043ba71857154714371327140519541973150212130b197b187a1757154b1939753a4539143504354714371327185419540a47571545471
private theorem box27662_2_gram18_checked : box27662_2_gram18.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27662_2_gram18_run (by decide +kernel)

def box27662_2_gram16 : Tree 12 := .split 10 0x2130321050212130321021303210b3973275a753 1 7 (-63039195157743) box27662_2_gram17 box27662_2_gram18
private theorem box27662_2_gram16_checked : box27662_2_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_2_gram16_run box27662_2_gram16_left_eq box27662_2_gram16_right_eq box27662_2_gram17_checked box27662_2_gram18_checked

def box27662_2_gram4 : Tree 12 := .split 2 0x95745471 3 7 (112426216521425) box27662_2_gram5 box27662_2_gram16
private theorem box27662_2_gram4_checked : box27662_2_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_2_gram4_run box27662_2_gram4_left_eq box27662_2_gram4_right_eq box27662_2_gram5_checked box27662_2_gram16_checked

def box27662_2_gram0 : Tree 12 := .split 6 0xb27676b2a152a05243909240 1 7 (-110324860391599) box27662_2_gram1 box27662_2_gram4
private theorem box27662_2_gram0_checked : box27662_2_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_2_start = true :=
  Tree.checkToFrom_split_eq box27662_2_gram0_run box27662_2_gram0_left_eq box27662_2_gram0_right_eq box27662_2_gram1_checked box27662_2_gram4_checked

def box27662_2 : CoherenceTree 12 := .box box27662_2_gram0

theorem box27662_2_checked : box27662_2.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27662_2_gram0)
    box27662_2_start_eq box27662_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
