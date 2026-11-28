module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.Bounds

/-! # Gram checks for row 26376 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram4_left.bind (run row26376Orientation.signs 4 0xa395a9b191b5ba81))).map Grid.toRows)
private def box26376_15_gram5_run0 : Option (Grid 12) := box26376_15_gram5_run0Rows.map Grid.ofRows
private theorem box26376_15_gram5_run0_eq : (box26376_15_gram4_left.bind (run row26376Orientation.signs 4 0xa395a9b191b5ba81)) = box26376_15_gram5_run0 := by decide +kernel

private theorem box26376_15_gram5_run : box26376_15_gram4_left.bind (run row26376Orientation.signs 4 0xa395a9b191b5ba81) = box26376_15_gram5_run0 :=
  box26376_15_gram5_run0_eq

private def box26376_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram5_run0 0 0 3 11 (-67127569513581) false).map Grid.toRows)
private def box26376_15_gram5_left : Option (Grid 12) := box26376_15_gram5_leftRows.map Grid.ofRows
private theorem box26376_15_gram5_left_eq : splitChild? row26376Orientation.signs box26376_15_gram5_run0 0 0 3 11 (-67127569513581) false = box26376_15_gram5_left := by decide +kernel

private def box26376_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram5_run0 0 0 3 11 (-67127569513581) true).map Grid.toRows)
private def box26376_15_gram5_right : Option (Grid 12) := box26376_15_gram5_rightRows.map Grid.ofRows
private theorem box26376_15_gram5_right_eq : splitChild? row26376Orientation.signs box26376_15_gram5_run0 0 0 3 11 (-67127569513581) true = box26376_15_gram5_right := by decide +kernel

private theorem box26376_15_gram6_run : box26376_15_gram5_left.bind (run row26376Orientation.signs 0 0x0) = box26376_15_gram5_left :=
  run_from_zero row26376Orientation.signs 0 box26376_15_gram5_left

private def box26376_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram5_left 0 0 1 11 (62584364126481) false).map Grid.toRows)
private def box26376_15_gram6_left : Option (Grid 12) := box26376_15_gram6_leftRows.map Grid.ofRows
private theorem box26376_15_gram6_left_eq : splitChild? row26376Orientation.signs box26376_15_gram5_left 0 0 1 11 (62584364126481) false = box26376_15_gram6_left := by decide +kernel

private def box26376_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram5_left 0 0 1 11 (62584364126481) true).map Grid.toRows)
private def box26376_15_gram6_right : Option (Grid 12) := box26376_15_gram6_rightRows.map Grid.ofRows
private theorem box26376_15_gram6_right_eq : splitChild? row26376Orientation.signs box26376_15_gram5_left 0 0 1 11 (62584364126481) true = box26376_15_gram6_right := by decide +kernel

private def box26376_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8b9a5ba81ba51))).map Grid.toRows)
private def box26376_15_gram7_run0 : Option (Grid 12) := box26376_15_gram7_run0Rows.map Grid.ofRows
private theorem box26376_15_gram7_run0_eq : (box26376_15_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8b9a5ba81ba51)) = box26376_15_gram7_run0 := by decide +kernel

private theorem box26376_15_gram7_run : box26376_15_gram6_left.bind (run row26376Orientation.signs 6 0xb3a9a3b8b3a8b9a5ba81ba51) = box26376_15_gram7_run0 :=
  box26376_15_gram7_run0_eq

def box26376_15_gram7 : Tree 12 := .close 6 0xb3a9a3b8b3a8b9a5ba81ba51
private theorem box26376_15_gram7_checked : box26376_15_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram7_run (by decide +kernel)

private def box26376_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram6_right.bind (run row26376Orientation.signs 7 0xb9a5a9b3b9a5a9b3ba83a3b8ba51))).map Grid.toRows)
private def box26376_15_gram8_run0 : Option (Grid 12) := box26376_15_gram8_run0Rows.map Grid.ofRows
private theorem box26376_15_gram8_run0_eq : (box26376_15_gram6_right.bind (run row26376Orientation.signs 7 0xb9a5a9b3b9a5a9b3ba83a3b8ba51)) = box26376_15_gram8_run0 := by decide +kernel

private theorem box26376_15_gram8_run : box26376_15_gram6_right.bind (run row26376Orientation.signs 7 0xb9a5a9b3b9a5a9b3ba83a3b8ba51) = box26376_15_gram8_run0 :=
  box26376_15_gram8_run0_eq

private def box26376_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram8_run0 0 0 3 11 (-85753168293570) false).map Grid.toRows)
private def box26376_15_gram8_left : Option (Grid 12) := box26376_15_gram8_leftRows.map Grid.ofRows
private theorem box26376_15_gram8_left_eq : splitChild? row26376Orientation.signs box26376_15_gram8_run0 0 0 3 11 (-85753168293570) false = box26376_15_gram8_left := by decide +kernel

private def box26376_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram8_run0 0 0 3 11 (-85753168293570) true).map Grid.toRows)
private def box26376_15_gram8_right : Option (Grid 12) := box26376_15_gram8_rightRows.map Grid.ofRows
private theorem box26376_15_gram8_right_eq : splitChild? row26376Orientation.signs box26376_15_gram8_run0 0 0 3 11 (-85753168293570) true = box26376_15_gram8_right := by decide +kernel

private def box26376_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram8_left.bind (run row26376Orientation.signs 10 0xba83ba53a3b9b3a9a3b8b3a8b9a5a9b3ba83ba53))).map Grid.toRows)
private def box26376_15_gram9_run0 : Option (Grid 12) := box26376_15_gram9_run0Rows.map Grid.ofRows
private theorem box26376_15_gram9_run0_eq : (box26376_15_gram8_left.bind (run row26376Orientation.signs 10 0xba83ba53a3b9b3a9a3b8b3a8b9a5a9b3ba83ba53)) = box26376_15_gram9_run0 := by decide +kernel

private theorem box26376_15_gram9_run : box26376_15_gram8_left.bind (run row26376Orientation.signs 10 0xba83ba53a3b9b3a9a3b8b3a8b9a5a9b3ba83ba53) = box26376_15_gram9_run0 :=
  box26376_15_gram9_run0_eq

def box26376_15_gram9 : Tree 12 := .close 10 0xba83ba53a3b9b3a9a3b8b3a8b9a5a9b3ba83ba53
private theorem box26376_15_gram9_checked : box26376_15_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram9_run (by decide +kernel)

private def box26376_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram8_right.bind (run row26376Orientation.signs 9 0xa3b8a1b5ba83ba51a1b5a39581b3ba8353b1))).map Grid.toRows)
private def box26376_15_gram10_run0 : Option (Grid 12) := box26376_15_gram10_run0Rows.map Grid.ofRows
private theorem box26376_15_gram10_run0_eq : (box26376_15_gram8_right.bind (run row26376Orientation.signs 9 0xa3b8a1b5ba83ba51a1b5a39581b3ba8353b1)) = box26376_15_gram10_run0 := by decide +kernel

private theorem box26376_15_gram10_run : box26376_15_gram8_right.bind (run row26376Orientation.signs 9 0xa3b8a1b5ba83ba51a1b5a39581b3ba8353b1) = box26376_15_gram10_run0 :=
  box26376_15_gram10_run0_eq

private def box26376_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram10_run0 0 0 1 11 (75594178250188) false).map Grid.toRows)
private def box26376_15_gram10_left : Option (Grid 12) := box26376_15_gram10_leftRows.map Grid.ofRows
private theorem box26376_15_gram10_left_eq : splitChild? row26376Orientation.signs box26376_15_gram10_run0 0 0 1 11 (75594178250188) false = box26376_15_gram10_left := by decide +kernel

private def box26376_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram10_run0 0 0 1 11 (75594178250188) true).map Grid.toRows)
private def box26376_15_gram10_right : Option (Grid 12) := box26376_15_gram10_rightRows.map Grid.ofRows
private theorem box26376_15_gram10_right_eq : splitChild? row26376Orientation.signs box26376_15_gram10_run0 0 0 1 11 (75594178250188) true = box26376_15_gram10_right := by decide +kernel

private def box26376_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram10_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8b3a8a39553b1ba81ba51))).map Grid.toRows)
private def box26376_15_gram11_run0 : Option (Grid 12) := box26376_15_gram11_run0Rows.map Grid.ofRows
private theorem box26376_15_gram11_run0_eq : (box26376_15_gram10_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8b3a8a39553b1ba81ba51)) = box26376_15_gram11_run0 := by decide +kernel

private theorem box26376_15_gram11_run : box26376_15_gram10_left.bind (run row26376Orientation.signs 7 0xb3a9a3b8b3a8a39553b1ba81ba51) = box26376_15_gram11_run0 :=
  box26376_15_gram11_run0_eq

def box26376_15_gram11 : Tree 12 := .close 7 0xb3a9a3b8b3a8a39553b1ba81ba51
private theorem box26376_15_gram11_checked : box26376_15_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram11_run (by decide +kernel)

private def box26376_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram10_right.bind (run row26376Orientation.signs 18 0xb9a3ba8393bab3a9a3b8b9a593a5a395ba83ba53a95353b1a3b8b3a893a5a39553b1ba51))).map Grid.toRows)
private def box26376_15_gram12_run0 : Option (Grid 12) := box26376_15_gram12_run0Rows.map Grid.ofRows
private theorem box26376_15_gram12_run0_eq : (box26376_15_gram10_right.bind (run row26376Orientation.signs 18 0xb9a3ba8393bab3a9a3b8b9a593a5a395ba83ba53a95353b1a3b8b3a893a5a39553b1ba51)) = box26376_15_gram12_run0 := by decide +kernel

private theorem box26376_15_gram12_run : box26376_15_gram10_right.bind (run row26376Orientation.signs 18 0xb9a3ba8393bab3a9a3b8b9a593a5a395ba83ba53a95353b1a3b8b3a893a5a39553b1ba51) = box26376_15_gram12_run0 :=
  box26376_15_gram12_run0_eq

def box26376_15_gram12 : Tree 12 := .close 18 0xb9a3ba8393bab3a9a3b8b9a593a5a395ba83ba53a95353b1a3b8b3a893a5a39553b1ba51
private theorem box26376_15_gram12_checked : box26376_15_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram12_run (by decide +kernel)

def box26376_15_gram10 : Tree 12 := .split 9 0xa3b8a1b5ba83ba51a1b5a39581b3ba8353b1 1 11 (75594178250188) box26376_15_gram11 box26376_15_gram12
private theorem box26376_15_gram10_checked : box26376_15_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram10_run box26376_15_gram10_left_eq box26376_15_gram10_right_eq box26376_15_gram11_checked box26376_15_gram12_checked

def box26376_15_gram8 : Tree 12 := .split 7 0xb9a5a9b3b9a5a9b3ba83a3b8ba51 3 11 (-85753168293570) box26376_15_gram9 box26376_15_gram10
private theorem box26376_15_gram8_checked : box26376_15_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram8_run box26376_15_gram8_left_eq box26376_15_gram8_right_eq box26376_15_gram9_checked box26376_15_gram10_checked

def box26376_15_gram6 : Tree 12 := .split 0 0x0 1 11 (62584364126481) box26376_15_gram7 box26376_15_gram8
private theorem box26376_15_gram6_checked : box26376_15_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram6_run box26376_15_gram6_left_eq box26376_15_gram6_right_eq box26376_15_gram7_checked box26376_15_gram8_checked

private theorem box26376_15_gram13_run : box26376_15_gram5_right.bind (run row26376Orientation.signs 0 0x0) = box26376_15_gram5_right :=
  run_from_zero row26376Orientation.signs 0 box26376_15_gram5_right

private def box26376_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram5_right 0 0 1 11 (61178937975393) false).map Grid.toRows)
private def box26376_15_gram13_left : Option (Grid 12) := box26376_15_gram13_leftRows.map Grid.ofRows
private theorem box26376_15_gram13_left_eq : splitChild? row26376Orientation.signs box26376_15_gram5_right 0 0 1 11 (61178937975393) false = box26376_15_gram13_left := by decide +kernel

private def box26376_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram5_right 0 0 1 11 (61178937975393) true).map Grid.toRows)
private def box26376_15_gram13_right : Option (Grid 12) := box26376_15_gram13_rightRows.map Grid.ofRows
private theorem box26376_15_gram13_right_eq : splitChild? row26376Orientation.signs box26376_15_gram5_right 0 0 1 11 (61178937975393) true = box26376_15_gram13_right := by decide +kernel

private def box26376_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram13_left.bind (run row26376Orientation.signs 8 0xba31a3b8a1b5b39493b1ba81ba51b431))).map Grid.toRows)
private def box26376_15_gram14_run0 : Option (Grid 12) := box26376_15_gram14_run0Rows.map Grid.ofRows
private theorem box26376_15_gram14_run0_eq : (box26376_15_gram13_left.bind (run row26376Orientation.signs 8 0xba31a3b8a1b5b39493b1ba81ba51b431)) = box26376_15_gram14_run0 := by decide +kernel

private theorem box26376_15_gram14_run : box26376_15_gram13_left.bind (run row26376Orientation.signs 8 0xba31a3b8a1b5b39493b1ba81ba51b431) = box26376_15_gram14_run0 :=
  box26376_15_gram14_run0_eq

def box26376_15_gram14 : Tree 12 := .close 8 0xba31a3b8a1b5b39493b1ba81ba51b431
private theorem box26376_15_gram14_checked : box26376_15_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram14_run (by decide +kernel)

private def box26376_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram13_right.bind (run row26376Orientation.signs 2 0x9041ba51))).map Grid.toRows)
private def box26376_15_gram15_run0 : Option (Grid 12) := box26376_15_gram15_run0Rows.map Grid.ofRows
private theorem box26376_15_gram15_run0_eq : (box26376_15_gram13_right.bind (run row26376Orientation.signs 2 0x9041ba51)) = box26376_15_gram15_run0 := by decide +kernel

private theorem box26376_15_gram15_run : box26376_15_gram13_right.bind (run row26376Orientation.signs 2 0x9041ba51) = box26376_15_gram15_run0 :=
  box26376_15_gram15_run0_eq

private def box26376_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram15_run0 0 0 3 11 (-48501970733592) false).map Grid.toRows)
private def box26376_15_gram15_left : Option (Grid 12) := box26376_15_gram15_leftRows.map Grid.ofRows
private theorem box26376_15_gram15_left_eq : splitChild? row26376Orientation.signs box26376_15_gram15_run0 0 0 3 11 (-48501970733592) false = box26376_15_gram15_left := by decide +kernel

private def box26376_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram15_run0 0 0 3 11 (-48501970733592) true).map Grid.toRows)
private def box26376_15_gram15_right : Option (Grid 12) := box26376_15_gram15_rightRows.map Grid.ofRows
private theorem box26376_15_gram15_right_eq : splitChild? row26376Orientation.signs box26376_15_gram15_run0 0 0 3 11 (-48501970733592) true = box26376_15_gram15_right := by decide +kernel

private def box26376_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram15_left.bind (run row26376Orientation.signs 5 0x804398b384b391b3b431))).map Grid.toRows)
private def box26376_15_gram16_run0 : Option (Grid 12) := box26376_15_gram16_run0Rows.map Grid.ofRows
private theorem box26376_15_gram16_run0_eq : (box26376_15_gram15_left.bind (run row26376Orientation.signs 5 0x804398b384b391b3b431)) = box26376_15_gram16_run0 := by decide +kernel

private theorem box26376_15_gram16_run : box26376_15_gram15_left.bind (run row26376Orientation.signs 5 0x804398b384b391b3b431) = box26376_15_gram16_run0 :=
  box26376_15_gram16_run0_eq

private def box26376_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram16_run0 0 0 1 11 (74891465174644) false).map Grid.toRows)
private def box26376_15_gram16_left : Option (Grid 12) := box26376_15_gram16_leftRows.map Grid.ofRows
private theorem box26376_15_gram16_left_eq : splitChild? row26376Orientation.signs box26376_15_gram16_run0 0 0 1 11 (74891465174644) false = box26376_15_gram16_left := by decide +kernel

private def box26376_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram16_run0 0 0 1 11 (74891465174644) true).map Grid.toRows)
private def box26376_15_gram16_right : Option (Grid 12) := box26376_15_gram16_rightRows.map Grid.ofRows
private theorem box26376_15_gram16_right_eq : splitChild? row26376Orientation.signs box26376_15_gram16_run0 0 0 1 11 (74891465174644) true = box26376_15_gram16_right := by decide +kernel

private def box26376_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram16_left.bind (run row26376Orientation.signs 32 0xa972a9b1a2b1ba81b261924021409230213092a7a29742b632b663b490b4619496b38143a951b490b210321092a7a297a1b591b5b9a593b463b490b4a9b1ba81ba51b431b031))).map Grid.toRows)
private def box26376_15_gram17_run0 : Option (Grid 12) := box26376_15_gram17_run0Rows.map Grid.ofRows
private theorem box26376_15_gram17_run0_eq : (box26376_15_gram16_left.bind (run row26376Orientation.signs 32 0xa972a9b1a2b1ba81b261924021409230213092a7a29742b632b663b490b4619496b38143a951b490b210321092a7a297a1b591b5b9a593b463b490b4a9b1ba81ba51b431b031)) = box26376_15_gram17_run0 := by decide +kernel

private def box26376_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram17_run0.bind (run row26376Orientation.signs 3 0xa972a9b1a2b1))).map Grid.toRows)
private def box26376_15_gram17_run32 : Option (Grid 12) := box26376_15_gram17_run32Rows.map Grid.ofRows
private theorem box26376_15_gram17_run32_eq : (box26376_15_gram17_run0.bind (run row26376Orientation.signs 3 0xa972a9b1a2b1)) = box26376_15_gram17_run32 := by decide +kernel

private theorem box26376_15_gram17_run : box26376_15_gram16_left.bind (run row26376Orientation.signs 35 0xa972a9b1a2b1ba81b261924021409230213092a7a29742b632b663b490b4619496b38143a951b490b210321092a7a297a1b591b5b9a593b463b490b4a9b1ba81ba51b431b031) = box26376_15_gram17_run32 :=
  run_from_eq row26376Orientation.signs 32 3 0xa972a9b1a2b1ba81b261924021409230213092a7a29742b632b663b490b4619496b38143a951b490b210321092a7a297a1b591b5b9a593b463b490b4a9b1ba81ba51b431b031 box26376_15_gram17_run0_eq (box26376_15_gram17_run32_eq)

def box26376_15_gram17 : Tree 12 := .close 35 0xa972a9b1a2b1ba81b261924021409230213092a7a29742b632b663b490b4619496b38143a951b490b210321092a7a297a1b591b5b9a593b463b490b4a9b1ba81ba51b431b031
private theorem box26376_15_gram17_checked : box26376_15_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram17_run (by decide +kernel)

private def box26376_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram16_right.bind (run row26376Orientation.signs 27 0x92a7a297b9a5a9b185b1ba5185baa3b8a1b591a5ba81ba51a1b5814398b1ba819840b9a563b490b484b381b3a9b1b261ba51b431b031))).map Grid.toRows)
private def box26376_15_gram18_run0 : Option (Grid 12) := box26376_15_gram18_run0Rows.map Grid.ofRows
private theorem box26376_15_gram18_run0_eq : (box26376_15_gram16_right.bind (run row26376Orientation.signs 27 0x92a7a297b9a5a9b185b1ba5185baa3b8a1b591a5ba81ba51a1b5814398b1ba819840b9a563b490b484b381b3a9b1b261ba51b431b031)) = box26376_15_gram18_run0 := by decide +kernel

private theorem box26376_15_gram18_run : box26376_15_gram16_right.bind (run row26376Orientation.signs 27 0x92a7a297b9a5a9b185b1ba5185baa3b8a1b591a5ba81ba51a1b5814398b1ba819840b9a563b490b484b381b3a9b1b261ba51b431b031) = box26376_15_gram18_run0 :=
  box26376_15_gram18_run0_eq

private def box26376_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram18_run0 0 0 3 11 (-57814770123587) false).map Grid.toRows)
private def box26376_15_gram18_left : Option (Grid 12) := box26376_15_gram18_leftRows.map Grid.ofRows
private theorem box26376_15_gram18_left_eq : splitChild? row26376Orientation.signs box26376_15_gram18_run0 0 0 3 11 (-57814770123587) false = box26376_15_gram18_left := by decide +kernel

private def box26376_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram18_run0 0 0 3 11 (-57814770123587) true).map Grid.toRows)
private def box26376_15_gram18_right : Option (Grid 12) := box26376_15_gram18_rightRows.map Grid.ofRows
private theorem box26376_15_gram18_right_eq : splitChild? row26376Orientation.signs box26376_15_gram18_run0 0 0 3 11 (-57814770123587) true = box26376_15_gram18_right := by decide +kernel

private def box26376_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram18_left.bind (run row26376Orientation.signs 32 0x321032b921b992a7a297b9a592b1b261a261a65121b0a9b8a1b5b9a56194a9b398b3a6b396b3ba81b26121b0a6b8a3b893b898a5a39563b4619496b385b381b353b1b431b031))).map Grid.toRows)
private def box26376_15_gram19_run0 : Option (Grid 12) := box26376_15_gram19_run0Rows.map Grid.ofRows
private theorem box26376_15_gram19_run0_eq : (box26376_15_gram18_left.bind (run row26376Orientation.signs 32 0x321032b921b992a7a297b9a592b1b261a261a65121b0a9b8a1b5b9a56194a9b398b3a6b396b3ba81b26121b0a6b8a3b893b898a5a39563b4619496b385b381b353b1b431b031)) = box26376_15_gram19_run0 := by decide +kernel

private def box26376_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram19_run0.bind (run row26376Orientation.signs 3 0x321032b921b9))).map Grid.toRows)
private def box26376_15_gram19_run32 : Option (Grid 12) := box26376_15_gram19_run32Rows.map Grid.ofRows
private theorem box26376_15_gram19_run32_eq : (box26376_15_gram19_run0.bind (run row26376Orientation.signs 3 0x321032b921b9)) = box26376_15_gram19_run32 := by decide +kernel

private theorem box26376_15_gram19_run : box26376_15_gram18_left.bind (run row26376Orientation.signs 35 0x321032b921b992a7a297b9a592b1b261a261a65121b0a9b8a1b5b9a56194a9b398b3a6b396b3ba81b26121b0a6b8a3b893b898a5a39563b4619496b385b381b353b1b431b031) = box26376_15_gram19_run32 :=
  run_from_eq row26376Orientation.signs 32 3 0x321032b921b992a7a297b9a592b1b261a261a65121b0a9b8a1b5b9a56194a9b398b3a6b396b3ba81b26121b0a6b8a3b893b898a5a39563b4619496b385b381b353b1b431b031 box26376_15_gram19_run0_eq (box26376_15_gram19_run32_eq)

def box26376_15_gram19 : Tree 12 := .close 35 0x321032b921b992a7a297b9a592b1b261a261a65121b0a9b8a1b5b9a56194a9b398b3a6b396b3ba81b26121b0a6b8a3b893b898a5a39563b4619496b385b381b353b1b431b031
private theorem box26376_15_gram19_checked : box26376_15_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram19_run (by decide +kernel)

private def box26376_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram18_right.bind (run row26376Orientation.signs 32 0xb9a3ba93a972a2b192b1ba81b2612130321092a7a29732b6a1b5b9a563b4619496b391b3814392b1ba81b26121b0b4909140b210a9b898a593b463b490b4619498b396b385b384b381b353b1b431b031))).map Grid.toRows)
private def box26376_15_gram20_run0 : Option (Grid 12) := box26376_15_gram20_run0Rows.map Grid.ofRows
private theorem box26376_15_gram20_run0_eq : (box26376_15_gram18_right.bind (run row26376Orientation.signs 32 0xb9a3ba93a972a2b192b1ba81b2612130321092a7a29732b6a1b5b9a563b4619496b391b3814392b1ba81b26121b0b4909140b210a9b898a593b463b490b4619498b396b385b384b381b353b1b431b031)) = box26376_15_gram20_run0 := by decide +kernel

private def box26376_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram20_run0.bind (run row26376Orientation.signs 8 0xb9a3ba93a972a2b192b1ba81b2612130))).map Grid.toRows)
private def box26376_15_gram20_run32 : Option (Grid 12) := box26376_15_gram20_run32Rows.map Grid.ofRows
private theorem box26376_15_gram20_run32_eq : (box26376_15_gram20_run0.bind (run row26376Orientation.signs 8 0xb9a3ba93a972a2b192b1ba81b2612130)) = box26376_15_gram20_run32 := by decide +kernel

private theorem box26376_15_gram20_run : box26376_15_gram18_right.bind (run row26376Orientation.signs 40 0xb9a3ba93a972a2b192b1ba81b2612130321092a7a29732b6a1b5b9a563b4619496b391b3814392b1ba81b26121b0b4909140b210a9b898a593b463b490b4619498b396b385b384b381b353b1b431b031) = box26376_15_gram20_run32 :=
  run_from_eq row26376Orientation.signs 32 8 0xb9a3ba93a972a2b192b1ba81b2612130321092a7a29732b6a1b5b9a563b4619496b391b3814392b1ba81b26121b0b4909140b210a9b898a593b463b490b4619498b396b385b384b381b353b1b431b031 box26376_15_gram20_run0_eq (box26376_15_gram20_run32_eq)

def box26376_15_gram20 : Tree 12 := .close 40 0xb9a3ba93a972a2b192b1ba81b2612130321092a7a29732b6a1b5b9a563b4619496b391b3814392b1ba81b26121b0b4909140b210a9b898a593b463b490b4619498b396b385b384b381b353b1b431b031
private theorem box26376_15_gram20_checked : box26376_15_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram20_run (by decide +kernel)

def box26376_15_gram18 : Tree 12 := .split 27 0x92a7a297b9a5a9b185b1ba5185baa3b8a1b591a5ba81ba51a1b5814398b1ba819840b9a563b490b484b381b3a9b1b261ba51b431b031 3 11 (-57814770123587) box26376_15_gram19 box26376_15_gram20
private theorem box26376_15_gram18_checked : box26376_15_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram18_run box26376_15_gram18_left_eq box26376_15_gram18_right_eq box26376_15_gram19_checked box26376_15_gram20_checked

def box26376_15_gram16 : Tree 12 := .split 5 0x804398b384b391b3b431 1 11 (74891465174644) box26376_15_gram17 box26376_15_gram18
private theorem box26376_15_gram16_checked : box26376_15_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram16_run box26376_15_gram16_left_eq box26376_15_gram16_right_eq box26376_15_gram17_checked box26376_15_gram18_checked

private def box26376_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram15_right.bind (run row26376Orientation.signs 32 0xa195a182a972a281924142318240214092a7a29782b642b6a9b186b1a2b1b2a182a1b2614231ba21214092304230321092a7a29732b1b2612140923042303210a9b132b1b26121402130321082b632b663b490b4619496b386b391b3b493b9432130321042b632b693b463b4b493804321b0b21093b484b380b3b493b093b431b031))).map Grid.toRows)
private def box26376_15_gram21_run0 : Option (Grid 12) := box26376_15_gram21_run0Rows.map Grid.ofRows
private theorem box26376_15_gram21_run0_eq : (box26376_15_gram15_right.bind (run row26376Orientation.signs 32 0xa195a182a972a281924142318240214092a7a29782b642b6a9b186b1a2b1b2a182a1b2614231ba21214092304230321092a7a29732b1b2612140923042303210a9b132b1b26121402130321082b632b663b490b4619496b386b391b3b493b9432130321042b632b693b463b4b493804321b0b21093b484b380b3b493b093b431b031)) = box26376_15_gram21_run0 := by decide +kernel

private def box26376_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram21_run0.bind (run row26376Orientation.signs 32 0xa195a182a972a281924142318240214092a7a29782b642b6a9b186b1a2b1b2a182a1b2614231ba21214092304230321092a7a29732b1b2612140923042303210a9b1))).map Grid.toRows)
private def box26376_15_gram21_run32 : Option (Grid 12) := box26376_15_gram21_run32Rows.map Grid.ofRows
private theorem box26376_15_gram21_run32_eq : (box26376_15_gram21_run0.bind (run row26376Orientation.signs 32 0xa195a182a972a281924142318240214092a7a29782b642b6a9b186b1a2b1b2a182a1b2614231ba21214092304230321092a7a29732b1b2612140923042303210a9b1)) = box26376_15_gram21_run32 := by decide +kernel

private def box26376_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram21_run32.bind (run row26376Orientation.signs 1 0xa195))).map Grid.toRows)
private def box26376_15_gram21_run64 : Option (Grid 12) := box26376_15_gram21_run64Rows.map Grid.ofRows
private theorem box26376_15_gram21_run64_eq : (box26376_15_gram21_run32.bind (run row26376Orientation.signs 1 0xa195)) = box26376_15_gram21_run64 := by decide +kernel

private theorem box26376_15_gram21_run : box26376_15_gram15_right.bind (run row26376Orientation.signs 65 0xa195a182a972a281924142318240214092a7a29782b642b6a9b186b1a2b1b2a182a1b2614231ba21214092304230321092a7a29732b1b2612140923042303210a9b132b1b26121402130321082b632b663b490b4619496b386b391b3b493b9432130321042b632b693b463b4b493804321b0b21093b484b380b3b493b093b431b031) = box26376_15_gram21_run64 :=
  run_from_eq row26376Orientation.signs 32 33 0xa195a182a972a281924142318240214092a7a29782b642b6a9b186b1a2b1b2a182a1b2614231ba21214092304230321092a7a29732b1b2612140923042303210a9b132b1b26121402130321082b632b663b490b4619496b386b391b3b493b9432130321042b632b693b463b4b493804321b0b21093b484b380b3b493b093b431b031 box26376_15_gram21_run0_eq (run_from_eq row26376Orientation.signs 32 1 0xa195a182a972a281924142318240214092a7a29782b642b6a9b186b1a2b1b2a182a1b2614231ba21214092304230321092a7a29732b1b2612140923042303210a9b1 box26376_15_gram21_run32_eq (box26376_15_gram21_run64_eq))

def box26376_15_gram21 : Tree 12 := .close 65 0xa195a182a972a281924142318240214092a7a29782b642b6a9b186b1a2b1b2a182a1b2614231ba21214092304230321092a7a29732b1b2612140923042303210a9b132b1b26121402130321082b632b663b490b4619496b386b391b3b493b9432130321042b632b693b463b4b493804321b0b21093b484b380b3b493b093b431b031
private theorem box26376_15_gram21_checked : box26376_15_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram21_run (by decide +kernel)

def box26376_15_gram15 : Tree 12 := .split 2 0x9041ba51 3 11 (-48501970733592) box26376_15_gram16 box26376_15_gram21
private theorem box26376_15_gram15_checked : box26376_15_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram15_run box26376_15_gram15_left_eq box26376_15_gram15_right_eq box26376_15_gram16_checked box26376_15_gram21_checked

def box26376_15_gram13 : Tree 12 := .split 0 0x0 1 11 (61178937975393) box26376_15_gram14 box26376_15_gram15
private theorem box26376_15_gram13_checked : box26376_15_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram13_run box26376_15_gram13_left_eq box26376_15_gram13_right_eq box26376_15_gram14_checked box26376_15_gram15_checked

def box26376_15_gram5 : Tree 12 := .split 4 0xa395a9b191b5ba81 3 11 (-67127569513581) box26376_15_gram6 box26376_15_gram13
theorem box26376_15_gram5_checked : box26376_15_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram5_run box26376_15_gram5_left_eq box26376_15_gram5_right_eq box26376_15_gram6_checked box26376_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
