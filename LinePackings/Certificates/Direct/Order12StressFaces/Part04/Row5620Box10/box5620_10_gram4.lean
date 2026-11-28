module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

/-! # Gram checks for row 5620 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_10_gram4_run : box5620_10_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram3_left

private def box5620_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram3_left 0 0 1 9 (66115196030450) false).map Grid.toRows)
private def box5620_10_gram4_left : Option (Grid 12) := box5620_10_gram4_leftRows.map Grid.ofRows
private theorem box5620_10_gram4_left_eq : splitChild? row5620Orientation.signs box5620_10_gram3_left 0 0 1 9 (66115196030450) false = box5620_10_gram4_left := by decide +kernel

private def box5620_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram3_left 0 0 1 9 (66115196030450) true).map Grid.toRows)
private def box5620_10_gram4_right : Option (Grid 12) := box5620_10_gram4_rightRows.map Grid.ofRows
private theorem box5620_10_gram4_right_eq : splitChild? row5620Orientation.signs box5620_10_gram3_left 0 0 1 9 (66115196030450) true = box5620_10_gram4_right := by decide +kernel

private theorem box5620_10_gram5_run : box5620_10_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram4_left

private def box5620_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram4_left 0 0 3 9 (-168393114622709) false).map Grid.toRows)
private def box5620_10_gram5_left : Option (Grid 12) := box5620_10_gram5_leftRows.map Grid.ofRows
private theorem box5620_10_gram5_left_eq : splitChild? row5620Orientation.signs box5620_10_gram4_left 0 0 3 9 (-168393114622709) false = box5620_10_gram5_left := by decide +kernel

private def box5620_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram4_left 0 0 3 9 (-168393114622709) true).map Grid.toRows)
private def box5620_10_gram5_right : Option (Grid 12) := box5620_10_gram5_rightRows.map Grid.ofRows
private theorem box5620_10_gram5_right_eq : splitChild? row5620Orientation.signs box5620_10_gram4_left 0 0 3 9 (-168393114622709) true = box5620_10_gram5_right := by decide +kernel

private theorem box5620_10_gram6_run : box5620_10_gram5_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram5_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram5_left

private def box5620_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram5_left 0 0 7 9 (-184920933208459) false).map Grid.toRows)
private def box5620_10_gram6_left : Option (Grid 12) := box5620_10_gram6_leftRows.map Grid.ofRows
private theorem box5620_10_gram6_left_eq : splitChild? row5620Orientation.signs box5620_10_gram5_left 0 0 7 9 (-184920933208459) false = box5620_10_gram6_left := by decide +kernel

private def box5620_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram5_left 0 0 7 9 (-184920933208459) true).map Grid.toRows)
private def box5620_10_gram6_right : Option (Grid 12) := box5620_10_gram6_rightRows.map Grid.ofRows
private theorem box5620_10_gram6_right_eq : splitChild? row5620Orientation.signs box5620_10_gram5_left 0 0 7 9 (-184920933208459) true = box5620_10_gram6_right := by decide +kernel

private theorem box5620_10_gram7_run : box5620_10_gram6_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram6_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram6_left

private def box5620_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram6_left 0 0 3 9 (-188122396368742) false).map Grid.toRows)
private def box5620_10_gram7_left : Option (Grid 12) := box5620_10_gram7_leftRows.map Grid.ofRows
private theorem box5620_10_gram7_left_eq : splitChild? row5620Orientation.signs box5620_10_gram6_left 0 0 3 9 (-188122396368742) false = box5620_10_gram7_left := by decide +kernel

private def box5620_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram6_left 0 0 3 9 (-188122396368742) true).map Grid.toRows)
private def box5620_10_gram7_right : Option (Grid 12) := box5620_10_gram7_rightRows.map Grid.ofRows
private theorem box5620_10_gram7_right_eq : splitChild? row5620Orientation.signs box5620_10_gram6_left 0 0 3 9 (-188122396368742) true = box5620_10_gram7_right := by decide +kernel

private def box5620_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram7_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_10_gram8_run0 : Option (Grid 12) := box5620_10_gram8_run0Rows.map Grid.ofRows
private theorem box5620_10_gram8_run0_eq : (box5620_10_gram7_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_10_gram8_run0 := by decide +kernel

private theorem box5620_10_gram8_run : box5620_10_gram7_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_10_gram8_run0 :=
  box5620_10_gram8_run0_eq

def box5620_10_gram8 : Tree 12 := .close 1 0x9031
private theorem box5620_10_gram8_checked : box5620_10_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram8_run (by decide +kernel)

private def box5620_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram7_right.bind (run row5620Orientation.signs 8 0x5062609390434391403191634391a1936173a697a397769371939063))).map Grid.toRows)
private def box5620_10_gram9_run0 : Option (Grid 12) := box5620_10_gram9_run0Rows.map Grid.ofRows
private theorem box5620_10_gram9_run0_eq : (box5620_10_gram7_right.bind (run row5620Orientation.signs 8 0x5062609390434391403191634391a1936173a697a397769371939063)) = box5620_10_gram9_run0 := by decide +kernel

private def box5620_10_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram9_run0.bind (run row5620Orientation.signs 6 0x506260939043439140319163))).map Grid.toRows)
private def box5620_10_gram9_run8 : Option (Grid 12) := box5620_10_gram9_run8Rows.map Grid.ofRows
private theorem box5620_10_gram9_run8_eq : (box5620_10_gram9_run0.bind (run row5620Orientation.signs 6 0x506260939043439140319163)) = box5620_10_gram9_run8 := by decide +kernel

private theorem box5620_10_gram9_run : box5620_10_gram7_right.bind (run row5620Orientation.signs 14 0x5062609390434391403191634391a1936173a697a397769371939063) = box5620_10_gram9_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x5062609390434391403191634391a1936173a697a397769371939063 box5620_10_gram9_run0_eq (box5620_10_gram9_run8_eq)

private def box5620_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram9_run8 0 0 1 9 (39940630213136) false).map Grid.toRows)
private def box5620_10_gram9_left : Option (Grid 12) := box5620_10_gram9_leftRows.map Grid.ofRows
private theorem box5620_10_gram9_left_eq : splitChild? row5620Orientation.signs box5620_10_gram9_run8 0 0 1 9 (39940630213136) false = box5620_10_gram9_left := by decide +kernel

private def box5620_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram9_run8 0 0 1 9 (39940630213136) true).map Grid.toRows)
private def box5620_10_gram9_right : Option (Grid 12) := box5620_10_gram9_rightRows.map Grid.ofRows
private theorem box5620_10_gram9_right_eq : splitChild? row5620Orientation.signs box5620_10_gram9_run8 0 0 1 9 (39940630213136) true = box5620_10_gram9_right := by decide +kernel

private def box5620_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram9_left.bind (run row5620Orientation.signs 8 0x90a5a06390435062a69140319521a190512051a9a3966592a09243916091926190312190))).map Grid.toRows)
private def box5620_10_gram10_run0 : Option (Grid 12) := box5620_10_gram10_run0Rows.map Grid.ofRows
private theorem box5620_10_gram10_run0_eq : (box5620_10_gram9_left.bind (run row5620Orientation.signs 8 0x90a5a06390435062a69140319521a190512051a9a3966592a09243916091926190312190)) = box5620_10_gram10_run0 := by decide +kernel

private def box5620_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram10_run0.bind (run row5620Orientation.signs 8 0x90a5a06390435062a69140319521a190512051a9))).map Grid.toRows)
private def box5620_10_gram10_run8 : Option (Grid 12) := box5620_10_gram10_run8Rows.map Grid.ofRows
private theorem box5620_10_gram10_run8_eq : (box5620_10_gram10_run0.bind (run row5620Orientation.signs 8 0x90a5a06390435062a69140319521a190512051a9)) = box5620_10_gram10_run8 := by decide +kernel

private def box5620_10_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram10_run8.bind (run row5620Orientation.signs 2 0x90a5a063))).map Grid.toRows)
private def box5620_10_gram10_run16 : Option (Grid 12) := box5620_10_gram10_run16Rows.map Grid.ofRows
private theorem box5620_10_gram10_run16_eq : (box5620_10_gram10_run8.bind (run row5620Orientation.signs 2 0x90a5a063)) = box5620_10_gram10_run16 := by decide +kernel

private theorem box5620_10_gram10_run : box5620_10_gram9_left.bind (run row5620Orientation.signs 18 0x90a5a06390435062a69140319521a190512051a9a3966592a09243916091926190312190) = box5620_10_gram10_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x90a5a06390435062a69140319521a190512051a9a3966592a09243916091926190312190 box5620_10_gram10_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x90a5a06390435062a69140319521a190512051a9 box5620_10_gram10_run8_eq (box5620_10_gram10_run16_eq))

def box5620_10_gram10 : Tree 12 := .close 18 0x90a5a06390435062a69140319521a190512051a9a3966592a09243916091926190312190
private theorem box5620_10_gram10_checked : box5620_10_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram10_run (by decide +kernel)

private def box5620_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram9_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_10_gram11_run0 : Option (Grid 12) := box5620_10_gram11_run0Rows.map Grid.ofRows
private theorem box5620_10_gram11_run0_eq : (box5620_10_gram9_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_10_gram11_run0 := by decide +kernel

private theorem box5620_10_gram11_run : box5620_10_gram9_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_10_gram11_run0 :=
  box5620_10_gram11_run0_eq

def box5620_10_gram11 : Tree 12 := .close 1 0x9031
private theorem box5620_10_gram11_checked : box5620_10_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram11_run (by decide +kernel)

def box5620_10_gram9 : Tree 12 := .split 14 0x5062609390434391403191634391a1936173a697a397769371939063 1 9 (39940630213136) box5620_10_gram10 box5620_10_gram11
private theorem box5620_10_gram9_checked : box5620_10_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram9_run box5620_10_gram9_left_eq box5620_10_gram9_right_eq box5620_10_gram10_checked box5620_10_gram11_checked

def box5620_10_gram7 : Tree 12 := .split 0 0x0 3 9 (-188122396368742) box5620_10_gram8 box5620_10_gram9
private theorem box5620_10_gram7_checked : box5620_10_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram7_run box5620_10_gram7_left_eq box5620_10_gram7_right_eq box5620_10_gram8_checked box5620_10_gram9_checked

private theorem box5620_10_gram12_run : box5620_10_gram6_right.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram6_right :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram6_right

private def box5620_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram6_right 0 0 3 9 (-188122396368742) false).map Grid.toRows)
private def box5620_10_gram12_left : Option (Grid 12) := box5620_10_gram12_leftRows.map Grid.ofRows
private theorem box5620_10_gram12_left_eq : splitChild? row5620Orientation.signs box5620_10_gram6_right 0 0 3 9 (-188122396368742) false = box5620_10_gram12_left := by decide +kernel

private def box5620_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram6_right 0 0 3 9 (-188122396368742) true).map Grid.toRows)
private def box5620_10_gram12_right : Option (Grid 12) := box5620_10_gram12_rightRows.map Grid.ofRows
private theorem box5620_10_gram12_right_eq : splitChild? row5620Orientation.signs box5620_10_gram6_right 0 0 3 9 (-188122396368742) true = box5620_10_gram12_right := by decide +kernel

private def box5620_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram12_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_10_gram13_run0 : Option (Grid 12) := box5620_10_gram13_run0Rows.map Grid.ofRows
private theorem box5620_10_gram13_run0_eq : (box5620_10_gram12_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_10_gram13_run0 := by decide +kernel

private theorem box5620_10_gram13_run : box5620_10_gram12_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_10_gram13_run0 :=
  box5620_10_gram13_run0_eq

def box5620_10_gram13 : Tree 12 := .close 1 0x9031
private theorem box5620_10_gram13_checked : box5620_10_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram13_run (by decide +kernel)

private def box5620_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram12_right.bind (run row5620Orientation.signs 8 0xa176904340314391a1937163a697a39776939063))).map Grid.toRows)
private def box5620_10_gram14_run0 : Option (Grid 12) := box5620_10_gram14_run0Rows.map Grid.ofRows
private theorem box5620_10_gram14_run0_eq : (box5620_10_gram12_right.bind (run row5620Orientation.signs 8 0xa176904340314391a1937163a697a39776939063)) = box5620_10_gram14_run0 := by decide +kernel

private def box5620_10_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram14_run0.bind (run row5620Orientation.signs 2 0xa1769043))).map Grid.toRows)
private def box5620_10_gram14_run8 : Option (Grid 12) := box5620_10_gram14_run8Rows.map Grid.ofRows
private theorem box5620_10_gram14_run8_eq : (box5620_10_gram14_run0.bind (run row5620Orientation.signs 2 0xa1769043)) = box5620_10_gram14_run8 := by decide +kernel

private theorem box5620_10_gram14_run : box5620_10_gram12_right.bind (run row5620Orientation.signs 10 0xa176904340314391a1937163a697a39776939063) = box5620_10_gram14_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0xa176904340314391a1937163a697a39776939063 box5620_10_gram14_run0_eq (box5620_10_gram14_run8_eq)

private def box5620_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram14_run8 0 0 1 9 (39929943237064) false).map Grid.toRows)
private def box5620_10_gram14_left : Option (Grid 12) := box5620_10_gram14_leftRows.map Grid.ofRows
private theorem box5620_10_gram14_left_eq : splitChild? row5620Orientation.signs box5620_10_gram14_run8 0 0 1 9 (39929943237064) false = box5620_10_gram14_left := by decide +kernel

private def box5620_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram14_run8 0 0 1 9 (39929943237064) true).map Grid.toRows)
private def box5620_10_gram14_right : Option (Grid 12) := box5620_10_gram14_rightRows.map Grid.ofRows
private theorem box5620_10_gram14_right_eq : splitChild? row5620Orientation.signs box5620_10_gram14_run8 0 0 1 9 (39929943237064) true = box5620_10_gram14_right := by decide +kernel

private def box5620_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram14_left.bind (run row5620Orientation.signs 8 0x90a550a2a092a29192619521a1902190512051a9a097a295619395a2a0925092a291926190312190))).map Grid.toRows)
private def box5620_10_gram15_run0 : Option (Grid 12) := box5620_10_gram15_run0Rows.map Grid.ofRows
private theorem box5620_10_gram15_run0_eq : (box5620_10_gram14_left.bind (run row5620Orientation.signs 8 0x90a550a2a092a29192619521a1902190512051a9a097a295619395a2a0925092a291926190312190)) = box5620_10_gram15_run0 := by decide +kernel

private def box5620_10_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram15_run0.bind (run row5620Orientation.signs 8 0x90a550a2a092a29192619521a1902190512051a9a097a295))).map Grid.toRows)
private def box5620_10_gram15_run8 : Option (Grid 12) := box5620_10_gram15_run8Rows.map Grid.ofRows
private theorem box5620_10_gram15_run8_eq : (box5620_10_gram15_run0.bind (run row5620Orientation.signs 8 0x90a550a2a092a29192619521a1902190512051a9a097a295)) = box5620_10_gram15_run8 := by decide +kernel

private def box5620_10_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram15_run8.bind (run row5620Orientation.signs 4 0x90a550a2a092a291))).map Grid.toRows)
private def box5620_10_gram15_run16 : Option (Grid 12) := box5620_10_gram15_run16Rows.map Grid.ofRows
private theorem box5620_10_gram15_run16_eq : (box5620_10_gram15_run8.bind (run row5620Orientation.signs 4 0x90a550a2a092a291)) = box5620_10_gram15_run16 := by decide +kernel

private theorem box5620_10_gram15_run : box5620_10_gram14_left.bind (run row5620Orientation.signs 20 0x90a550a2a092a29192619521a1902190512051a9a097a295619395a2a0925092a291926190312190) = box5620_10_gram15_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x90a550a2a092a29192619521a1902190512051a9a097a295619395a2a0925092a291926190312190 box5620_10_gram15_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x90a550a2a092a29192619521a1902190512051a9a097a295 box5620_10_gram15_run8_eq (box5620_10_gram15_run16_eq))

def box5620_10_gram15 : Tree 12 := .close 20 0x90a550a2a092a29192619521a1902190512051a9a097a295619395a2a0925092a291926190312190
private theorem box5620_10_gram15_checked : box5620_10_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram15_run (by decide +kernel)

private def box5620_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram14_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_10_gram16_run0 : Option (Grid 12) := box5620_10_gram16_run0Rows.map Grid.ofRows
private theorem box5620_10_gram16_run0_eq : (box5620_10_gram14_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_10_gram16_run0 := by decide +kernel

private theorem box5620_10_gram16_run : box5620_10_gram14_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_10_gram16_run0 :=
  box5620_10_gram16_run0_eq

def box5620_10_gram16 : Tree 12 := .close 1 0x9031
private theorem box5620_10_gram16_checked : box5620_10_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram16_run (by decide +kernel)

def box5620_10_gram14 : Tree 12 := .split 10 0xa176904340314391a1937163a697a39776939063 1 9 (39929943237064) box5620_10_gram15 box5620_10_gram16
private theorem box5620_10_gram14_checked : box5620_10_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram14_run box5620_10_gram14_left_eq box5620_10_gram14_right_eq box5620_10_gram15_checked box5620_10_gram16_checked

def box5620_10_gram12 : Tree 12 := .split 0 0x0 3 9 (-188122396368742) box5620_10_gram13 box5620_10_gram14
private theorem box5620_10_gram12_checked : box5620_10_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram12_run box5620_10_gram12_left_eq box5620_10_gram12_right_eq box5620_10_gram13_checked box5620_10_gram14_checked

def box5620_10_gram6 : Tree 12 := .split 0 0x0 7 9 (-184920933208459) box5620_10_gram7 box5620_10_gram12
private theorem box5620_10_gram6_checked : box5620_10_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram6_run box5620_10_gram6_left_eq box5620_10_gram6_right_eq box5620_10_gram7_checked box5620_10_gram12_checked

private def box5620_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram5_right.bind (run row5620Orientation.signs 2 0x72637693))).map Grid.toRows)
private def box5620_10_gram17_run0 : Option (Grid 12) := box5620_10_gram17_run0Rows.map Grid.ofRows
private theorem box5620_10_gram17_run0_eq : (box5620_10_gram5_right.bind (run row5620Orientation.signs 2 0x72637693)) = box5620_10_gram17_run0 := by decide +kernel

private theorem box5620_10_gram17_run : box5620_10_gram5_right.bind (run row5620Orientation.signs 2 0x72637693) = box5620_10_gram17_run0 :=
  box5620_10_gram17_run0_eq

private def box5620_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram17_run0 0 0 7 9 (-184920933208459) false).map Grid.toRows)
private def box5620_10_gram17_left : Option (Grid 12) := box5620_10_gram17_leftRows.map Grid.ofRows
private theorem box5620_10_gram17_left_eq : splitChild? row5620Orientation.signs box5620_10_gram17_run0 0 0 7 9 (-184920933208459) false = box5620_10_gram17_left := by decide +kernel

private def box5620_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram17_run0 0 0 7 9 (-184920933208459) true).map Grid.toRows)
private def box5620_10_gram17_right : Option (Grid 12) := box5620_10_gram17_rightRows.map Grid.ofRows
private theorem box5620_10_gram17_right_eq : splitChild? row5620Orientation.signs box5620_10_gram17_run0 0 0 7 9 (-184920933208459) true = box5620_10_gram17_right := by decide +kernel

private def box5620_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram17_left.bind (run row5620Orientation.signs 2 0xa193a397))).map Grid.toRows)
private def box5620_10_gram18_run0 : Option (Grid 12) := box5620_10_gram18_run0Rows.map Grid.ofRows
private theorem box5620_10_gram18_run0_eq : (box5620_10_gram17_left.bind (run row5620Orientation.signs 2 0xa193a397)) = box5620_10_gram18_run0 := by decide +kernel

private theorem box5620_10_gram18_run : box5620_10_gram17_left.bind (run row5620Orientation.signs 2 0xa193a397) = box5620_10_gram18_run0 :=
  box5620_10_gram18_run0_eq

private def box5620_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram18_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5620_10_gram18_left : Option (Grid 12) := box5620_10_gram18_leftRows.map Grid.ofRows
private theorem box5620_10_gram18_left_eq : splitChild? row5620Orientation.signs box5620_10_gram18_run0 0 0 1 9 (45260457447350) false = box5620_10_gram18_left := by decide +kernel

private def box5620_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram18_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5620_10_gram18_right : Option (Grid 12) := box5620_10_gram18_rightRows.map Grid.ofRows
private theorem box5620_10_gram18_right_eq : splitChild? row5620Orientation.signs box5620_10_gram18_run0 0 0 1 9 (45260457447350) true = box5620_10_gram18_right := by decide +kernel

private def box5620_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram18_left.bind (run row5620Orientation.signs 2 0xa1949261))).map Grid.toRows)
private def box5620_10_gram19_run0 : Option (Grid 12) := box5620_10_gram19_run0Rows.map Grid.ofRows
private theorem box5620_10_gram19_run0_eq : (box5620_10_gram18_left.bind (run row5620Orientation.signs 2 0xa1949261)) = box5620_10_gram19_run0 := by decide +kernel

private theorem box5620_10_gram19_run : box5620_10_gram18_left.bind (run row5620Orientation.signs 2 0xa1949261) = box5620_10_gram19_run0 :=
  box5620_10_gram19_run0_eq

private def box5620_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram19_run0 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram19_left : Option (Grid 12) := box5620_10_gram19_leftRows.map Grid.ofRows
private theorem box5620_10_gram19_left_eq : splitChild? row5620Orientation.signs box5620_10_gram19_run0 0 0 3 9 (-148663832876677) false = box5620_10_gram19_left := by decide +kernel

private def box5620_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram19_run0 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram19_right : Option (Grid 12) := box5620_10_gram19_rightRows.map Grid.ofRows
private theorem box5620_10_gram19_right_eq : splitChild? row5620Orientation.signs box5620_10_gram19_run0 0 0 3 9 (-148663832876677) true = box5620_10_gram19_right := by decide +kernel

private def box5620_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram19_left.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9a295a293906395a25062a13260329261326121903210926121907693a2939063))).map Grid.toRows)
private def box5620_10_gram20_run0 : Option (Grid 12) := box5620_10_gram20_run0Rows.map Grid.ofRows
private theorem box5620_10_gram20_run0_eq : (box5620_10_gram19_left.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9a295a293906395a25062a13260329261326121903210926121907693a2939063)) = box5620_10_gram20_run0 := by decide +kernel

private def box5620_10_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram20_run0.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9a295a293906395a25062a13260329261))).map Grid.toRows)
private def box5620_10_gram20_run8 : Option (Grid 12) := box5620_10_gram20_run8Rows.map Grid.ofRows
private theorem box5620_10_gram20_run8_eq : (box5620_10_gram20_run0.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9a295a293906395a25062a13260329261)) = box5620_10_gram20_run8 := by decide +kernel

private def box5620_10_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram20_run8.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9))).map Grid.toRows)
private def box5620_10_gram20_run16 : Option (Grid 12) := box5620_10_gram20_run16Rows.map Grid.ofRows
private theorem box5620_10_gram20_run16_eq : (box5620_10_gram20_run8.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9)) = box5620_10_gram20_run16 := by decide +kernel

private def box5620_10_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram20_run16.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132))).map Grid.toRows)
private def box5620_10_gram20_run24 : Option (Grid 12) := box5620_10_gram20_run24Rows.map Grid.ofRows
private theorem box5620_10_gram20_run24_eq : (box5620_10_gram20_run16.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132)) = box5620_10_gram20_run24 := by decide +kernel

private def box5620_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram20_run24.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9))).map Grid.toRows)
private def box5620_10_gram20_run32 : Option (Grid 12) := box5620_10_gram20_run32Rows.map Grid.ofRows
private theorem box5620_10_gram20_run32_eq : (box5620_10_gram20_run24.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9)) = box5620_10_gram20_run32 := by decide +kernel

private def box5620_10_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram20_run32.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a26592))).map Grid.toRows)
private def box5620_10_gram20_run40 : Option (Grid 12) := box5620_10_gram20_run40Rows.map Grid.ofRows
private theorem box5620_10_gram20_run40_eq : (box5620_10_gram20_run32.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a26592)) = box5620_10_gram20_run40 := by decide +kernel

private def box5620_10_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram20_run40.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a13292613261952165212190))).map Grid.toRows)
private def box5620_10_gram20_run48 : Option (Grid 12) := box5620_10_gram20_run48Rows.map Grid.ofRows
private theorem box5620_10_gram20_run48_eq : (box5620_10_gram20_run40.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9a2535362a13292613261952165212190)) = box5620_10_gram20_run48 := by decide +kernel

private def box5620_10_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram20_run48.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9))).map Grid.toRows)
private def box5620_10_gram20_run56 : Option (Grid 12) := box5620_10_gram20_run56Rows.map Grid.ofRows
private theorem box5620_10_gram20_run56_eq : (box5620_10_gram20_run48.bind (run row5620Orientation.signs 8 0x7162615271322130321072a932a951a9)) = box5620_10_gram20_run56 := by decide +kernel

private theorem box5620_10_gram20_run : box5620_10_gram19_left.bind (run row5620Orientation.signs 64 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9a295a293906395a25062a13260329261326121903210926121907693a2939063) = box5620_10_gram20_run56 :=
  run_from_eq row5620Orientation.signs 8 56 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9a295a293906395a25062a13260329261326121903210926121907693a2939063 box5620_10_gram20_run0_eq (run_from_eq row5620Orientation.signs 8 48 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9a295a293906395a25062a13260329261 box5620_10_gram20_run8_eq (run_from_eq row5620Orientation.signs 8 40 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9 box5620_10_gram20_run16_eq (run_from_eq row5620Orientation.signs 8 32 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132 box5620_10_gram20_run24_eq (run_from_eq row5620Orientation.signs 8 24 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9 box5620_10_gram20_run32_eq (run_from_eq row5620Orientation.signs 8 16 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a26592 box5620_10_gram20_run40_eq (run_from_eq row5620Orientation.signs 8 8 0x7162615271322130321072a932a951a9a2535362a13292613261952165212190 box5620_10_gram20_run48_eq (box5620_10_gram20_run56_eq)))))))

def box5620_10_gram20 : Tree 12 := .close 64 0x7162615271322130321072a932a951a9a2535362a132926132619521652121905120321053a951a9a295906395a265925062a1326032952121905120321051a9a295a2937293906395a265925062a132603292613261952121905120321051a9a295a293906395a25062a13260329261326121903210926121907693a2939063
private theorem box5620_10_gram20_checked : box5620_10_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram20_run (by decide +kernel)

private def box5620_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram19_right.bind (run row5620Orientation.signs 8 0x329692a5a2939261952121305120321051a95062a1326032329192612130a3973296))).map Grid.toRows)
private def box5620_10_gram21_run0 : Option (Grid 12) := box5620_10_gram21_run0Rows.map Grid.ofRows
private theorem box5620_10_gram21_run0_eq : (box5620_10_gram19_right.bind (run row5620Orientation.signs 8 0x329692a5a2939261952121305120321051a95062a1326032329192612130a3973296)) = box5620_10_gram21_run0 := by decide +kernel

private def box5620_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram21_run0.bind (run row5620Orientation.signs 8 0x329692a5a2939261952121305120321051a9))).map Grid.toRows)
private def box5620_10_gram21_run8 : Option (Grid 12) := box5620_10_gram21_run8Rows.map Grid.ofRows
private theorem box5620_10_gram21_run8_eq : (box5620_10_gram21_run0.bind (run row5620Orientation.signs 8 0x329692a5a2939261952121305120321051a9)) = box5620_10_gram21_run8 := by decide +kernel

private def box5620_10_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram21_run8.bind (run row5620Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5620_10_gram21_run16 : Option (Grid 12) := box5620_10_gram21_run16Rows.map Grid.ofRows
private theorem box5620_10_gram21_run16_eq : (box5620_10_gram21_run8.bind (run row5620Orientation.signs 1 0x3296)) = box5620_10_gram21_run16 := by decide +kernel

private theorem box5620_10_gram21_run : box5620_10_gram19_right.bind (run row5620Orientation.signs 17 0x329692a5a2939261952121305120321051a95062a1326032329192612130a3973296) = box5620_10_gram21_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x329692a5a2939261952121305120321051a95062a1326032329192612130a3973296 box5620_10_gram21_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x329692a5a2939261952121305120321051a9 box5620_10_gram21_run8_eq (box5620_10_gram21_run16_eq))

def box5620_10_gram21 : Tree 12 := .close 17 0x329692a5a2939261952121305120321051a95062a1326032329192612130a3973296
private theorem box5620_10_gram21_checked : box5620_10_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram21_run (by decide +kernel)

def box5620_10_gram19 : Tree 12 := .split 2 0xa1949261 3 9 (-148663832876677) box5620_10_gram20 box5620_10_gram21
private theorem box5620_10_gram19_checked : box5620_10_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram19_run box5620_10_gram19_left_eq box5620_10_gram19_right_eq box5620_10_gram20_checked box5620_10_gram21_checked

private theorem box5620_10_gram22_run : box5620_10_gram18_right.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram18_right :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram18_right

private def box5620_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram18_right 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram22_left : Option (Grid 12) := box5620_10_gram22_leftRows.map Grid.ofRows
private theorem box5620_10_gram22_left_eq : splitChild? row5620Orientation.signs box5620_10_gram18_right 0 0 3 9 (-148663832876677) false = box5620_10_gram22_left := by decide +kernel

private def box5620_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram18_right 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram22_right : Option (Grid 12) := box5620_10_gram22_rightRows.map Grid.ofRows
private theorem box5620_10_gram22_right_eq : splitChild? row5620Orientation.signs box5620_10_gram18_right 0 0 3 9 (-148663832876677) true = box5620_10_gram22_right := by decide +kernel

private def box5620_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram22_left.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a2938062829198418130321080438062829140918031219083968194a4939063984343919031))).map Grid.toRows)
private def box5620_10_gram23_run0 : Option (Grid 12) := box5620_10_gram23_run0Rows.map Grid.ofRows
private theorem box5620_10_gram23_run0_eq : (box5620_10_gram22_left.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a2938062829198418130321080438062829140918031219083968194a4939063984343919031)) = box5620_10_gram23_run0 := by decide +kernel

private def box5620_10_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram23_run0.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a2938062829198418130321080438062829140918031))).map Grid.toRows)
private def box5620_10_gram23_run8 : Option (Grid 12) := box5620_10_gram23_run8Rows.map Grid.ofRows
private theorem box5620_10_gram23_run8_eq : (box5620_10_gram23_run0.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a2938062829198418130321080438062829140918031)) = box5620_10_gram23_run8 := by decide +kernel

private def box5620_10_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram23_run8.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a29380628291))).map Grid.toRows)
private def box5620_10_gram23_run16 : Option (Grid 12) := box5620_10_gram23_run16Rows.map Grid.ofRows
private theorem box5620_10_gram23_run16_eq : (box5620_10_gram23_run8.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a29380628291)) = box5620_10_gram23_run16 := by decide +kernel

private def box5620_10_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram23_run16.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130))).map Grid.toRows)
private def box5620_10_gram23_run24 : Option (Grid 12) := box5620_10_gram23_run24Rows.map Grid.ofRows
private theorem box5620_10_gram23_run24_eq : (box5620_10_gram23_run16.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130)) = box5620_10_gram23_run24 := by decide +kernel

private def box5620_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram23_run24.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2))).map Grid.toRows)
private def box5620_10_gram23_run32 : Option (Grid 12) := box5620_10_gram23_run32Rows.map Grid.ofRows
private theorem box5620_10_gram23_run32_eq : (box5620_10_gram23_run24.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194a4834283a84395a2)) = box5620_10_gram23_run32 := by decide +kernel

private def box5620_10_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram23_run32.bind (run row5620Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box5620_10_gram23_run40 : Option (Grid 12) := box5620_10_gram23_run40Rows.map Grid.ofRows
private theorem box5620_10_gram23_run40_eq : (box5620_10_gram23_run32.bind (run row5620Orientation.signs 2 0x321032a9)) = box5620_10_gram23_run40 := by decide +kernel

private theorem box5620_10_gram23_run : box5620_10_gram22_left.bind (run row5620Orientation.signs 42 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a2938062829198418130321080438062829140918031219083968194a4939063984343919031) = box5620_10_gram23_run40 :=
  run_from_eq row5620Orientation.signs 8 34 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a2938062829198418130321080438062829140918031219083968194a4939063984343919031 box5620_10_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 26 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a2938062829198418130321080438062829140918031 box5620_10_gram23_run8_eq (run_from_eq row5620Orientation.signs 8 18 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a29380628291 box5620_10_gram23_run16_eq (run_from_eq row5620Orientation.signs 8 10 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130 box5620_10_gram23_run24_eq (run_from_eq row5620Orientation.signs 8 2 0x321032a99286a295a2942194a4834283a84395a2 box5620_10_gram23_run32_eq (box5620_10_gram23_run40_eq)))))

def box5620_10_gram23 : Tree 12 := .close 42 0x321032a99286a295a2942194a4834283a84395a2a492a832829142919841429021908130839632969286a8948194a2938062829198418130321080438062829140918031219083968194a4939063984343919031
private theorem box5620_10_gram23_checked : box5620_10_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram23_run (by decide +kernel)

private def box5620_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram22_right.bind (run row5620Orientation.signs 8 0x9832829121303210b3878396a29595a29832829121303210a29581948793a29395a250629832213032108396a29382932130321060322130a3973296))).map Grid.toRows)
private def box5620_10_gram24_run0 : Option (Grid 12) := box5620_10_gram24_run0Rows.map Grid.ofRows
private theorem box5620_10_gram24_run0_eq : (box5620_10_gram22_right.bind (run row5620Orientation.signs 8 0x9832829121303210b3878396a29595a29832829121303210a29581948793a29395a250629832213032108396a29382932130321060322130a3973296)) = box5620_10_gram24_run0 := by decide +kernel

private def box5620_10_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram24_run0.bind (run row5620Orientation.signs 8 0x9832829121303210b3878396a29595a29832829121303210a29581948793a29395a250629832213032108396))).map Grid.toRows)
private def box5620_10_gram24_run8 : Option (Grid 12) := box5620_10_gram24_run8Rows.map Grid.ofRows
private theorem box5620_10_gram24_run8_eq : (box5620_10_gram24_run0.bind (run row5620Orientation.signs 8 0x9832829121303210b3878396a29595a29832829121303210a29581948793a29395a250629832213032108396)) = box5620_10_gram24_run8 := by decide +kernel

private def box5620_10_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram24_run8.bind (run row5620Orientation.signs 8 0x9832829121303210b3878396a29595a29832829121303210a2958194))).map Grid.toRows)
private def box5620_10_gram24_run16 : Option (Grid 12) := box5620_10_gram24_run16Rows.map Grid.ofRows
private theorem box5620_10_gram24_run16_eq : (box5620_10_gram24_run8.bind (run row5620Orientation.signs 8 0x9832829121303210b3878396a29595a29832829121303210a2958194)) = box5620_10_gram24_run16 := by decide +kernel

private def box5620_10_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram24_run16.bind (run row5620Orientation.signs 6 0x9832829121303210b3878396))).map Grid.toRows)
private def box5620_10_gram24_run24 : Option (Grid 12) := box5620_10_gram24_run24Rows.map Grid.ofRows
private theorem box5620_10_gram24_run24_eq : (box5620_10_gram24_run16.bind (run row5620Orientation.signs 6 0x9832829121303210b3878396)) = box5620_10_gram24_run24 := by decide +kernel

private theorem box5620_10_gram24_run : box5620_10_gram22_right.bind (run row5620Orientation.signs 30 0x9832829121303210b3878396a29595a29832829121303210a29581948793a29395a250629832213032108396a29382932130321060322130a3973296) = box5620_10_gram24_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x9832829121303210b3878396a29595a29832829121303210a29581948793a29395a250629832213032108396a29382932130321060322130a3973296 box5620_10_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x9832829121303210b3878396a29595a29832829121303210a29581948793a29395a250629832213032108396 box5620_10_gram24_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x9832829121303210b3878396a29595a29832829121303210a2958194 box5620_10_gram24_run16_eq (box5620_10_gram24_run24_eq)))

private def box5620_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram24_run24 0 0 7 9 (-196386305661617) false).map Grid.toRows)
private def box5620_10_gram24_left : Option (Grid 12) := box5620_10_gram24_leftRows.map Grid.ofRows
private theorem box5620_10_gram24_left_eq : splitChild? row5620Orientation.signs box5620_10_gram24_run24 0 0 7 9 (-196386305661617) false = box5620_10_gram24_left := by decide +kernel

private def box5620_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram24_run24 0 0 7 9 (-196386305661617) true).map Grid.toRows)
private def box5620_10_gram24_right : Option (Grid 12) := box5620_10_gram24_rightRows.map Grid.ofRows
private theorem box5620_10_gram24_right_eq : splitChild? row5620Orientation.signs box5620_10_gram24_run24 0 0 7 9 (-196386305661617) true = box5620_10_gram24_right := by decide +kernel

private def box5620_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram24_left.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8739873a832a13282912130a397839632969286a8939873))).map Grid.toRows)
private def box5620_10_gram25_run0 : Option (Grid 12) := box5620_10_gram25_run0Rows.map Grid.ofRows
private theorem box5620_10_gram25_run0_eq : (box5620_10_gram24_left.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8739873a832a13282912130a397839632969286a8939873)) = box5620_10_gram25_run0 := by decide +kernel

private def box5620_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram25_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8739873a832a132))).map Grid.toRows)
private def box5620_10_gram25_run8 : Option (Grid 12) := box5620_10_gram25_run8Rows.map Grid.ofRows
private theorem box5620_10_gram25_run8_eq : (box5620_10_gram25_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8739873a832a132)) = box5620_10_gram25_run8 := by decide +kernel

private def box5620_10_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram25_run8.bind (run row5620Orientation.signs 6 0x92a5a2939521213051203210))).map Grid.toRows)
private def box5620_10_gram25_run16 : Option (Grid 12) := box5620_10_gram25_run16Rows.map Grid.ofRows
private theorem box5620_10_gram25_run16_eq : (box5620_10_gram25_run8.bind (run row5620Orientation.signs 6 0x92a5a2939521213051203210)) = box5620_10_gram25_run16 := by decide +kernel

private theorem box5620_10_gram25_run : box5620_10_gram24_left.bind (run row5620Orientation.signs 22 0x92a5a293952121305120321051a93296928698a3a8739873a832a13282912130a397839632969286a8939873) = box5620_10_gram25_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x92a5a293952121305120321051a93296928698a3a8739873a832a13282912130a397839632969286a8939873 box5620_10_gram25_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x92a5a293952121305120321051a93296928698a3a8739873a832a132 box5620_10_gram25_run8_eq (box5620_10_gram25_run16_eq))

def box5620_10_gram25 : Tree 12 := .close 22 0x92a5a293952121305120321051a93296928698a3a8739873a832a13282912130a397839632969286a8939873
private theorem box5620_10_gram25_checked : box5620_10_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram25_run (by decide +kernel)

private def box5620_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram24_right.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a382a3b29395a28162a832b9a7b2a582a3a893a293ba73a873b6a7a697a3977693))).map Grid.toRows)
private def box5620_10_gram26_run0 : Option (Grid 12) := box5620_10_gram26_run0Rows.map Grid.ofRows
private theorem box5620_10_gram26_run0_eq : (box5620_10_gram24_right.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a382a3b29395a28162a832b9a7b2a582a3a893a293ba73a873b6a7a697a3977693)) = box5620_10_gram26_run0 := by decide +kernel

private def box5620_10_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram26_run0.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a382a3b29395a28162a832b9a7b2a582a3))).map Grid.toRows)
private def box5620_10_gram26_run8 : Option (Grid 12) := box5620_10_gram26_run8Rows.map Grid.ofRows
private theorem box5620_10_gram26_run8_eq : (box5620_10_gram26_run0.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a382a3b29395a28162a832b9a7b2a582a3)) = box5620_10_gram26_run8 := by decide +kernel

private def box5620_10_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram26_run8.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a3))).map Grid.toRows)
private def box5620_10_gram26_run16 : Option (Grid 12) := box5620_10_gram26_run16Rows.map Grid.ofRows
private theorem box5620_10_gram26_run16_eq : (box5620_10_gram26_run8.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a3)) = box5620_10_gram26_run16 := by decide +kernel

private def box5620_10_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram26_run16.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a832))).map Grid.toRows)
private def box5620_10_gram26_run24 : Option (Grid 12) := box5620_10_gram26_run24Rows.map Grid.ofRows
private theorem box5620_10_gram26_run24_eq : (box5620_10_gram26_run16.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a832)) = box5620_10_gram26_run24 := by decide +kernel

private def box5620_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram26_run24.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a3))).map Grid.toRows)
private def box5620_10_gram26_run32 : Option (Grid 12) := box5620_10_gram26_run32Rows.map Grid.ofRows
private theorem box5620_10_gram26_run32_eq : (box5620_10_gram26_run24.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a3)) = box5620_10_gram26_run32 := by decide +kernel

private def box5620_10_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram26_run32.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7))).map Grid.toRows)
private def box5620_10_gram26_run40 : Option (Grid 12) := box5620_10_gram26_run40Rows.map Grid.ofRows
private theorem box5620_10_gram26_run40_eq : (box5620_10_gram26_run32.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7)) = box5620_10_gram26_run40 := by decide +kernel

private def box5620_10_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram26_run40.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062))).map Grid.toRows)
private def box5620_10_gram26_run48 : Option (Grid 12) := box5620_10_gram26_run48Rows.map Grid.ofRows
private theorem box5620_10_gram26_run48_eq : (box5620_10_gram26_run40.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062)) = box5620_10_gram26_run48 := by decide +kernel

private def box5620_10_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram26_run48.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b387))).map Grid.toRows)
private def box5620_10_gram26_run56 : Option (Grid 12) := box5620_10_gram26_run56Rows.map Grid.ofRows
private theorem box5620_10_gram26_run56_eq : (box5620_10_gram26_run48.bind (run row5620Orientation.signs 8 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b387)) = box5620_10_gram26_run56 := by decide +kernel

private def box5620_10_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram26_run56.bind (run row5620Orientation.signs 7 0x72a9a2b592a5b293a2937293ba73))).map Grid.toRows)
private def box5620_10_gram26_run64 : Option (Grid 12) := box5620_10_gram26_run64Rows.map Grid.ofRows
private theorem box5620_10_gram26_run64_eq : (box5620_10_gram26_run56.bind (run row5620Orientation.signs 7 0x72a9a2b592a5b293a2937293ba73)) = box5620_10_gram26_run64 := by decide +kernel

private theorem box5620_10_gram26_run : box5620_10_gram24_right.bind (run row5620Orientation.signs 71 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a382a3b29395a28162a832b9a7b2a582a3a893a293ba73a873b6a7a697a3977693) = box5620_10_gram26_run64 :=
  run_from_eq row5620Orientation.signs 8 63 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a382a3b29395a28162a832b9a7b2a582a3a893a293ba73a873b6a7a697a3977693 box5620_10_gram26_run0_eq (run_from_eq row5620Orientation.signs 8 55 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a382a3b29395a28162a832b9a7b2a582a3 box5620_10_gram26_run8_eq (run_from_eq row5620Orientation.signs 8 47 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a3 box5620_10_gram26_run16_eq (run_from_eq row5620Orientation.signs 8 39 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a832 box5620_10_gram26_run24_eq (run_from_eq row5620Orientation.signs 8 31 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a3 box5620_10_gram26_run32_eq (run_from_eq row5620Orientation.signs 8 23 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7 box5620_10_gram26_run40_eq (run_from_eq row5620Orientation.signs 8 15 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062 box5620_10_gram26_run48_eq (run_from_eq row5620Orientation.signs 8 7 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b387 box5620_10_gram26_run56_eq (box5620_10_gram26_run64_eq))))))))

def box5620_10_gram26 : Tree 12 := .close 71 0x72a9a2b592a5b293a2937293ba73b392952121305120321051a9b9a7b38732969286b2a587a3a293ba73b3925062ba52a832a1326032984181302130b9a7b387839632969286a2b5b2a5819498a387a3b293ba73a87365b28062ba52a83298418031b3878396a295819498a387a382a3b29395a28162a832b9a7b2a582a3a893a293ba73a873b6a7a697a3977693
private theorem box5620_10_gram26_checked : box5620_10_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram26_run (by decide +kernel)

def box5620_10_gram24 : Tree 12 := .split 30 0x9832829121303210b3878396a29595a29832829121303210a29581948793a29395a250629832213032108396a29382932130321060322130a3973296 7 9 (-196386305661617) box5620_10_gram25 box5620_10_gram26
private theorem box5620_10_gram24_checked : box5620_10_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram24_run box5620_10_gram24_left_eq box5620_10_gram24_right_eq box5620_10_gram25_checked box5620_10_gram26_checked

def box5620_10_gram22 : Tree 12 := .split 0 0x0 3 9 (-148663832876677) box5620_10_gram23 box5620_10_gram24
private theorem box5620_10_gram22_checked : box5620_10_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram22_run box5620_10_gram22_left_eq box5620_10_gram22_right_eq box5620_10_gram23_checked box5620_10_gram24_checked

def box5620_10_gram18 : Tree 12 := .split 2 0xa193a397 1 9 (45260457447350) box5620_10_gram19 box5620_10_gram22
private theorem box5620_10_gram18_checked : box5620_10_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram18_run box5620_10_gram18_left_eq box5620_10_gram18_right_eq box5620_10_gram19_checked box5620_10_gram22_checked

private def box5620_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram17_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_10_gram27_run0 : Option (Grid 12) := box5620_10_gram27_run0Rows.map Grid.ofRows
private theorem box5620_10_gram27_run0_eq : (box5620_10_gram17_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_10_gram27_run0 := by decide +kernel

private theorem box5620_10_gram27_run : box5620_10_gram17_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_10_gram27_run0 :=
  box5620_10_gram27_run0_eq

private def box5620_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram27_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5620_10_gram27_left : Option (Grid 12) := box5620_10_gram27_leftRows.map Grid.ofRows
private theorem box5620_10_gram27_left_eq : splitChild? row5620Orientation.signs box5620_10_gram27_run0 0 0 1 9 (45260457447350) false = box5620_10_gram27_left := by decide +kernel

private def box5620_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram27_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5620_10_gram27_right : Option (Grid 12) := box5620_10_gram27_rightRows.map Grid.ofRows
private theorem box5620_10_gram27_right_eq : splitChild? row5620Orientation.signs box5620_10_gram27_run0 0 0 1 9 (45260457447350) true = box5620_10_gram27_right := by decide +kernel

private def box5620_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram27_left.bind (run row5620Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5620_10_gram28_run0 : Option (Grid 12) := box5620_10_gram28_run0Rows.map Grid.ofRows
private theorem box5620_10_gram28_run0_eq : (box5620_10_gram27_left.bind (run row5620Orientation.signs 1 0x9261)) = box5620_10_gram28_run0 := by decide +kernel

private theorem box5620_10_gram28_run : box5620_10_gram27_left.bind (run row5620Orientation.signs 1 0x9261) = box5620_10_gram28_run0 :=
  box5620_10_gram28_run0_eq

private def box5620_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram28_run0 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram28_left : Option (Grid 12) := box5620_10_gram28_leftRows.map Grid.ofRows
private theorem box5620_10_gram28_left_eq : splitChild? row5620Orientation.signs box5620_10_gram28_run0 0 0 3 9 (-148663832876677) false = box5620_10_gram28_left := by decide +kernel

private def box5620_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram28_run0 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram28_right : Option (Grid 12) := box5620_10_gram28_rightRows.map Grid.ofRows
private theorem box5620_10_gram28_right_eq : splitChild? row5620Orientation.signs box5620_10_gram28_run0 0 0 3 9 (-148663832876677) true = box5620_10_gram28_right := by decide +kernel

private def box5620_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram28_left.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a132603240919261326180314031219083968196a6937693a293a1939063984381434391))).map Grid.toRows)
private def box5620_10_gram29_run0 : Option (Grid 12) := box5620_10_gram29_run0Rows.map Grid.ofRows
private theorem box5620_10_gram29_run0_eq : (box5620_10_gram28_left.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a132603240919261326180314031219083968196a6937693a293a1939063984381434391)) = box5620_10_gram29_run0 := by decide +kernel

private def box5620_10_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run0.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a132603240919261326180314031219083968196))).map Grid.toRows)
private def box5620_10_gram29_run8 : Option (Grid 12) := box5620_10_gram29_run8Rows.map Grid.ofRows
private theorem box5620_10_gram29_run8_eq : (box5620_10_gram29_run0.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a132603240919261326180314031219083968196)) = box5620_10_gram29_run8 := by decide +kernel

private def box5620_10_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run8.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a1326032))).map Grid.toRows)
private def box5620_10_gram29_run16 : Option (Grid 12) := box5620_10_gram29_run16Rows.map Grid.ofRows
private theorem box5620_10_gram29_run16_eq : (box5620_10_gram29_run8.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a1326032)) = box5620_10_gram29_run16 := by decide +kernel

private def box5620_10_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run16.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176))).map Grid.toRows)
private def box5620_10_gram29_run24 : Option (Grid 12) := box5620_10_gram29_run24Rows.map Grid.ofRows
private theorem box5620_10_gram29_run24_eq : (box5620_10_gram29_run16.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176)) = box5620_10_gram29_run24 := by decide +kernel

private def box5620_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run24.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062))).map Grid.toRows)
private def box5620_10_gram29_run32 : Option (Grid 12) := box5620_10_gram29_run32Rows.map Grid.ofRows
private theorem box5620_10_gram29_run32_eq : (box5620_10_gram29_run24.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062)) = box5620_10_gram29_run32 := by decide +kernel

private def box5620_10_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run32.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a291926132619521))).map Grid.toRows)
private def box5620_10_gram29_run40 : Option (Grid 12) := box5620_10_gram29_run40Rows.map Grid.ofRows
private theorem box5620_10_gram29_run40_eq : (box5620_10_gram29_run32.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a291926132619521)) = box5620_10_gram29_run40 := by decide +kernel

private def box5620_10_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run40.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a2))).map Grid.toRows)
private def box5620_10_gram29_run48 : Option (Grid 12) := box5620_10_gram29_run48Rows.map Grid.ofRows
private theorem box5620_10_gram29_run48_eq : (box5620_10_gram29_run40.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a2)) = box5620_10_gram29_run48 := by decide +kernel

private def box5620_10_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run48.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261))).map Grid.toRows)
private def box5620_10_gram29_run56 : Option (Grid 12) := box5620_10_gram29_run56Rows.map Grid.ofRows
private theorem box5620_10_gram29_run56_eq : (box5620_10_gram29_run48.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261)) = box5620_10_gram29_run56 := by decide +kernel

private def box5620_10_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run56.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295))).map Grid.toRows)
private def box5620_10_gram29_run64 : Option (Grid 12) := box5620_10_gram29_run64Rows.map Grid.ofRows
private theorem box5620_10_gram29_run64_eq : (box5620_10_gram29_run56.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295)) = box5620_10_gram29_run64 := by decide +kernel

private def box5620_10_gram29_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run64.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a291))).map Grid.toRows)
private def box5620_10_gram29_run72 : Option (Grid 12) := box5620_10_gram29_run72Rows.map Grid.ofRows
private theorem box5620_10_gram29_run72_eq : (box5620_10_gram29_run64.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a291)) = box5620_10_gram29_run72 := by decide +kernel

private def box5620_10_gram29_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run72.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9))).map Grid.toRows)
private def box5620_10_gram29_run80 : Option (Grid 12) := box5620_10_gram29_run80Rows.map Grid.ofRows
private theorem box5620_10_gram29_run80_eq : (box5620_10_gram29_run72.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9)) = box5620_10_gram29_run80 := by decide +kernel

private def box5620_10_gram29_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run80.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a132))).map Grid.toRows)
private def box5620_10_gram29_run88 : Option (Grid 12) := box5620_10_gram29_run88Rows.map Grid.ofRows
private theorem box5620_10_gram29_run88_eq : (box5620_10_gram29_run80.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a132)) = box5620_10_gram29_run88 := by decide +kernel

private def box5620_10_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run88.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a291829132619521))).map Grid.toRows)
private def box5620_10_gram29_run96 : Option (Grid 12) := box5620_10_gram29_run96Rows.map Grid.ofRows
private theorem box5620_10_gram29_run96_eq : (box5620_10_gram29_run88.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a291829132619521)) = box5620_10_gram29_run96 := by decide +kernel

private def box5620_10_gram29_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run96.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9))).map Grid.toRows)
private def box5620_10_gram29_run104 : Option (Grid 12) := box5620_10_gram29_run104Rows.map Grid.ofRows
private theorem box5620_10_gram29_run104_eq : (box5620_10_gram29_run96.bind (run row5620Orientation.signs 8 0x7632762072a932a9a29772a57293a2535320321075a953a9)) = box5620_10_gram29_run104 := by decide +kernel

private def box5620_10_gram29_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram29_run104.bind (run row5620Orientation.signs 4 0x7632762072a932a9))).map Grid.toRows)
private def box5620_10_gram29_run112 : Option (Grid 12) := box5620_10_gram29_run112Rows.map Grid.ofRows
private theorem box5620_10_gram29_run112_eq : (box5620_10_gram29_run104.bind (run row5620Orientation.signs 4 0x7632762072a932a9)) = box5620_10_gram29_run112 := by decide +kernel

private theorem box5620_10_gram29_run : box5620_10_gram28_left.bind (run row5620Orientation.signs 116 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a132603240919261326180314031219083968196a6937693a293a1939063984381434391) = box5620_10_gram29_run112 :=
  run_from_eq row5620Orientation.signs 8 108 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a132603240919261326180314031219083968196a6937693a293a1939063984381434391 box5620_10_gram29_run0_eq (run_from_eq row5620Orientation.signs 8 100 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a132603240919261326180314031219083968196 box5620_10_gram29_run8_eq (run_from_eq row5620Orientation.signs 8 92 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a1326032 box5620_10_gram29_run16_eq (run_from_eq row5620Orientation.signs 8 84 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176 box5620_10_gram29_run24_eq (run_from_eq row5620Orientation.signs 8 76 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062 box5620_10_gram29_run32_eq (run_from_eq row5620Orientation.signs 8 68 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a291926132619521 box5620_10_gram29_run40_eq (run_from_eq row5620Orientation.signs 8 60 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a2 box5620_10_gram29_run48_eq (run_from_eq row5620Orientation.signs 8 52 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261 box5620_10_gram29_run56_eq (run_from_eq row5620Orientation.signs 8 44 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295 box5620_10_gram29_run64_eq (run_from_eq row5620Orientation.signs 8 36 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a291 box5620_10_gram29_run72_eq (run_from_eq row5620Orientation.signs 8 28 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9 box5620_10_gram29_run80_eq (run_from_eq row5620Orientation.signs 8 20 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a132 box5620_10_gram29_run88_eq (run_from_eq row5620Orientation.signs 8 12 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a291829132619521 box5620_10_gram29_run96_eq (run_from_eq row5620Orientation.signs 8 4 0x7632762072a932a9a29772a57293a2535320321075a953a9 box5620_10_gram29_run104_eq (box5620_10_gram29_run112_eq))))))))))))))

def box5620_10_gram29 : Tree 12 := .close 116 0x7632762072a932a9a29772a57293a2535320321075a953a9508395a253628062a2918291326195216521512053a951a9a29595a25062a1326032a2919261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a29192613261952121905120321051a9a295906395a265925062a1326032a29192613261952121905120321051a9a295906395a25062a1326032a2919261326121903210a176a295716390638143804395a2a132603240919261326180314031219083968196a6937693a293a1939063984381434391
private theorem box5620_10_gram29_checked : box5620_10_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram29_run (by decide +kernel)

private def box5620_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram28_right.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a29261952121305120321051a95062a1326032329192612130a3973296a293a193))).map Grid.toRows)
private def box5620_10_gram30_run0 : Option (Grid 12) := box5620_10_gram30_run0Rows.map Grid.ofRows
private theorem box5620_10_gram30_run0_eq : (box5620_10_gram28_right.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a29261952121305120321051a95062a1326032329192612130a3973296a293a193)) = box5620_10_gram30_run0 := by decide +kernel

private def box5620_10_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram30_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a29261952121305120321051a95062a132))).map Grid.toRows)
private def box5620_10_gram30_run8 : Option (Grid 12) := box5620_10_gram30_run8Rows.map Grid.ofRows
private theorem box5620_10_gram30_run8_eq : (box5620_10_gram30_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a29261952121305120321051a95062a132)) = box5620_10_gram30_run8 := by decide +kernel

private def box5620_10_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram30_run8.bind (run row5620Orientation.signs 6 0x72a992a5a295a293729395a2))).map Grid.toRows)
private def box5620_10_gram30_run16 : Option (Grid 12) := box5620_10_gram30_run16Rows.map Grid.ofRows
private theorem box5620_10_gram30_run16_eq : (box5620_10_gram30_run8.bind (run row5620Orientation.signs 6 0x72a992a5a295a293729395a2)) = box5620_10_gram30_run16 := by decide +kernel

private theorem box5620_10_gram30_run : box5620_10_gram28_right.bind (run row5620Orientation.signs 22 0x72a992a5a295a293729395a29261952121305120321051a95062a1326032329192612130a3973296a293a193) = box5620_10_gram30_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x72a992a5a295a293729395a29261952121305120321051a95062a1326032329192612130a3973296a293a193 box5620_10_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x72a992a5a295a293729395a29261952121305120321051a95062a132 box5620_10_gram30_run8_eq (box5620_10_gram30_run16_eq))

def box5620_10_gram30 : Tree 12 := .close 22 0x72a992a5a295a293729395a29261952121305120321051a95062a1326032329192612130a3973296a293a193
private theorem box5620_10_gram30_checked : box5620_10_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram30_run (by decide +kernel)

def box5620_10_gram28 : Tree 12 := .split 1 0x9261 3 9 (-148663832876677) box5620_10_gram29 box5620_10_gram30
private theorem box5620_10_gram28_checked : box5620_10_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram28_run box5620_10_gram28_left_eq box5620_10_gram28_right_eq box5620_10_gram29_checked box5620_10_gram30_checked

private def box5620_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram27_right.bind (run row5620Orientation.signs 3 0x4031a1934391))).map Grid.toRows)
private def box5620_10_gram31_run0 : Option (Grid 12) := box5620_10_gram31_run0Rows.map Grid.ofRows
private theorem box5620_10_gram31_run0_eq : (box5620_10_gram27_right.bind (run row5620Orientation.signs 3 0x4031a1934391)) = box5620_10_gram31_run0 := by decide +kernel

private theorem box5620_10_gram31_run : box5620_10_gram27_right.bind (run row5620Orientation.signs 3 0x4031a1934391) = box5620_10_gram31_run0 :=
  box5620_10_gram31_run0_eq

private def box5620_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram31_run0 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram31_left : Option (Grid 12) := box5620_10_gram31_leftRows.map Grid.ofRows
private theorem box5620_10_gram31_left_eq : splitChild? row5620Orientation.signs box5620_10_gram31_run0 0 0 3 9 (-148663832876677) false = box5620_10_gram31_left := by decide +kernel

private def box5620_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram31_run0 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram31_right : Option (Grid 12) := box5620_10_gram31_rightRows.map Grid.ofRows
private theorem box5620_10_gram31_right_eq : splitChild? row5620Orientation.signs box5620_10_gram31_run0 0 0 3 9 (-148663832876677) true = box5620_10_gram31_right := by decide +kernel

private def box5620_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram31_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a176716380438062829140912190839681948094a6937693a493a19390639843439140919031))).map Grid.toRows)
private def box5620_10_gram32_run0 : Option (Grid 12) := box5620_10_gram32_run0Rows.map Grid.ofRows
private theorem box5620_10_gram32_run0_eq : (box5620_10_gram31_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a176716380438062829140912190839681948094a6937693a493a19390639843439140919031)) = box5620_10_gram32_run0 := by decide +kernel

private def box5620_10_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram32_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a176716380438062829140912190839681948094a693))).map Grid.toRows)
private def box5620_10_gram32_run8 : Option (Grid 12) := box5620_10_gram32_run8Rows.map Grid.ofRows
private theorem box5620_10_gram32_run8_eq : (box5620_10_gram32_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a176716380438062829140912190839681948094a693)) = box5620_10_gram32_run8 := by decide +kernel

private def box5620_10_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram32_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a17671638043))).map Grid.toRows)
private def box5620_10_gram32_run16 : Option (Grid 12) := box5620_10_gram32_run16Rows.map Grid.ofRows
private theorem box5620_10_gram32_run16_eq : (box5620_10_gram32_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a17671638043)) = box5620_10_gram32_run16 := by decide +kernel

private def box5620_10_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram32_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062))).map Grid.toRows)
private def box5620_10_gram32_run24 : Option (Grid 12) := box5620_10_gram32_run24Rows.map Grid.ofRows
private theorem box5620_10_gram32_run24_eq : (box5620_10_gram32_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062)) = box5620_10_gram32_run24 := by decide +kernel

private def box5620_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram32_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130))).map Grid.toRows)
private def box5620_10_gram32_run32 : Option (Grid 12) := box5620_10_gram32_run32Rows.map Grid.ofRows
private theorem box5620_10_gram32_run32_eq : (box5620_10_gram32_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130)) = box5620_10_gram32_run32 := by decide +kernel

private def box5620_10_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram32_run32.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492))).map Grid.toRows)
private def box5620_10_gram32_run40 : Option (Grid 12) := box5620_10_gram32_run40Rows.map Grid.ofRows
private theorem box5620_10_gram32_run40_eq : (box5620_10_gram32_run32.bind (run row5620Orientation.signs 8 0x321032a99286a2952194a2834283a84395a2a492)) = box5620_10_gram32_run40 := by decide +kernel

private def box5620_10_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram32_run40.bind (run row5620Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box5620_10_gram32_run48 : Option (Grid 12) := box5620_10_gram32_run48Rows.map Grid.ofRows
private theorem box5620_10_gram32_run48_eq : (box5620_10_gram32_run40.bind (run row5620Orientation.signs 2 0x321032a9)) = box5620_10_gram32_run48 := by decide +kernel

private theorem box5620_10_gram32_run : box5620_10_gram31_left.bind (run row5620Orientation.signs 50 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a176716380438062829140912190839681948094a6937693a493a19390639843439140919031) = box5620_10_gram32_run48 :=
  run_from_eq row5620Orientation.signs 8 42 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a176716380438062829140912190839681948094a6937693a493a19390639843439140919031 box5620_10_gram32_run0_eq (run_from_eq row5620Orientation.signs 8 34 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a176716380438062829140912190839681948094a693 box5620_10_gram32_run8_eq (run_from_eq row5620Orientation.signs 8 26 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a17671638043 box5620_10_gram32_run16_eq (run_from_eq row5620Orientation.signs 8 18 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062 box5620_10_gram32_run24_eq (run_from_eq row5620Orientation.signs 8 10 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130 box5620_10_gram32_run32_eq (run_from_eq row5620Orientation.signs 8 2 0x321032a99286a2952194a2834283a84395a2a492 box5620_10_gram32_run40_eq (box5620_10_gram32_run48_eq))))))

def box5620_10_gram32 : Tree 12 := .close 50 0x321032a99286a2952194a2834283a84395a2a492a832a291829142919841429021908130839632969286a295a894819495a28062a2918291984181303210a176716380438062829140912190839681948094a6937693a493a19390639843439140919031
private theorem box5620_10_gram32_checked : box5620_10_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram32_run (by decide +kernel)

private def box5620_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram31_right.bind (run row5620Orientation.signs 8 0x81628291803121305120321083968194506298326032829121303210819498322130321042902130329682939063))).map Grid.toRows)
private def box5620_10_gram33_run0 : Option (Grid 12) := box5620_10_gram33_run0Rows.map Grid.ofRows
private theorem box5620_10_gram33_run0_eq : (box5620_10_gram31_right.bind (run row5620Orientation.signs 8 0x81628291803121305120321083968194506298326032829121303210819498322130321042902130329682939063)) = box5620_10_gram33_run0 := by decide +kernel

private def box5620_10_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram33_run0.bind (run row5620Orientation.signs 8 0x816282918031213051203210839681945062983260328291213032108194))).map Grid.toRows)
private def box5620_10_gram33_run8 : Option (Grid 12) := box5620_10_gram33_run8Rows.map Grid.ofRows
private theorem box5620_10_gram33_run8_eq : (box5620_10_gram33_run0.bind (run row5620Orientation.signs 8 0x816282918031213051203210839681945062983260328291213032108194)) = box5620_10_gram33_run8 := by decide +kernel

private def box5620_10_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram33_run8.bind (run row5620Orientation.signs 7 0x8162829180312130512032108396))).map Grid.toRows)
private def box5620_10_gram33_run16 : Option (Grid 12) := box5620_10_gram33_run16Rows.map Grid.ofRows
private theorem box5620_10_gram33_run16_eq : (box5620_10_gram33_run8.bind (run row5620Orientation.signs 7 0x8162829180312130512032108396)) = box5620_10_gram33_run16 := by decide +kernel

private theorem box5620_10_gram33_run : box5620_10_gram31_right.bind (run row5620Orientation.signs 23 0x81628291803121305120321083968194506298326032829121303210819498322130321042902130329682939063) = box5620_10_gram33_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x81628291803121305120321083968194506298326032829121303210819498322130321042902130329682939063 box5620_10_gram33_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x816282918031213051203210839681945062983260328291213032108194 box5620_10_gram33_run8_eq (box5620_10_gram33_run16_eq))

private def box5620_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram33_run16 0 0 7 9 (-173455560755301) false).map Grid.toRows)
private def box5620_10_gram33_left : Option (Grid 12) := box5620_10_gram33_leftRows.map Grid.ofRows
private theorem box5620_10_gram33_left_eq : splitChild? row5620Orientation.signs box5620_10_gram33_run16 0 0 7 9 (-173455560755301) false = box5620_10_gram33_left := by decide +kernel

private def box5620_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram33_run16 0 0 7 9 (-173455560755301) true).map Grid.toRows)
private def box5620_10_gram33_right : Option (Grid 12) := box5620_10_gram33_rightRows.map Grid.ofRows
private theorem box5620_10_gram33_right_eq : splitChild? row5620Orientation.signs box5620_10_gram33_run16 0 0 7 9 (-173455560755301) true = box5620_10_gram33_right := by decide +kernel

private def box5620_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram33_left.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a29595a2a29595a2a893a293a873a397))).map Grid.toRows)
private def box5620_10_gram34_run0 : Option (Grid 12) := box5620_10_gram34_run0Rows.map Grid.ofRows
private theorem box5620_10_gram34_run0_eq : (box5620_10_gram33_left.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a29595a2a29595a2a893a293a873a397)) = box5620_10_gram34_run0 := by decide +kernel

private def box5620_10_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram34_run0.bind (run row5620Orientation.signs 4 0x51a9a29595a2a132))).map Grid.toRows)
private def box5620_10_gram34_run8 : Option (Grid 12) := box5620_10_gram34_run8Rows.map Grid.ofRows
private theorem box5620_10_gram34_run8_eq : (box5620_10_gram34_run0.bind (run row5620Orientation.signs 4 0x51a9a29595a2a132)) = box5620_10_gram34_run8 := by decide +kernel

private theorem box5620_10_gram34_run : box5620_10_gram33_left.bind (run row5620Orientation.signs 12 0x51a9a29595a2a132a29595a2a29595a2a893a293a873a397) = box5620_10_gram34_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x51a9a29595a2a132a29595a2a29595a2a893a293a873a397 box5620_10_gram34_run0_eq (box5620_10_gram34_run8_eq)

private def box5620_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram34_run8 0 0 1 9 (55687826738900) false).map Grid.toRows)
private def box5620_10_gram34_left : Option (Grid 12) := box5620_10_gram34_leftRows.map Grid.ofRows
private theorem box5620_10_gram34_left_eq : splitChild? row5620Orientation.signs box5620_10_gram34_run8 0 0 1 9 (55687826738900) false = box5620_10_gram34_left := by decide +kernel

private def box5620_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram34_run8 0 0 1 9 (55687826738900) true).map Grid.toRows)
private def box5620_10_gram34_right : Option (Grid 12) := box5620_10_gram34_rightRows.map Grid.ofRows
private theorem box5620_10_gram34_right_eq : splitChild? row5620Orientation.signs box5620_10_gram34_run8 0 0 1 9 (55687826738900) true = box5620_10_gram34_right := by decide +kernel

private def box5620_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram34_left.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521213051a983963296a295819498a3a29395a265928162a8328291926198419521))).map Grid.toRows)
private def box5620_10_gram35_run0 : Option (Grid 12) := box5620_10_gram35_run0Rows.map Grid.ofRows
private theorem box5620_10_gram35_run0_eq : (box5620_10_gram34_left.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521213051a983963296a295819498a3a29395a265928162a8328291926198419521)) = box5620_10_gram35_run0 := by decide +kernel

private def box5620_10_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram35_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521213051a983963296a295819498a3a293))).map Grid.toRows)
private def box5620_10_gram35_run8 : Option (Grid 12) := box5620_10_gram35_run8Rows.map Grid.ofRows
private theorem box5620_10_gram35_run8_eq : (box5620_10_gram35_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521213051a983963296a295819498a3a293)) = box5620_10_gram35_run8 := by decide +kernel

private def box5620_10_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram35_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521))).map Grid.toRows)
private def box5620_10_gram35_run16 : Option (Grid 12) := box5620_10_gram35_run16Rows.map Grid.ofRows
private theorem box5620_10_gram35_run16_eq : (box5620_10_gram35_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521)) = box5620_10_gram35_run16 := by decide +kernel

private def box5620_10_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram35_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a932969286))).map Grid.toRows)
private def box5620_10_gram35_run24 : Option (Grid 12) := box5620_10_gram35_run24Rows.map Grid.ofRows
private theorem box5620_10_gram35_run24_eq : (box5620_10_gram35_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a932969286)) = box5620_10_gram35_run24 := by decide +kernel

private def box5620_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram35_run24.bind (run row5620Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5620_10_gram35_run32 : Option (Grid 12) := box5620_10_gram35_run32Rows.map Grid.ofRows
private theorem box5620_10_gram35_run32_eq : (box5620_10_gram35_run24.bind (run row5620Orientation.signs 1 0x92a5)) = box5620_10_gram35_run32 := by decide +kernel

private theorem box5620_10_gram35_run : box5620_10_gram34_left.bind (run row5620Orientation.signs 33 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521213051a983963296a295819498a3a29395a265928162a8328291926198419521) = box5620_10_gram35_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521213051a983963296a295819498a3a29395a265928162a8328291926198419521 box5620_10_gram35_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521213051a983963296a295819498a3a293 box5620_10_gram35_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521 box5620_10_gram35_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x92a5a293952121305120321051a932969286 box5620_10_gram35_run24_eq (box5620_10_gram35_run32_eq))))

def box5620_10_gram35 : Tree 12 := .close 33 0x92a5a293952121305120321051a93296928698a3a8935062a832a132603298419521213051a983963296a295819498a3a29395a265928162a8328291926198419521
private theorem box5620_10_gram35_checked : box5620_10_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram35_run (by decide +kernel)

private def box5620_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram34_right.bind (run row5620Orientation.signs 8 0xa043a492a3924392a0924382908282914291928198418031982181302130839632969286819498a3a893408380438062a83243918291409198419031))).map Grid.toRows)
private def box5620_10_gram36_run0 : Option (Grid 12) := box5620_10_gram36_run0Rows.map Grid.ofRows
private theorem box5620_10_gram36_run0_eq : (box5620_10_gram34_right.bind (run row5620Orientation.signs 8 0xa043a492a3924392a0924382908282914291928198418031982181302130839632969286819498a3a893408380438062a83243918291409198419031)) = box5620_10_gram36_run0 := by decide +kernel

private def box5620_10_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram36_run0.bind (run row5620Orientation.signs 8 0xa043a492a3924392a0924382908282914291928198418031982181302130839632969286819498a3a8934083))).map Grid.toRows)
private def box5620_10_gram36_run8 : Option (Grid 12) := box5620_10_gram36_run8Rows.map Grid.ofRows
private theorem box5620_10_gram36_run8_eq : (box5620_10_gram36_run0.bind (run row5620Orientation.signs 8 0xa043a492a3924392a0924382908282914291928198418031982181302130839632969286819498a3a8934083)) = box5620_10_gram36_run8 := by decide +kernel

private def box5620_10_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram36_run8.bind (run row5620Orientation.signs 8 0xa043a492a3924392a092438290828291429192819841803198218130))).map Grid.toRows)
private def box5620_10_gram36_run16 : Option (Grid 12) := box5620_10_gram36_run16Rows.map Grid.ofRows
private theorem box5620_10_gram36_run16_eq : (box5620_10_gram36_run8.bind (run row5620Orientation.signs 8 0xa043a492a3924392a092438290828291429192819841803198218130)) = box5620_10_gram36_run16 := by decide +kernel

private def box5620_10_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram36_run16.bind (run row5620Orientation.signs 6 0xa043a492a3924392a0924382))).map Grid.toRows)
private def box5620_10_gram36_run24 : Option (Grid 12) := box5620_10_gram36_run24Rows.map Grid.ofRows
private theorem box5620_10_gram36_run24_eq : (box5620_10_gram36_run16.bind (run row5620Orientation.signs 6 0xa043a492a3924392a0924382)) = box5620_10_gram36_run24 := by decide +kernel

private theorem box5620_10_gram36_run : box5620_10_gram34_right.bind (run row5620Orientation.signs 30 0xa043a492a3924392a0924382908282914291928198418031982181302130839632969286819498a3a893408380438062a83243918291409198419031) = box5620_10_gram36_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0xa043a492a3924392a0924382908282914291928198418031982181302130839632969286819498a3a893408380438062a83243918291409198419031 box5620_10_gram36_run0_eq (run_from_eq row5620Orientation.signs 8 14 0xa043a492a3924392a0924382908282914291928198418031982181302130839632969286819498a3a8934083 box5620_10_gram36_run8_eq (run_from_eq row5620Orientation.signs 8 6 0xa043a492a3924392a092438290828291429192819841803198218130 box5620_10_gram36_run16_eq (box5620_10_gram36_run24_eq)))

def box5620_10_gram36 : Tree 12 := .close 30 0xa043a492a3924392a0924382908282914291928198418031982181302130839632969286819498a3a893408380438062a83243918291409198419031
private theorem box5620_10_gram36_checked : box5620_10_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram36_run (by decide +kernel)

def box5620_10_gram34 : Tree 12 := .split 12 0x51a9a29595a2a132a29595a2a29595a2a893a293a873a397 1 9 (55687826738900) box5620_10_gram35 box5620_10_gram36
private theorem box5620_10_gram34_checked : box5620_10_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram34_run box5620_10_gram34_left_eq box5620_10_gram34_right_eq box5620_10_gram35_checked box5620_10_gram36_checked

private def box5620_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram33_right.bind (run row5620Orientation.signs 8 0xa132a29595a2a29595a2a29595a2a893a293a873a163a697a3977693))).map Grid.toRows)
private def box5620_10_gram37_run0 : Option (Grid 12) := box5620_10_gram37_run0Rows.map Grid.ofRows
private theorem box5620_10_gram37_run0_eq : (box5620_10_gram33_right.bind (run row5620Orientation.signs 8 0xa132a29595a2a29595a2a29595a2a893a293a873a163a697a3977693)) = box5620_10_gram37_run0 := by decide +kernel

private def box5620_10_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram37_run0.bind (run row5620Orientation.signs 6 0xa132a29595a2a29595a2a295))).map Grid.toRows)
private def box5620_10_gram37_run8 : Option (Grid 12) := box5620_10_gram37_run8Rows.map Grid.ofRows
private theorem box5620_10_gram37_run8_eq : (box5620_10_gram37_run0.bind (run row5620Orientation.signs 6 0xa132a29595a2a29595a2a295)) = box5620_10_gram37_run8 := by decide +kernel

private theorem box5620_10_gram37_run : box5620_10_gram33_right.bind (run row5620Orientation.signs 14 0xa132a29595a2a29595a2a29595a2a893a293a873a163a697a3977693) = box5620_10_gram37_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0xa132a29595a2a29595a2a29595a2a893a293a873a163a697a3977693 box5620_10_gram37_run0_eq (box5620_10_gram37_run8_eq)

private def box5620_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram37_run8 0 0 1 9 (55687826738900) false).map Grid.toRows)
private def box5620_10_gram37_left : Option (Grid 12) := box5620_10_gram37_leftRows.map Grid.ofRows
private theorem box5620_10_gram37_left_eq : splitChild? row5620Orientation.signs box5620_10_gram37_run8 0 0 1 9 (55687826738900) false = box5620_10_gram37_left := by decide +kernel

private def box5620_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram37_run8 0 0 1 9 (55687826738900) true).map Grid.toRows)
private def box5620_10_gram37_right : Option (Grid 12) := box5620_10_gram37_rightRows.map Grid.ofRows
private theorem box5620_10_gram37_right_eq : splitChild? row5620Orientation.signs box5620_10_gram37_run8 0 0 1 9 (55687826738900) true = box5620_10_gram37_right := by decide +kernel

private def box5620_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram37_left.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a8326032829198419521213051a932968194659281629832829192619841))).map Grid.toRows)
private def box5620_10_gram38_run0 : Option (Grid 12) := box5620_10_gram38_run0Rows.map Grid.ofRows
private theorem box5620_10_gram38_run0_eq : (box5620_10_gram37_left.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a8326032829198419521213051a932968194659281629832829192619841)) = box5620_10_gram38_run0 := by decide +kernel

private def box5620_10_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram38_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a8326032829198419521213051a9))).map Grid.toRows)
private def box5620_10_gram38_run8 : Option (Grid 12) := box5620_10_gram38_run8Rows.map Grid.ofRows
private theorem box5620_10_gram38_run8_eq : (box5620_10_gram38_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a8935062a8326032829198419521213051a9)) = box5620_10_gram38_run8 := by decide +kernel

private def box5620_10_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram38_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a893))).map Grid.toRows)
private def box5620_10_gram38_run16 : Option (Grid 12) := box5620_10_gram38_run16Rows.map Grid.ofRows
private theorem box5620_10_gram38_run16_eq : (box5620_10_gram38_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928698a3a893)) = box5620_10_gram38_run16 := by decide +kernel

private def box5620_10_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram38_run16.bind (run row5620Orientation.signs 3 0x92a5a2939521))).map Grid.toRows)
private def box5620_10_gram38_run24 : Option (Grid 12) := box5620_10_gram38_run24Rows.map Grid.ofRows
private theorem box5620_10_gram38_run24_eq : (box5620_10_gram38_run16.bind (run row5620Orientation.signs 3 0x92a5a2939521)) = box5620_10_gram38_run24 := by decide +kernel

private theorem box5620_10_gram38_run : box5620_10_gram37_left.bind (run row5620Orientation.signs 27 0x92a5a293952121305120321051a93296928698a3a8935062a8326032829198419521213051a932968194659281629832829192619841) = box5620_10_gram38_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x92a5a293952121305120321051a93296928698a3a8935062a8326032829198419521213051a932968194659281629832829192619841 box5620_10_gram38_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x92a5a293952121305120321051a93296928698a3a8935062a8326032829198419521213051a9 box5620_10_gram38_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x92a5a293952121305120321051a93296928698a3a893 box5620_10_gram38_run16_eq (box5620_10_gram38_run24_eq)))

def box5620_10_gram38 : Tree 12 := .close 27 0x92a5a293952121305120321051a93296928698a3a8935062a8326032829198419521213051a932968194659281629832829192619841
private theorem box5620_10_gram38_checked : box5620_10_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram38_run (by decide +kernel)

private def box5620_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram37_right.bind (run row5620Orientation.signs 8 0x916261329281328198418130213032108396329692862186819498a3a89380438062a83243918291409198419031))).map Grid.toRows)
private def box5620_10_gram39_run0 : Option (Grid 12) := box5620_10_gram39_run0Rows.map Grid.ofRows
private theorem box5620_10_gram39_run0_eq : (box5620_10_gram37_right.bind (run row5620Orientation.signs 8 0x916261329281328198418130213032108396329692862186819498a3a89380438062a83243918291409198419031)) = box5620_10_gram39_run0 := by decide +kernel

private def box5620_10_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram39_run0.bind (run row5620Orientation.signs 8 0x916261329281328198418130213032108396329692862186819498a3a893))).map Grid.toRows)
private def box5620_10_gram39_run8 : Option (Grid 12) := box5620_10_gram39_run8Rows.map Grid.ofRows
private theorem box5620_10_gram39_run8_eq : (box5620_10_gram39_run0.bind (run row5620Orientation.signs 8 0x916261329281328198418130213032108396329692862186819498a3a893)) = box5620_10_gram39_run8 := by decide +kernel

private def box5620_10_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram39_run8.bind (run row5620Orientation.signs 7 0x9162613292813281984181302130))).map Grid.toRows)
private def box5620_10_gram39_run16 : Option (Grid 12) := box5620_10_gram39_run16Rows.map Grid.ofRows
private theorem box5620_10_gram39_run16_eq : (box5620_10_gram39_run8.bind (run row5620Orientation.signs 7 0x9162613292813281984181302130)) = box5620_10_gram39_run16 := by decide +kernel

private theorem box5620_10_gram39_run : box5620_10_gram37_right.bind (run row5620Orientation.signs 23 0x916261329281328198418130213032108396329692862186819498a3a89380438062a83243918291409198419031) = box5620_10_gram39_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x916261329281328198418130213032108396329692862186819498a3a89380438062a83243918291409198419031 box5620_10_gram39_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x916261329281328198418130213032108396329692862186819498a3a893 box5620_10_gram39_run8_eq (box5620_10_gram39_run16_eq))

def box5620_10_gram39 : Tree 12 := .close 23 0x916261329281328198418130213032108396329692862186819498a3a89380438062a83243918291409198419031
private theorem box5620_10_gram39_checked : box5620_10_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram39_run (by decide +kernel)

def box5620_10_gram37 : Tree 12 := .split 14 0xa132a29595a2a29595a2a29595a2a893a293a873a163a697a3977693 1 9 (55687826738900) box5620_10_gram38 box5620_10_gram39
private theorem box5620_10_gram37_checked : box5620_10_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram37_run box5620_10_gram37_left_eq box5620_10_gram37_right_eq box5620_10_gram38_checked box5620_10_gram39_checked

def box5620_10_gram33 : Tree 12 := .split 23 0x81628291803121305120321083968194506298326032829121303210819498322130321042902130329682939063 7 9 (-173455560755301) box5620_10_gram34 box5620_10_gram37
private theorem box5620_10_gram33_checked : box5620_10_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram33_run box5620_10_gram33_left_eq box5620_10_gram33_right_eq box5620_10_gram34_checked box5620_10_gram37_checked

def box5620_10_gram31 : Tree 12 := .split 3 0x4031a1934391 3 9 (-148663832876677) box5620_10_gram32 box5620_10_gram33
private theorem box5620_10_gram31_checked : box5620_10_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram31_run box5620_10_gram31_left_eq box5620_10_gram31_right_eq box5620_10_gram32_checked box5620_10_gram33_checked

def box5620_10_gram27 : Tree 12 := .split 1 0xa397 1 9 (45260457447350) box5620_10_gram28 box5620_10_gram31
private theorem box5620_10_gram27_checked : box5620_10_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram27_run box5620_10_gram27_left_eq box5620_10_gram27_right_eq box5620_10_gram28_checked box5620_10_gram31_checked

def box5620_10_gram17 : Tree 12 := .split 2 0x72637693 7 9 (-184920933208459) box5620_10_gram18 box5620_10_gram27
private theorem box5620_10_gram17_checked : box5620_10_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram17_run box5620_10_gram17_left_eq box5620_10_gram17_right_eq box5620_10_gram18_checked box5620_10_gram27_checked

def box5620_10_gram5 : Tree 12 := .split 0 0x0 3 9 (-168393114622709) box5620_10_gram6 box5620_10_gram17
private theorem box5620_10_gram5_checked : box5620_10_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram5_run box5620_10_gram5_left_eq box5620_10_gram5_right_eq box5620_10_gram6_checked box5620_10_gram17_checked

private def box5620_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram4_right.bind (run row5620Orientation.signs 8 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321))).map Grid.toRows)
private def box5620_10_gram40_run0 : Option (Grid 12) := box5620_10_gram40_run0Rows.map Grid.ofRows
private theorem box5620_10_gram40_run0_eq : (box5620_10_gram4_right.bind (run row5620Orientation.signs 8 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321)) = box5620_10_gram40_run0 := by decide +kernel

private def box5620_10_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram40_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819493844381826198419821813021303210839692862186806282919841))).map Grid.toRows)
private def box5620_10_gram40_run8 : Option (Grid 12) := box5620_10_gram40_run8Rows.map Grid.ofRows
private theorem box5620_10_gram40_run8_eq : (box5620_10_gram40_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819493844381826198419821813021303210839692862186806282919841)) = box5620_10_gram40_run8 := by decide +kernel

private def box5620_10_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram40_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194938443818261984198218130))).map Grid.toRows)
private def box5620_10_gram40_run16 : Option (Grid 12) := box5620_10_gram40_run16Rows.map Grid.ofRows
private theorem box5620_10_gram40_run16_eq : (box5620_10_gram40_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194938443818261984198218130)) = box5620_10_gram40_run16 := by decide +kernel

private def box5620_10_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram40_run16.bind (run row5620Orientation.signs 3 0x321032969286))).map Grid.toRows)
private def box5620_10_gram40_run24 : Option (Grid 12) := box5620_10_gram40_run24Rows.map Grid.ofRows
private theorem box5620_10_gram40_run24_eq : (box5620_10_gram40_run16.bind (run row5620Orientation.signs 3 0x321032969286)) = box5620_10_gram40_run24 := by decide +kernel

private theorem box5620_10_gram40_run : box5620_10_gram4_right.bind (run row5620Orientation.signs 27 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321) = box5620_10_gram40_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321 box5620_10_gram40_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x3210329692862186819493844381826198419821813021303210839692862186806282919841 box5620_10_gram40_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x32103296928621868194938443818261984198218130 box5620_10_gram40_run16_eq (box5620_10_gram40_run24_eq)))

def box5620_10_gram40 : Tree 12 := .close 27 0x321032969286218681949384438182619841982181302130321083969286218680628291984180318130806282918031839681949321
private theorem box5620_10_gram40_checked : box5620_10_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram40_run (by decide +kernel)

def box5620_10_gram4 : Tree 12 := .split 0 0x0 1 9 (66115196030450) box5620_10_gram5 box5620_10_gram40
theorem box5620_10_gram4_checked : box5620_10_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram4_run box5620_10_gram4_left_eq box5620_10_gram4_right_eq box5620_10_gram5_checked box5620_10_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
