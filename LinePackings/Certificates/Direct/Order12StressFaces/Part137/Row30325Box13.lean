module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30325_13_start : Option (Grid 12) := box30325_13_startRows.map Grid.ofRows
private theorem box30325_13_start_eq : (some (angleStart row30325Pattern row30325Cuts (208590549928640, 208959985835573))) = box30325_13_start := by decide +kernel

private def box30325_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_start.bind (run row30325Orientation.signs 8 0x60323260b37698b487636582a8626032))).map Grid.toRows)
private def box30325_13_gram0_run0 : Option (Grid 12) := box30325_13_gram0_run0Rows.map Grid.ofRows
private theorem box30325_13_gram0_run0_eq : (box30325_13_start.bind (run row30325Orientation.signs 8 0x60323260b37698b487636582a8626032)) = box30325_13_gram0_run0 := by decide +kernel

private theorem box30325_13_gram0_run : box30325_13_start.bind (run row30325Orientation.signs 8 0x60323260b37698b487636582a8626032) = box30325_13_gram0_run0 :=
  box30325_13_gram0_run0_eq

private def box30325_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram0_run0 0 0 10 11 (120321873988820) false).map Grid.toRows)
private def box30325_13_gram0_left : Option (Grid 12) := box30325_13_gram0_leftRows.map Grid.ofRows
private theorem box30325_13_gram0_left_eq : splitChild? row30325Orientation.signs box30325_13_gram0_run0 0 0 10 11 (120321873988820) false = box30325_13_gram0_left := by decide +kernel

private def box30325_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram0_run0 0 0 10 11 (120321873988820) true).map Grid.toRows)
private def box30325_13_gram0_right : Option (Grid 12) := box30325_13_gram0_rightRows.map Grid.ofRows
private theorem box30325_13_gram0_right_eq : splitChild? row30325Orientation.signs box30325_13_gram0_run0 0 0 10 11 (120321873988820) true = box30325_13_gram0_right := by decide +kernel

private def box30325_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram0_left.bind (run row30325Orientation.signs 2 0xa1b5b2a5))).map Grid.toRows)
private def box30325_13_gram1_run0 : Option (Grid 12) := box30325_13_gram1_run0Rows.map Grid.ofRows
private theorem box30325_13_gram1_run0_eq : (box30325_13_gram0_left.bind (run row30325Orientation.signs 2 0xa1b5b2a5)) = box30325_13_gram1_run0 := by decide +kernel

private theorem box30325_13_gram1_run : box30325_13_gram0_left.bind (run row30325Orientation.signs 2 0xa1b5b2a5) = box30325_13_gram1_run0 :=
  box30325_13_gram1_run0_eq

private def box30325_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram1_run0 0 0 6 10 (-107409452378385) false).map Grid.toRows)
private def box30325_13_gram1_left : Option (Grid 12) := box30325_13_gram1_leftRows.map Grid.ofRows
private theorem box30325_13_gram1_left_eq : splitChild? row30325Orientation.signs box30325_13_gram1_run0 0 0 6 10 (-107409452378385) false = box30325_13_gram1_left := by decide +kernel

private def box30325_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram1_run0 0 0 6 10 (-107409452378385) true).map Grid.toRows)
private def box30325_13_gram1_right : Option (Grid 12) := box30325_13_gram1_rightRows.map Grid.ofRows
private theorem box30325_13_gram1_right_eq : splitChild? row30325Orientation.signs box30325_13_gram1_run0 0 0 6 10 (-107409452378385) true = box30325_13_gram1_right := by decide +kernel

private def box30325_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram1_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_13_gram2_run0 : Option (Grid 12) := box30325_13_gram2_run0Rows.map Grid.ofRows
private theorem box30325_13_gram2_run0_eq : (box30325_13_gram1_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_13_gram2_run0 := by decide +kernel

private theorem box30325_13_gram2_run : box30325_13_gram1_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_13_gram2_run0 :=
  box30325_13_gram2_run0_eq

def box30325_13_gram2 : Tree 12 := .close 1 0xa296
private theorem box30325_13_gram2_checked : box30325_13_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram2_run (by decide +kernel)

private theorem box30325_13_gram3_run : box30325_13_gram1_right.bind (run row30325Orientation.signs 0 0x0) = box30325_13_gram1_right :=
  run_from_zero row30325Orientation.signs 0 box30325_13_gram1_right

private def box30325_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram1_right 0 0 10 11 (76002818065444) false).map Grid.toRows)
private def box30325_13_gram3_left : Option (Grid 12) := box30325_13_gram3_leftRows.map Grid.ofRows
private theorem box30325_13_gram3_left_eq : splitChild? row30325Orientation.signs box30325_13_gram1_right 0 0 10 11 (76002818065444) false = box30325_13_gram3_left := by decide +kernel

private def box30325_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram1_right 0 0 10 11 (76002818065444) true).map Grid.toRows)
private def box30325_13_gram3_right : Option (Grid 12) := box30325_13_gram3_rightRows.map Grid.ofRows
private theorem box30325_13_gram3_right_eq : splitChild? row30325Orientation.signs box30325_13_gram1_right 0 0 10 11 (76002818065444) true = box30325_13_gram3_right := by decide +kernel

private def box30325_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram3_left.bind (run row30325Orientation.signs 10 0xb4a9a4b1a49191b49184815221baba7575baa1b5))).map Grid.toRows)
private def box30325_13_gram4_run0 : Option (Grid 12) := box30325_13_gram4_run0Rows.map Grid.ofRows
private theorem box30325_13_gram4_run0_eq : (box30325_13_gram3_left.bind (run row30325Orientation.signs 10 0xb4a9a4b1a49191b49184815221baba7575baa1b5)) = box30325_13_gram4_run0 := by decide +kernel

private theorem box30325_13_gram4_run : box30325_13_gram3_left.bind (run row30325Orientation.signs 10 0xb4a9a4b1a49191b49184815221baba7575baa1b5) = box30325_13_gram4_run0 :=
  box30325_13_gram4_run0_eq

def box30325_13_gram4 : Tree 12 := .close 10 0xb4a9a4b1a49191b49184815221baba7575baa1b5
private theorem box30325_13_gram4_checked : box30325_13_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram4_run (by decide +kernel)

private theorem box30325_13_gram5_run : box30325_13_gram3_right.bind (run row30325Orientation.signs 0 0x0) = box30325_13_gram3_right :=
  run_from_zero row30325Orientation.signs 0 box30325_13_gram3_right

private def box30325_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram3_right 0 0 6 10 (-67545872240357) false).map Grid.toRows)
private def box30325_13_gram5_left : Option (Grid 12) := box30325_13_gram5_leftRows.map Grid.ofRows
private theorem box30325_13_gram5_left_eq : splitChild? row30325Orientation.signs box30325_13_gram3_right 0 0 6 10 (-67545872240357) false = box30325_13_gram5_left := by decide +kernel

private def box30325_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram3_right 0 0 6 10 (-67545872240357) true).map Grid.toRows)
private def box30325_13_gram5_right : Option (Grid 12) := box30325_13_gram5_rightRows.map Grid.ofRows
private theorem box30325_13_gram5_right_eq : splitChild? row30325Orientation.signs box30325_13_gram3_right 0 0 6 10 (-67545872240357) true = box30325_13_gram5_right := by decide +kernel

private def box30325_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram5_left.bind (run row30325Orientation.signs 3 0x986292a6a862))).map Grid.toRows)
private def box30325_13_gram6_run0 : Option (Grid 12) := box30325_13_gram6_run0Rows.map Grid.ofRows
private theorem box30325_13_gram6_run0_eq : (box30325_13_gram5_left.bind (run row30325Orientation.signs 3 0x986292a6a862)) = box30325_13_gram6_run0 := by decide +kernel

private theorem box30325_13_gram6_run : box30325_13_gram5_left.bind (run row30325Orientation.signs 3 0x986292a6a862) = box30325_13_gram6_run0 :=
  box30325_13_gram6_run0_eq

private def box30325_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram6_run0 0 0 10 11 (98162346027132) false).map Grid.toRows)
private def box30325_13_gram6_left : Option (Grid 12) := box30325_13_gram6_leftRows.map Grid.ofRows
private theorem box30325_13_gram6_left_eq : splitChild? row30325Orientation.signs box30325_13_gram6_run0 0 0 10 11 (98162346027132) false = box30325_13_gram6_left := by decide +kernel

private def box30325_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram6_run0 0 0 10 11 (98162346027132) true).map Grid.toRows)
private def box30325_13_gram6_right : Option (Grid 12) := box30325_13_gram6_rightRows.map Grid.ofRows
private theorem box30325_13_gram6_right_eq : splitChild? row30325Orientation.signs box30325_13_gram6_run0 0 0 10 11 (98162346027132) true = box30325_13_gram6_right := by decide +kernel

private def box30325_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram6_left.bind (run row30325Orientation.signs 3 0x71a575baa1b5))).map Grid.toRows)
private def box30325_13_gram7_run0 : Option (Grid 12) := box30325_13_gram7_run0Rows.map Grid.ofRows
private theorem box30325_13_gram7_run0_eq : (box30325_13_gram6_left.bind (run row30325Orientation.signs 3 0x71a575baa1b5)) = box30325_13_gram7_run0 := by decide +kernel

private theorem box30325_13_gram7_run : box30325_13_gram6_left.bind (run row30325Orientation.signs 3 0x71a575baa1b5) = box30325_13_gram7_run0 :=
  box30325_13_gram7_run0_eq

private def box30325_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram7_run0 0 0 6 10 (-87477662309371) false).map Grid.toRows)
private def box30325_13_gram7_left : Option (Grid 12) := box30325_13_gram7_leftRows.map Grid.ofRows
private theorem box30325_13_gram7_left_eq : splitChild? row30325Orientation.signs box30325_13_gram7_run0 0 0 6 10 (-87477662309371) false = box30325_13_gram7_left := by decide +kernel

private def box30325_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram7_run0 0 0 6 10 (-87477662309371) true).map Grid.toRows)
private def box30325_13_gram7_right : Option (Grid 12) := box30325_13_gram7_rightRows.map Grid.ofRows
private theorem box30325_13_gram7_right_eq : splitChild? row30325Orientation.signs box30325_13_gram7_run0 0 0 6 10 (-87477662309371) true = box30325_13_gram7_right := by decide +kernel

private def box30325_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram7_left.bind (run row30325Orientation.signs 17 0xb1949184b9a291729862815292ba72ba21baa2b9b2a997a692a682a672a6a896a296))).map Grid.toRows)
private def box30325_13_gram8_run0 : Option (Grid 12) := box30325_13_gram8_run0Rows.map Grid.ofRows
private theorem box30325_13_gram8_run0_eq : (box30325_13_gram7_left.bind (run row30325Orientation.signs 17 0xb1949184b9a291729862815292ba72ba21baa2b9b2a997a692a682a672a6a896a296)) = box30325_13_gram8_run0 := by decide +kernel

private theorem box30325_13_gram8_run : box30325_13_gram7_left.bind (run row30325Orientation.signs 17 0xb1949184b9a291729862815292ba72ba21baa2b9b2a997a692a682a672a6a896a296) = box30325_13_gram8_run0 :=
  box30325_13_gram8_run0_eq

def box30325_13_gram8 : Tree 12 := .close 17 0xb1949184b9a291729862815292ba72ba21baa2b9b2a997a692a682a672a6a896a296
private theorem box30325_13_gram8_checked : box30325_13_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram8_run (by decide +kernel)

private def box30325_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram7_right.bind (run row30325Orientation.signs 3 0x86baa8b6a896))).map Grid.toRows)
private def box30325_13_gram9_run0 : Option (Grid 12) := box30325_13_gram9_run0Rows.map Grid.ofRows
private theorem box30325_13_gram9_run0_eq : (box30325_13_gram7_right.bind (run row30325Orientation.signs 3 0x86baa8b6a896)) = box30325_13_gram9_run0 := by decide +kernel

private theorem box30325_13_gram9_run : box30325_13_gram7_right.bind (run row30325Orientation.signs 3 0x86baa8b6a896) = box30325_13_gram9_run0 :=
  box30325_13_gram9_run0_eq

def box30325_13_gram9 : Tree 12 := .close 3 0x86baa8b6a896
private theorem box30325_13_gram9_checked : box30325_13_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram9_run (by decide +kernel)

def box30325_13_gram7 : Tree 12 := .split 3 0x71a575baa1b5 6 10 (-87477662309371) box30325_13_gram8 box30325_13_gram9
private theorem box30325_13_gram7_checked : box30325_13_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box30325_13_gram7_run box30325_13_gram7_left_eq box30325_13_gram7_right_eq box30325_13_gram8_checked box30325_13_gram9_checked

private def box30325_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram6_right.bind (run row30325Orientation.signs 7 0xa89692a6a2b572b571a575bab2a6))).map Grid.toRows)
private def box30325_13_gram10_run0 : Option (Grid 12) := box30325_13_gram10_run0Rows.map Grid.ofRows
private theorem box30325_13_gram10_run0_eq : (box30325_13_gram6_right.bind (run row30325Orientation.signs 7 0xa89692a6a2b572b571a575bab2a6)) = box30325_13_gram10_run0 := by decide +kernel

private theorem box30325_13_gram10_run : box30325_13_gram6_right.bind (run row30325Orientation.signs 7 0xa89692a6a2b572b571a575bab2a6) = box30325_13_gram10_run0 :=
  box30325_13_gram10_run0_eq

private def box30325_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram10_run0 0 0 6 10 (-87477662309371) false).map Grid.toRows)
private def box30325_13_gram10_left : Option (Grid 12) := box30325_13_gram10_leftRows.map Grid.ofRows
private theorem box30325_13_gram10_left_eq : splitChild? row30325Orientation.signs box30325_13_gram10_run0 0 0 6 10 (-87477662309371) false = box30325_13_gram10_left := by decide +kernel

private def box30325_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram10_run0 0 0 6 10 (-87477662309371) true).map Grid.toRows)
private def box30325_13_gram10_right : Option (Grid 12) := box30325_13_gram10_rightRows.map Grid.ofRows
private theorem box30325_13_gram10_right_eq : splitChild? row30325Orientation.signs box30325_13_gram10_run0 0 0 6 10 (-87477662309371) true = box30325_13_gram10_right := by decide +kernel

private def box30325_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram10_left.bind (run row30325Orientation.signs 21 0xa196a17691766173716397a271926152312065ba21b961a997a6b2a692a672a6a29691b4918498a2a862))).map Grid.toRows)
private def box30325_13_gram11_run0 : Option (Grid 12) := box30325_13_gram11_run0Rows.map Grid.ofRows
private theorem box30325_13_gram11_run0_eq : (box30325_13_gram10_left.bind (run row30325Orientation.signs 21 0xa196a17691766173716397a271926152312065ba21b961a997a6b2a692a672a6a29691b4918498a2a862)) = box30325_13_gram11_run0 := by decide +kernel

private theorem box30325_13_gram11_run : box30325_13_gram10_left.bind (run row30325Orientation.signs 21 0xa196a17691766173716397a271926152312065ba21b961a997a6b2a692a672a6a29691b4918498a2a862) = box30325_13_gram11_run0 :=
  box30325_13_gram11_run0_eq

def box30325_13_gram11 : Tree 12 := .close 21 0xa196a17691766173716397a271926152312065ba21b961a997a6b2a692a672a6a29691b4918498a2a862
private theorem box30325_13_gram11_checked : box30325_13_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram11_run (by decide +kernel)

private def box30325_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram10_right.bind (run row30325Orientation.signs 22 0x329193212130312032102197317671636152312071b921b961a993a6937691b49184986265ba97a692a6a376))).map Grid.toRows)
private def box30325_13_gram12_run0 : Option (Grid 12) := box30325_13_gram12_run0Rows.map Grid.ofRows
private theorem box30325_13_gram12_run0_eq : (box30325_13_gram10_right.bind (run row30325Orientation.signs 22 0x329193212130312032102197317671636152312071b921b961a993a6937691b49184986265ba97a692a6a376)) = box30325_13_gram12_run0 := by decide +kernel

private theorem box30325_13_gram12_run : box30325_13_gram10_right.bind (run row30325Orientation.signs 22 0x329193212130312032102197317671636152312071b921b961a993a6937691b49184986265ba97a692a6a376) = box30325_13_gram12_run0 :=
  box30325_13_gram12_run0_eq

def box30325_13_gram12 : Tree 12 := .close 22 0x329193212130312032102197317671636152312071b921b961a993a6937691b49184986265ba97a692a6a376
private theorem box30325_13_gram12_checked : box30325_13_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram12_run (by decide +kernel)

def box30325_13_gram10 : Tree 12 := .split 7 0xa89692a6a2b572b571a575bab2a6 6 10 (-87477662309371) box30325_13_gram11 box30325_13_gram12
private theorem box30325_13_gram10_checked : box30325_13_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box30325_13_gram10_run box30325_13_gram10_left_eq box30325_13_gram10_right_eq box30325_13_gram11_checked box30325_13_gram12_checked

def box30325_13_gram6 : Tree 12 := .split 3 0x986292a6a862 10 11 (98162346027132) box30325_13_gram7 box30325_13_gram10
private theorem box30325_13_gram6_checked : box30325_13_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box30325_13_gram6_run box30325_13_gram6_left_eq box30325_13_gram6_right_eq box30325_13_gram7_checked box30325_13_gram10_checked

private theorem box30325_13_gram13_run : box30325_13_gram5_right.bind (run row30325Orientation.signs 0 0x0) = box30325_13_gram5_right :=
  run_from_zero row30325Orientation.signs 0 box30325_13_gram5_right

private def box30325_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram5_right 0 0 10 11 (98162346027132) false).map Grid.toRows)
private def box30325_13_gram13_left : Option (Grid 12) := box30325_13_gram13_leftRows.map Grid.ofRows
private theorem box30325_13_gram13_left_eq : splitChild? row30325Orientation.signs box30325_13_gram5_right 0 0 10 11 (98162346027132) false = box30325_13_gram13_left := by decide +kernel

private def box30325_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram5_right 0 0 10 11 (98162346027132) true).map Grid.toRows)
private def box30325_13_gram13_right : Option (Grid 12) := box30325_13_gram13_rightRows.map Grid.ofRows
private theorem box30325_13_gram13_right_eq : splitChild? row30325Orientation.signs box30325_13_gram5_right 0 0 10 11 (98162346027132) true = box30325_13_gram13_right := by decide +kernel

private def box30325_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram13_left.bind (run row30325Orientation.signs 11 0x98a671a591b49184815275ba21baa8b6b2a6a8b5b2a5))).map Grid.toRows)
private def box30325_13_gram14_run0 : Option (Grid 12) := box30325_13_gram14_run0Rows.map Grid.ofRows
private theorem box30325_13_gram14_run0_eq : (box30325_13_gram13_left.bind (run row30325Orientation.signs 11 0x98a671a591b49184815275ba21baa8b6b2a6a8b5b2a5)) = box30325_13_gram14_run0 := by decide +kernel

private theorem box30325_13_gram14_run : box30325_13_gram13_left.bind (run row30325Orientation.signs 11 0x98a671a591b49184815275ba21baa8b6b2a6a8b5b2a5) = box30325_13_gram14_run0 :=
  box30325_13_gram14_run0_eq

private def box30325_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram14_run0 0 0 6 10 (-47614082171343) false).map Grid.toRows)
private def box30325_13_gram14_left : Option (Grid 12) := box30325_13_gram14_leftRows.map Grid.ofRows
private theorem box30325_13_gram14_left_eq : splitChild? row30325Orientation.signs box30325_13_gram14_run0 0 0 6 10 (-47614082171343) false = box30325_13_gram14_left := by decide +kernel

private def box30325_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram14_run0 0 0 6 10 (-47614082171343) true).map Grid.toRows)
private def box30325_13_gram14_right : Option (Grid 12) := box30325_13_gram14_rightRows.map Grid.ofRows
private theorem box30325_13_gram14_right_eq : splitChild? row30325Orientation.signs box30325_13_gram14_run0 0 0 6 10 (-47614082171343) true = box30325_13_gram14_right := by decide +kernel

private def box30325_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram14_left.bind (run row30325Orientation.signs 3 0xb6a8a8b6a896))).map Grid.toRows)
private def box30325_13_gram15_run0 : Option (Grid 12) := box30325_13_gram15_run0Rows.map Grid.ofRows
private theorem box30325_13_gram15_run0_eq : (box30325_13_gram14_left.bind (run row30325Orientation.signs 3 0xb6a8a8b6a896)) = box30325_13_gram15_run0 := by decide +kernel

private theorem box30325_13_gram15_run : box30325_13_gram14_left.bind (run row30325Orientation.signs 3 0xb6a8a8b6a896) = box30325_13_gram15_run0 :=
  box30325_13_gram15_run0_eq

def box30325_13_gram15 : Tree 12 := .close 3 0xb6a8a8b6a896
private theorem box30325_13_gram15_checked : box30325_13_gram15.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram15_run (by decide +kernel)

private def box30325_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram14_right.bind (run row30325Orientation.signs 31 0x213021b931b7b3a692a632a6a376a2b5b1a571a5a1959184a1637163956281526152312065ba21b963a865a7a8b692b682b698a6b2a692a632a6a896a376))).map Grid.toRows)
private def box30325_13_gram16_run0 : Option (Grid 12) := box30325_13_gram16_run0Rows.map Grid.ofRows
private theorem box30325_13_gram16_run0_eq : (box30325_13_gram14_right.bind (run row30325Orientation.signs 31 0x213021b931b7b3a692a632a6a376a2b5b1a571a5a1959184a1637163956281526152312065ba21b963a865a7a8b692b682b698a6b2a692a632a6a896a376)) = box30325_13_gram16_run0 := by decide +kernel

private theorem box30325_13_gram16_run : box30325_13_gram14_right.bind (run row30325Orientation.signs 31 0x213021b931b7b3a692a632a6a376a2b5b1a571a5a1959184a1637163956281526152312065ba21b963a865a7a8b692b682b698a6b2a692a632a6a896a376) = box30325_13_gram16_run0 :=
  box30325_13_gram16_run0_eq

def box30325_13_gram16 : Tree 12 := .close 31 0x213021b931b7b3a692a632a6a376a2b5b1a571a5a1959184a1637163956281526152312065ba21b963a865a7a8b692b682b698a6b2a692a632a6a896a376
private theorem box30325_13_gram16_checked : box30325_13_gram16.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram16_run (by decide +kernel)

def box30325_13_gram14 : Tree 12 := .split 11 0x98a671a591b49184815275ba21baa8b6b2a6a8b5b2a5 6 10 (-47614082171343) box30325_13_gram15 box30325_13_gram16
private theorem box30325_13_gram14_checked : box30325_13_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box30325_13_gram14_run box30325_13_gram14_left_eq box30325_13_gram14_right_eq box30325_13_gram15_checked box30325_13_gram16_checked

private def box30325_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram13_right.bind (run row30325Orientation.signs 2 0x71a575ba))).map Grid.toRows)
private def box30325_13_gram17_run0 : Option (Grid 12) := box30325_13_gram17_run0Rows.map Grid.ofRows
private theorem box30325_13_gram17_run0_eq : (box30325_13_gram13_right.bind (run row30325Orientation.signs 2 0x71a575ba)) = box30325_13_gram17_run0 := by decide +kernel

private theorem box30325_13_gram17_run : box30325_13_gram13_right.bind (run row30325Orientation.signs 2 0x71a575ba) = box30325_13_gram17_run0 :=
  box30325_13_gram17_run0_eq

private def box30325_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram17_run0 0 0 6 10 (-47614082171343) false).map Grid.toRows)
private def box30325_13_gram17_left : Option (Grid 12) := box30325_13_gram17_leftRows.map Grid.ofRows
private theorem box30325_13_gram17_left_eq : splitChild? row30325Orientation.signs box30325_13_gram17_run0 0 0 6 10 (-47614082171343) false = box30325_13_gram17_left := by decide +kernel

private def box30325_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram17_run0 0 0 6 10 (-47614082171343) true).map Grid.toRows)
private def box30325_13_gram17_right : Option (Grid 12) := box30325_13_gram17_rightRows.map Grid.ofRows
private theorem box30325_13_gram17_right_eq : splitChild? row30325Orientation.signs box30325_13_gram17_run0 0 0 6 10 (-47614082171343) true = box30325_13_gram17_right := by decide +kernel

private def box30325_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram17_left.bind (run row30325Orientation.signs 32 0x53b7b3a7b3a5a38253825362321075ba219782b6b2a6b296ba863176a2b572b571636152312065ba71b921b961a992a6a896b296a2b591b4918498a2658253b7a8b682b6b2a692a6a2b5a86282b6b29697a6b2a692a6a376))).map Grid.toRows)
private def box30325_13_gram18_run0 : Option (Grid 12) := box30325_13_gram18_run0Rows.map Grid.ofRows
private theorem box30325_13_gram18_run0_eq : (box30325_13_gram17_left.bind (run row30325Orientation.signs 32 0x53b7b3a7b3a5a38253825362321075ba219782b6b2a6b296ba863176a2b572b571636152312065ba71b921b961a992a6a896b296a2b591b4918498a2658253b7a8b682b6b2a692a6a2b5a86282b6b29697a6b2a692a6a376)) = box30325_13_gram18_run0 := by decide +kernel

private def box30325_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram18_run0.bind (run row30325Orientation.signs 12 0x53b7b3a7b3a5a38253825362321075ba219782b6b2a6b296))).map Grid.toRows)
private def box30325_13_gram18_run32 : Option (Grid 12) := box30325_13_gram18_run32Rows.map Grid.ofRows
private theorem box30325_13_gram18_run32_eq : (box30325_13_gram18_run0.bind (run row30325Orientation.signs 12 0x53b7b3a7b3a5a38253825362321075ba219782b6b2a6b296)) = box30325_13_gram18_run32 := by decide +kernel

private theorem box30325_13_gram18_run : box30325_13_gram17_left.bind (run row30325Orientation.signs 44 0x53b7b3a7b3a5a38253825362321075ba219782b6b2a6b296ba863176a2b572b571636152312065ba71b921b961a992a6a896b296a2b591b4918498a2658253b7a8b682b6b2a692a6a2b5a86282b6b29697a6b2a692a6a376) = box30325_13_gram18_run32 :=
  run_from_eq row30325Orientation.signs 32 12 0x53b7b3a7b3a5a38253825362321075ba219782b6b2a6b296ba863176a2b572b571636152312065ba71b921b961a992a6a896b296a2b591b4918498a2658253b7a8b682b6b2a692a6a2b5a86282b6b29697a6b2a692a6a376 box30325_13_gram18_run0_eq (box30325_13_gram18_run32_eq)

def box30325_13_gram18 : Tree 12 := .close 44 0x53b7b3a7b3a5a38253825362321075ba219782b6b2a6b296ba863176a2b572b571636152312065ba71b921b961a992a6a896b296a2b591b4918498a2658253b7a8b682b6b2a692a6a2b5a86282b6b29697a6b2a692a6a376
private theorem box30325_13_gram18_checked : box30325_13_gram18.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram18_run (by decide +kernel)

private def box30325_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram17_right.bind (run row30325Orientation.signs 32 0xb1a7b1a5a19591b4a1637163b1929562615292b1b2912130312021b961a931b792a632a6a2b5b1a571a591b4918465a3a163716381526152312076ba65ba21baa3b753b765a7b3a6b2a632a6a376))).map Grid.toRows)
private def box30325_13_gram19_run0 : Option (Grid 12) := box30325_13_gram19_run0Rows.map Grid.ofRows
private theorem box30325_13_gram19_run0_eq : (box30325_13_gram17_right.bind (run row30325Orientation.signs 32 0xb1a7b1a5a19591b4a1637163b1929562615292b1b2912130312021b961a931b792a632a6a2b5b1a571a591b4918465a3a163716381526152312076ba65ba21baa3b753b765a7b3a6b2a632a6a376)) = box30325_13_gram19_run0 := by decide +kernel

private def box30325_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram19_run0.bind (run row30325Orientation.signs 7 0xb1a7b1a5a19591b4a1637163b192))).map Grid.toRows)
private def box30325_13_gram19_run32 : Option (Grid 12) := box30325_13_gram19_run32Rows.map Grid.ofRows
private theorem box30325_13_gram19_run32_eq : (box30325_13_gram19_run0.bind (run row30325Orientation.signs 7 0xb1a7b1a5a19591b4a1637163b192)) = box30325_13_gram19_run32 := by decide +kernel

private theorem box30325_13_gram19_run : box30325_13_gram17_right.bind (run row30325Orientation.signs 39 0xb1a7b1a5a19591b4a1637163b1929562615292b1b2912130312021b961a931b792a632a6a2b5b1a571a591b4918465a3a163716381526152312076ba65ba21baa3b753b765a7b3a6b2a632a6a376) = box30325_13_gram19_run32 :=
  run_from_eq row30325Orientation.signs 32 7 0xb1a7b1a5a19591b4a1637163b1929562615292b1b2912130312021b961a931b792a632a6a2b5b1a571a591b4918465a3a163716381526152312076ba65ba21baa3b753b765a7b3a6b2a632a6a376 box30325_13_gram19_run0_eq (box30325_13_gram19_run32_eq)

def box30325_13_gram19 : Tree 12 := .close 39 0xb1a7b1a5a19591b4a1637163b1929562615292b1b2912130312021b961a931b792a632a6a2b5b1a571a591b4918465a3a163716381526152312076ba65ba21baa3b753b765a7b3a6b2a632a6a376
private theorem box30325_13_gram19_checked : box30325_13_gram19.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram19_run (by decide +kernel)

def box30325_13_gram17 : Tree 12 := .split 2 0x71a575ba 6 10 (-47614082171343) box30325_13_gram18 box30325_13_gram19
private theorem box30325_13_gram17_checked : box30325_13_gram17.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box30325_13_gram17_run box30325_13_gram17_left_eq box30325_13_gram17_right_eq box30325_13_gram18_checked box30325_13_gram19_checked

def box30325_13_gram13 : Tree 12 := .split 0 0x0 10 11 (98162346027132) box30325_13_gram14 box30325_13_gram17
private theorem box30325_13_gram13_checked : box30325_13_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box30325_13_gram13_run box30325_13_gram13_left_eq box30325_13_gram13_right_eq box30325_13_gram14_checked box30325_13_gram17_checked

def box30325_13_gram5 : Tree 12 := .split 0 0x0 6 10 (-67545872240357) box30325_13_gram6 box30325_13_gram13
private theorem box30325_13_gram5_checked : box30325_13_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_13_gram5_run box30325_13_gram5_left_eq box30325_13_gram5_right_eq box30325_13_gram6_checked box30325_13_gram13_checked

def box30325_13_gram3 : Tree 12 := .split 0 0x0 10 11 (76002818065444) box30325_13_gram4 box30325_13_gram5
private theorem box30325_13_gram3_checked : box30325_13_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30325_13_gram3_run box30325_13_gram3_left_eq box30325_13_gram3_right_eq box30325_13_gram4_checked box30325_13_gram5_checked

def box30325_13_gram1 : Tree 12 := .split 2 0xa1b5b2a5 6 10 (-107409452378385) box30325_13_gram2 box30325_13_gram3
private theorem box30325_13_gram1_checked : box30325_13_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30325_13_gram1_run box30325_13_gram1_left_eq box30325_13_gram1_right_eq box30325_13_gram2_checked box30325_13_gram3_checked

private def box30325_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7))).map Grid.toRows)
private def box30325_13_gram20_run0 : Option (Grid 12) := box30325_13_gram20_run0Rows.map Grid.ofRows
private theorem box30325_13_gram20_run0_eq : (box30325_13_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7)) = box30325_13_gram20_run0 := by decide +kernel

private theorem box30325_13_gram20_run : box30325_13_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7) = box30325_13_gram20_run0 :=
  box30325_13_gram20_run0_eq

private def box30325_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram20_run0 0 0 6 10 (-77112797307799) false).map Grid.toRows)
private def box30325_13_gram20_left : Option (Grid 12) := box30325_13_gram20_leftRows.map Grid.ofRows
private theorem box30325_13_gram20_left_eq : splitChild? row30325Orientation.signs box30325_13_gram20_run0 0 0 6 10 (-77112797307799) false = box30325_13_gram20_left := by decide +kernel

private def box30325_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram20_run0 0 0 6 10 (-77112797307799) true).map Grid.toRows)
private def box30325_13_gram20_right : Option (Grid 12) := box30325_13_gram20_rightRows.map Grid.ofRows
private theorem box30325_13_gram20_right_eq : splitChild? row30325Orientation.signs box30325_13_gram20_run0 0 0 6 10 (-77112797307799) true = box30325_13_gram20_right := by decide +kernel

private def box30325_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram20_left.bind (run row30325Orientation.signs 32 0x9321213093203120321021b932a8a3b7317691848152615290b1b3919051312071b931b921b961a993a692a695869376a6b5a2b571b571a591b4918498a297a2ba62a862506275baa8b675a692a672a6ba86a6b5a2b572b5a1b565b26582b06275baa3b782b675a6b2a6ba86a862))).map Grid.toRows)
private def box30325_13_gram21_run0 : Option (Grid 12) := box30325_13_gram21_run0Rows.map Grid.ofRows
private theorem box30325_13_gram21_run0_eq : (box30325_13_gram20_left.bind (run row30325Orientation.signs 32 0x9321213093203120321021b932a8a3b7317691848152615290b1b3919051312071b931b921b961a993a692a695869376a6b5a2b571b571a591b4918498a297a2ba62a862506275baa8b675a692a672a6ba86a6b5a2b572b5a1b565b26582b06275baa3b782b675a6b2a6ba86a862)) = box30325_13_gram21_run0 := by decide +kernel

private def box30325_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram21_run0.bind (run row30325Orientation.signs 23 0x9321213093203120321021b932a8a3b7317691848152615290b1b3919051312071b931b921b961a993a692a69586))).map Grid.toRows)
private def box30325_13_gram21_run32 : Option (Grid 12) := box30325_13_gram21_run32Rows.map Grid.ofRows
private theorem box30325_13_gram21_run32_eq : (box30325_13_gram21_run0.bind (run row30325Orientation.signs 23 0x9321213093203120321021b932a8a3b7317691848152615290b1b3919051312071b931b921b961a993a692a69586)) = box30325_13_gram21_run32 := by decide +kernel

private theorem box30325_13_gram21_run : box30325_13_gram20_left.bind (run row30325Orientation.signs 55 0x9321213093203120321021b932a8a3b7317691848152615290b1b3919051312071b931b921b961a993a692a695869376a6b5a2b571b571a591b4918498a297a2ba62a862506275baa8b675a692a672a6ba86a6b5a2b572b5a1b565b26582b06275baa3b782b675a6b2a6ba86a862) = box30325_13_gram21_run32 :=
  run_from_eq row30325Orientation.signs 32 23 0x9321213093203120321021b932a8a3b7317691848152615290b1b3919051312071b931b921b961a993a692a695869376a6b5a2b571b571a591b4918498a297a2ba62a862506275baa8b675a692a672a6ba86a6b5a2b572b5a1b565b26582b06275baa3b782b675a6b2a6ba86a862 box30325_13_gram21_run0_eq (box30325_13_gram21_run32_eq)

def box30325_13_gram21 : Tree 12 := .close 55 0x9321213093203120321021b932a8a3b7317691848152615290b1b3919051312071b931b921b961a993a692a695869376a6b5a2b571b571a591b4918498a297a2ba62a862506275baa8b675a692a672a6ba86a6b5a2b572b5a1b565b26582b06275baa3b782b675a6b2a6ba86a862
private theorem box30325_13_gram21_checked : box30325_13_gram21.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram21_run (by decide +kernel)

private theorem box30325_13_gram22_run : box30325_13_gram20_right.bind (run row30325Orientation.signs 0 0x0) = box30325_13_gram20_right :=
  run_from_zero row30325Orientation.signs 0 box30325_13_gram20_right

private def box30325_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram20_right 0 0 10 11 (164640929912196) false).map Grid.toRows)
private def box30325_13_gram22_left : Option (Grid 12) := box30325_13_gram22_leftRows.map Grid.ofRows
private theorem box30325_13_gram22_left_eq : splitChild? row30325Orientation.signs box30325_13_gram20_right 0 0 10 11 (164640929912196) false = box30325_13_gram22_left := by decide +kernel

private def box30325_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram20_right 0 0 10 11 (164640929912196) true).map Grid.toRows)
private def box30325_13_gram22_right : Option (Grid 12) := box30325_13_gram22_rightRows.map Grid.ofRows
private theorem box30325_13_gram22_right_eq : splitChild? row30325Orientation.signs box30325_13_gram20_right 0 0 10 11 (164640929912196) true = box30325_13_gram22_right := by decide +kernel

private theorem box30325_13_gram23_run : box30325_13_gram22_left.bind (run row30325Orientation.signs 0 0x0) = box30325_13_gram22_left :=
  run_from_zero row30325Orientation.signs 0 box30325_13_gram22_left

private def box30325_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram22_left 0 0 6 10 (-52397544705064) false).map Grid.toRows)
private def box30325_13_gram23_left : Option (Grid 12) := box30325_13_gram23_leftRows.map Grid.ofRows
private theorem box30325_13_gram23_left_eq : splitChild? row30325Orientation.signs box30325_13_gram22_left 0 0 6 10 (-52397544705064) false = box30325_13_gram23_left := by decide +kernel

private def box30325_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram22_left 0 0 6 10 (-52397544705064) true).map Grid.toRows)
private def box30325_13_gram23_right : Option (Grid 12) := box30325_13_gram23_rightRows.map Grid.ofRows
private theorem box30325_13_gram23_right_eq : splitChild? row30325Orientation.signs box30325_13_gram22_left 0 0 6 10 (-52397544705064) true = box30325_13_gram23_right := by decide +kernel

private def box30325_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram23_left.bind (run row30325Orientation.signs 8 0x93a292a69376a2b597a693a6b2a6a376))).map Grid.toRows)
private def box30325_13_gram24_run0 : Option (Grid 12) := box30325_13_gram24_run0Rows.map Grid.ofRows
private theorem box30325_13_gram24_run0_eq : (box30325_13_gram23_left.bind (run row30325Orientation.signs 8 0x93a292a69376a2b597a693a6b2a6a376)) = box30325_13_gram24_run0 := by decide +kernel

private theorem box30325_13_gram24_run : box30325_13_gram23_left.bind (run row30325Orientation.signs 8 0x93a292a69376a2b597a693a6b2a6a376) = box30325_13_gram24_run0 :=
  box30325_13_gram24_run0_eq

private def box30325_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram24_run0 0 0 10 11 (142481401950508) false).map Grid.toRows)
private def box30325_13_gram24_left : Option (Grid 12) := box30325_13_gram24_leftRows.map Grid.ofRows
private theorem box30325_13_gram24_left_eq : splitChild? row30325Orientation.signs box30325_13_gram24_run0 0 0 10 11 (142481401950508) false = box30325_13_gram24_left := by decide +kernel

private def box30325_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram24_run0 0 0 10 11 (142481401950508) true).map Grid.toRows)
private def box30325_13_gram24_right : Option (Grid 12) := box30325_13_gram24_rightRows.map Grid.ofRows
private theorem box30325_13_gram24_right_eq : splitChild? row30325Orientation.signs box30325_13_gram24_run0 0 0 10 11 (142481401950508) true = box30325_13_gram24_right := by decide +kernel

private def box30325_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram24_left.bind (run row30325Orientation.signs 3 0x71a575baa1b5))).map Grid.toRows)
private def box30325_13_gram25_run0 : Option (Grid 12) := box30325_13_gram25_run0Rows.map Grid.ofRows
private theorem box30325_13_gram25_run0_eq : (box30325_13_gram24_left.bind (run row30325Orientation.signs 3 0x71a575baa1b5)) = box30325_13_gram25_run0 := by decide +kernel

private theorem box30325_13_gram25_run : box30325_13_gram24_left.bind (run row30325Orientation.signs 3 0x71a575baa1b5) = box30325_13_gram25_run0 :=
  box30325_13_gram25_run0_eq

private def box30325_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram25_run0 0 0 6 10 (-64755171006432) false).map Grid.toRows)
private def box30325_13_gram25_left : Option (Grid 12) := box30325_13_gram25_leftRows.map Grid.ofRows
private theorem box30325_13_gram25_left_eq : splitChild? row30325Orientation.signs box30325_13_gram25_run0 0 0 6 10 (-64755171006432) false = box30325_13_gram25_left := by decide +kernel

private def box30325_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram25_run0 0 0 6 10 (-64755171006432) true).map Grid.toRows)
private def box30325_13_gram25_right : Option (Grid 12) := box30325_13_gram25_rightRows.map Grid.ofRows
private theorem box30325_13_gram25_right_eq : splitChild? row30325Orientation.signs box30325_13_gram25_run0 0 0 6 10 (-64755171006432) true = box30325_13_gram25_right := by decide +kernel

private def box30325_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram25_left.bind (run row30325Orientation.signs 24 0x76317130312071b931b921b961a932a892a6a896a2b591b4918470639862615265ba21b997a693a6b2a692a6a376a862))).map Grid.toRows)
private def box30325_13_gram26_run0 : Option (Grid 12) := box30325_13_gram26_run0Rows.map Grid.ofRows
private theorem box30325_13_gram26_run0_eq : (box30325_13_gram25_left.bind (run row30325Orientation.signs 24 0x76317130312071b931b921b961a932a892a6a896a2b591b4918470639862615265ba21b997a693a6b2a692a6a376a862)) = box30325_13_gram26_run0 := by decide +kernel

private theorem box30325_13_gram26_run : box30325_13_gram25_left.bind (run row30325Orientation.signs 24 0x76317130312071b931b921b961a932a892a6a896a2b591b4918470639862615265ba21b997a693a6b2a692a6a376a862) = box30325_13_gram26_run0 :=
  box30325_13_gram26_run0_eq

def box30325_13_gram26 : Tree 12 := .close 24 0x76317130312071b931b921b961a932a892a6a896a2b591b4918470639862615265ba21b997a693a6b2a692a6a376a862
private theorem box30325_13_gram26_checked : box30325_13_gram26.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram26_run (by decide +kernel)

private def box30325_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram25_right.bind (run row30325Orientation.signs 15 0xb931932121303120321031b921b993a691b4918493a2986292a632a6a376))).map Grid.toRows)
private def box30325_13_gram27_run0 : Option (Grid 12) := box30325_13_gram27_run0Rows.map Grid.ofRows
private theorem box30325_13_gram27_run0_eq : (box30325_13_gram25_right.bind (run row30325Orientation.signs 15 0xb931932121303120321031b921b993a691b4918493a2986292a632a6a376)) = box30325_13_gram27_run0 := by decide +kernel

private theorem box30325_13_gram27_run : box30325_13_gram25_right.bind (run row30325Orientation.signs 15 0xb931932121303120321031b921b993a691b4918493a2986292a632a6a376) = box30325_13_gram27_run0 :=
  box30325_13_gram27_run0_eq

def box30325_13_gram27 : Tree 12 := .close 15 0xb931932121303120321031b921b993a691b4918493a2986292a632a6a376
private theorem box30325_13_gram27_checked : box30325_13_gram27.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram27_run (by decide +kernel)

def box30325_13_gram25 : Tree 12 := .split 3 0x71a575baa1b5 6 10 (-64755171006432) box30325_13_gram26 box30325_13_gram27
private theorem box30325_13_gram25_checked : box30325_13_gram25.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box30325_13_gram25_run box30325_13_gram25_left_eq box30325_13_gram25_right_eq box30325_13_gram26_checked box30325_13_gram27_checked

private def box30325_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram24_right.bind (run row30325Orientation.signs 21 0x213031b921b932a8a8b791b4938487a293a2986243b943b8b3a7a8b698b682b6b9a6b2a692a672a6a2b5))).map Grid.toRows)
private def box30325_13_gram28_run0 : Option (Grid 12) := box30325_13_gram28_run0Rows.map Grid.ofRows
private theorem box30325_13_gram28_run0_eq : (box30325_13_gram24_right.bind (run row30325Orientation.signs 21 0x213031b921b932a8a8b791b4938487a293a2986243b943b8b3a7a8b698b682b6b9a6b2a692a672a6a2b5)) = box30325_13_gram28_run0 := by decide +kernel

private theorem box30325_13_gram28_run : box30325_13_gram24_right.bind (run row30325Orientation.signs 21 0x213031b921b932a8a8b791b4938487a293a2986243b943b8b3a7a8b698b682b6b9a6b2a692a672a6a2b5) = box30325_13_gram28_run0 :=
  box30325_13_gram28_run0_eq

def box30325_13_gram28 : Tree 12 := .close 21 0x213031b921b932a8a8b791b4938487a293a2986243b943b8b3a7a8b698b682b6b9a6b2a692a672a6a2b5
private theorem box30325_13_gram28_checked : box30325_13_gram28.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram28_run (by decide +kernel)

def box30325_13_gram24 : Tree 12 := .split 8 0x93a292a69376a2b597a693a6b2a6a376 10 11 (142481401950508) box30325_13_gram25 box30325_13_gram28
private theorem box30325_13_gram24_checked : box30325_13_gram24.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box30325_13_gram24_run box30325_13_gram24_left_eq box30325_13_gram24_right_eq box30325_13_gram25_checked box30325_13_gram28_checked

private theorem box30325_13_gram29_run : box30325_13_gram23_right.bind (run row30325Orientation.signs 0 0x0) = box30325_13_gram23_right :=
  run_from_zero row30325Orientation.signs 0 box30325_13_gram23_right

private def box30325_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram23_right 0 0 10 11 (142481401950508) false).map Grid.toRows)
private def box30325_13_gram29_left : Option (Grid 12) := box30325_13_gram29_leftRows.map Grid.ofRows
private theorem box30325_13_gram29_left_eq : splitChild? row30325Orientation.signs box30325_13_gram23_right 0 0 10 11 (142481401950508) false = box30325_13_gram29_left := by decide +kernel

private def box30325_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram23_right 0 0 10 11 (142481401950508) true).map Grid.toRows)
private def box30325_13_gram29_right : Option (Grid 12) := box30325_13_gram29_rightRows.map Grid.ofRows
private theorem box30325_13_gram29_right_eq : splitChild? row30325Orientation.signs box30325_13_gram23_right 0 0 10 11 (142481401950508) true = box30325_13_gram29_right := by decide +kernel

private def box30325_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram29_left.bind (run row30325Orientation.signs 4 0x71a575baa8b7a1b5))).map Grid.toRows)
private def box30325_13_gram30_run0 : Option (Grid 12) := box30325_13_gram30_run0Rows.map Grid.ofRows
private theorem box30325_13_gram30_run0_eq : (box30325_13_gram29_left.bind (run row30325Orientation.signs 4 0x71a575baa8b7a1b5)) = box30325_13_gram30_run0 := by decide +kernel

private theorem box30325_13_gram30_run : box30325_13_gram29_left.bind (run row30325Orientation.signs 4 0x71a575baa8b7a1b5) = box30325_13_gram30_run0 :=
  box30325_13_gram30_run0_eq

private def box30325_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram30_run0 0 0 6 10 (-40039918403696) false).map Grid.toRows)
private def box30325_13_gram30_left : Option (Grid 12) := box30325_13_gram30_leftRows.map Grid.ofRows
private theorem box30325_13_gram30_left_eq : splitChild? row30325Orientation.signs box30325_13_gram30_run0 0 0 6 10 (-40039918403696) false = box30325_13_gram30_left := by decide +kernel

private def box30325_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram30_run0 0 0 6 10 (-40039918403696) true).map Grid.toRows)
private def box30325_13_gram30_right : Option (Grid 12) := box30325_13_gram30_rightRows.map Grid.ofRows
private theorem box30325_13_gram30_right_eq : splitChild? row30325Orientation.signs box30325_13_gram30_run0 0 0 6 10 (-40039918403696) true = box30325_13_gram30_right := by decide +kernel

private def box30325_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram30_left.bind (run row30325Orientation.signs 8 0xa896a2b5986297a693a6b2a692a6a376))).map Grid.toRows)
private def box30325_13_gram31_run0 : Option (Grid 12) := box30325_13_gram31_run0Rows.map Grid.ofRows
private theorem box30325_13_gram31_run0_eq : (box30325_13_gram30_left.bind (run row30325Orientation.signs 8 0xa896a2b5986297a693a6b2a692a6a376)) = box30325_13_gram31_run0 := by decide +kernel

private theorem box30325_13_gram31_run : box30325_13_gram30_left.bind (run row30325Orientation.signs 8 0xa896a2b5986297a693a6b2a692a6a376) = box30325_13_gram31_run0 :=
  box30325_13_gram31_run0_eq

private def box30325_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram31_run0 0 0 10 11 (131401637969664) false).map Grid.toRows)
private def box30325_13_gram31_left : Option (Grid 12) := box30325_13_gram31_leftRows.map Grid.ofRows
private theorem box30325_13_gram31_left_eq : splitChild? row30325Orientation.signs box30325_13_gram31_run0 0 0 10 11 (131401637969664) false = box30325_13_gram31_left := by decide +kernel

private def box30325_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram31_run0 0 0 10 11 (131401637969664) true).map Grid.toRows)
private def box30325_13_gram31_right : Option (Grid 12) := box30325_13_gram31_rightRows.map Grid.ofRows
private theorem box30325_13_gram31_right_eq : splitChild? row30325Orientation.signs box30325_13_gram31_run0 0 0 10 11 (131401637969664) true = box30325_13_gram31_right := by decide +kernel

private def box30325_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram31_left.bind (run row30325Orientation.signs 26 0xb19797a6b1a57195a17591b491849563a163716381526152312076ba75ba65ba21ba63b865a832a8a3b753b7a8b682b6b3a6b2a6))).map Grid.toRows)
private def box30325_13_gram32_run0 : Option (Grid 12) := box30325_13_gram32_run0Rows.map Grid.ofRows
private theorem box30325_13_gram32_run0_eq : (box30325_13_gram31_left.bind (run row30325Orientation.signs 26 0xb19797a6b1a57195a17591b491849563a163716381526152312076ba75ba65ba21ba63b865a832a8a3b753b7a8b682b6b3a6b2a6)) = box30325_13_gram32_run0 := by decide +kernel

private theorem box30325_13_gram32_run : box30325_13_gram31_left.bind (run row30325Orientation.signs 26 0xb19797a6b1a57195a17591b491849563a163716381526152312076ba75ba65ba21ba63b865a832a8a3b753b7a8b682b6b3a6b2a6) = box30325_13_gram32_run0 :=
  box30325_13_gram32_run0_eq

def box30325_13_gram32 : Tree 12 := .close 26 0xb19797a6b1a57195a17591b491849563a163716381526152312076ba75ba65ba21ba63b865a832a8a3b753b7a8b682b6b3a6b2a6
private theorem box30325_13_gram32_checked : box30325_13_gram32.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram32_run (by decide +kernel)

private def box30325_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram31_right.bind (run row30325Orientation.signs 16 0x312031b921b9b3a7b2a692a632a6a2b591b4918493a2986282b6b2a692a6a2b5))).map Grid.toRows)
private def box30325_13_gram33_run0 : Option (Grid 12) := box30325_13_gram33_run0Rows.map Grid.ofRows
private theorem box30325_13_gram33_run0_eq : (box30325_13_gram31_right.bind (run row30325Orientation.signs 16 0x312031b921b9b3a7b2a692a632a6a2b591b4918493a2986282b6b2a692a6a2b5)) = box30325_13_gram33_run0 := by decide +kernel

private theorem box30325_13_gram33_run : box30325_13_gram31_right.bind (run row30325Orientation.signs 16 0x312031b921b9b3a7b2a692a632a6a2b591b4918493a2986282b6b2a692a6a2b5) = box30325_13_gram33_run0 :=
  box30325_13_gram33_run0_eq

def box30325_13_gram33 : Tree 12 := .close 16 0x312031b921b9b3a7b2a692a632a6a2b591b4918493a2986282b6b2a692a6a2b5
private theorem box30325_13_gram33_checked : box30325_13_gram33.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram33_run (by decide +kernel)

def box30325_13_gram31 : Tree 12 := .split 8 0xa896a2b5986297a693a6b2a692a6a376 10 11 (131401637969664) box30325_13_gram32 box30325_13_gram33
private theorem box30325_13_gram31_checked : box30325_13_gram31.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box30325_13_gram31_run box30325_13_gram31_left_eq box30325_13_gram31_right_eq box30325_13_gram32_checked box30325_13_gram33_checked

private def box30325_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram30_right.bind (run row30325Orientation.signs 32 0x321021b931b7b1a571a591b49184a1637163615271306130312021ba63b8a3b798a6b3a6b2a692a632a6a2b565a37063603263b865a8a3b753a7a8b6b3a6b2a632a6a376))).map Grid.toRows)
private def box30325_13_gram34_run0 : Option (Grid 12) := box30325_13_gram34_run0Rows.map Grid.ofRows
private theorem box30325_13_gram34_run0_eq : (box30325_13_gram30_right.bind (run row30325Orientation.signs 32 0x321021b931b7b1a571a591b49184a1637163615271306130312021ba63b8a3b798a6b3a6b2a692a632a6a2b565a37063603263b865a8a3b753a7a8b6b3a6b2a632a6a376)) = box30325_13_gram34_run0 := by decide +kernel

private def box30325_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram34_run0.bind (run row30325Orientation.signs 2 0x321021b9))).map Grid.toRows)
private def box30325_13_gram34_run32 : Option (Grid 12) := box30325_13_gram34_run32Rows.map Grid.ofRows
private theorem box30325_13_gram34_run32_eq : (box30325_13_gram34_run0.bind (run row30325Orientation.signs 2 0x321021b9)) = box30325_13_gram34_run32 := by decide +kernel

private theorem box30325_13_gram34_run : box30325_13_gram30_right.bind (run row30325Orientation.signs 34 0x321021b931b7b1a571a591b49184a1637163615271306130312021ba63b8a3b798a6b3a6b2a692a632a6a2b565a37063603263b865a8a3b753a7a8b6b3a6b2a632a6a376) = box30325_13_gram34_run32 :=
  run_from_eq row30325Orientation.signs 32 2 0x321021b931b7b1a571a591b49184a1637163615271306130312021ba63b8a3b798a6b3a6b2a692a632a6a2b565a37063603263b865a8a3b753a7a8b6b3a6b2a632a6a376 box30325_13_gram34_run0_eq (box30325_13_gram34_run32_eq)

def box30325_13_gram34 : Tree 12 := .close 34 0x321021b931b7b1a571a591b49184a1637163615271306130312021ba63b8a3b798a6b3a6b2a692a632a6a2b565a37063603263b865a8a3b753a7a8b6b3a6b2a632a6a376
private theorem box30325_13_gram34_checked : box30325_13_gram34.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram34_run (by decide +kernel)

def box30325_13_gram30 : Tree 12 := .split 4 0x71a575baa8b7a1b5 6 10 (-40039918403696) box30325_13_gram31 box30325_13_gram34
private theorem box30325_13_gram30_checked : box30325_13_gram30.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box30325_13_gram30_run box30325_13_gram30_left_eq box30325_13_gram30_right_eq box30325_13_gram31_checked box30325_13_gram34_checked

private def box30325_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram29_right.bind (run row30325Orientation.signs 3 0xa2b5b3a7b2a6))).map Grid.toRows)
private def box30325_13_gram35_run0 : Option (Grid 12) := box30325_13_gram35_run0Rows.map Grid.ofRows
private theorem box30325_13_gram35_run0_eq : (box30325_13_gram29_right.bind (run row30325Orientation.signs 3 0xa2b5b3a7b2a6)) = box30325_13_gram35_run0 := by decide +kernel

private theorem box30325_13_gram35_run : box30325_13_gram29_right.bind (run row30325Orientation.signs 3 0xa2b5b3a7b2a6) = box30325_13_gram35_run0 :=
  box30325_13_gram35_run0_eq

private def box30325_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram35_run0 0 0 6 10 (-40039918403696) false).map Grid.toRows)
private def box30325_13_gram35_left : Option (Grid 12) := box30325_13_gram35_leftRows.map Grid.ofRows
private theorem box30325_13_gram35_left_eq : splitChild? row30325Orientation.signs box30325_13_gram35_run0 0 0 6 10 (-40039918403696) false = box30325_13_gram35_left := by decide +kernel

private def box30325_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_13_gram35_run0 0 0 6 10 (-40039918403696) true).map Grid.toRows)
private def box30325_13_gram35_right : Option (Grid 12) := box30325_13_gram35_rightRows.map Grid.ofRows
private theorem box30325_13_gram35_right_eq : splitChild? row30325Orientation.signs box30325_13_gram35_run0 0 0 6 10 (-40039918403696) true = box30325_13_gram35_right := by decide +kernel

private def box30325_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram35_left.bind (run row30325Orientation.signs 10 0x312031b921b991b493a2b9a693a692a632a6a376))).map Grid.toRows)
private def box30325_13_gram36_run0 : Option (Grid 12) := box30325_13_gram36_run0Rows.map Grid.ofRows
private theorem box30325_13_gram36_run0_eq : (box30325_13_gram35_left.bind (run row30325Orientation.signs 10 0x312031b921b991b493a2b9a693a692a632a6a376)) = box30325_13_gram36_run0 := by decide +kernel

private theorem box30325_13_gram36_run : box30325_13_gram35_left.bind (run row30325Orientation.signs 10 0x312031b921b991b493a2b9a693a692a632a6a376) = box30325_13_gram36_run0 :=
  box30325_13_gram36_run0_eq

def box30325_13_gram36 : Tree 12 := .close 10 0x312031b921b991b493a2b9a693a692a632a6a376
private theorem box30325_13_gram36_checked : box30325_13_gram36.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box30325_13_gram36_run (by decide +kernel)

private def box30325_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram35_right.bind (run row30325Orientation.signs 12 0x93212130312031b921b991b493a2b9a693a692a632a6a376))).map Grid.toRows)
private def box30325_13_gram37_run0 : Option (Grid 12) := box30325_13_gram37_run0Rows.map Grid.ofRows
private theorem box30325_13_gram37_run0_eq : (box30325_13_gram35_right.bind (run row30325Orientation.signs 12 0x93212130312031b921b991b493a2b9a693a692a632a6a376)) = box30325_13_gram37_run0 := by decide +kernel

private theorem box30325_13_gram37_run : box30325_13_gram35_right.bind (run row30325Orientation.signs 12 0x93212130312031b921b991b493a2b9a693a692a632a6a376) = box30325_13_gram37_run0 :=
  box30325_13_gram37_run0_eq

def box30325_13_gram37 : Tree 12 := .close 12 0x93212130312031b921b991b493a2b9a693a692a632a6a376
private theorem box30325_13_gram37_checked : box30325_13_gram37.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram37_run (by decide +kernel)

def box30325_13_gram35 : Tree 12 := .split 3 0xa2b5b3a7b2a6 6 10 (-40039918403696) box30325_13_gram36 box30325_13_gram37
private theorem box30325_13_gram35_checked : box30325_13_gram35.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box30325_13_gram35_run box30325_13_gram35_left_eq box30325_13_gram35_right_eq box30325_13_gram36_checked box30325_13_gram37_checked

def box30325_13_gram29 : Tree 12 := .split 0 0x0 10 11 (142481401950508) box30325_13_gram30 box30325_13_gram35
private theorem box30325_13_gram29_checked : box30325_13_gram29.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box30325_13_gram29_run box30325_13_gram29_left_eq box30325_13_gram29_right_eq box30325_13_gram30_checked box30325_13_gram35_checked

def box30325_13_gram23 : Tree 12 := .split 0 0x0 6 10 (-52397544705064) box30325_13_gram24 box30325_13_gram29
private theorem box30325_13_gram23_checked : box30325_13_gram23.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box30325_13_gram23_run box30325_13_gram23_left_eq box30325_13_gram23_right_eq box30325_13_gram24_checked box30325_13_gram29_checked

private def box30325_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_13_gram22_right.bind (run row30325Orientation.signs 20 0xa396a37693b13120a6b921b932a8b3a7a8b682b6b9a693a6b2a692a6a376a2b591b4a6b9b9a6b2a6))).map Grid.toRows)
private def box30325_13_gram38_run0 : Option (Grid 12) := box30325_13_gram38_run0Rows.map Grid.ofRows
private theorem box30325_13_gram38_run0_eq : (box30325_13_gram22_right.bind (run row30325Orientation.signs 20 0xa396a37693b13120a6b921b932a8b3a7a8b682b6b9a693a6b2a692a6a376a2b591b4a6b9b9a6b2a6)) = box30325_13_gram38_run0 := by decide +kernel

private theorem box30325_13_gram38_run : box30325_13_gram22_right.bind (run row30325Orientation.signs 20 0xa396a37693b13120a6b921b932a8b3a7a8b682b6b9a693a6b2a692a6a376a2b591b4a6b9b9a6b2a6) = box30325_13_gram38_run0 :=
  box30325_13_gram38_run0_eq

def box30325_13_gram38 : Tree 12 := .close 20 0xa396a37693b13120a6b921b932a8b3a7a8b682b6b9a693a6b2a692a6a376a2b591b4a6b9b9a6b2a6
private theorem box30325_13_gram38_checked : box30325_13_gram38.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box30325_13_gram38_run (by decide +kernel)

def box30325_13_gram22 : Tree 12 := .split 0 0x0 10 11 (164640929912196) box30325_13_gram23 box30325_13_gram38
private theorem box30325_13_gram22_checked : box30325_13_gram22.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box30325_13_gram22_run box30325_13_gram22_left_eq box30325_13_gram22_right_eq box30325_13_gram23_checked box30325_13_gram38_checked

def box30325_13_gram20 : Tree 12 := .split 2 0xa6b9b3a7 6 10 (-77112797307799) box30325_13_gram21 box30325_13_gram22
private theorem box30325_13_gram20_checked : box30325_13_gram20.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_13_gram20_run box30325_13_gram20_left_eq box30325_13_gram20_right_eq box30325_13_gram21_checked box30325_13_gram22_checked

def box30325_13_gram0 : Tree 12 := .split 8 0x60323260b37698b487636582a8626032 10 11 (120321873988820) box30325_13_gram1 box30325_13_gram20
private theorem box30325_13_gram0_checked : box30325_13_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_13_start = true :=
  Tree.checkToFrom_split_eq box30325_13_gram0_run box30325_13_gram0_left_eq box30325_13_gram0_right_eq box30325_13_gram1_checked box30325_13_gram20_checked

def box30325_13 : CoherenceTree 12 := .box box30325_13_gram0

theorem box30325_13_checked : box30325_13.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30325_13_gram0)
    box30325_13_start_eq box30325_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
