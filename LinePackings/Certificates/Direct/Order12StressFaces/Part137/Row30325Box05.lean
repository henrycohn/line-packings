module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30325_5_start : Option (Grid 12) := box30325_5_startRows.map Grid.ofRows
private theorem box30325_5_start_eq : (some (angleStart row30325Pattern row30325Cuts (205635062673177, 206004498580110))) = box30325_5_start := by decide +kernel

private def box30325_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_start.bind (run row30325Orientation.signs 4 0x326064b991b46582))).map Grid.toRows)
private def box30325_5_gram0_run0 : Option (Grid 12) := box30325_5_gram0_run0Rows.map Grid.ofRows
private theorem box30325_5_gram0_run0_eq : (box30325_5_start.bind (run row30325Orientation.signs 4 0x326064b991b46582)) = box30325_5_gram0_run0 := by decide +kernel

private theorem box30325_5_gram0_run : box30325_5_start.bind (run row30325Orientation.signs 4 0x326064b991b46582) = box30325_5_gram0_run0 :=
  box30325_5_gram0_run0_eq

private def box30325_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram0_run0 0 0 6 10 (-111810604827335) false).map Grid.toRows)
private def box30325_5_gram0_left : Option (Grid 12) := box30325_5_gram0_leftRows.map Grid.ofRows
private theorem box30325_5_gram0_left_eq : splitChild? row30325Orientation.signs box30325_5_gram0_run0 0 0 6 10 (-111810604827335) false = box30325_5_gram0_left := by decide +kernel

private def box30325_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram0_run0 0 0 6 10 (-111810604827335) true).map Grid.toRows)
private def box30325_5_gram0_right : Option (Grid 12) := box30325_5_gram0_rightRows.map Grid.ofRows
private theorem box30325_5_gram0_right_eq : splitChild? row30325Orientation.signs box30325_5_gram0_run0 0 0 6 10 (-111810604827335) true = box30325_5_gram0_right := by decide +kernel

private def box30325_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram0_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_5_gram1_run0 : Option (Grid 12) := box30325_5_gram1_run0Rows.map Grid.ofRows
private theorem box30325_5_gram1_run0_eq : (box30325_5_gram0_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_5_gram1_run0 := by decide +kernel

private theorem box30325_5_gram1_run : box30325_5_gram0_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_5_gram1_run0 :=
  box30325_5_gram1_run0_eq

def box30325_5_gram1 : Tree 12 := .close 1 0xa296
private theorem box30325_5_gram1_checked : box30325_5_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box30325_5_gram1_run (by decide +kernel)

private def box30325_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram0_right.bind (run row30325Orientation.signs 1 0x61a9))).map Grid.toRows)
private def box30325_5_gram2_run0 : Option (Grid 12) := box30325_5_gram2_run0Rows.map Grid.ofRows
private theorem box30325_5_gram2_run0_eq : (box30325_5_gram0_right.bind (run row30325Orientation.signs 1 0x61a9)) = box30325_5_gram2_run0 := by decide +kernel

private theorem box30325_5_gram2_run : box30325_5_gram0_right.bind (run row30325Orientation.signs 1 0x61a9) = box30325_5_gram2_run0 :=
  box30325_5_gram2_run0_eq

private def box30325_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram2_run0 0 0 10 11 (114756288986714) false).map Grid.toRows)
private def box30325_5_gram2_left : Option (Grid 12) := box30325_5_gram2_leftRows.map Grid.ofRows
private theorem box30325_5_gram2_left_eq : splitChild? row30325Orientation.signs box30325_5_gram2_run0 0 0 10 11 (114756288986714) false = box30325_5_gram2_left := by decide +kernel

private def box30325_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram2_run0 0 0 10 11 (114756288986714) true).map Grid.toRows)
private def box30325_5_gram2_right : Option (Grid 12) := box30325_5_gram2_rightRows.map Grid.ofRows
private theorem box30325_5_gram2_right_eq : splitChild? row30325Orientation.signs box30325_5_gram2_run0 0 0 10 11 (114756288986714) true = box30325_5_gram2_right := by decide +kernel

private def box30325_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram2_left.bind (run row30325Orientation.signs 8 0x71a575baba94a4b1ba94a491a1b9b2a5))).map Grid.toRows)
private def box30325_5_gram3_run0 : Option (Grid 12) := box30325_5_gram3_run0Rows.map Grid.ofRows
private theorem box30325_5_gram3_run0_eq : (box30325_5_gram2_left.bind (run row30325Orientation.signs 8 0x71a575baba94a4b1ba94a491a1b9b2a5)) = box30325_5_gram3_run0 := by decide +kernel

private theorem box30325_5_gram3_run : box30325_5_gram2_left.bind (run row30325Orientation.signs 8 0x71a575baba94a4b1ba94a491a1b9b2a5) = box30325_5_gram3_run0 :=
  box30325_5_gram3_run0_eq

private def box30325_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram3_run0 0 0 6 10 (-65397079532511) false).map Grid.toRows)
private def box30325_5_gram3_left : Option (Grid 12) := box30325_5_gram3_leftRows.map Grid.ofRows
private theorem box30325_5_gram3_left_eq : splitChild? row30325Orientation.signs box30325_5_gram3_run0 0 0 6 10 (-65397079532511) false = box30325_5_gram3_left := by decide +kernel

private def box30325_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram3_run0 0 0 6 10 (-65397079532511) true).map Grid.toRows)
private def box30325_5_gram3_right : Option (Grid 12) := box30325_5_gram3_rightRows.map Grid.ofRows
private theorem box30325_5_gram3_right_eq : splitChild? row30325Orientation.signs box30325_5_gram3_run0 0 0 6 10 (-65397079532511) true = box30325_5_gram3_right := by decide +kernel

private def box30325_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram3_left.bind (run row30325Orientation.signs 23 0x432121303120321042b63176217672b561b4619471636152b29172914251312071b921b964a997a692a672a665a2))).map Grid.toRows)
private def box30325_5_gram4_run0 : Option (Grid 12) := box30325_5_gram4_run0Rows.map Grid.ofRows
private theorem box30325_5_gram4_run0_eq : (box30325_5_gram3_left.bind (run row30325Orientation.signs 23 0x432121303120321042b63176217672b561b4619471636152b29172914251312071b921b964a997a692a672a665a2)) = box30325_5_gram4_run0 := by decide +kernel

private theorem box30325_5_gram4_run : box30325_5_gram3_left.bind (run row30325Orientation.signs 23 0x432121303120321042b63176217672b561b4619471636152b29172914251312071b921b964a997a692a672a665a2) = box30325_5_gram4_run0 :=
  box30325_5_gram4_run0_eq

def box30325_5_gram4 : Tree 12 := .close 23 0x432121303120321042b63176217672b561b4619471636152b29172914251312071b921b964a997a692a672a665a2
private theorem box30325_5_gram4_checked : box30325_5_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30325_5_gram4_run (by decide +kernel)

private def box30325_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram3_right.bind (run row30325Orientation.signs 15 0x63212130321031b7617371636152312021b961a9b3a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_5_gram5_run0 : Option (Grid 12) := box30325_5_gram5_run0Rows.map Grid.ofRows
private theorem box30325_5_gram5_run0_eq : (box30325_5_gram3_right.bind (run row30325Orientation.signs 15 0x63212130321031b7617371636152312021b961a9b3a6b2a692a632a6a376)) = box30325_5_gram5_run0 := by decide +kernel

private theorem box30325_5_gram5_run : box30325_5_gram3_right.bind (run row30325Orientation.signs 15 0x63212130321031b7617371636152312021b961a9b3a6b2a692a632a6a376) = box30325_5_gram5_run0 :=
  box30325_5_gram5_run0_eq

def box30325_5_gram5 : Tree 12 := .close 15 0x63212130321031b7617371636152312021b961a9b3a6b2a692a632a6a376
private theorem box30325_5_gram5_checked : box30325_5_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box30325_5_gram5_run (by decide +kernel)

def box30325_5_gram3 : Tree 12 := .split 8 0x71a575baba94a4b1ba94a491a1b9b2a5 6 10 (-65397079532511) box30325_5_gram4 box30325_5_gram5
private theorem box30325_5_gram3_checked : box30325_5_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box30325_5_gram3_run box30325_5_gram3_left_eq box30325_5_gram3_right_eq box30325_5_gram4_checked box30325_5_gram5_checked

private def box30325_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box30325_5_gram6_run0 : Option (Grid 12) := box30325_5_gram6_run0Rows.map Grid.ofRows
private theorem box30325_5_gram6_run0_eq : (box30325_5_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7)) = box30325_5_gram6_run0 := by decide +kernel

private theorem box30325_5_gram6_run : box30325_5_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7) = box30325_5_gram6_run0 :=
  box30325_5_gram6_run0_eq

private def box30325_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram6_run0 0 0 6 10 (-65397079532511) false).map Grid.toRows)
private def box30325_5_gram6_left : Option (Grid 12) := box30325_5_gram6_leftRows.map Grid.ofRows
private theorem box30325_5_gram6_left_eq : splitChild? row30325Orientation.signs box30325_5_gram6_run0 0 0 6 10 (-65397079532511) false = box30325_5_gram6_left := by decide +kernel

private def box30325_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram6_run0 0 0 6 10 (-65397079532511) true).map Grid.toRows)
private def box30325_5_gram6_right : Option (Grid 12) := box30325_5_gram6_rightRows.map Grid.ofRows
private theorem box30325_5_gram6_right_eq : splitChild? row30325Orientation.signs box30325_5_gram6_run0 0 0 6 10 (-65397079532511) true = box30325_5_gram6_right := by decide +kernel

private def box30325_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram6_left.bind (run row30325Orientation.signs 23 0x321031b932a8a3b7b3a7a382b3913120321031b921b992a6a8969376a2b59862312021b997a6b2a692a6ba86a862))).map Grid.toRows)
private def box30325_5_gram7_run0 : Option (Grid 12) := box30325_5_gram7_run0Rows.map Grid.ofRows
private theorem box30325_5_gram7_run0_eq : (box30325_5_gram6_left.bind (run row30325Orientation.signs 23 0x321031b932a8a3b7b3a7a382b3913120321031b921b992a6a8969376a2b59862312021b997a6b2a692a6ba86a862)) = box30325_5_gram7_run0 := by decide +kernel

private theorem box30325_5_gram7_run : box30325_5_gram6_left.bind (run row30325Orientation.signs 23 0x321031b932a8a3b7b3a7a382b3913120321031b921b992a6a8969376a2b59862312021b997a6b2a692a6ba86a862) = box30325_5_gram7_run0 :=
  box30325_5_gram7_run0_eq

def box30325_5_gram7 : Tree 12 := .close 23 0x321031b932a8a3b7b3a7a382b3913120321031b921b992a6a8969376a2b59862312021b997a6b2a692a6ba86a862
private theorem box30325_5_gram7_checked : box30325_5_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box30325_5_gram7_run (by decide +kernel)

private def box30325_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram6_right.bind (run row30325Orientation.signs 14 0xb39171309376a163706361526032312021b997a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_5_gram8_run0 : Option (Grid 12) := box30325_5_gram8_run0Rows.map Grid.ofRows
private theorem box30325_5_gram8_run0_eq : (box30325_5_gram6_right.bind (run row30325Orientation.signs 14 0xb39171309376a163706361526032312021b997a6b2a692a632a6a376)) = box30325_5_gram8_run0 := by decide +kernel

private theorem box30325_5_gram8_run : box30325_5_gram6_right.bind (run row30325Orientation.signs 14 0xb39171309376a163706361526032312021b997a6b2a692a632a6a376) = box30325_5_gram8_run0 :=
  box30325_5_gram8_run0_eq

private def box30325_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram8_run0 0 0 10 11 (160380393783412) false).map Grid.toRows)
private def box30325_5_gram8_left : Option (Grid 12) := box30325_5_gram8_leftRows.map Grid.ofRows
private theorem box30325_5_gram8_left_eq : splitChild? row30325Orientation.signs box30325_5_gram8_run0 0 0 10 11 (160380393783412) false = box30325_5_gram8_left := by decide +kernel

private def box30325_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_5_gram8_run0 0 0 10 11 (160380393783412) true).map Grid.toRows)
private def box30325_5_gram8_right : Option (Grid 12) := box30325_5_gram8_rightRows.map Grid.ofRows
private theorem box30325_5_gram8_right_eq : splitChild? row30325Orientation.signs box30325_5_gram8_run0 0 0 10 11 (160380393783412) true = box30325_5_gram8_right := by decide +kernel

private def box30325_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram8_left.bind (run row30325Orientation.signs 32 0x632121303120321061ba61a963b8a1b731b721b6b1a571a5a19591b47163615295b17591b391b2912130312071ba21b961a9a1b731b732a6b1a571a5a19591b4a1637163615295b1b39175ba21b9a3b7b1a5))).map Grid.toRows)
private def box30325_5_gram9_run0 : Option (Grid 12) := box30325_5_gram9_run0Rows.map Grid.ofRows
private theorem box30325_5_gram9_run0_eq : (box30325_5_gram8_left.bind (run row30325Orientation.signs 32 0x632121303120321061ba61a963b8a1b731b721b6b1a571a5a19591b47163615295b17591b391b2912130312071ba21b961a9a1b731b732a6b1a571a5a19591b4a1637163615295b1b39175ba21b9a3b7b1a5)) = box30325_5_gram9_run0 := by decide +kernel

private def box30325_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram9_run0.bind (run row30325Orientation.signs 9 0x632121303120321061ba61a963b8a1b731b7))).map Grid.toRows)
private def box30325_5_gram9_run32 : Option (Grid 12) := box30325_5_gram9_run32Rows.map Grid.ofRows
private theorem box30325_5_gram9_run32_eq : (box30325_5_gram9_run0.bind (run row30325Orientation.signs 9 0x632121303120321061ba61a963b8a1b731b7)) = box30325_5_gram9_run32 := by decide +kernel

private theorem box30325_5_gram9_run : box30325_5_gram8_left.bind (run row30325Orientation.signs 41 0x632121303120321061ba61a963b8a1b731b721b6b1a571a5a19591b47163615295b17591b391b2912130312071ba21b961a9a1b731b732a6b1a571a5a19591b4a1637163615295b1b39175ba21b9a3b7b1a5) = box30325_5_gram9_run32 :=
  run_from_eq row30325Orientation.signs 32 9 0x632121303120321061ba61a963b8a1b731b721b6b1a571a5a19591b47163615295b17591b391b2912130312071ba21b961a9a1b731b732a6b1a571a5a19591b4a1637163615295b1b39175ba21b9a3b7b1a5 box30325_5_gram9_run0_eq (box30325_5_gram9_run32_eq)

def box30325_5_gram9 : Tree 12 := .close 41 0x632121303120321061ba61a963b8a1b731b721b6b1a571a5a19591b47163615295b17591b391b2912130312071ba21b961a9a1b731b732a6b1a571a5a19591b4a1637163615295b1b39175ba21b9a3b7b1a5
private theorem box30325_5_gram9_checked : box30325_5_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box30325_5_gram9_run (by decide +kernel)

private def box30325_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_5_gram8_right.bind (run row30325Orientation.signs 13 0x61b361a36152b3912130312093ba31b921b963b8a3b7b3a7b2a6))).map Grid.toRows)
private def box30325_5_gram10_run0 : Option (Grid 12) := box30325_5_gram10_run0Rows.map Grid.ofRows
private theorem box30325_5_gram10_run0_eq : (box30325_5_gram8_right.bind (run row30325Orientation.signs 13 0x61b361a36152b3912130312093ba31b921b963b8a3b7b3a7b2a6)) = box30325_5_gram10_run0 := by decide +kernel

private theorem box30325_5_gram10_run : box30325_5_gram8_right.bind (run row30325Orientation.signs 13 0x61b361a36152b3912130312093ba31b921b963b8a3b7b3a7b2a6) = box30325_5_gram10_run0 :=
  box30325_5_gram10_run0_eq

def box30325_5_gram10 : Tree 12 := .close 13 0x61b361a36152b3912130312093ba31b921b963b8a3b7b3a7b2a6
private theorem box30325_5_gram10_checked : box30325_5_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box30325_5_gram10_run (by decide +kernel)

def box30325_5_gram8 : Tree 12 := .split 14 0xb39171309376a163706361526032312021b997a6b2a692a632a6a376 10 11 (160380393783412) box30325_5_gram9 box30325_5_gram10
private theorem box30325_5_gram8_checked : box30325_5_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box30325_5_gram8_run box30325_5_gram8_left_eq box30325_5_gram8_right_eq box30325_5_gram9_checked box30325_5_gram10_checked

def box30325_5_gram6 : Tree 12 := .split 1 0xb3a7 6 10 (-65397079532511) box30325_5_gram7 box30325_5_gram8
private theorem box30325_5_gram6_checked : box30325_5_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30325_5_gram6_run box30325_5_gram6_left_eq box30325_5_gram6_right_eq box30325_5_gram7_checked box30325_5_gram8_checked

def box30325_5_gram2 : Tree 12 := .split 1 0x61a9 10 11 (114756288986714) box30325_5_gram3 box30325_5_gram6
private theorem box30325_5_gram2_checked : box30325_5_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_5_gram2_run box30325_5_gram2_left_eq box30325_5_gram2_right_eq box30325_5_gram3_checked box30325_5_gram6_checked

def box30325_5_gram0 : Tree 12 := .split 4 0x326064b991b46582 6 10 (-111810604827335) box30325_5_gram1 box30325_5_gram2
private theorem box30325_5_gram0_checked : box30325_5_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_5_start = true :=
  Tree.checkToFrom_split_eq box30325_5_gram0_run box30325_5_gram0_left_eq box30325_5_gram0_right_eq box30325_5_gram1_checked box30325_5_gram2_checked

def box30325_5 : CoherenceTree 12 := .box box30325_5_gram0

theorem box30325_5_checked : box30325_5.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30325_5_gram0)
    box30325_5_start_eq box30325_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
