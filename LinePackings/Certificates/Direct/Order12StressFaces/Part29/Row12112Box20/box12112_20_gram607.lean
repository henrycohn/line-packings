module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram606_left.bind (run row12112Orientation.signs 2 0x50636032))).map Grid.toRows)
private def box12112_20_gram607_run0 : Option (Grid 12) := box12112_20_gram607_run0Rows.map Grid.ofRows
private theorem box12112_20_gram607_run0_eq : (box12112_20_gram606_left.bind (run row12112Orientation.signs 2 0x50636032)) = box12112_20_gram607_run0 := by decide +kernel

private theorem box12112_20_gram607_run : box12112_20_gram606_left.bind (run row12112Orientation.signs 2 0x50636032) = box12112_20_gram607_run0 :=
  box12112_20_gram607_run0_eq

private def box12112_20_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram607_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram607_left : Option (Grid 12) := box12112_20_gram607_leftRows.map Grid.ofRows
private theorem box12112_20_gram607_left_eq : splitChild? row12112Orientation.signs box12112_20_gram607_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram607_left := by decide +kernel

private def box12112_20_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram607_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram607_right : Option (Grid 12) := box12112_20_gram607_rightRows.map Grid.ofRows
private theorem box12112_20_gram607_right_eq : splitChild? row12112Orientation.signs box12112_20_gram607_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram607_right := by decide +kernel

private def box12112_20_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram607_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_20_gram608_run0 : Option (Grid 12) := box12112_20_gram608_run0Rows.map Grid.ofRows
private theorem box12112_20_gram608_run0_eq : (box12112_20_gram607_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_20_gram608_run0 := by decide +kernel

private theorem box12112_20_gram608_run : box12112_20_gram607_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_20_gram608_run0 :=
  box12112_20_gram608_run0_eq

private def box12112_20_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram608_run0 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram608_left : Option (Grid 12) := box12112_20_gram608_leftRows.map Grid.ofRows
private theorem box12112_20_gram608_left_eq : splitChild? row12112Orientation.signs box12112_20_gram608_run0 0 0 2 3 (64440156103779) false = box12112_20_gram608_left := by decide +kernel

private def box12112_20_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram608_run0 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram608_right : Option (Grid 12) := box12112_20_gram608_rightRows.map Grid.ofRows
private theorem box12112_20_gram608_right_eq : splitChild? row12112Orientation.signs box12112_20_gram608_run0 0 0 2 3 (64440156103779) true = box12112_20_gram608_right := by decide +kernel

private def box12112_20_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram608_left.bind (run row12112Orientation.signs 32 0xa152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132b321b1a5b563b263b372b321b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130))).map Grid.toRows)
private def box12112_20_gram609_run0 : Option (Grid 12) := box12112_20_gram609_run0Rows.map Grid.ofRows
private theorem box12112_20_gram609_run0_eq : (box12112_20_gram608_left.bind (run row12112Orientation.signs 32 0xa152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132b321b1a5b563b263b372b321b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130)) = box12112_20_gram609_run0 := by decide +kernel

private def box12112_20_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram609_run0.bind (run row12112Orientation.signs 24 0xa152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132b321b1a5b563b263b372b321b1a5b563))).map Grid.toRows)
private def box12112_20_gram609_run32 : Option (Grid 12) := box12112_20_gram609_run32Rows.map Grid.ofRows
private theorem box12112_20_gram609_run32_eq : (box12112_20_gram609_run0.bind (run row12112Orientation.signs 24 0xa152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132b321b1a5b563b263b372b321b1a5b563)) = box12112_20_gram609_run32 := by decide +kernel

private theorem box12112_20_gram609_run : box12112_20_gram608_left.bind (run row12112Orientation.signs 56 0xa152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132b321b1a5b563b263b372b321b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130) = box12112_20_gram609_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132b321b1a5b563b263b372b321b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130 box12112_20_gram609_run0_eq (box12112_20_gram609_run32_eq)

private def box12112_20_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram609_run32 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram609_left : Option (Grid 12) := box12112_20_gram609_leftRows.map Grid.ofRows
private theorem box12112_20_gram609_left_eq : splitChild? row12112Orientation.signs box12112_20_gram609_run32 0 0 3 6 (29467159600769) false = box12112_20_gram609_left := by decide +kernel

private def box12112_20_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram609_run32 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram609_right : Option (Grid 12) := box12112_20_gram609_rightRows.map Grid.ofRows
private theorem box12112_20_gram609_right_eq : splitChild? row12112Orientation.signs box12112_20_gram609_run32 0 0 3 6 (29467159600769) true = box12112_20_gram609_right := by decide +kernel

private def box12112_20_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram609_left.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5a194b563b372a152a2b1a941b321b1a59183b563b2639362a1526532a2b1))).map Grid.toRows)
private def box12112_20_gram610_run0 : Option (Grid 12) := box12112_20_gram610_run0Rows.map Grid.ofRows
private theorem box12112_20_gram610_run0_eq : (box12112_20_gram609_left.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5a194b563b372a152a2b1a941b321b1a59183b563b2639362a1526532a2b1)) = box12112_20_gram610_run0 := by decide +kernel

private theorem box12112_20_gram610_run : box12112_20_gram609_left.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5a194b563b372a152a2b1a941b321b1a59183b563b2639362a1526532a2b1) = box12112_20_gram610_run0 :=
  box12112_20_gram610_run0_eq

def box12112_20_gram610 : Tree 12 := .close 21 0xb1a2a152a2b1a25151bab1a5a194b563b372a152a2b1a941b321b1a59183b563b2639362a1526532a2b1
private theorem box12112_20_gram610_checked : box12112_20_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram609_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram610_run (by decide +kernel)

private def box12112_20_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram609_right.bind (run row12112Orientation.signs 11 0x51bab1a5b563b372a152a2b1b321b1a5b563b2636532))).map Grid.toRows)
private def box12112_20_gram611_run0 : Option (Grid 12) := box12112_20_gram611_run0Rows.map Grid.ofRows
private theorem box12112_20_gram611_run0_eq : (box12112_20_gram609_right.bind (run row12112Orientation.signs 11 0x51bab1a5b563b372a152a2b1b321b1a5b563b2636532)) = box12112_20_gram611_run0 := by decide +kernel

private theorem box12112_20_gram611_run : box12112_20_gram609_right.bind (run row12112Orientation.signs 11 0x51bab1a5b563b372a152a2b1b321b1a5b563b2636532) = box12112_20_gram611_run0 :=
  box12112_20_gram611_run0_eq

def box12112_20_gram611 : Tree 12 := .close 11 0x51bab1a5b563b372a152a2b1b321b1a5b563b2636532
private theorem box12112_20_gram611_checked : box12112_20_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram609_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram611_run (by decide +kernel)

def box12112_20_gram609 : Tree 12 := .split 56 0xa152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b132b321b1a5b563b263b372b321b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132513292712130 3 6 (29467159600769) box12112_20_gram610 box12112_20_gram611
private theorem box12112_20_gram609_checked : box12112_20_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram608_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram609_run box12112_20_gram609_left_eq box12112_20_gram609_right_eq box12112_20_gram610_checked box12112_20_gram611_checked

private def box12112_20_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram608_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram612_run0 : Option (Grid 12) := box12112_20_gram612_run0Rows.map Grid.ofRows
private theorem box12112_20_gram612_run0_eq : (box12112_20_gram608_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram612_run0 := by decide +kernel

private theorem box12112_20_gram612_run : box12112_20_gram608_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram612_run0 :=
  box12112_20_gram612_run0_eq

def box12112_20_gram612 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram612_checked : box12112_20_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram608_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram612_run (by decide +kernel)

def box12112_20_gram608 : Tree 12 := .split 3 0x728575217283 2 3 (64440156103779) box12112_20_gram609 box12112_20_gram612
private theorem box12112_20_gram608_checked : box12112_20_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram607_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram608_run box12112_20_gram608_left_eq box12112_20_gram608_right_eq box12112_20_gram609_checked box12112_20_gram612_checked

private theorem box12112_20_gram613_run : box12112_20_gram607_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram607_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram607_right

private def box12112_20_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram607_right 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram613_left : Option (Grid 12) := box12112_20_gram613_leftRows.map Grid.ofRows
private theorem box12112_20_gram613_left_eq : splitChild? row12112Orientation.signs box12112_20_gram607_right 0 0 2 3 (64440156103779) false = box12112_20_gram613_left := by decide +kernel

private def box12112_20_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram607_right 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram613_right : Option (Grid 12) := box12112_20_gram613_rightRows.map Grid.ofRows
private theorem box12112_20_gram613_right_eq : splitChild? row12112Orientation.signs box12112_20_gram607_right 0 0 2 3 (64440156103779) true = box12112_20_gram613_right := by decide +kernel

private def box12112_20_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram613_left.bind (run row12112Orientation.signs 8 0x72857521728575217285b16251322130))).map Grid.toRows)
private def box12112_20_gram614_run0 : Option (Grid 12) := box12112_20_gram614_run0Rows.map Grid.ofRows
private theorem box12112_20_gram614_run0_eq : (box12112_20_gram613_left.bind (run row12112Orientation.signs 8 0x72857521728575217285b16251322130)) = box12112_20_gram614_run0 := by decide +kernel

private theorem box12112_20_gram614_run : box12112_20_gram613_left.bind (run row12112Orientation.signs 8 0x72857521728575217285b16251322130) = box12112_20_gram614_run0 :=
  box12112_20_gram614_run0_eq

private def box12112_20_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram614_run0 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram614_left : Option (Grid 12) := box12112_20_gram614_leftRows.map Grid.ofRows
private theorem box12112_20_gram614_left_eq : splitChild? row12112Orientation.signs box12112_20_gram614_run0 0 0 3 6 (29467159600769) false = box12112_20_gram614_left := by decide +kernel

private def box12112_20_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram614_run0 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram614_right : Option (Grid 12) := box12112_20_gram614_rightRows.map Grid.ofRows
private theorem box12112_20_gram614_right_eq : splitChild? row12112Orientation.signs box12112_20_gram614_run0 0 0 3 6 (29467159600769) true = box12112_20_gram614_right := by decide +kernel

private def box12112_20_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram614_left.bind (run row12112Orientation.signs 3 0xb26365326132))).map Grid.toRows)
private def box12112_20_gram615_run0 : Option (Grid 12) := box12112_20_gram615_run0Rows.map Grid.ofRows
private theorem box12112_20_gram615_run0_eq : (box12112_20_gram614_left.bind (run row12112Orientation.signs 3 0xb26365326132)) = box12112_20_gram615_run0 := by decide +kernel

private theorem box12112_20_gram615_run : box12112_20_gram614_left.bind (run row12112Orientation.signs 3 0xb26365326132) = box12112_20_gram615_run0 :=
  box12112_20_gram615_run0_eq

private def box12112_20_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram615_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram615_left : Option (Grid 12) := box12112_20_gram615_leftRows.map Grid.ofRows
private theorem box12112_20_gram615_left_eq : splitChild? row12112Orientation.signs box12112_20_gram615_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram615_left := by decide +kernel

private def box12112_20_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram615_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram615_right : Option (Grid 12) := box12112_20_gram615_rightRows.map Grid.ofRows
private theorem box12112_20_gram615_right_eq : splitChild? row12112Orientation.signs box12112_20_gram615_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram615_right := by decide +kernel

private def box12112_20_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram615_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a5a1949183b563b263b3729362b13271327285b263b3727521b263b3727285b263b37271329271752172859183b263b37293627532713292717285752172857283718381528132))).map Grid.toRows)
private def box12112_20_gram616_run0 : Option (Grid 12) := box12112_20_gram616_run0Rows.map Grid.ofRows
private theorem box12112_20_gram616_run0_eq : (box12112_20_gram615_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a5a1949183b563b263b3729362b13271327285b263b3727521b263b3727285b263b37271329271752172859183b263b37293627532713292717285752172857283718381528132)) = box12112_20_gram616_run0 := by decide +kernel

private def box12112_20_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram616_run0.bind (run row12112Orientation.signs 22 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a5a1949183b563))).map Grid.toRows)
private def box12112_20_gram616_run32 : Option (Grid 12) := box12112_20_gram616_run32Rows.map Grid.ofRows
private theorem box12112_20_gram616_run32_eq : (box12112_20_gram616_run0.bind (run row12112Orientation.signs 22 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a5a1949183b563)) = box12112_20_gram616_run32 := by decide +kernel

private theorem box12112_20_gram616_run : box12112_20_gram615_left.bind (run row12112Orientation.signs 54 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a5a1949183b563b263b3729362b13271327285b263b3727521b263b3727285b263b37271329271752172859183b263b37293627532713292717285752172857283718381528132) = box12112_20_gram616_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a5a1949183b563b263b3729362b13271327285b263b3727521b263b3727285b263b37271329271752172859183b263b37293627532713292717285752172857283718381528132 box12112_20_gram616_run0_eq (box12112_20_gram616_run32_eq)

def box12112_20_gram616 : Tree 12 := .close 54 0xa1b2b1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b321b1a5a1949183b563b263b3729362b13271327285b263b3727521b263b3727285b263b37271329271752172859183b263b37293627532713292717285752172857283718381528132
private theorem box12112_20_gram616_checked : box12112_20_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram615_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram616_run (by decide +kernel)

private def box12112_20_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram615_right.bind (run row12112Orientation.signs 32 0xb196b986918691a486b3b983b873b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b1729362b1329271b2638063b372a05286326532813271325132503272835382508286528152))).map Grid.toRows)
private def box12112_20_gram617_run0 : Option (Grid 12) := box12112_20_gram617_run0Rows.map Grid.ofRows
private theorem box12112_20_gram617_run0_eq : (box12112_20_gram615_right.bind (run row12112Orientation.signs 32 0xb196b986918691a486b3b983b873b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b1729362b1329271b2638063b372a05286326532813271325132503272835382508286528152)) = box12112_20_gram617_run0 := by decide +kernel

private def box12112_20_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram617_run0.bind (run row12112Orientation.signs 10 0xb196b986918691a486b3b983b873b372a152a2b1))).map Grid.toRows)
private def box12112_20_gram617_run32 : Option (Grid 12) := box12112_20_gram617_run32Rows.map Grid.ofRows
private theorem box12112_20_gram617_run32_eq : (box12112_20_gram617_run0.bind (run row12112Orientation.signs 10 0xb196b986918691a486b3b983b873b372a152a2b1)) = box12112_20_gram617_run32 := by decide +kernel

private theorem box12112_20_gram617_run : box12112_20_gram615_right.bind (run row12112Orientation.signs 42 0xb196b986918691a486b3b983b873b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b1729362b1329271b2638063b372a05286326532813271325132503272835382508286528152) = box12112_20_gram617_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb196b986918691a486b3b983b873b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b1729362b1329271b2638063b372a05286326532813271325132503272835382508286528152 box12112_20_gram617_run0_eq (box12112_20_gram617_run32_eq)

def box12112_20_gram617 : Tree 12 := .close 42 0xb196b986918691a486b3b983b873b372a152a2b1b321a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b1729362b1329271b2638063b372a05286326532813271325132503272835382508286528152
private theorem box12112_20_gram617_checked : box12112_20_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram615_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram617_run (by decide +kernel)

def box12112_20_gram615 : Tree 12 := .split 3 0xb26365326132 2 8 (-127490167093845) box12112_20_gram616 box12112_20_gram617
private theorem box12112_20_gram615_checked : box12112_20_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram614_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram615_run box12112_20_gram615_left_eq box12112_20_gram615_right_eq box12112_20_gram616_checked box12112_20_gram617_checked

private def box12112_20_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram614_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372728575637683b26365326132))).map Grid.toRows)
private def box12112_20_gram618_run0 : Option (Grid 12) := box12112_20_gram618_run0Rows.map Grid.ofRows
private theorem box12112_20_gram618_run0_eq : (box12112_20_gram614_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372728575637683b26365326132)) = box12112_20_gram618_run0 := by decide +kernel

private theorem box12112_20_gram618_run : box12112_20_gram614_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372728575637683b26365326132) = box12112_20_gram618_run0 :=
  box12112_20_gram618_run0_eq

private def box12112_20_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram618_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram618_left : Option (Grid 12) := box12112_20_gram618_leftRows.map Grid.ofRows
private theorem box12112_20_gram618_left_eq : splitChild? row12112Orientation.signs box12112_20_gram618_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram618_left := by decide +kernel

private def box12112_20_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram618_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram618_right : Option (Grid 12) := box12112_20_gram618_rightRows.map Grid.ofRows
private theorem box12112_20_gram618_right_eq : splitChild? row12112Orientation.signs box12112_20_gram618_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram618_right := by decide +kernel

private def box12112_20_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram618_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b3729362b132927172859183b263b37275217285b263b37293627532713292717285b263b3727521728572837183b263b37281528132))).map Grid.toRows)
private def box12112_20_gram619_run0 : Option (Grid 12) := box12112_20_gram619_run0Rows.map Grid.ofRows
private theorem box12112_20_gram619_run0_eq : (box12112_20_gram618_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b3729362b132927172859183b263b37275217285b263b37293627532713292717285b263b3727521728572837183b263b37281528132)) = box12112_20_gram619_run0 := by decide +kernel

private def box12112_20_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram619_run0.bind (run row12112Orientation.signs 14 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b321))).map Grid.toRows)
private def box12112_20_gram619_run32 : Option (Grid 12) := box12112_20_gram619_run32Rows.map Grid.ofRows
private theorem box12112_20_gram619_run32_eq : (box12112_20_gram619_run0.bind (run row12112Orientation.signs 14 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b321)) = box12112_20_gram619_run32 := by decide +kernel

private theorem box12112_20_gram619_run : box12112_20_gram618_left.bind (run row12112Orientation.signs 46 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b3729362b132927172859183b263b37275217285b263b37293627532713292717285b263b3727521728572837183b263b37281528132) = box12112_20_gram619_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b3729362b132927172859183b263b37275217285b263b37293627532713292717285b263b3727521728572837183b263b37281528132 box12112_20_gram619_run0_eq (box12112_20_gram619_run32_eq)

def box12112_20_gram619 : Tree 12 := .close 46 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b3729362b132927172859183b263b37275217285b263b37293627532713292717285b263b3727521728572837183b263b37281528132
private theorem box12112_20_gram619_checked : box12112_20_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram618_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram619_run (by decide +kernel)

private def box12112_20_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram618_right.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b263b3726532b13251325386a194b2639182b372863265328132713292717283538286528152))).map Grid.toRows)
private def box12112_20_gram620_run0 : Option (Grid 12) := box12112_20_gram620_run0Rows.map Grid.ofRows
private theorem box12112_20_gram620_run0_eq : (box12112_20_gram618_right.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b263b3726532b13251325386a194b2639182b372863265328132713292717283538286528152)) = box12112_20_gram620_run0 := by decide +kernel

private theorem box12112_20_gram620_run : box12112_20_gram618_right.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b263b3726532b13251325386a194b2639182b372863265328132713292717283538286528152) = box12112_20_gram620_run0 :=
  box12112_20_gram620_run0_eq

def box12112_20_gram620 : Tree 12 := .close 22 0x21b7b1a5b563b263b3726532b13251325386a194b2639182b372863265328132713292717283538286528152
private theorem box12112_20_gram620_checked : box12112_20_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram618_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram620_run (by decide +kernel)

def box12112_20_gram618 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372728575637683b26365326132 2 8 (-127490167093845) box12112_20_gram619 box12112_20_gram620
private theorem box12112_20_gram618_checked : box12112_20_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram614_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram618_run box12112_20_gram618_left_eq box12112_20_gram618_right_eq box12112_20_gram619_checked box12112_20_gram620_checked

def box12112_20_gram614 : Tree 12 := .split 8 0x72857521728575217285b16251322130 3 6 (29467159600769) box12112_20_gram615 box12112_20_gram618
private theorem box12112_20_gram614_checked : box12112_20_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram613_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram614_run box12112_20_gram614_left_eq box12112_20_gram614_right_eq box12112_20_gram615_checked box12112_20_gram618_checked

private def box12112_20_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram613_right.bind (run row12112Orientation.signs 15 0x72859271752172857521728371834253b162815281326132513250322130))).map Grid.toRows)
private def box12112_20_gram621_run0 : Option (Grid 12) := box12112_20_gram621_run0Rows.map Grid.ofRows
private theorem box12112_20_gram621_run0_eq : (box12112_20_gram613_right.bind (run row12112Orientation.signs 15 0x72859271752172857521728371834253b162815281326132513250322130)) = box12112_20_gram621_run0 := by decide +kernel

private theorem box12112_20_gram621_run : box12112_20_gram613_right.bind (run row12112Orientation.signs 15 0x72859271752172857521728371834253b162815281326132513250322130) = box12112_20_gram621_run0 :=
  box12112_20_gram621_run0_eq

private def box12112_20_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram621_run0 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram621_left : Option (Grid 12) := box12112_20_gram621_leftRows.map Grid.ofRows
private theorem box12112_20_gram621_left_eq : splitChild? row12112Orientation.signs box12112_20_gram621_run0 0 0 3 6 (29467159600769) false = box12112_20_gram621_left := by decide +kernel

private def box12112_20_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram621_run0 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram621_right : Option (Grid 12) := box12112_20_gram621_rightRows.map Grid.ofRows
private theorem box12112_20_gram621_right_eq : splitChild? row12112Orientation.signs box12112_20_gram621_run0 0 0 3 6 (29467159600769) true = box12112_20_gram621_right := by decide +kernel

private def box12112_20_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram621_left.bind (run row12112Orientation.signs 14 0x40318690439190717063a19476839183867393629062863261326032))).map Grid.toRows)
private def box12112_20_gram622_run0 : Option (Grid 12) := box12112_20_gram622_run0Rows.map Grid.ofRows
private theorem box12112_20_gram622_run0_eq : (box12112_20_gram621_left.bind (run row12112Orientation.signs 14 0x40318690439190717063a19476839183867393629062863261326032)) = box12112_20_gram622_run0 := by decide +kernel

private theorem box12112_20_gram622_run : box12112_20_gram621_left.bind (run row12112Orientation.signs 14 0x40318690439190717063a19476839183867393629062863261326032) = box12112_20_gram622_run0 :=
  box12112_20_gram622_run0_eq

private def box12112_20_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram622_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram622_left : Option (Grid 12) := box12112_20_gram622_leftRows.map Grid.ofRows
private theorem box12112_20_gram622_left_eq : splitChild? row12112Orientation.signs box12112_20_gram622_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram622_left := by decide +kernel

private def box12112_20_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram622_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram622_right : Option (Grid 12) := box12112_20_gram622_rightRows.map Grid.ofRows
private theorem box12112_20_gram622_right_eq : splitChild? row12112Orientation.signs box12112_20_gram622_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram622_right := by decide +kernel

private def box12112_20_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram622_left.bind (run row12112Orientation.signs 20 0x84618621648061988196819391838692936284919271928672857283918371838152805286328132))).map Grid.toRows)
private def box12112_20_gram623_run0 : Option (Grid 12) := box12112_20_gram623_run0Rows.map Grid.ofRows
private theorem box12112_20_gram623_run0_eq : (box12112_20_gram622_left.bind (run row12112Orientation.signs 20 0x84618621648061988196819391838692936284919271928672857283918371838152805286328132)) = box12112_20_gram623_run0 := by decide +kernel

private theorem box12112_20_gram623_run : box12112_20_gram622_left.bind (run row12112Orientation.signs 20 0x84618621648061988196819391838692936284919271928672857283918371838152805286328132) = box12112_20_gram623_run0 :=
  box12112_20_gram623_run0_eq

def box12112_20_gram623 : Tree 12 := .close 20 0x84618621648061988196819391838692936284919271928672857283918371838152805286328132
private theorem box12112_20_gram623_checked : box12112_20_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram622_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram623_run (by decide +kernel)

private def box12112_20_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram622_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285b372752172857183b2638152))).map Grid.toRows)
private def box12112_20_gram624_run0 : Option (Grid 12) := box12112_20_gram624_run0Rows.map Grid.ofRows
private theorem box12112_20_gram624_run0_eq : (box12112_20_gram622_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285b372752172857183b2638152)) = box12112_20_gram624_run0 := by decide +kernel

private theorem box12112_20_gram624_run : box12112_20_gram622_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285b372752172857183b2638152) = box12112_20_gram624_run0 :=
  box12112_20_gram624_run0_eq

private def box12112_20_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram624_run0 0 0 2 3 (71112562310367) false).map Grid.toRows)
private def box12112_20_gram624_left : Option (Grid 12) := box12112_20_gram624_leftRows.map Grid.ofRows
private theorem box12112_20_gram624_left_eq : splitChild? row12112Orientation.signs box12112_20_gram624_run0 0 0 2 3 (71112562310367) false = box12112_20_gram624_left := by decide +kernel

private def box12112_20_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram624_run0 0 0 2 3 (71112562310367) true).map Grid.toRows)
private def box12112_20_gram624_right : Option (Grid 12) := box12112_20_gram624_rightRows.map Grid.ofRows
private theorem box12112_20_gram624_right_eq : splitChild? row12112Orientation.signs box12112_20_gram624_run0 0 0 2 3 (71112562310367) true = box12112_20_gram624_right := by decide +kernel

private def box12112_20_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram624_left.bind (run row12112Orientation.signs 10 0xb1a5b563b372b1726532713251327283b2635382))).map Grid.toRows)
private def box12112_20_gram625_run0 : Option (Grid 12) := box12112_20_gram625_run0Rows.map Grid.ofRows
private theorem box12112_20_gram625_run0_eq : (box12112_20_gram624_left.bind (run row12112Orientation.signs 10 0xb1a5b563b372b1726532713251327283b2635382)) = box12112_20_gram625_run0 := by decide +kernel

private theorem box12112_20_gram625_run : box12112_20_gram624_left.bind (run row12112Orientation.signs 10 0xb1a5b563b372b1726532713251327283b2635382) = box12112_20_gram625_run0 :=
  box12112_20_gram625_run0_eq

def box12112_20_gram625 : Tree 12 := .close 10 0xb1a5b563b372b1726532713251327283b2635382
private theorem box12112_20_gram625_checked : box12112_20_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram624_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram625_run (by decide +kernel)

private def box12112_20_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram624_right.bind (run row12112Orientation.signs 32 0xb241b421b490b9604230429692869086b263b06380634063b372b1729062b43292719071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063b372936290628152863276326532813261325132603275212130))).map Grid.toRows)
private def box12112_20_gram626_run0 : Option (Grid 12) := box12112_20_gram626_run0Rows.map Grid.ofRows
private theorem box12112_20_gram626_run0_eq : (box12112_20_gram624_right.bind (run row12112Orientation.signs 32 0xb241b421b490b9604230429692869086b263b06380634063b372b1729062b43292719071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063b372936290628152863276326532813261325132603275212130)) = box12112_20_gram626_run0 := by decide +kernel

private def box12112_20_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram626_run0.bind (run row12112Orientation.signs 25 0xb241b421b490b9604230429692869086b263b06380634063b372b1729062b43292719071403143218690648092867285b263))).map Grid.toRows)
private def box12112_20_gram626_run32 : Option (Grid 12) := box12112_20_gram626_run32Rows.map Grid.ofRows
private theorem box12112_20_gram626_run32_eq : (box12112_20_gram626_run0.bind (run row12112Orientation.signs 25 0xb241b421b490b9604230429692869086b263b06380634063b372b1729062b43292719071403143218690648092867285b263)) = box12112_20_gram626_run32 := by decide +kernel

private theorem box12112_20_gram626_run : box12112_20_gram624_right.bind (run row12112Orientation.signs 57 0xb241b421b490b9604230429692869086b263b06380634063b372b1729062b43292719071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063b372936290628152863276326532813261325132603275212130) = box12112_20_gram626_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb241b421b490b9604230429692869086b263b06380634063b372b1729062b43292719071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063b372936290628152863276326532813261325132603275212130 box12112_20_gram626_run0_eq (box12112_20_gram626_run32_eq)

def box12112_20_gram626 : Tree 12 := .close 57 0xb241b421b490b9604230429692869086b263b06380634063b372b1729062b43292719071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063b372936290628152863276326532813261325132603275212130
private theorem box12112_20_gram626_checked : box12112_20_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram624_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram626_run (by decide +kernel)

def box12112_20_gram624 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285b372752172857183b2638152 2 3 (71112562310367) box12112_20_gram625 box12112_20_gram626
private theorem box12112_20_gram624_checked : box12112_20_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram622_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram624_run box12112_20_gram624_left_eq box12112_20_gram624_right_eq box12112_20_gram625_checked box12112_20_gram626_checked

def box12112_20_gram622 : Tree 12 := .split 14 0x40318690439190717063a19476839183867393629062863261326032 2 8 (-127490167093845) box12112_20_gram623 box12112_20_gram624
private theorem box12112_20_gram622_checked : box12112_20_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram621_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram622_run box12112_20_gram622_left_eq box12112_20_gram622_right_eq box12112_20_gram623_checked box12112_20_gram624_checked

private def box12112_20_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram621_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936290626032))).map Grid.toRows)
private def box12112_20_gram627_run0 : Option (Grid 12) := box12112_20_gram627_run0Rows.map Grid.ofRows
private theorem box12112_20_gram627_run0_eq : (box12112_20_gram621_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936290626032)) = box12112_20_gram627_run0 := by decide +kernel

private theorem box12112_20_gram627_run : box12112_20_gram621_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936290626032) = box12112_20_gram627_run0 :=
  box12112_20_gram627_run0_eq

private def box12112_20_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram627_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram627_left : Option (Grid 12) := box12112_20_gram627_leftRows.map Grid.ofRows
private theorem box12112_20_gram627_left_eq : splitChild? row12112Orientation.signs box12112_20_gram627_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram627_left := by decide +kernel

private def box12112_20_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram627_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram627_right : Option (Grid 12) := box12112_20_gram627_rightRows.map Grid.ofRows
private theorem box12112_20_gram627_right_eq : splitChild? row12112Orientation.signs box12112_20_gram627_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram627_right := by decide +kernel

private def box12112_20_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram627_left.bind (run row12112Orientation.signs 32 0xb142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b3724391907140317285b2637063b372936243919271752172857683728391837183b263b3728152805286328132))).map Grid.toRows)
private def box12112_20_gram628_run0 : Option (Grid 12) := box12112_20_gram628_run0Rows.map Grid.ofRows
private theorem box12112_20_gram628_run0_eq : (box12112_20_gram627_left.bind (run row12112Orientation.signs 32 0xb142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b3724391907140317285b2637063b372936243919271752172857683728391837183b263b3728152805286328132)) = box12112_20_gram628_run0 := by decide +kernel

private def box12112_20_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram628_run0.bind (run row12112Orientation.signs 9 0xb142b4324251432154ba42969286b563b263))).map Grid.toRows)
private def box12112_20_gram628_run32 : Option (Grid 12) := box12112_20_gram628_run32Rows.map Grid.ofRows
private theorem box12112_20_gram628_run32_eq : (box12112_20_gram628_run0.bind (run row12112Orientation.signs 9 0xb142b4324251432154ba42969286b563b263)) = box12112_20_gram628_run32 := by decide +kernel

private theorem box12112_20_gram628_run : box12112_20_gram627_left.bind (run row12112Orientation.signs 41 0xb142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b3724391907140317285b2637063b372936243919271752172857683728391837183b263b3728152805286328132) = box12112_20_gram628_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b3724391907140317285b2637063b372936243919271752172857683728391837183b263b3728152805286328132 box12112_20_gram628_run0_eq (box12112_20_gram628_run32_eq)

def box12112_20_gram628 : Tree 12 := .close 41 0xb142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b3724391907140317285b2637063b372936243919271752172857683728391837183b263b3728152805286328132
private theorem box12112_20_gram628_checked : box12112_20_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram627_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram628_run (by decide +kernel)

private def box12112_20_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram627_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b3727285b263b37275217285718381528132))).map Grid.toRows)
private def box12112_20_gram629_run0 : Option (Grid 12) := box12112_20_gram629_run0Rows.map Grid.ofRows
private theorem box12112_20_gram629_run0_eq : (box12112_20_gram627_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b3727285b263b37275217285718381528132)) = box12112_20_gram629_run0 := by decide +kernel

private theorem box12112_20_gram629_run : box12112_20_gram627_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b3727285b263b37275217285718381528132) = box12112_20_gram629_run0 :=
  box12112_20_gram629_run0_eq

private def box12112_20_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram629_run0 0 0 2 3 (71112562310367) false).map Grid.toRows)
private def box12112_20_gram629_left : Option (Grid 12) := box12112_20_gram629_leftRows.map Grid.ofRows
private theorem box12112_20_gram629_left_eq : splitChild? row12112Orientation.signs box12112_20_gram629_run0 0 0 2 3 (71112562310367) false = box12112_20_gram629_left := by decide +kernel

private def box12112_20_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram629_run0 0 0 2 3 (71112562310367) true).map Grid.toRows)
private def box12112_20_gram629_right : Option (Grid 12) := box12112_20_gram629_rightRows.map Grid.ofRows
private theorem box12112_20_gram629_right_eq : splitChild? row12112Orientation.signs box12112_20_gram629_run0 0 0 2 3 (71112562310367) true = box12112_20_gram629_right := by decide +kernel

private def box12112_20_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram629_left.bind (run row12112Orientation.signs 16 0x817371b28132b1a5a19472839183b563b2635382b37293628152653251322130))).map Grid.toRows)
private def box12112_20_gram630_run0 : Option (Grid 12) := box12112_20_gram630_run0Rows.map Grid.ofRows
private theorem box12112_20_gram630_run0_eq : (box12112_20_gram629_left.bind (run row12112Orientation.signs 16 0x817371b28132b1a5a19472839183b563b2635382b37293628152653251322130)) = box12112_20_gram630_run0 := by decide +kernel

private theorem box12112_20_gram630_run : box12112_20_gram629_left.bind (run row12112Orientation.signs 16 0x817371b28132b1a5a19472839183b563b2635382b37293628152653251322130) = box12112_20_gram630_run0 :=
  box12112_20_gram630_run0_eq

def box12112_20_gram630 : Tree 12 := .close 16 0x817371b28132b1a5a19472839183b563b2635382b37293628152653251322130
private theorem box12112_20_gram630_checked : box12112_20_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram629_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram630_run (by decide +kernel)

private def box12112_20_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram629_right.bind (run row12112Orientation.signs 19 0x61946451643054bab563b372b432439142107283918342539362815265328132613251322130))).map Grid.toRows)
private def box12112_20_gram631_run0 : Option (Grid 12) := box12112_20_gram631_run0Rows.map Grid.ofRows
private theorem box12112_20_gram631_run0_eq : (box12112_20_gram629_right.bind (run row12112Orientation.signs 19 0x61946451643054bab563b372b432439142107283918342539362815265328132613251322130)) = box12112_20_gram631_run0 := by decide +kernel

private theorem box12112_20_gram631_run : box12112_20_gram629_right.bind (run row12112Orientation.signs 19 0x61946451643054bab563b372b432439142107283918342539362815265328132613251322130) = box12112_20_gram631_run0 :=
  box12112_20_gram631_run0_eq

def box12112_20_gram631 : Tree 12 := .close 19 0x61946451643054bab563b372b432439142107283918342539362815265328132613251322130
private theorem box12112_20_gram631_checked : box12112_20_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram629_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram631_run (by decide +kernel)

def box12112_20_gram629 : Tree 12 := .split 14 0xb263b372b263b372b263b3727285b263b37275217285718381528132 2 3 (71112562310367) box12112_20_gram630 box12112_20_gram631
private theorem box12112_20_gram629_checked : box12112_20_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram627_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram629_run box12112_20_gram629_left_eq box12112_20_gram629_right_eq box12112_20_gram630_checked box12112_20_gram631_checked

def box12112_20_gram627 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936290626032 2 8 (-127490167093845) box12112_20_gram628 box12112_20_gram629
private theorem box12112_20_gram627_checked : box12112_20_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram621_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram627_run box12112_20_gram627_left_eq box12112_20_gram627_right_eq box12112_20_gram628_checked box12112_20_gram629_checked

def box12112_20_gram621 : Tree 12 := .split 15 0x72859271752172857521728371834253b162815281326132513250322130 3 6 (29467159600769) box12112_20_gram622 box12112_20_gram627
private theorem box12112_20_gram621_checked : box12112_20_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram613_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram621_run box12112_20_gram621_left_eq box12112_20_gram621_right_eq box12112_20_gram622_checked box12112_20_gram627_checked

def box12112_20_gram613 : Tree 12 := .split 0 0x0 2 3 (64440156103779) box12112_20_gram614 box12112_20_gram621
private theorem box12112_20_gram613_checked : box12112_20_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram607_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram613_run box12112_20_gram613_left_eq box12112_20_gram613_right_eq box12112_20_gram614_checked box12112_20_gram621_checked

def box12112_20_gram607 : Tree 12 := .split 2 0x50636032 2 8 (-138943994674911) box12112_20_gram608 box12112_20_gram613
theorem box12112_20_gram607_checked : box12112_20_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram606_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram607_run box12112_20_gram607_left_eq box12112_20_gram607_right_eq box12112_20_gram608_checked box12112_20_gram613_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
