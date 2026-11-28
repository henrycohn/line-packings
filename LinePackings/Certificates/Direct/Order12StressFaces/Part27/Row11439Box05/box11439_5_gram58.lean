module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

/-! # Gram checks for row 11439 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram0_right.bind (run row11439Orientation.signs 2 0x32707052))).map Grid.toRows)
private def box11439_5_gram58_run0 : Option (Grid 12) := box11439_5_gram58_run0Rows.map Grid.ofRows
private theorem box11439_5_gram58_run0_eq : (box11439_5_gram0_right.bind (run row11439Orientation.signs 2 0x32707052)) = box11439_5_gram58_run0 := by decide +kernel

private theorem box11439_5_gram58_run : box11439_5_gram0_right.bind (run row11439Orientation.signs 2 0x32707052) = box11439_5_gram58_run0 :=
  box11439_5_gram58_run0_eq

private def box11439_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram58_run0 0 0 3 10 (-112494026408898) false).map Grid.toRows)
private def box11439_5_gram58_left : Option (Grid 12) := box11439_5_gram58_leftRows.map Grid.ofRows
private theorem box11439_5_gram58_left_eq : splitChild? row11439Orientation.signs box11439_5_gram58_run0 0 0 3 10 (-112494026408898) false = box11439_5_gram58_left := by decide +kernel

private def box11439_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram58_run0 0 0 3 10 (-112494026408898) true).map Grid.toRows)
private def box11439_5_gram58_right : Option (Grid 12) := box11439_5_gram58_rightRows.map Grid.ofRows
private theorem box11439_5_gram58_right_eq : splitChild? row11439Orientation.signs box11439_5_gram58_run0 0 0 3 10 (-112494026408898) true = box11439_5_gram58_right := by decide +kernel

private theorem box11439_5_gram59_run : box11439_5_gram58_left.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram58_left :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram58_left

private def box11439_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram58_left 0 0 3 5 (-76875330906065) false).map Grid.toRows)
private def box11439_5_gram59_left : Option (Grid 12) := box11439_5_gram59_leftRows.map Grid.ofRows
private theorem box11439_5_gram59_left_eq : splitChild? row11439Orientation.signs box11439_5_gram58_left 0 0 3 5 (-76875330906065) false = box11439_5_gram59_left := by decide +kernel

private def box11439_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram58_left 0 0 3 5 (-76875330906065) true).map Grid.toRows)
private def box11439_5_gram59_right : Option (Grid 12) := box11439_5_gram59_rightRows.map Grid.ofRows
private theorem box11439_5_gram59_right_eq : splitChild? row11439Orientation.signs box11439_5_gram58_left 0 0 3 5 (-76875330906065) true = box11439_5_gram59_right := by decide +kernel

private def box11439_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_5_gram60_run0 : Option (Grid 12) := box11439_5_gram60_run0Rows.map Grid.ofRows
private theorem box11439_5_gram60_run0_eq : (box11439_5_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_5_gram60_run0 := by decide +kernel

private theorem box11439_5_gram60_run : box11439_5_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_5_gram60_run0 :=
  box11439_5_gram60_run0_eq

def box11439_5_gram60 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_5_gram60_checked : box11439_5_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram59_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram60_run (by decide +kernel)

private theorem box11439_5_gram61_run : box11439_5_gram59_right.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram59_right :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram59_right

private def box11439_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram59_right 0 0 0 5 (159249262494504) false).map Grid.toRows)
private def box11439_5_gram61_left : Option (Grid 12) := box11439_5_gram61_leftRows.map Grid.ofRows
private theorem box11439_5_gram61_left_eq : splitChild? row11439Orientation.signs box11439_5_gram59_right 0 0 0 5 (159249262494504) false = box11439_5_gram61_left := by decide +kernel

private def box11439_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram59_right 0 0 0 5 (159249262494504) true).map Grid.toRows)
private def box11439_5_gram61_right : Option (Grid 12) := box11439_5_gram61_rightRows.map Grid.ofRows
private theorem box11439_5_gram61_right_eq : splitChild? row11439Orientation.signs box11439_5_gram59_right 0 0 0 5 (159249262494504) true = box11439_5_gram61_right := by decide +kernel

private theorem box11439_5_gram62_run : box11439_5_gram61_left.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram61_left :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram61_left

private def box11439_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram61_left 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box11439_5_gram62_left : Option (Grid 12) := box11439_5_gram62_leftRows.map Grid.ofRows
private theorem box11439_5_gram62_left_eq : splitChild? row11439Orientation.signs box11439_5_gram61_left 0 0 3 10 (-159249262494504) false = box11439_5_gram62_left := by decide +kernel

private def box11439_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram61_left 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box11439_5_gram62_right : Option (Grid 12) := box11439_5_gram62_rightRows.map Grid.ofRows
private theorem box11439_5_gram62_right_eq : splitChild? row11439Orientation.signs box11439_5_gram61_left 0 0 3 10 (-159249262494504) true = box11439_5_gram62_right := by decide +kernel

private theorem box11439_5_gram63_run : box11439_5_gram62_left.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram62_left :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram62_left

private def box11439_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram62_left 0 0 3 5 (-48229939851363) false).map Grid.toRows)
private def box11439_5_gram63_left : Option (Grid 12) := box11439_5_gram63_leftRows.map Grid.ofRows
private theorem box11439_5_gram63_left_eq : splitChild? row11439Orientation.signs box11439_5_gram62_left 0 0 3 5 (-48229939851363) false = box11439_5_gram63_left := by decide +kernel

private def box11439_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram62_left 0 0 3 5 (-48229939851363) true).map Grid.toRows)
private def box11439_5_gram63_right : Option (Grid 12) := box11439_5_gram63_rightRows.map Grid.ofRows
private theorem box11439_5_gram63_right_eq : splitChild? row11439Orientation.signs box11439_5_gram62_left 0 0 3 5 (-48229939851363) true = box11439_5_gram63_right := by decide +kernel

private def box11439_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram63_left.bind (run row11439Orientation.signs 5 0xa38585a3853053a88530))).map Grid.toRows)
private def box11439_5_gram64_run0 : Option (Grid 12) := box11439_5_gram64_run0Rows.map Grid.ofRows
private theorem box11439_5_gram64_run0_eq : (box11439_5_gram63_left.bind (run row11439Orientation.signs 5 0xa38585a3853053a88530)) = box11439_5_gram64_run0 := by decide +kernel

private theorem box11439_5_gram64_run : box11439_5_gram63_left.bind (run row11439Orientation.signs 5 0xa38585a3853053a88530) = box11439_5_gram64_run0 :=
  box11439_5_gram64_run0_eq

def box11439_5_gram64 : Tree 12 := .close 5 0xa38585a3853053a88530
private theorem box11439_5_gram64_checked : box11439_5_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram64_run (by decide +kernel)

private def box11439_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram63_right.bind (run row11439Orientation.signs 32 0x852082a680528670825076ba60a882a6ba766072827182a086708130213076ba60a886a7ba76a27672a587a3a75370536072a052a071327076ba53a8ba76a27672a5a385a183708385738073a7537053a052817076ba53a885a7ba76a27687a3a7538753705376baba7676a5a375a753))).map Grid.toRows)
private def box11439_5_gram65_run0 : Option (Grid 12) := box11439_5_gram65_run0Rows.map Grid.ofRows
private theorem box11439_5_gram65_run0_eq : (box11439_5_gram63_right.bind (run row11439Orientation.signs 32 0x852082a680528670825076ba60a882a6ba766072827182a086708130213076ba60a886a7ba76a27672a587a3a75370536072a052a071327076ba53a8ba76a27672a5a385a183708385738073a7537053a052817076ba53a885a7ba76a27687a3a7538753705376baba7676a5a375a753)) = box11439_5_gram65_run0 := by decide +kernel

private def box11439_5_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram65_run0.bind (run row11439Orientation.signs 24 0x852082a680528670825076ba60a882a6ba766072827182a086708130213076ba60a886a7ba76a27672a587a3a7537053))).map Grid.toRows)
private def box11439_5_gram65_run32 : Option (Grid 12) := box11439_5_gram65_run32Rows.map Grid.ofRows
private theorem box11439_5_gram65_run32_eq : (box11439_5_gram65_run0.bind (run row11439Orientation.signs 24 0x852082a680528670825076ba60a882a6ba766072827182a086708130213076ba60a886a7ba76a27672a587a3a7537053)) = box11439_5_gram65_run32 := by decide +kernel

private theorem box11439_5_gram65_run : box11439_5_gram63_right.bind (run row11439Orientation.signs 56 0x852082a680528670825076ba60a882a6ba766072827182a086708130213076ba60a886a7ba76a27672a587a3a75370536072a052a071327076ba53a8ba76a27672a5a385a183708385738073a7537053a052817076ba53a885a7ba76a27687a3a7538753705376baba7676a5a375a753) = box11439_5_gram65_run32 :=
  run_from_eq row11439Orientation.signs 32 24 0x852082a680528670825076ba60a882a6ba766072827182a086708130213076ba60a886a7ba76a27672a587a3a75370536072a052a071327076ba53a8ba76a27672a5a385a183708385738073a7537053a052817076ba53a885a7ba76a27687a3a7538753705376baba7676a5a375a753 box11439_5_gram65_run0_eq (box11439_5_gram65_run32_eq)

def box11439_5_gram65 : Tree 12 := .close 56 0x852082a680528670825076ba60a882a6ba766072827182a086708130213076ba60a886a7ba76a27672a587a3a75370536072a052a071327076ba53a8ba76a27672a5a385a183708385738073a7537053a052817076ba53a885a7ba76a27687a3a7538753705376baba7676a5a375a753
private theorem box11439_5_gram65_checked : box11439_5_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram65_run (by decide +kernel)

def box11439_5_gram63 : Tree 12 := .split 0 0x0 3 5 (-48229939851363) box11439_5_gram64 box11439_5_gram65
private theorem box11439_5_gram63_checked : box11439_5_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram62_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram63_run box11439_5_gram63_left_eq box11439_5_gram63_right_eq box11439_5_gram64_checked box11439_5_gram65_checked

private def box11439_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram62_right.bind (run row11439Orientation.signs 2 0x87a34031))).map Grid.toRows)
private def box11439_5_gram66_run0 : Option (Grid 12) := box11439_5_gram66_run0Rows.map Grid.ofRows
private theorem box11439_5_gram66_run0_eq : (box11439_5_gram62_right.bind (run row11439Orientation.signs 2 0x87a34031)) = box11439_5_gram66_run0 := by decide +kernel

private theorem box11439_5_gram66_run : box11439_5_gram62_right.bind (run row11439Orientation.signs 2 0x87a34031) = box11439_5_gram66_run0 :=
  box11439_5_gram66_run0_eq

private def box11439_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram66_run0 0 0 3 5 (-47929442571876) false).map Grid.toRows)
private def box11439_5_gram66_left : Option (Grid 12) := box11439_5_gram66_leftRows.map Grid.ofRows
private theorem box11439_5_gram66_left_eq : splitChild? row11439Orientation.signs box11439_5_gram66_run0 0 0 3 5 (-47929442571876) false = box11439_5_gram66_left := by decide +kernel

private def box11439_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram66_run0 0 0 3 5 (-47929442571876) true).map Grid.toRows)
private def box11439_5_gram66_right : Option (Grid 12) := box11439_5_gram66_rightRows.map Grid.ofRows
private theorem box11439_5_gram66_right_eq : splitChild? row11439Orientation.signs box11439_5_gram66_run0 0 0 3 5 (-47929442571876) true = box11439_5_gram66_right := by decide +kernel

private def box11439_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram66_left.bind (run row11439Orientation.signs 32 0x852082a5805285a0a083a05280528250827182318230213082a5a2433240431040a1a043a052a271a241425021304310a18340313270817043107083a073807387534031431085a3a753425370534053403143508530))).map Grid.toRows)
private def box11439_5_gram67_run0 : Option (Grid 12) := box11439_5_gram67_run0Rows.map Grid.ofRows
private theorem box11439_5_gram67_run0_eq : (box11439_5_gram66_left.bind (run row11439Orientation.signs 32 0x852082a5805285a0a083a05280528250827182318230213082a5a2433240431040a1a043a052a271a241425021304310a18340313270817043107083a073807387534031431085a3a753425370534053403143508530)) = box11439_5_gram67_run0 := by decide +kernel

private def box11439_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram67_run0.bind (run row11439Orientation.signs 11 0x852082a5805285a0a083a05280528250827182318230))).map Grid.toRows)
private def box11439_5_gram67_run32 : Option (Grid 12) := box11439_5_gram67_run32Rows.map Grid.ofRows
private theorem box11439_5_gram67_run32_eq : (box11439_5_gram67_run0.bind (run row11439Orientation.signs 11 0x852082a5805285a0a083a05280528250827182318230)) = box11439_5_gram67_run32 := by decide +kernel

private theorem box11439_5_gram67_run : box11439_5_gram66_left.bind (run row11439Orientation.signs 43 0x852082a5805285a0a083a05280528250827182318230213082a5a2433240431040a1a043a052a271a241425021304310a18340313270817043107083a073807387534031431085a3a753425370534053403143508530) = box11439_5_gram67_run32 :=
  run_from_eq row11439Orientation.signs 32 11 0x852082a5805285a0a083a05280528250827182318230213082a5a2433240431040a1a043a052a271a241425021304310a18340313270817043107083a073807387534031431085a3a753425370534053403143508530 box11439_5_gram67_run0_eq (box11439_5_gram67_run32_eq)

def box11439_5_gram67 : Tree 12 := .close 43 0x852082a5805285a0a083a05280528250827182318230213082a5a2433240431040a1a043a052a271a241425021304310a18340313270817043107083a073807387534031431085a3a753425370534053403143508530
private theorem box11439_5_gram67_checked : box11439_5_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram67_run (by decide +kernel)

private def box11439_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram66_right.bind (run row11439Orientation.signs 3 0x85a3a7538753))).map Grid.toRows)
private def box11439_5_gram68_run0 : Option (Grid 12) := box11439_5_gram68_run0Rows.map Grid.ofRows
private theorem box11439_5_gram68_run0_eq : (box11439_5_gram66_right.bind (run row11439Orientation.signs 3 0x85a3a7538753)) = box11439_5_gram68_run0 := by decide +kernel

private theorem box11439_5_gram68_run : box11439_5_gram66_right.bind (run row11439Orientation.signs 3 0x85a3a7538753) = box11439_5_gram68_run0 :=
  box11439_5_gram68_run0_eq

private def box11439_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram68_run0 0 0 0 5 (135871644451701) false).map Grid.toRows)
private def box11439_5_gram68_left : Option (Grid 12) := box11439_5_gram68_leftRows.map Grid.ofRows
private theorem box11439_5_gram68_left_eq : splitChild? row11439Orientation.signs box11439_5_gram68_run0 0 0 0 5 (135871644451701) false = box11439_5_gram68_left := by decide +kernel

private def box11439_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram68_run0 0 0 0 5 (135871644451701) true).map Grid.toRows)
private def box11439_5_gram68_right : Option (Grid 12) := box11439_5_gram68_rightRows.map Grid.ofRows
private theorem box11439_5_gram68_right_eq : splitChild? row11439Orientation.signs box11439_5_gram68_run0 0 0 0 5 (135871644451701) true = box11439_5_gram68_right := by decide +kernel

private def box11439_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram68_left.bind (run row11439Orientation.signs 32 0x852082a680a6865363526052653285a065a063a860a88653a0436052653240a1432185a065a0a13063a860a886a463a4a18342538143a04364324031432184a063a44253a04364a2645240314321425365a2a152a0524321a25342535172432142502130a273827340314350325032104031435021505130))).map Grid.toRows)
private def box11439_5_gram69_run0 : Option (Grid 12) := box11439_5_gram69_run0Rows.map Grid.ofRows
private theorem box11439_5_gram69_run0_eq : (box11439_5_gram68_left.bind (run row11439Orientation.signs 32 0x852082a680a6865363526052653285a065a063a860a88653a0436052653240a1432185a065a0a13063a860a886a463a4a18342538143a04364324031432184a063a44253a04364a2645240314321425365a2a152a0524321a25342535172432142502130a273827340314350325032104031435021505130)) = box11439_5_gram69_run0 := by decide +kernel

private def box11439_5_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram69_run0.bind (run row11439Orientation.signs 28 0x852082a680a6865363526052653285a065a063a860a88653a0436052653240a1432185a065a0a13063a860a886a463a4a18342538143a043))).map Grid.toRows)
private def box11439_5_gram69_run32 : Option (Grid 12) := box11439_5_gram69_run32Rows.map Grid.ofRows
private theorem box11439_5_gram69_run32_eq : (box11439_5_gram69_run0.bind (run row11439Orientation.signs 28 0x852082a680a6865363526052653285a065a063a860a88653a0436052653240a1432185a065a0a13063a860a886a463a4a18342538143a043)) = box11439_5_gram69_run32 := by decide +kernel

private theorem box11439_5_gram69_run : box11439_5_gram68_left.bind (run row11439Orientation.signs 60 0x852082a680a6865363526052653285a065a063a860a88653a0436052653240a1432185a065a0a13063a860a886a463a4a18342538143a04364324031432184a063a44253a04364a2645240314321425365a2a152a0524321a25342535172432142502130a273827340314350325032104031435021505130) = box11439_5_gram69_run32 :=
  run_from_eq row11439Orientation.signs 32 28 0x852082a680a6865363526052653285a065a063a860a88653a0436052653240a1432185a065a0a13063a860a886a463a4a18342538143a04364324031432184a063a44253a04364a2645240314321425365a2a152a0524321a25342535172432142502130a273827340314350325032104031435021505130 box11439_5_gram69_run0_eq (box11439_5_gram69_run32_eq)

def box11439_5_gram69 : Tree 12 := .close 60 0x852082a680a6865363526052653285a065a063a860a88653a0436052653240a1432185a065a0a13063a860a886a463a4a18342538143a04364324031432184a063a44253a04364a2645240314321425365a2a152a0524321a25342535172432142502130a273827340314350325032104031435021505130
private theorem box11439_5_gram69_checked : box11439_5_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram68_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram69_run (by decide +kernel)

private def box11439_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram68_right.bind (run row11439Orientation.signs 24 0x1075708387a0a710a043432142503240431070a840a1a043a052a241403142504310a183403181702170431070534053))).map Grid.toRows)
private def box11439_5_gram70_run0 : Option (Grid 12) := box11439_5_gram70_run0Rows.map Grid.ofRows
private theorem box11439_5_gram70_run0_eq : (box11439_5_gram68_right.bind (run row11439Orientation.signs 24 0x1075708387a0a710a043432142503240431070a840a1a043a052a241403142504310a183403181702170431070534053)) = box11439_5_gram70_run0 := by decide +kernel

private theorem box11439_5_gram70_run : box11439_5_gram68_right.bind (run row11439Orientation.signs 24 0x1075708387a0a710a043432142503240431070a840a1a043a052a241403142504310a183403181702170431070534053) = box11439_5_gram70_run0 :=
  box11439_5_gram70_run0_eq

def box11439_5_gram70 : Tree 12 := .close 24 0x1075708387a0a710a043432142503240431070a840a1a043a052a241403142504310a183403181702170431070534053
private theorem box11439_5_gram70_checked : box11439_5_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram70_run (by decide +kernel)

def box11439_5_gram68 : Tree 12 := .split 3 0x85a3a7538753 0 5 (135871644451701) box11439_5_gram69 box11439_5_gram70
private theorem box11439_5_gram68_checked : box11439_5_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram66_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram68_run box11439_5_gram68_left_eq box11439_5_gram68_right_eq box11439_5_gram69_checked box11439_5_gram70_checked

def box11439_5_gram66 : Tree 12 := .split 2 0x87a34031 3 5 (-47929442571876) box11439_5_gram67 box11439_5_gram68
private theorem box11439_5_gram66_checked : box11439_5_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram62_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram66_run box11439_5_gram66_left_eq box11439_5_gram66_right_eq box11439_5_gram67_checked box11439_5_gram68_checked

def box11439_5_gram62 : Tree 12 := .split 0 0x0 3 10 (-159249262494504) box11439_5_gram63 box11439_5_gram66
private theorem box11439_5_gram62_checked : box11439_5_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram61_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram62_run box11439_5_gram62_left_eq box11439_5_gram62_right_eq box11439_5_gram63_checked box11439_5_gram66_checked

private def box11439_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram61_right.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_5_gram71_run0 : Option (Grid 12) := box11439_5_gram71_run0Rows.map Grid.ofRows
private theorem box11439_5_gram71_run0_eq : (box11439_5_gram61_right.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_5_gram71_run0 := by decide +kernel

private theorem box11439_5_gram71_run : box11439_5_gram61_right.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_5_gram71_run0 :=
  box11439_5_gram71_run0_eq

def box11439_5_gram71 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_5_gram71_checked : box11439_5_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram71_run (by decide +kernel)

def box11439_5_gram61 : Tree 12 := .split 0 0x0 0 5 (159249262494504) box11439_5_gram62 box11439_5_gram71
private theorem box11439_5_gram61_checked : box11439_5_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram61_run box11439_5_gram61_left_eq box11439_5_gram61_right_eq box11439_5_gram62_checked box11439_5_gram71_checked

def box11439_5_gram59 : Tree 12 := .split 0 0x0 3 5 (-76875330906065) box11439_5_gram60 box11439_5_gram61
private theorem box11439_5_gram59_checked : box11439_5_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram59_run box11439_5_gram59_left_eq box11439_5_gram59_right_eq box11439_5_gram60_checked box11439_5_gram61_checked

private theorem box11439_5_gram72_run : box11439_5_gram58_right.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram58_right :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram58_right

private def box11439_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram58_right 0 0 3 5 (-76875330906065) false).map Grid.toRows)
private def box11439_5_gram72_left : Option (Grid 12) := box11439_5_gram72_leftRows.map Grid.ofRows
private theorem box11439_5_gram72_left_eq : splitChild? row11439Orientation.signs box11439_5_gram58_right 0 0 3 5 (-76875330906065) false = box11439_5_gram72_left := by decide +kernel

private def box11439_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram58_right 0 0 3 5 (-76875330906065) true).map Grid.toRows)
private def box11439_5_gram72_right : Option (Grid 12) := box11439_5_gram72_rightRows.map Grid.ofRows
private theorem box11439_5_gram72_right_eq : splitChild? row11439Orientation.signs box11439_5_gram58_right 0 0 3 5 (-76875330906065) true = box11439_5_gram72_right := by decide +kernel

private def box11439_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram72_left.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_5_gram73_run0 : Option (Grid 12) := box11439_5_gram73_run0Rows.map Grid.ofRows
private theorem box11439_5_gram73_run0_eq : (box11439_5_gram72_left.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_5_gram73_run0 := by decide +kernel

private theorem box11439_5_gram73_run : box11439_5_gram72_left.bind (run row11439Orientation.signs 2 0x30414053) = box11439_5_gram73_run0 :=
  box11439_5_gram73_run0_eq

def box11439_5_gram73 : Tree 12 := .close 2 0x30414053
private theorem box11439_5_gram73_checked : box11439_5_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram72_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram73_run (by decide +kernel)

private theorem box11439_5_gram74_run : box11439_5_gram72_right.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram72_right :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram72_right

private def box11439_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram72_right 0 0 0 5 (159249262494504) false).map Grid.toRows)
private def box11439_5_gram74_left : Option (Grid 12) := box11439_5_gram74_leftRows.map Grid.ofRows
private theorem box11439_5_gram74_left_eq : splitChild? row11439Orientation.signs box11439_5_gram72_right 0 0 0 5 (159249262494504) false = box11439_5_gram74_left := by decide +kernel

private def box11439_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram72_right 0 0 0 5 (159249262494504) true).map Grid.toRows)
private def box11439_5_gram74_right : Option (Grid 12) := box11439_5_gram74_rightRows.map Grid.ofRows
private theorem box11439_5_gram74_right_eq : splitChild? row11439Orientation.signs box11439_5_gram72_right 0 0 0 5 (159249262494504) true = box11439_5_gram74_right := by decide +kernel

private theorem box11439_5_gram75_run : box11439_5_gram74_left.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram74_left :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram74_left

private def box11439_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram74_left 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box11439_5_gram75_left : Option (Grid 12) := box11439_5_gram75_leftRows.map Grid.ofRows
private theorem box11439_5_gram75_left_eq : splitChild? row11439Orientation.signs box11439_5_gram74_left 0 0 3 10 (-65738790323292) false = box11439_5_gram75_left := by decide +kernel

private def box11439_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram74_left 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box11439_5_gram75_right : Option (Grid 12) := box11439_5_gram75_rightRows.map Grid.ofRows
private theorem box11439_5_gram75_right_eq : splitChild? row11439Orientation.signs box11439_5_gram74_left 0 0 3 10 (-65738790323292) true = box11439_5_gram75_right := by decide +kernel

private def box11439_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram75_left.bind (run row11439Orientation.signs 7 0x4031435040314350403143504031))).map Grid.toRows)
private def box11439_5_gram76_run0 : Option (Grid 12) := box11439_5_gram76_run0Rows.map Grid.ofRows
private theorem box11439_5_gram76_run0_eq : (box11439_5_gram75_left.bind (run row11439Orientation.signs 7 0x4031435040314350403143504031)) = box11439_5_gram76_run0 := by decide +kernel

private theorem box11439_5_gram76_run : box11439_5_gram75_left.bind (run row11439Orientation.signs 7 0x4031435040314350403143504031) = box11439_5_gram76_run0 :=
  box11439_5_gram76_run0_eq

private def box11439_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram76_run0 0 0 3 5 (-47929442571876) false).map Grid.toRows)
private def box11439_5_gram76_left : Option (Grid 12) := box11439_5_gram76_leftRows.map Grid.ofRows
private theorem box11439_5_gram76_left_eq : splitChild? row11439Orientation.signs box11439_5_gram76_run0 0 0 3 5 (-47929442571876) false = box11439_5_gram76_left := by decide +kernel

private def box11439_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram76_run0 0 0 3 5 (-47929442571876) true).map Grid.toRows)
private def box11439_5_gram76_right : Option (Grid 12) := box11439_5_gram76_rightRows.map Grid.ofRows
private theorem box11439_5_gram76_right_eq : splitChild? row11439Orientation.signs box11439_5_gram76_run0 0 0 3 5 (-47929442571876) true = box11439_5_gram76_right := by decide +kernel

private def box11439_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram76_left.bind (run row11439Orientation.signs 19 0x4230432032a54253a243403142503240431032a5a24340313270425043107053405340314350))).map Grid.toRows)
private def box11439_5_gram77_run0 : Option (Grid 12) := box11439_5_gram77_run0Rows.map Grid.ofRows
private theorem box11439_5_gram77_run0_eq : (box11439_5_gram76_left.bind (run row11439Orientation.signs 19 0x4230432032a54253a243403142503240431032a5a24340313270425043107053405340314350)) = box11439_5_gram77_run0 := by decide +kernel

private theorem box11439_5_gram77_run : box11439_5_gram76_left.bind (run row11439Orientation.signs 19 0x4230432032a54253a243403142503240431032a5a24340313270425043107053405340314350) = box11439_5_gram77_run0 :=
  box11439_5_gram77_run0_eq

def box11439_5_gram77 : Tree 12 := .close 19 0x4230432032a54253a243403142503240431032a5a24340313270425043107053405340314350
private theorem box11439_5_gram77_checked : box11439_5_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram76_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram77_run (by decide +kernel)

private def box11439_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram76_right.bind (run row11439Orientation.signs 1 0xa753))).map Grid.toRows)
private def box11439_5_gram78_run0 : Option (Grid 12) := box11439_5_gram78_run0Rows.map Grid.ofRows
private theorem box11439_5_gram78_run0_eq : (box11439_5_gram76_right.bind (run row11439Orientation.signs 1 0xa753)) = box11439_5_gram78_run0 := by decide +kernel

private theorem box11439_5_gram78_run : box11439_5_gram76_right.bind (run row11439Orientation.signs 1 0xa753) = box11439_5_gram78_run0 :=
  box11439_5_gram78_run0_eq

private def box11439_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram78_run0 0 0 0 5 (135871644451701) false).map Grid.toRows)
private def box11439_5_gram78_left : Option (Grid 12) := box11439_5_gram78_leftRows.map Grid.ofRows
private theorem box11439_5_gram78_left_eq : splitChild? row11439Orientation.signs box11439_5_gram78_run0 0 0 0 5 (135871644451701) false = box11439_5_gram78_left := by decide +kernel

private def box11439_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram78_run0 0 0 0 5 (135871644451701) true).map Grid.toRows)
private def box11439_5_gram78_right : Option (Grid 12) := box11439_5_gram78_rightRows.map Grid.ofRows
private theorem box11439_5_gram78_right_eq : splitChild? row11439Orientation.signs box11439_5_gram78_run0 0 0 0 5 (135871644451701) true = box11439_5_gram78_right := by decide +kernel

private def box11439_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram78_left.bind (run row11439Orientation.signs 6 0x32a5a2733250321021505130))).map Grid.toRows)
private def box11439_5_gram79_run0 : Option (Grid 12) := box11439_5_gram79_run0Rows.map Grid.ofRows
private theorem box11439_5_gram79_run0_eq : (box11439_5_gram78_left.bind (run row11439Orientation.signs 6 0x32a5a2733250321021505130)) = box11439_5_gram79_run0 := by decide +kernel

private theorem box11439_5_gram79_run : box11439_5_gram78_left.bind (run row11439Orientation.signs 6 0x32a5a2733250321021505130) = box11439_5_gram79_run0 :=
  box11439_5_gram79_run0_eq

def box11439_5_gram79 : Tree 12 := .close 6 0x32a5a2733250321021505130
private theorem box11439_5_gram79_checked : box11439_5_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram78_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram79_run (by decide +kernel)

private def box11439_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram78_right.bind (run row11439Orientation.signs 28 0x10a3a183a04343a2a352a152a052a4325132403232414031402142502130432032a5a2433241403181702170425043107053405340314350))).map Grid.toRows)
private def box11439_5_gram80_run0 : Option (Grid 12) := box11439_5_gram80_run0Rows.map Grid.ofRows
private theorem box11439_5_gram80_run0_eq : (box11439_5_gram78_right.bind (run row11439Orientation.signs 28 0x10a3a183a04343a2a352a152a052a4325132403232414031402142502130432032a5a2433241403181702170425043107053405340314350)) = box11439_5_gram80_run0 := by decide +kernel

private theorem box11439_5_gram80_run : box11439_5_gram78_right.bind (run row11439Orientation.signs 28 0x10a3a183a04343a2a352a152a052a4325132403232414031402142502130432032a5a2433241403181702170425043107053405340314350) = box11439_5_gram80_run0 :=
  box11439_5_gram80_run0_eq

def box11439_5_gram80 : Tree 12 := .close 28 0x10a3a183a04343a2a352a152a052a4325132403232414031402142502130432032a5a2433241403181702170425043107053405340314350
private theorem box11439_5_gram80_checked : box11439_5_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram78_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram80_run (by decide +kernel)

def box11439_5_gram78 : Tree 12 := .split 1 0xa753 0 5 (135871644451701) box11439_5_gram79 box11439_5_gram80
private theorem box11439_5_gram78_checked : box11439_5_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram76_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram78_run box11439_5_gram78_left_eq box11439_5_gram78_right_eq box11439_5_gram79_checked box11439_5_gram80_checked

def box11439_5_gram76 : Tree 12 := .split 7 0x4031435040314350403143504031 3 5 (-47929442571876) box11439_5_gram77 box11439_5_gram78
private theorem box11439_5_gram76_checked : box11439_5_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram75_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram76_run box11439_5_gram76_left_eq box11439_5_gram76_right_eq box11439_5_gram77_checked box11439_5_gram78_checked

private def box11439_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram75_right.bind (run row11439Orientation.signs 2 0x403143a5))).map Grid.toRows)
private def box11439_5_gram81_run0 : Option (Grid 12) := box11439_5_gram81_run0Rows.map Grid.ofRows
private theorem box11439_5_gram81_run0_eq : (box11439_5_gram75_right.bind (run row11439Orientation.signs 2 0x403143a5)) = box11439_5_gram81_run0 := by decide +kernel

private theorem box11439_5_gram81_run : box11439_5_gram75_right.bind (run row11439Orientation.signs 2 0x403143a5) = box11439_5_gram81_run0 :=
  box11439_5_gram81_run0_eq

private def box11439_5_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram81_run0 0 0 3 5 (-47929442571876) false).map Grid.toRows)
private def box11439_5_gram81_left : Option (Grid 12) := box11439_5_gram81_leftRows.map Grid.ofRows
private theorem box11439_5_gram81_left_eq : splitChild? row11439Orientation.signs box11439_5_gram81_run0 0 0 3 5 (-47929442571876) false = box11439_5_gram81_left := by decide +kernel

private def box11439_5_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram81_run0 0 0 3 5 (-47929442571876) true).map Grid.toRows)
private def box11439_5_gram81_right : Option (Grid 12) := box11439_5_gram81_rightRows.map Grid.ofRows
private theorem box11439_5_gram81_right_eq : splitChild? row11439Orientation.signs box11439_5_gram81_run0 0 0 3 5 (-47929442571876) true = box11439_5_gram81_right := by decide +kernel

private def box11439_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram81_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350))).map Grid.toRows)
private def box11439_5_gram82_run0 : Option (Grid 12) := box11439_5_gram82_run0Rows.map Grid.ofRows
private theorem box11439_5_gram82_run0_eq : (box11439_5_gram81_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350)) = box11439_5_gram82_run0 := by decide +kernel

private theorem box11439_5_gram82_run : box11439_5_gram81_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350) = box11439_5_gram82_run0 :=
  box11439_5_gram82_run0_eq

def box11439_5_gram82 : Tree 12 := .close 12 0xa432324142502130431032a5a275a7534253405340314350
private theorem box11439_5_gram82_checked : box11439_5_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram81_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram82_run (by decide +kernel)

private def box11439_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram81_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_5_gram83_run0 : Option (Grid 12) := box11439_5_gram83_run0Rows.map Grid.ofRows
private theorem box11439_5_gram83_run0_eq : (box11439_5_gram81_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_5_gram83_run0 := by decide +kernel

private theorem box11439_5_gram83_run : box11439_5_gram81_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_5_gram83_run0 :=
  box11439_5_gram83_run0_eq

private def box11439_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram83_run0 0 0 0 5 (135871644451701) false).map Grid.toRows)
private def box11439_5_gram83_left : Option (Grid 12) := box11439_5_gram83_leftRows.map Grid.ofRows
private theorem box11439_5_gram83_left_eq : splitChild? row11439Orientation.signs box11439_5_gram83_run0 0 0 0 5 (135871644451701) false = box11439_5_gram83_left := by decide +kernel

private def box11439_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram83_run0 0 0 0 5 (135871644451701) true).map Grid.toRows)
private def box11439_5_gram83_right : Option (Grid 12) := box11439_5_gram83_rightRows.map Grid.ofRows
private theorem box11439_5_gram83_right_eq : splitChild? row11439Orientation.signs box11439_5_gram83_run0 0 0 0 5 (135871644451701) true = box11439_5_gram83_right := by decide +kernel

private def box11439_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram83_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130))).map Grid.toRows)
private def box11439_5_gram84_run0 : Option (Grid 12) := box11439_5_gram84_run0Rows.map Grid.ofRows
private theorem box11439_5_gram84_run0_eq : (box11439_5_gram83_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130)) = box11439_5_gram84_run0 := by decide +kernel

private theorem box11439_5_gram84_run : box11439_5_gram83_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130) = box11439_5_gram84_run0 :=
  box11439_5_gram84_run0_eq

def box11439_5_gram84 : Tree 12 := .close 7 0xa253a24342503250321021505130
private theorem box11439_5_gram84_checked : box11439_5_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram83_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram84_run (by decide +kernel)

private def box11439_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram83_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250))).map Grid.toRows)
private def box11439_5_gram85_run0 : Option (Grid 12) := box11439_5_gram85_run0Rows.map Grid.ofRows
private theorem box11439_5_gram85_run0_eq : (box11439_5_gram83_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250)) = box11439_5_gram85_run0 := by decide +kernel

private theorem box11439_5_gram85_run : box11439_5_gram83_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250) = box11439_5_gram85_run0 :=
  box11439_5_gram85_run0_eq

def box11439_5_gram85 : Tree 12 := .close 6 0x3241213032a5a24343504250
private theorem box11439_5_gram85_checked : box11439_5_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram83_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram85_run (by decide +kernel)

def box11439_5_gram83 : Tree 12 := .split 2 0x32707053 0 5 (135871644451701) box11439_5_gram84 box11439_5_gram85
private theorem box11439_5_gram83_checked : box11439_5_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram81_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram83_run box11439_5_gram83_left_eq box11439_5_gram83_right_eq box11439_5_gram84_checked box11439_5_gram85_checked

def box11439_5_gram81 : Tree 12 := .split 2 0x403143a5 3 5 (-47929442571876) box11439_5_gram82 box11439_5_gram83
private theorem box11439_5_gram81_checked : box11439_5_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram75_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram81_run box11439_5_gram81_left_eq box11439_5_gram81_right_eq box11439_5_gram82_checked box11439_5_gram83_checked

def box11439_5_gram75 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box11439_5_gram76 box11439_5_gram81
private theorem box11439_5_gram75_checked : box11439_5_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram74_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram75_run box11439_5_gram75_left_eq box11439_5_gram75_right_eq box11439_5_gram76_checked box11439_5_gram81_checked

private def box11439_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram74_right.bind (run row11439Orientation.signs 11 0x3241213032a5a2433241217042504310405370524031))).map Grid.toRows)
private def box11439_5_gram86_run0 : Option (Grid 12) := box11439_5_gram86_run0Rows.map Grid.ofRows
private theorem box11439_5_gram86_run0_eq : (box11439_5_gram74_right.bind (run row11439Orientation.signs 11 0x3241213032a5a2433241217042504310405370524031)) = box11439_5_gram86_run0 := by decide +kernel

private theorem box11439_5_gram86_run : box11439_5_gram74_right.bind (run row11439Orientation.signs 11 0x3241213032a5a2433241217042504310405370524031) = box11439_5_gram86_run0 :=
  box11439_5_gram86_run0_eq

def box11439_5_gram86 : Tree 12 := .close 11 0x3241213032a5a2433241217042504310405370524031
private theorem box11439_5_gram86_checked : box11439_5_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram74_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram86_run (by decide +kernel)

def box11439_5_gram74 : Tree 12 := .split 0 0x0 0 5 (159249262494504) box11439_5_gram75 box11439_5_gram86
private theorem box11439_5_gram74_checked : box11439_5_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram72_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram74_run box11439_5_gram74_left_eq box11439_5_gram74_right_eq box11439_5_gram75_checked box11439_5_gram86_checked

def box11439_5_gram72 : Tree 12 := .split 0 0x0 3 5 (-76875330906065) box11439_5_gram73 box11439_5_gram74
private theorem box11439_5_gram72_checked : box11439_5_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram72_run box11439_5_gram72_left_eq box11439_5_gram72_right_eq box11439_5_gram73_checked box11439_5_gram74_checked

def box11439_5_gram58 : Tree 12 := .split 2 0x32707052 3 10 (-112494026408898) box11439_5_gram59 box11439_5_gram72
theorem box11439_5_gram58_checked : box11439_5_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram58_run box11439_5_gram58_left_eq box11439_5_gram58_right_eq box11439_5_gram59_checked box11439_5_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
