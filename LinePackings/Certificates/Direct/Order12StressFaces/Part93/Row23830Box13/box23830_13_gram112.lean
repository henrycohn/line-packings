module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

/-! # Gram checks for row 23830 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_13_gram112_run : box23830_13_gram111_left.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram111_left :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram111_left

private def box23830_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram111_left 0 0 0 5 (187478418084601) false).map Grid.toRows)
private def box23830_13_gram112_left : Option (Grid 12) := box23830_13_gram112_leftRows.map Grid.ofRows
private theorem box23830_13_gram112_left_eq : splitChild? row23830Orientation.signs box23830_13_gram111_left 0 0 0 5 (187478418084601) false = box23830_13_gram112_left := by decide +kernel

private def box23830_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram111_left 0 0 0 5 (187478418084601) true).map Grid.toRows)
private def box23830_13_gram112_right : Option (Grid 12) := box23830_13_gram112_rightRows.map Grid.ofRows
private theorem box23830_13_gram112_right_eq : splitChild? row23830Orientation.signs box23830_13_gram111_left 0 0 0 5 (187478418084601) true = box23830_13_gram112_right := by decide +kernel

private def box23830_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram112_left.bind (run row23830Orientation.signs 4 0x3210738521505310))).map Grid.toRows)
private def box23830_13_gram113_run0 : Option (Grid 12) := box23830_13_gram113_run0Rows.map Grid.ofRows
private theorem box23830_13_gram113_run0_eq : (box23830_13_gram112_left.bind (run row23830Orientation.signs 4 0x3210738521505310)) = box23830_13_gram113_run0 := by decide +kernel

private theorem box23830_13_gram113_run : box23830_13_gram112_left.bind (run row23830Orientation.signs 4 0x3210738521505310) = box23830_13_gram113_run0 :=
  box23830_13_gram113_run0_eq

private def box23830_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram113_run0 0 0 1 11 (124573654434888) false).map Grid.toRows)
private def box23830_13_gram113_left : Option (Grid 12) := box23830_13_gram113_leftRows.map Grid.ofRows
private theorem box23830_13_gram113_left_eq : splitChild? row23830Orientation.signs box23830_13_gram113_run0 0 0 1 11 (124573654434888) false = box23830_13_gram113_left := by decide +kernel

private def box23830_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram113_run0 0 0 1 11 (124573654434888) true).map Grid.toRows)
private def box23830_13_gram113_right : Option (Grid 12) := box23830_13_gram113_rightRows.map Grid.ofRows
private theorem box23830_13_gram113_right_eq : splitChild? row23830Orientation.signs box23830_13_gram113_run0 0 0 1 11 (124573654434888) true = box23830_13_gram113_right := by decide +kernel

private def box23830_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram113_left.bind (run row23830Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23830_13_gram114_run0 : Option (Grid 12) := box23830_13_gram114_run0Rows.map Grid.ofRows
private theorem box23830_13_gram114_run0_eq : (box23830_13_gram113_left.bind (run row23830Orientation.signs 2 0x405154b1)) = box23830_13_gram114_run0 := by decide +kernel

private theorem box23830_13_gram114_run : box23830_13_gram113_left.bind (run row23830Orientation.signs 2 0x405154b1) = box23830_13_gram114_run0 :=
  box23830_13_gram114_run0_eq

private def box23830_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram114_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box23830_13_gram114_left : Option (Grid 12) := box23830_13_gram114_leftRows.map Grid.ofRows
private theorem box23830_13_gram114_left_eq : splitChild? row23830Orientation.signs box23830_13_gram114_run0 0 0 0 5 (176737634209115) false = box23830_13_gram114_left := by decide +kernel

private def box23830_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram114_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box23830_13_gram114_right : Option (Grid 12) := box23830_13_gram114_rightRows.map Grid.ofRows
private theorem box23830_13_gram114_right_eq : splitChild? row23830Orientation.signs box23830_13_gram114_run0 0 0 0 5 (176737634209115) true = box23830_13_gram114_right := by decide +kernel

private def box23830_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram114_left.bind (run row23830Orientation.signs 32 0x60a4a043a372a072a3424321a3b064a02130321042a6a29692838253a243a372a072ba40a94021307385a243a372a0727532703232107385a243a3727532425121303210a243a37294b064b0b690213032107385a394b35143514251b051405121505310))).map Grid.toRows)
private def box23830_13_gram115_run0 : Option (Grid 12) := box23830_13_gram115_run0Rows.map Grid.ofRows
private theorem box23830_13_gram115_run0_eq : (box23830_13_gram114_left.bind (run row23830Orientation.signs 32 0x60a4a043a372a072a3424321a3b064a02130321042a6a29692838253a243a372a072ba40a94021307385a243a372a0727532703232107385a243a3727532425121303210a243a37294b064b0b690213032107385a394b35143514251b051405121505310)) = box23830_13_gram115_run0 := by decide +kernel

private def box23830_13_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram115_run0.bind (run row23830Orientation.signs 18 0x60a4a043a372a072a3424321a3b064a02130321042a6a29692838253a243a372a072ba40))).map Grid.toRows)
private def box23830_13_gram115_run32 : Option (Grid 12) := box23830_13_gram115_run32Rows.map Grid.ofRows
private theorem box23830_13_gram115_run32_eq : (box23830_13_gram115_run0.bind (run row23830Orientation.signs 18 0x60a4a043a372a072a3424321a3b064a02130321042a6a29692838253a243a372a072ba40)) = box23830_13_gram115_run32 := by decide +kernel

private theorem box23830_13_gram115_run : box23830_13_gram114_left.bind (run row23830Orientation.signs 50 0x60a4a043a372a072a3424321a3b064a02130321042a6a29692838253a243a372a072ba40a94021307385a243a372a0727532703232107385a243a3727532425121303210a243a37294b064b0b690213032107385a394b35143514251b051405121505310) = box23830_13_gram115_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0x60a4a043a372a072a3424321a3b064a02130321042a6a29692838253a243a372a072ba40a94021307385a243a372a0727532703232107385a243a3727532425121303210a243a37294b064b0b690213032107385a394b35143514251b051405121505310 box23830_13_gram115_run0_eq (box23830_13_gram115_run32_eq)

def box23830_13_gram115 : Tree 12 := .close 50 0x60a4a043a372a072a3424321a3b064a02130321042a6a29692838253a243a372a072ba40a94021307385a243a372a0727532703232107385a243a3727532425121303210a243a37294b064b0b690213032107385a394b35143514251b051405121505310
private theorem box23830_13_gram115_checked : box23830_13_gram115.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram114_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram115_run (by decide +kernel)

private def box23830_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram114_right.bind (run row23830Orientation.signs 20 0x3210a372a072a243a372213032104253a243a3727032213032107385a39442534351425121505310))).map Grid.toRows)
private def box23830_13_gram116_run0 : Option (Grid 12) := box23830_13_gram116_run0Rows.map Grid.ofRows
private theorem box23830_13_gram116_run0_eq : (box23830_13_gram114_right.bind (run row23830Orientation.signs 20 0x3210a372a072a243a372213032104253a243a3727032213032107385a39442534351425121505310)) = box23830_13_gram116_run0 := by decide +kernel

private theorem box23830_13_gram116_run : box23830_13_gram114_right.bind (run row23830Orientation.signs 20 0x3210a372a072a243a372213032104253a243a3727032213032107385a39442534351425121505310) = box23830_13_gram116_run0 :=
  box23830_13_gram116_run0_eq

private def box23830_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram116_run0 0 0 1 11 (119190800971968) false).map Grid.toRows)
private def box23830_13_gram116_left : Option (Grid 12) := box23830_13_gram116_leftRows.map Grid.ofRows
private theorem box23830_13_gram116_left_eq : splitChild? row23830Orientation.signs box23830_13_gram116_run0 0 0 1 11 (119190800971968) false = box23830_13_gram116_left := by decide +kernel

private def box23830_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram116_run0 0 0 1 11 (119190800971968) true).map Grid.toRows)
private def box23830_13_gram116_right : Option (Grid 12) := box23830_13_gram116_rightRows.map Grid.ofRows
private theorem box23830_13_gram116_right_eq : splitChild? row23830Orientation.signs box23830_13_gram116_run0 0 0 1 11 (119190800971968) true = box23830_13_gram116_right := by decide +kernel

private def box23830_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram116_left.bind (run row23830Orientation.signs 32 0x642042a640a6a29660a4a043a372a072a342a3b064a0a940a296a072a0b1ba40a9409240a1b4a243a372a07294b064b0b690ba404253a243904343514051b310425354b1b051))).map Grid.toRows)
private def box23830_13_gram117_run0 : Option (Grid 12) := box23830_13_gram117_run0Rows.map Grid.ofRows
private theorem box23830_13_gram117_run0_eq : (box23830_13_gram116_left.bind (run row23830Orientation.signs 32 0x642042a640a6a29660a4a043a372a072a342a3b064a0a940a296a072a0b1ba40a9409240a1b4a243a372a07294b064b0b690ba404253a243904343514051b310425354b1b051)) = box23830_13_gram117_run0 := by decide +kernel

private def box23830_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram117_run0.bind (run row23830Orientation.signs 3 0x642042a640a6))).map Grid.toRows)
private def box23830_13_gram117_run32 : Option (Grid 12) := box23830_13_gram117_run32Rows.map Grid.ofRows
private theorem box23830_13_gram117_run32_eq : (box23830_13_gram117_run0.bind (run row23830Orientation.signs 3 0x642042a640a6)) = box23830_13_gram117_run32 := by decide +kernel

private theorem box23830_13_gram117_run : box23830_13_gram116_left.bind (run row23830Orientation.signs 35 0x642042a640a6a29660a4a043a372a072a342a3b064a0a940a296a072a0b1ba40a9409240a1b4a243a372a07294b064b0b690ba404253a243904343514051b310425354b1b051) = box23830_13_gram117_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x642042a640a6a29660a4a043a372a072a342a3b064a0a940a296a072a0b1ba40a9409240a1b4a243a372a07294b064b0b690ba404253a243904343514051b310425354b1b051 box23830_13_gram117_run0_eq (box23830_13_gram117_run32_eq)

def box23830_13_gram117 : Tree 12 := .close 35 0x642042a640a6a29660a4a043a372a072a342a3b064a0a940a296a072a0b1ba40a9409240a1b4a243a372a07294b064b0b690ba404253a243904343514051b310425354b1b051
private theorem box23830_13_gram117_checked : box23830_13_gram117.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram117_run (by decide +kernel)

private def box23830_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram116_right.bind (run row23830Orientation.signs 14 0x94a6a940a07294b064b0b690a2439043435140514250425354b1b051))).map Grid.toRows)
private def box23830_13_gram118_run0 : Option (Grid 12) := box23830_13_gram118_run0Rows.map Grid.ofRows
private theorem box23830_13_gram118_run0_eq : (box23830_13_gram116_right.bind (run row23830Orientation.signs 14 0x94a6a940a07294b064b0b690a2439043435140514250425354b1b051)) = box23830_13_gram118_run0 := by decide +kernel

private theorem box23830_13_gram118_run : box23830_13_gram116_right.bind (run row23830Orientation.signs 14 0x94a6a940a07294b064b0b690a2439043435140514250425354b1b051) = box23830_13_gram118_run0 :=
  box23830_13_gram118_run0_eq

def box23830_13_gram118 : Tree 12 := .close 14 0x94a6a940a07294b064b0b690a2439043435140514250425354b1b051
private theorem box23830_13_gram118_checked : box23830_13_gram118.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram118_run (by decide +kernel)

def box23830_13_gram116 : Tree 12 := .split 20 0x3210a372a072a243a372213032104253a243a3727032213032107385a39442534351425121505310 1 11 (119190800971968) box23830_13_gram117 box23830_13_gram118
private theorem box23830_13_gram116_checked : box23830_13_gram116.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram114_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram116_run box23830_13_gram116_left_eq box23830_13_gram116_right_eq box23830_13_gram117_checked box23830_13_gram118_checked

def box23830_13_gram114 : Tree 12 := .split 2 0x405154b1 0 5 (176737634209115) box23830_13_gram115 box23830_13_gram116
private theorem box23830_13_gram114_checked : box23830_13_gram114.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram113_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram114_run box23830_13_gram114_left_eq box23830_13_gram114_right_eq box23830_13_gram115_checked box23830_13_gram116_checked

private def box23830_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram113_right.bind (run row23830Orientation.signs 14 0xa243a372a243a372a39494b042b04390425043514251405154b1b051))).map Grid.toRows)
private def box23830_13_gram119_run0 : Option (Grid 12) := box23830_13_gram119_run0Rows.map Grid.ofRows
private theorem box23830_13_gram119_run0_eq : (box23830_13_gram113_right.bind (run row23830Orientation.signs 14 0xa243a372a243a372a39494b042b04390425043514251405154b1b051)) = box23830_13_gram119_run0 := by decide +kernel

private theorem box23830_13_gram119_run : box23830_13_gram113_right.bind (run row23830Orientation.signs 14 0xa243a372a243a372a39494b042b04390425043514251405154b1b051) = box23830_13_gram119_run0 :=
  box23830_13_gram119_run0_eq

private def box23830_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram119_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box23830_13_gram119_left : Option (Grid 12) := box23830_13_gram119_leftRows.map Grid.ofRows
private theorem box23830_13_gram119_left_eq : splitChild? row23830Orientation.signs box23830_13_gram119_run0 0 0 0 5 (176737634209115) false = box23830_13_gram119_left := by decide +kernel

private def box23830_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram119_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box23830_13_gram119_right : Option (Grid 12) := box23830_13_gram119_rightRows.map Grid.ofRows
private theorem box23830_13_gram119_right_eq : splitChild? row23830Orientation.signs box23830_13_gram119_run0 0 0 0 5 (176737634209115) true = box23830_13_gram119_right := by decide +kernel

private def box23830_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram119_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a372a0727032b2514251b690649021303210a394a24360b2a372b251425194b0b690439021303210a24390b143514251b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram120_run0 : Option (Grid 12) := box23830_13_gram120_run0Rows.map Grid.ofRows
private theorem box23830_13_gram120_run0_eq : (box23830_13_gram119_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a372a0727032b2514251b690649021303210a394a24360b2a372b251425194b0b690439021303210a24390b143514251b0514051325021505310)) = box23830_13_gram120_run0 := by decide +kernel

private def box23830_13_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram120_run0.bind (run row23830Orientation.signs 9 0x40a6a09660a4a094a964a07264b064a0b690))).map Grid.toRows)
private def box23830_13_gram120_run32 : Option (Grid 12) := box23830_13_gram120_run32Rows.map Grid.ofRows
private theorem box23830_13_gram120_run32_eq : (box23830_13_gram120_run0.bind (run row23830Orientation.signs 9 0x40a6a09660a4a094a964a07264b064a0b690)) = box23830_13_gram120_run32 := by decide +kernel

private theorem box23830_13_gram120_run : box23830_13_gram119_left.bind (run row23830Orientation.signs 41 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a372a0727032b2514251b690649021303210a394a24360b2a372b251425194b0b690439021303210a24390b143514251b0514051325021505310) = box23830_13_gram120_run32 :=
  run_from_eq row23830Orientation.signs 32 9 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a372a0727032b2514251b690649021303210a394a24360b2a372b251425194b0b690439021303210a24390b143514251b0514051325021505310 box23830_13_gram120_run0_eq (box23830_13_gram120_run32_eq)

def box23830_13_gram120 : Tree 12 := .close 41 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a372a0727032b2514251b690649021303210a394a24360b2a372b251425194b0b690439021303210a24390b143514251b0514051325021505310
private theorem box23830_13_gram120_checked : box23830_13_gram120.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram119_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram120_run (by decide +kernel)

private def box23830_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram119_right.bind (run row23830Orientation.signs 32 0xa094a964a0b264a06490ba40b24094a642a6a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a29692838253a243a372a072a9403210a296928382534253a243a372a072a94021303210a243a372a07221303210b25342537053a243a372703294b064b0b6902130321073854253a2439043a372b3514351b05140514250325021505310))).map Grid.toRows)
private def box23830_13_gram121_run0 : Option (Grid 12) := box23830_13_gram121_run0Rows.map Grid.ofRows
private theorem box23830_13_gram121_run0_eq : (box23830_13_gram119_right.bind (run row23830Orientation.signs 32 0xa094a964a0b264a06490ba40b24094a642a6a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a29692838253a243a372a072a9403210a296928382534253a243a372a072a94021303210a243a372a07221303210b25342537053a243a372703294b064b0b6902130321073854253a2439043a372b3514351b05140514250325021505310)) = box23830_13_gram121_run0 := by decide +kernel

private def box23830_13_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram121_run0.bind (run row23830Orientation.signs 32 0xa094a964a0b264a06490ba40b24094a642a6a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a29692838253a243a372a072a9403210a296928382534253a243a372a072))).map Grid.toRows)
private def box23830_13_gram121_run32 : Option (Grid 12) := box23830_13_gram121_run32Rows.map Grid.ofRows
private theorem box23830_13_gram121_run32_eq : (box23830_13_gram121_run0.bind (run row23830Orientation.signs 32 0xa094a964a0b264a06490ba40b24094a642a6a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a29692838253a243a372a072a9403210a296928382534253a243a372a072)) = box23830_13_gram121_run32 := by decide +kernel

private def box23830_13_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram121_run32.bind (run row23830Orientation.signs 4 0xa094a964a0b264a0))).map Grid.toRows)
private def box23830_13_gram121_run64 : Option (Grid 12) := box23830_13_gram121_run64Rows.map Grid.ofRows
private theorem box23830_13_gram121_run64_eq : (box23830_13_gram121_run32.bind (run row23830Orientation.signs 4 0xa094a964a0b264a0)) = box23830_13_gram121_run64 := by decide +kernel

private theorem box23830_13_gram121_run : box23830_13_gram119_right.bind (run row23830Orientation.signs 68 0xa094a964a0b264a06490ba40b24094a642a6a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a29692838253a243a372a072a9403210a296928382534253a243a372a072a94021303210a243a372a07221303210b25342537053a243a372703294b064b0b6902130321073854253a2439043a372b3514351b05140514250325021505310) = box23830_13_gram121_run64 :=
  run_from_eq row23830Orientation.signs 32 36 0xa094a964a0b264a06490ba40b24094a642a6a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a29692838253a243a372a072a9403210a296928382534253a243a372a072a94021303210a243a372a07221303210b25342537053a243a372703294b064b0b6902130321073854253a2439043a372b3514351b05140514250325021505310 box23830_13_gram121_run0_eq (run_from_eq row23830Orientation.signs 32 4 0xa094a964a0b264a06490ba40b24094a642a6a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a29692838253a243a372a072a9403210a296928382534253a243a372a072 box23830_13_gram121_run32_eq (box23830_13_gram121_run64_eq))

def box23830_13_gram121 : Tree 12 := .close 68 0xa094a964a0b264a06490ba40b24094a642a6a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a29692838253a243a372a072a9403210a296928382534253a243a372a072a94021303210a243a372a07221303210b25342537053a243a372703294b064b0b6902130321073854253a2439043a372b3514351b05140514250325021505310
private theorem box23830_13_gram121_checked : box23830_13_gram121.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram119_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram121_run (by decide +kernel)

def box23830_13_gram119 : Tree 12 := .split 14 0xa243a372a243a372a39494b042b04390425043514251405154b1b051 0 5 (176737634209115) box23830_13_gram120 box23830_13_gram121
private theorem box23830_13_gram119_checked : box23830_13_gram119.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram113_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram119_run box23830_13_gram119_left_eq box23830_13_gram119_right_eq box23830_13_gram120_checked box23830_13_gram121_checked

def box23830_13_gram113 : Tree 12 := .split 4 0x3210738521505310 1 11 (124573654434888) box23830_13_gram114 box23830_13_gram119
private theorem box23830_13_gram113_checked : box23830_13_gram113.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram112_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram113_run box23830_13_gram113_left_eq box23830_13_gram113_right_eq box23830_13_gram114_checked box23830_13_gram119_checked

private theorem box23830_13_gram122_run : box23830_13_gram112_right.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram112_right :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram112_right

private def box23830_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram112_right 0 0 1 11 (124573654434888) false).map Grid.toRows)
private def box23830_13_gram122_left : Option (Grid 12) := box23830_13_gram122_leftRows.map Grid.ofRows
private theorem box23830_13_gram122_left_eq : splitChild? row23830Orientation.signs box23830_13_gram112_right 0 0 1 11 (124573654434888) false = box23830_13_gram122_left := by decide +kernel

private def box23830_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram112_right 0 0 1 11 (124573654434888) true).map Grid.toRows)
private def box23830_13_gram122_right : Option (Grid 12) := box23830_13_gram122_rightRows.map Grid.ofRows
private theorem box23830_13_gram122_right_eq : splitChild? row23830Orientation.signs box23830_13_gram112_right 0 0 1 11 (124573654434888) true = box23830_13_gram122_right := by decide +kernel

private def box23830_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram122_left.bind (run row23830Orientation.signs 4 0x809191b054b1b051))).map Grid.toRows)
private def box23830_13_gram123_run0 : Option (Grid 12) := box23830_13_gram123_run0Rows.map Grid.ofRows
private theorem box23830_13_gram123_run0_eq : (box23830_13_gram122_left.bind (run row23830Orientation.signs 4 0x809191b054b1b051)) = box23830_13_gram123_run0 := by decide +kernel

private theorem box23830_13_gram123_run : box23830_13_gram122_left.bind (run row23830Orientation.signs 4 0x809191b054b1b051) = box23830_13_gram123_run0 :=
  box23830_13_gram123_run0_eq

private def box23830_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram123_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23830_13_gram123_left : Option (Grid 12) := box23830_13_gram123_leftRows.map Grid.ofRows
private theorem box23830_13_gram123_left_eq : splitChild? row23830Orientation.signs box23830_13_gram123_run0 0 0 0 5 (198219201960087) false = box23830_13_gram123_left := by decide +kernel

private def box23830_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram123_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23830_13_gram123_right : Option (Grid 12) := box23830_13_gram123_rightRows.map Grid.ofRows
private theorem box23830_13_gram123_right_eq : splitChild? row23830Orientation.signs box23830_13_gram123_run0 0 0 0 5 (198219201960087) true = box23830_13_gram123_right := by decide +kernel

private def box23830_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram123_left.bind (run row23830Orientation.signs 13 0xa372a243a372703232107385a394908380534351425121505310))).map Grid.toRows)
private def box23830_13_gram124_run0 : Option (Grid 12) := box23830_13_gram124_run0Rows.map Grid.ofRows
private theorem box23830_13_gram124_run0_eq : (box23830_13_gram123_left.bind (run row23830Orientation.signs 13 0xa372a243a372703232107385a394908380534351425121505310)) = box23830_13_gram124_run0 := by decide +kernel

private theorem box23830_13_gram124_run : box23830_13_gram123_left.bind (run row23830Orientation.signs 13 0xa372a243a372703232107385a394908380534351425121505310) = box23830_13_gram124_run0 :=
  box23830_13_gram124_run0_eq

private def box23830_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram124_run0 0 0 1 11 (119190800971968) false).map Grid.toRows)
private def box23830_13_gram124_left : Option (Grid 12) := box23830_13_gram124_leftRows.map Grid.ofRows
private theorem box23830_13_gram124_left_eq : splitChild? row23830Orientation.signs box23830_13_gram124_run0 0 0 1 11 (119190800971968) false = box23830_13_gram124_left := by decide +kernel

private def box23830_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram124_run0 0 0 1 11 (119190800971968) true).map Grid.toRows)
private def box23830_13_gram124_right : Option (Grid 12) := box23830_13_gram124_rightRows.map Grid.ofRows
private theorem box23830_13_gram124_right_eq : splitChild? row23830Orientation.signs box23830_13_gram124_run0 0 0 1 11 (119190800971968) true = box23830_13_gram124_right := by decide +kernel

private def box23830_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram124_left.bind (run row23830Orientation.signs 32 0xa09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a296a1b4a243a372a072a0b1ba40a94092403240a2964253a243a372a072a0b1a940a296a1b4a243a372a072ba40a94092403240a243a372a0724253a243a37294b064b0b69032404253a24390434351405194b0425354b1b051))).map Grid.toRows)
private def box23830_13_gram125_run0 : Option (Grid 12) := box23830_13_gram125_run0Rows.map Grid.ofRows
private theorem box23830_13_gram125_run0_eq : (box23830_13_gram124_left.bind (run row23830Orientation.signs 32 0xa09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a296a1b4a243a372a072a0b1ba40a94092403240a2964253a243a372a072a0b1a940a296a1b4a243a372a072ba40a94092403240a243a372a0724253a243a37294b064b0b69032404253a24390434351405194b0425354b1b051)) = box23830_13_gram125_run0 := by decide +kernel

private def box23830_13_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram125_run0.bind (run row23830Orientation.signs 27 0xa09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a296a1b4a243a372a072a0b1ba40a94092403240a2964253a243))).map Grid.toRows)
private def box23830_13_gram125_run32 : Option (Grid 12) := box23830_13_gram125_run32Rows.map Grid.ofRows
private theorem box23830_13_gram125_run32_eq : (box23830_13_gram125_run0.bind (run row23830Orientation.signs 27 0xa09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a296a1b4a243a372a072a0b1ba40a94092403240a2964253a243)) = box23830_13_gram125_run32 := by decide +kernel

private theorem box23830_13_gram125_run : box23830_13_gram124_left.bind (run row23830Orientation.signs 59 0xa09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a296a1b4a243a372a072a0b1ba40a94092403240a2964253a243a372a072a0b1a940a296a1b4a243a372a072ba40a94092403240a243a372a0724253a243a37294b064b0b69032404253a24390434351405194b0425354b1b051) = box23830_13_gram125_run32 :=
  run_from_eq row23830Orientation.signs 32 27 0xa09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a296a1b4a243a372a072a0b1ba40a94092403240a2964253a243a372a072a0b1a940a296a1b4a243a372a072ba40a94092403240a243a372a0724253a243a37294b064b0b69032404253a24390434351405194b0425354b1b051 box23830_13_gram125_run0_eq (box23830_13_gram125_run32_eq)

def box23830_13_gram125 : Tree 12 := .close 59 0xa09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a296a1b4a243a372a072a0b1ba40a94092403240a2964253a243a372a072a0b1a940a296a1b4a243a372a072ba40a94092403240a243a372a0724253a243a37294b064b0b69032404253a24390434351405194b0425354b1b051
private theorem box23830_13_gram125_checked : box23830_13_gram125.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram124_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram125_run (by decide +kernel)

private def box23830_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram124_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b051))).map Grid.toRows)
private def box23830_13_gram126_run0 : Option (Grid 12) := box23830_13_gram126_run0Rows.map Grid.ofRows
private theorem box23830_13_gram126_run0_eq : (box23830_13_gram124_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b051)) = box23830_13_gram126_run0 := by decide +kernel

private def box23830_13_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram126_run0.bind (run row23830Orientation.signs 1 0x40a6))).map Grid.toRows)
private def box23830_13_gram126_run32 : Option (Grid 12) := box23830_13_gram126_run32Rows.map Grid.ofRows
private theorem box23830_13_gram126_run32_eq : (box23830_13_gram126_run0.bind (run row23830Orientation.signs 1 0x40a6)) = box23830_13_gram126_run32 := by decide +kernel

private theorem box23830_13_gram126_run : box23830_13_gram124_right.bind (run row23830Orientation.signs 33 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b051) = box23830_13_gram126_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b051 box23830_13_gram126_run0_eq (box23830_13_gram126_run32_eq)

def box23830_13_gram126 : Tree 12 := .close 33 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b0b6904253a243904343514051425354b1b051
private theorem box23830_13_gram126_checked : box23830_13_gram126.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram124_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram126_run (by decide +kernel)

def box23830_13_gram124 : Tree 12 := .split 13 0xa372a243a372703232107385a394908380534351425121505310 1 11 (119190800971968) box23830_13_gram125 box23830_13_gram126
private theorem box23830_13_gram124_checked : box23830_13_gram124.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram124_run box23830_13_gram124_left_eq box23830_13_gram124_right_eq box23830_13_gram125_checked box23830_13_gram126_checked

private def box23830_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram123_right.bind (run row23830Orientation.signs 20 0xa372a243a37232102153a243a3723210ba94a3944253215332107385215380534351325021505310))).map Grid.toRows)
private def box23830_13_gram127_run0 : Option (Grid 12) := box23830_13_gram127_run0Rows.map Grid.ofRows
private theorem box23830_13_gram127_run0_eq : (box23830_13_gram123_right.bind (run row23830Orientation.signs 20 0xa372a243a37232102153a243a3723210ba94a3944253215332107385215380534351325021505310)) = box23830_13_gram127_run0 := by decide +kernel

private theorem box23830_13_gram127_run : box23830_13_gram123_right.bind (run row23830Orientation.signs 20 0xa372a243a37232102153a243a3723210ba94a3944253215332107385215380534351325021505310) = box23830_13_gram127_run0 :=
  box23830_13_gram127_run0_eq

private def box23830_13_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram127_run0 0 0 1 11 (119190800971968) false).map Grid.toRows)
private def box23830_13_gram127_left : Option (Grid 12) := box23830_13_gram127_leftRows.map Grid.ofRows
private theorem box23830_13_gram127_left_eq : splitChild? row23830Orientation.signs box23830_13_gram127_run0 0 0 1 11 (119190800971968) false = box23830_13_gram127_left := by decide +kernel

private def box23830_13_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram127_run0 0 0 1 11 (119190800971968) true).map Grid.toRows)
private def box23830_13_gram127_right : Option (Grid 12) := box23830_13_gram127_rightRows.map Grid.ofRows
private theorem box23830_13_gram127_right_eq : splitChild? row23830Orientation.signs box23830_13_gram127_run0 0 0 1 11 (119190800971968) true = box23830_13_gram127_right := by decide +kernel

private def box23830_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram127_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a072a960a940a296a072a0b1ba40a9409240a1b4a243a372a072a1944253a243a372703294b064b0b690324090834253a2434351405180b3425354b1b351b051))).map Grid.toRows)
private def box23830_13_gram128_run0 : Option (Grid 12) := box23830_13_gram128_run0Rows.map Grid.ofRows
private theorem box23830_13_gram128_run0_eq : (box23830_13_gram127_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a072a960a940a296a072a0b1ba40a9409240a1b4a243a372a072a1944253a243a372703294b064b0b690324090834253a2434351405180b3425354b1b351b051)) = box23830_13_gram128_run0 := by decide +kernel

private def box23830_13_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram128_run0.bind (run row23830Orientation.signs 4 0x40a6a09660a4a094))).map Grid.toRows)
private def box23830_13_gram128_run32 : Option (Grid 12) := box23830_13_gram128_run32Rows.map Grid.ofRows
private theorem box23830_13_gram128_run32_eq : (box23830_13_gram128_run0.bind (run row23830Orientation.signs 4 0x40a6a09660a4a094)) = box23830_13_gram128_run32 := by decide +kernel

private theorem box23830_13_gram128_run : box23830_13_gram127_left.bind (run row23830Orientation.signs 36 0x40a6a09660a4a094a072a960a940a296a072a0b1ba40a9409240a1b4a243a372a072a1944253a243a372703294b064b0b690324090834253a2434351405180b3425354b1b351b051) = box23830_13_gram128_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x40a6a09660a4a094a072a960a940a296a072a0b1ba40a9409240a1b4a243a372a072a1944253a243a372703294b064b0b690324090834253a2434351405180b3425354b1b351b051 box23830_13_gram128_run0_eq (box23830_13_gram128_run32_eq)

def box23830_13_gram128 : Tree 12 := .close 36 0x40a6a09660a4a094a072a960a940a296a072a0b1ba40a9409240a1b4a243a372a072a1944253a243a372703294b064b0b690324090834253a2434351405180b3425354b1b351b051
private theorem box23830_13_gram128_checked : box23830_13_gram128.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram127_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram128_run (by decide +kernel)

private def box23830_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram127_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a072a960a940a296a072a0b16490ba40a9409240a194a243a372a072703294b0324090834253a24343514051a1b480b3425354b1b351b051))).map Grid.toRows)
private def box23830_13_gram129_run0 : Option (Grid 12) := box23830_13_gram129_run0Rows.map Grid.ofRows
private theorem box23830_13_gram129_run0_eq : (box23830_13_gram127_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a072a960a940a296a072a0b16490ba40a9409240a194a243a372a072703294b0324090834253a24343514051a1b480b3425354b1b351b051)) = box23830_13_gram129_run0 := by decide +kernel

private theorem box23830_13_gram129_run : box23830_13_gram127_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a072a960a940a296a072a0b16490ba40a9409240a194a243a372a072703294b0324090834253a24343514051a1b480b3425354b1b351b051) = box23830_13_gram129_run0 :=
  box23830_13_gram129_run0_eq

def box23830_13_gram129 : Tree 12 := .close 32 0x40a6a09660a4a094a072a960a940a296a072a0b16490ba40a9409240a194a243a372a072703294b0324090834253a24343514051a1b480b3425354b1b351b051
private theorem box23830_13_gram129_checked : box23830_13_gram129.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram127_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram129_run (by decide +kernel)

def box23830_13_gram127 : Tree 12 := .split 20 0xa372a243a37232102153a243a3723210ba94a3944253215332107385215380534351325021505310 1 11 (119190800971968) box23830_13_gram128 box23830_13_gram129
private theorem box23830_13_gram127_checked : box23830_13_gram127.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram127_run box23830_13_gram127_left_eq box23830_13_gram127_right_eq box23830_13_gram128_checked box23830_13_gram129_checked

def box23830_13_gram123 : Tree 12 := .split 4 0x809191b054b1b051 0 5 (198219201960087) box23830_13_gram124 box23830_13_gram127
private theorem box23830_13_gram123_checked : box23830_13_gram123.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram123_run box23830_13_gram123_left_eq box23830_13_gram123_right_eq box23830_13_gram124_checked box23830_13_gram127_checked

private def box23830_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram122_right.bind (run row23830Orientation.signs 4 0x80b998b154b1b051))).map Grid.toRows)
private def box23830_13_gram130_run0 : Option (Grid 12) := box23830_13_gram130_run0Rows.map Grid.ofRows
private theorem box23830_13_gram130_run0_eq : (box23830_13_gram122_right.bind (run row23830Orientation.signs 4 0x80b998b154b1b051)) = box23830_13_gram130_run0 := by decide +kernel

private theorem box23830_13_gram130_run : box23830_13_gram122_right.bind (run row23830Orientation.signs 4 0x80b998b154b1b051) = box23830_13_gram130_run0 :=
  box23830_13_gram130_run0_eq

private def box23830_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram130_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23830_13_gram130_left : Option (Grid 12) := box23830_13_gram130_leftRows.map Grid.ofRows
private theorem box23830_13_gram130_left_eq : splitChild? row23830Orientation.signs box23830_13_gram130_run0 0 0 0 5 (198219201960087) false = box23830_13_gram130_left := by decide +kernel

private def box23830_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram130_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23830_13_gram130_right : Option (Grid 12) := box23830_13_gram130_rightRows.map Grid.ofRows
private theorem box23830_13_gram130_right_eq : splitChild? row23830Orientation.signs box23830_13_gram130_run0 0 0 0 5 (198219201960087) true = box23830_13_gram130_right := by decide +kernel

private def box23830_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram130_left.bind (run row23830Orientation.signs 22 0xa372a072a243a372a243a372ba94928382534253a243a372703232107385a394908342538053435121505310))).map Grid.toRows)
private def box23830_13_gram131_run0 : Option (Grid 12) := box23830_13_gram131_run0Rows.map Grid.ofRows
private theorem box23830_13_gram131_run0_eq : (box23830_13_gram130_left.bind (run row23830Orientation.signs 22 0xa372a072a243a372a243a372ba94928382534253a243a372703232107385a394908342538053435121505310)) = box23830_13_gram131_run0 := by decide +kernel

private theorem box23830_13_gram131_run : box23830_13_gram130_left.bind (run row23830Orientation.signs 22 0xa372a072a243a372a243a372ba94928382534253a243a372703232107385a394908342538053435121505310) = box23830_13_gram131_run0 :=
  box23830_13_gram131_run0_eq

private def box23830_13_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram131_run0 0 0 1 11 (129956507897808) false).map Grid.toRows)
private def box23830_13_gram131_left : Option (Grid 12) := box23830_13_gram131_leftRows.map Grid.ofRows
private theorem box23830_13_gram131_left_eq : splitChild? row23830Orientation.signs box23830_13_gram131_run0 0 0 1 11 (129956507897808) false = box23830_13_gram131_left := by decide +kernel

private def box23830_13_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram131_run0 0 0 1 11 (129956507897808) true).map Grid.toRows)
private def box23830_13_gram131_right : Option (Grid 12) := box23830_13_gram131_rightRows.map Grid.ofRows
private theorem box23830_13_gram131_right_eq : splitChild? row23830Orientation.signs box23830_13_gram131_run0 0 0 1 11 (129956507897808) true = box23830_13_gram131_right := by decide +kernel

private def box23830_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram131_left.bind (run row23830Orientation.signs 31 0x40a6a09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a1b4a243a372a07294b064b0b690ba404253a243904343514051425354b1b051))).map Grid.toRows)
private def box23830_13_gram132_run0 : Option (Grid 12) := box23830_13_gram132_run0Rows.map Grid.ofRows
private theorem box23830_13_gram132_run0_eq : (box23830_13_gram131_left.bind (run row23830Orientation.signs 31 0x40a6a09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a1b4a243a372a07294b064b0b690ba404253a243904343514051425354b1b051)) = box23830_13_gram132_run0 := by decide +kernel

private theorem box23830_13_gram132_run : box23830_13_gram131_left.bind (run row23830Orientation.signs 31 0x40a6a09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a1b4a243a372a07294b064b0b690ba404253a243904343514051425354b1b051) = box23830_13_gram132_run0 :=
  box23830_13_gram132_run0_eq

def box23830_13_gram132 : Tree 12 := .close 31 0x40a6a09660a4a094a964a07264a0a940a296a243a372a072a0b1ba40a940a1b4a243a372a07294b064b0b690ba404253a243904343514051425354b1b051
private theorem box23830_13_gram132_checked : box23830_13_gram132.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram131_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram132_run (by decide +kernel)

private def box23830_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram131_right.bind (run row23830Orientation.signs 30 0x60a4a043a372a072a342649094a642a6a29664b0a3b0b690ba40a940a24360b2a372a07294b0b690a243904343514051b253425354b1b351b251b051))).map Grid.toRows)
private def box23830_13_gram133_run0 : Option (Grid 12) := box23830_13_gram133_run0Rows.map Grid.ofRows
private theorem box23830_13_gram133_run0_eq : (box23830_13_gram131_right.bind (run row23830Orientation.signs 30 0x60a4a043a372a072a342649094a642a6a29664b0a3b0b690ba40a940a24360b2a372a07294b0b690a243904343514051b253425354b1b351b251b051)) = box23830_13_gram133_run0 := by decide +kernel

private theorem box23830_13_gram133_run : box23830_13_gram131_right.bind (run row23830Orientation.signs 30 0x60a4a043a372a072a342649094a642a6a29664b0a3b0b690ba40a940a24360b2a372a07294b0b690a243904343514051b253425354b1b351b251b051) = box23830_13_gram133_run0 :=
  box23830_13_gram133_run0_eq

def box23830_13_gram133 : Tree 12 := .close 30 0x60a4a043a372a072a342649094a642a6a29664b0a3b0b690ba40a940a24360b2a372a07294b0b690a243904343514051b253425354b1b351b251b051
private theorem box23830_13_gram133_checked : box23830_13_gram133.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram131_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram133_run (by decide +kernel)

def box23830_13_gram131 : Tree 12 := .split 22 0xa372a072a243a372a243a372ba94928382534253a243a372703232107385a394908342538053435121505310 1 11 (129956507897808) box23830_13_gram132 box23830_13_gram133
private theorem box23830_13_gram131_checked : box23830_13_gram131.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram130_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram131_run box23830_13_gram131_left_eq box23830_13_gram131_right_eq box23830_13_gram132_checked box23830_13_gram133_checked

private def box23830_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram130_right.bind (run row23830Orientation.signs 21 0xa372a243a372321042532153a243a37270323210425321533210ba94a394738590838053435121505310))).map Grid.toRows)
private def box23830_13_gram134_run0 : Option (Grid 12) := box23830_13_gram134_run0Rows.map Grid.ofRows
private theorem box23830_13_gram134_run0_eq : (box23830_13_gram130_right.bind (run row23830Orientation.signs 21 0xa372a243a372321042532153a243a37270323210425321533210ba94a394738590838053435121505310)) = box23830_13_gram134_run0 := by decide +kernel

private theorem box23830_13_gram134_run : box23830_13_gram130_right.bind (run row23830Orientation.signs 21 0xa372a243a372321042532153a243a37270323210425321533210ba94a394738590838053435121505310) = box23830_13_gram134_run0 :=
  box23830_13_gram134_run0_eq

private def box23830_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram134_run0 0 0 1 11 (129956507897808) false).map Grid.toRows)
private def box23830_13_gram134_left : Option (Grid 12) := box23830_13_gram134_leftRows.map Grid.ofRows
private theorem box23830_13_gram134_left_eq : splitChild? row23830Orientation.signs box23830_13_gram134_run0 0 0 1 11 (129956507897808) false = box23830_13_gram134_left := by decide +kernel

private def box23830_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram134_run0 0 0 1 11 (129956507897808) true).map Grid.toRows)
private def box23830_13_gram134_right : Option (Grid 12) := box23830_13_gram134_rightRows.map Grid.ofRows
private theorem box23830_13_gram134_right_eq : splitChild? row23830Orientation.signs box23830_13_gram134_run0 0 0 1 11 (129956507897808) true = box23830_13_gram134_right := by decide +kernel

private def box23830_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram134_left.bind (run row23830Orientation.signs 32 0xa094a964a07264a0649094a6a296a24360b2a372a072a0b164b0b690ba40a9409240a1b4a24360b2a372a072703294b0b6903240a19490834253a243904360b24351405194b0b69080b3b253425354b1b351b251b051))).map Grid.toRows)
private def box23830_13_gram135_run0 : Option (Grid 12) := box23830_13_gram135_run0Rows.map Grid.ofRows
private theorem box23830_13_gram135_run0_eq : (box23830_13_gram134_left.bind (run row23830Orientation.signs 32 0xa094a964a07264a0649094a6a296a24360b2a372a072a0b164b0b690ba40a9409240a1b4a24360b2a372a072703294b0b6903240a19490834253a243904360b24351405194b0b69080b3b253425354b1b351b251b051)) = box23830_13_gram135_run0 := by decide +kernel

private def box23830_13_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram135_run0.bind (run row23830Orientation.signs 11 0xa094a964a07264a0649094a6a296a24360b2a372a072))).map Grid.toRows)
private def box23830_13_gram135_run32 : Option (Grid 12) := box23830_13_gram135_run32Rows.map Grid.ofRows
private theorem box23830_13_gram135_run32_eq : (box23830_13_gram135_run0.bind (run row23830Orientation.signs 11 0xa094a964a07264a0649094a6a296a24360b2a372a072)) = box23830_13_gram135_run32 := by decide +kernel

private theorem box23830_13_gram135_run : box23830_13_gram134_left.bind (run row23830Orientation.signs 43 0xa094a964a07264a0649094a6a296a24360b2a372a072a0b164b0b690ba40a9409240a1b4a24360b2a372a072703294b0b6903240a19490834253a243904360b24351405194b0b69080b3b253425354b1b351b251b051) = box23830_13_gram135_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0xa094a964a07264a0649094a6a296a24360b2a372a072a0b164b0b690ba40a9409240a1b4a24360b2a372a072703294b0b6903240a19490834253a243904360b24351405194b0b69080b3b253425354b1b351b251b051 box23830_13_gram135_run0_eq (box23830_13_gram135_run32_eq)

def box23830_13_gram135 : Tree 12 := .close 43 0xa094a964a07264a0649094a6a296a24360b2a372a072a0b164b0b690ba40a9409240a1b4a24360b2a372a072703294b0b6903240a19490834253a243904360b24351405194b0b69080b3b253425354b1b351b251b051
private theorem box23830_13_gram135_checked : box23830_13_gram135.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram134_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram135_run (by decide +kernel)

private def box23830_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram134_right.bind (run row23830Orientation.signs 18 0x94a664b0b690a940908360b2a07294b0a24343514051b69080b3b253425354b1b351b051))).map Grid.toRows)
private def box23830_13_gram136_run0 : Option (Grid 12) := box23830_13_gram136_run0Rows.map Grid.ofRows
private theorem box23830_13_gram136_run0_eq : (box23830_13_gram134_right.bind (run row23830Orientation.signs 18 0x94a664b0b690a940908360b2a07294b0a24343514051b69080b3b253425354b1b351b051)) = box23830_13_gram136_run0 := by decide +kernel

private theorem box23830_13_gram136_run : box23830_13_gram134_right.bind (run row23830Orientation.signs 18 0x94a664b0b690a940908360b2a07294b0a24343514051b69080b3b253425354b1b351b051) = box23830_13_gram136_run0 :=
  box23830_13_gram136_run0_eq

def box23830_13_gram136 : Tree 12 := .close 18 0x94a664b0b690a940908360b2a07294b0a24343514051b69080b3b253425354b1b351b051
private theorem box23830_13_gram136_checked : box23830_13_gram136.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram134_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram136_run (by decide +kernel)

def box23830_13_gram134 : Tree 12 := .split 21 0xa372a243a372321042532153a243a37270323210425321533210ba94a394738590838053435121505310 1 11 (129956507897808) box23830_13_gram135 box23830_13_gram136
private theorem box23830_13_gram134_checked : box23830_13_gram134.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram130_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram134_run box23830_13_gram134_left_eq box23830_13_gram134_right_eq box23830_13_gram135_checked box23830_13_gram136_checked

def box23830_13_gram130 : Tree 12 := .split 4 0x80b998b154b1b051 0 5 (198219201960087) box23830_13_gram131 box23830_13_gram134
private theorem box23830_13_gram130_checked : box23830_13_gram130.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram122_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram130_run box23830_13_gram130_left_eq box23830_13_gram130_right_eq box23830_13_gram131_checked box23830_13_gram134_checked

def box23830_13_gram122 : Tree 12 := .split 0 0x0 1 11 (124573654434888) box23830_13_gram123 box23830_13_gram130
private theorem box23830_13_gram122_checked : box23830_13_gram122.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram112_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram122_run box23830_13_gram122_left_eq box23830_13_gram122_right_eq box23830_13_gram123_checked box23830_13_gram130_checked

def box23830_13_gram112 : Tree 12 := .split 0 0x0 0 5 (187478418084601) box23830_13_gram113 box23830_13_gram122
theorem box23830_13_gram112_checked : box23830_13_gram112.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram111_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram112_run box23830_13_gram112_left_eq box23830_13_gram112_right_eq box23830_13_gram113_checked box23830_13_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
