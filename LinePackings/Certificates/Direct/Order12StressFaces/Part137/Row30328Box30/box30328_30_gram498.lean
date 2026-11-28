module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_30_gram498_run : box30328_30_gram497_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram497_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram497_left

private def box30328_30_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram497_left 0 0 5 7 (-189682446628139) false).map Grid.toRows)
private def box30328_30_gram498_left : Option (Grid 12) := box30328_30_gram498_leftRows.map Grid.ofRows
private theorem box30328_30_gram498_left_eq : splitChild? row30328Orientation.signs box30328_30_gram497_left 0 0 5 7 (-189682446628139) false = box30328_30_gram498_left := by decide +kernel

private def box30328_30_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram497_left 0 0 5 7 (-189682446628139) true).map Grid.toRows)
private def box30328_30_gram498_right : Option (Grid 12) := box30328_30_gram498_rightRows.map Grid.ofRows
private theorem box30328_30_gram498_right_eq : splitChild? row30328Orientation.signs box30328_30_gram497_left 0 0 5 7 (-189682446628139) true = box30328_30_gram498_right := by decide +kernel

private def box30328_30_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram498_left.bind (run row30328Orientation.signs 32 0xa0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b170a0726072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram499_run0 : Option (Grid 12) := box30328_30_gram499_run0Rows.map Grid.ofRows
private theorem box30328_30_gram499_run0_eq : (box30328_30_gram498_left.bind (run row30328Orientation.signs 32 0xa0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b170a0726072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_30_gram499_run0 := by decide +kernel

private def box30328_30_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram499_run0.bind (run row30328Orientation.signs 32 0xa0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b170a0726072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b052b071a051))).map Grid.toRows)
private def box30328_30_gram499_run32 : Option (Grid 12) := box30328_30_gram499_run32Rows.map Grid.ofRows
private theorem box30328_30_gram499_run32_eq : (box30328_30_gram499_run0.bind (run row30328Orientation.signs 32 0xa0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b170a0726072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b052b071a051)) = box30328_30_gram499_run32 := by decide +kernel

private def box30328_30_gram499_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram499_run32.bind (run row30328Orientation.signs 3 0xa0726072b052))).map Grid.toRows)
private def box30328_30_gram499_run64 : Option (Grid 12) := box30328_30_gram499_run64Rows.map Grid.ofRows
private theorem box30328_30_gram499_run64_eq : (box30328_30_gram499_run32.bind (run row30328Orientation.signs 3 0xa0726072b052)) = box30328_30_gram499_run64 := by decide +kernel

private theorem box30328_30_gram499_run : box30328_30_gram498_left.bind (run row30328Orientation.signs 67 0xa0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b170a0726072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_30_gram499_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0xa0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b170a0726072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_30_gram499_run0_eq (run_from_eq row30328Orientation.signs 32 3 0xa0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b170a0726072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b052b071a051 box30328_30_gram499_run32_eq (box30328_30_gram499_run64_eq))

private def box30328_30_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram499_run64 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram499_left : Option (Grid 12) := box30328_30_gram499_leftRows.map Grid.ofRows
private theorem box30328_30_gram499_left_eq : splitChild? row30328Orientation.signs box30328_30_gram499_run64 0 0 0 5 (175832058244277) false = box30328_30_gram499_left := by decide +kernel

private def box30328_30_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram499_run64 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram499_right : Option (Grid 12) := box30328_30_gram499_rightRows.map Grid.ofRows
private theorem box30328_30_gram499_right_eq : splitChild? row30328Orientation.signs box30328_30_gram499_run64 0 0 0 5 (175832058244277) true = box30328_30_gram499_right := by decide +kernel

private def box30328_30_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram499_left.bind (run row30328Orientation.signs 32 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba7091769076a0b5b0a597a2b1a290a2917261726072b052a2b154a1a451a0514051ba2176b0a1b071b061b097a0b2a072a0ba7021ba92a6b1a290a2a672a0726072b052a2b154a1b071a451a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a6a672a0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b1702150))).map Grid.toRows)
private def box30328_30_gram500_run0 : Option (Grid 12) := box30328_30_gram500_run0Rows.map Grid.ofRows
private theorem box30328_30_gram500_run0_eq : (box30328_30_gram499_left.bind (run row30328Orientation.signs 32 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba7091769076a0b5b0a597a2b1a290a2917261726072b052a2b154a1a451a0514051ba2176b0a1b071b061b097a0b2a072a0ba7021ba92a6b1a290a2a672a0726072b052a2b154a1b071a451a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a6a672a0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b1702150)) = box30328_30_gram500_run0 := by decide +kernel

private def box30328_30_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram500_run0.bind (run row30328Orientation.signs 32 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba7091769076a0b5b0a597a2b1a290a2917261726072b052a2b154a1a451a0514051ba2176b0a1b071b061b097a0b2a072a0ba7021ba92a6b1a290a2a672a0726072))).map Grid.toRows)
private def box30328_30_gram500_run32 : Option (Grid 12) := box30328_30_gram500_run32Rows.map Grid.ofRows
private theorem box30328_30_gram500_run32_eq : (box30328_30_gram500_run0.bind (run row30328Orientation.signs 32 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba7091769076a0b5b0a597a2b1a290a2917261726072b052a2b154a1a451a0514051ba2176b0a1b071b061b097a0b2a072a0ba7021ba92a6b1a290a2a672a0726072)) = box30328_30_gram500_run32 := by decide +kernel

private def box30328_30_gram500_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram500_run32.bind (run row30328Orientation.signs 27 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba70))).map Grid.toRows)
private def box30328_30_gram500_run64 : Option (Grid 12) := box30328_30_gram500_run64Rows.map Grid.ofRows
private theorem box30328_30_gram500_run64_eq : (box30328_30_gram500_run32.bind (run row30328Orientation.signs 27 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba70)) = box30328_30_gram500_run64 := by decide +kernel

private theorem box30328_30_gram500_run : box30328_30_gram499_left.bind (run row30328Orientation.signs 91 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba7091769076a0b5b0a597a2b1a290a2917261726072b052a2b154a1a451a0514051ba2176b0a1b071b061b097a0b2a072a0ba7021ba92a6b1a290a2a672a0726072b052a2b154a1b071a451a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a6a672a0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b1702150) = box30328_30_gram500_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba7091769076a0b5b0a597a2b1a290a2917261726072b052a2b154a1a451a0514051ba2176b0a1b071b061b097a0b2a072a0ba7021ba92a6b1a290a2a672a0726072b052a2b154a1b071a451a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a6a672a0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b1702150 box30328_30_gram500_run0_eq (run_from_eq row30328Orientation.signs 32 27 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba7091769076a0b5b0a597a2b1a290a2917261726072b052a2b154a1a451a0514051ba2176b0a1b071b061b097a0b2a072a0ba7021ba92a6b1a290a2a672a0726072 box30328_30_gram500_run32_eq (box30328_30_gram500_run64_eq))

def box30328_30_gram500 : Tree 12 := .close 91 0xa470a46074607410641064a961a960a940a974969076a0b56072b0529071a451a0514051a6b076b0a1b071b097a064a0b2a072a0ba7091769076a0b5b0a597a2b1a290a2917261726072b052a2b154a1a451a0514051ba2176b0a1b071b061b097a0b2a072a0ba7021ba92a6b1a290a2a672a0726072b052a2b154a1b071a451a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a6a672a0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b1702150
private theorem box30328_30_gram500_checked : box30328_30_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram499_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram500_run (by decide +kernel)

private def box30328_30_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram499_right.bind (run row30328Orientation.signs 12 0xa072b052b071a051a1b0b2a0a2b5b1a5a072a2b1ba212150))).map Grid.toRows)
private def box30328_30_gram501_run0 : Option (Grid 12) := box30328_30_gram501_run0Rows.map Grid.ofRows
private theorem box30328_30_gram501_run0_eq : (box30328_30_gram499_right.bind (run row30328Orientation.signs 12 0xa072b052b071a051a1b0b2a0a2b5b1a5a072a2b1ba212150)) = box30328_30_gram501_run0 := by decide +kernel

private theorem box30328_30_gram501_run : box30328_30_gram499_right.bind (run row30328Orientation.signs 12 0xa072b052b071a051a1b0b2a0a2b5b1a5a072a2b1ba212150) = box30328_30_gram501_run0 :=
  box30328_30_gram501_run0_eq

private def box30328_30_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram501_run0 0 0 0 7 (41103732437500) false).map Grid.toRows)
private def box30328_30_gram501_left : Option (Grid 12) := box30328_30_gram501_leftRows.map Grid.ofRows
private theorem box30328_30_gram501_left_eq : splitChild? row30328Orientation.signs box30328_30_gram501_run0 0 0 0 7 (41103732437500) false = box30328_30_gram501_left := by decide +kernel

private def box30328_30_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram501_run0 0 0 0 7 (41103732437500) true).map Grid.toRows)
private def box30328_30_gram501_right : Option (Grid 12) := box30328_30_gram501_rightRows.map Grid.ofRows
private theorem box30328_30_gram501_right_eq : splitChild? row30328Orientation.signs box30328_30_gram501_run0 0 0 0 7 (41103732437500) true = box30328_30_gram501_right := by decide +kernel

private def box30328_30_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram501_left.bind (run row30328Orientation.signs 23 0xb0a5b0a2a2b1a0b1a1b0b2a0ba70b17021baa0b571a2b0a2a172a2b1a0b1b271b071a1b071b072a0ba70a270b170))).map Grid.toRows)
private def box30328_30_gram502_run0 : Option (Grid 12) := box30328_30_gram502_run0Rows.map Grid.ofRows
private theorem box30328_30_gram502_run0_eq : (box30328_30_gram501_left.bind (run row30328Orientation.signs 23 0xb0a5b0a2a2b1a0b1a1b0b2a0ba70b17021baa0b571a2b0a2a172a2b1a0b1b271b071a1b071b072a0ba70a270b170)) = box30328_30_gram502_run0 := by decide +kernel

private theorem box30328_30_gram502_run : box30328_30_gram501_left.bind (run row30328Orientation.signs 23 0xb0a5b0a2a2b1a0b1a1b0b2a0ba70b17021baa0b571a2b0a2a172a2b1a0b1b271b071a1b071b072a0ba70a270b170) = box30328_30_gram502_run0 :=
  box30328_30_gram502_run0_eq

def box30328_30_gram502 : Tree 12 := .close 23 0xb0a5b0a2a2b1a0b1a1b0b2a0ba70b17021baa0b571a2b0a2a172a2b1a0b1b271b071a1b071b072a0ba70a270b170
private theorem box30328_30_gram502_checked : box30328_30_gram502.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram501_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram502_run (by decide +kernel)

private def box30328_30_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram501_right.bind (run row30328Orientation.signs 32 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0b2a072a03270b310421092a6a2b5b1a5865365b290a26372a0726072b05254b1b071a051ba2176b065b0a1b071b0b2a072a0a67032703170312063b892a6a2b5b1a5865365b2a6726372a072b352b052b071a051ba2176b0a1b071b0b2a072a0a670b3703270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a063705370))).map Grid.toRows)
private def box30328_30_gram503_run0 : Option (Grid 12) := box30328_30_gram503_run0Rows.map Grid.ofRows
private theorem box30328_30_gram503_run0_eq : (box30328_30_gram501_right.bind (run row30328Orientation.signs 32 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0b2a072a03270b310421092a6a2b5b1a5865365b290a26372a0726072b05254b1b071a051ba2176b065b0a1b071b0b2a072a0a67032703170312063b892a6a2b5b1a5865365b2a6726372a072b352b052b071a051ba2176b0a1b071b0b2a072a0a670b3703270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a063705370)) = box30328_30_gram503_run0 := by decide +kernel

private def box30328_30_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram503_run0.bind (run row30328Orientation.signs 32 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0b2a072a03270b310421092a6a2b5b1a5865365b290a26372a0726072b05254b1b071a051ba2176b065b0a1b071b0b2a072a0a67032703170312063b892a6a2b5))).map Grid.toRows)
private def box30328_30_gram503_run32 : Option (Grid 12) := box30328_30_gram503_run32Rows.map Grid.ofRows
private theorem box30328_30_gram503_run32_eq : (box30328_30_gram503_run0.bind (run row30328Orientation.signs 32 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0b2a072a03270b310421092a6a2b5b1a5865365b290a26372a0726072b05254b1b071a051ba2176b065b0a1b071b0b2a072a0a67032703170312063b892a6a2b5)) = box30328_30_gram503_run32 := by decide +kernel

private def box30328_30_gram503_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram503_run32.bind (run row30328Orientation.signs 13 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0))).map Grid.toRows)
private def box30328_30_gram503_run64 : Option (Grid 12) := box30328_30_gram503_run64Rows.map Grid.ofRows
private theorem box30328_30_gram503_run64_eq : (box30328_30_gram503_run32.bind (run row30328Orientation.signs 13 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0)) = box30328_30_gram503_run64 := by decide +kernel

private theorem box30328_30_gram503_run : box30328_30_gram501_right.bind (run row30328Orientation.signs 77 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0b2a072a03270b310421092a6a2b5b1a5865365b290a26372a0726072b05254b1b071a051ba2176b065b0a1b071b0b2a072a0a67032703170312063b892a6a2b5b1a5865365b2a6726372a072b352b052b071a051ba2176b0a1b071b0b2a072a0a670b3703270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a063705370) = box30328_30_gram503_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0b2a072a03270b310421092a6a2b5b1a5865365b290a26372a0726072b05254b1b071a051ba2176b065b0a1b071b0b2a072a0a67032703170312063b892a6a2b5b1a5865365b2a6726372a072b352b052b071a051ba2176b0a1b071b0b2a072a0a670b3703270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a063705370 box30328_30_gram503_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0b2a072a03270b310421092a6a2b5b1a5865365b290a26372a0726072b05254b1b071a051ba2176b065b0a1b071b0b2a072a0a67032703170312063b892a6a2b5 box30328_30_gram503_run32_eq (box30328_30_gram503_run64_eq))

private def box30328_30_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram503_run64 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram503_left : Option (Grid 12) := box30328_30_gram503_leftRows.map Grid.ofRows
private theorem box30328_30_gram503_left_eq : splitChild? row30328Orientation.signs box30328_30_gram503_run64 0 0 5 7 (-199598293162056) false = box30328_30_gram503_left := by decide +kernel

private def box30328_30_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram503_run64 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram503_right : Option (Grid 12) := box30328_30_gram503_rightRows.map Grid.ofRows
private theorem box30328_30_gram503_right_eq : splitChild? row30328Orientation.signs box30328_30_gram503_run64 0 0 5 7 (-199598293162056) true = box30328_30_gram503_right := by decide +kernel

private def box30328_30_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram503_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram504_run0 : Option (Grid 12) := box30328_30_gram504_run0Rows.map Grid.ofRows
private theorem box30328_30_gram504_run0_eq : (box30328_30_gram503_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram504_run0 := by decide +kernel

private theorem box30328_30_gram504_run : box30328_30_gram503_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram504_run0 :=
  box30328_30_gram504_run0_eq

def box30328_30_gram504 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram504_checked : box30328_30_gram504.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram503_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram504_run (by decide +kernel)

private def box30328_30_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram503_right.bind (run row30328Orientation.signs 32 0xa08440838073a85387a243a280a2a842a2b1a0b142a1a461a4514051a1b06470a370741064a942a961a9a8b782b692a6a0b5a8538653825365b2b1a2b0a2a672637291726172607274b1a2b1a0b154a1b071a451ba21a6b076b0a1b071b0b2a072a0a2703270b17021ba82b672b5a0b571a5b0a5ba758753865365725370))).map Grid.toRows)
private def box30328_30_gram505_run0 : Option (Grid 12) := box30328_30_gram505_run0Rows.map Grid.ofRows
private theorem box30328_30_gram505_run0_eq : (box30328_30_gram503_right.bind (run row30328Orientation.signs 32 0xa08440838073a85387a243a280a2a842a2b1a0b142a1a461a4514051a1b06470a370741064a942a961a9a8b782b692a6a0b5a8538653825365b2b1a2b0a2a672637291726172607274b1a2b1a0b154a1b071a451ba21a6b076b0a1b071b0b2a072a0a2703270b17021ba82b672b5a0b571a5b0a5ba758753865365725370)) = box30328_30_gram505_run0 := by decide +kernel

private def box30328_30_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram505_run0.bind (run row30328Orientation.signs 31 0xa08440838073a85387a243a280a2a842a2b1a0b142a1a461a4514051a1b06470a370741064a942a961a9a8b782b692a6a0b5a8538653825365b2b1a2b0a2))).map Grid.toRows)
private def box30328_30_gram505_run32 : Option (Grid 12) := box30328_30_gram505_run32Rows.map Grid.ofRows
private theorem box30328_30_gram505_run32_eq : (box30328_30_gram505_run0.bind (run row30328Orientation.signs 31 0xa08440838073a85387a243a280a2a842a2b1a0b142a1a461a4514051a1b06470a370741064a942a961a9a8b782b692a6a0b5a8538653825365b2b1a2b0a2)) = box30328_30_gram505_run32 := by decide +kernel

private theorem box30328_30_gram505_run : box30328_30_gram503_right.bind (run row30328Orientation.signs 63 0xa08440838073a85387a243a280a2a842a2b1a0b142a1a461a4514051a1b06470a370741064a942a961a9a8b782b692a6a0b5a8538653825365b2b1a2b0a2a672637291726172607274b1a2b1a0b154a1b071a451ba21a6b076b0a1b071b0b2a072a0a2703270b17021ba82b672b5a0b571a5b0a5ba758753865365725370) = box30328_30_gram505_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0xa08440838073a85387a243a280a2a842a2b1a0b142a1a461a4514051a1b06470a370741064a942a961a9a8b782b692a6a0b5a8538653825365b2b1a2b0a2a672637291726172607274b1a2b1a0b154a1b071a451ba21a6b076b0a1b071b0b2a072a0a2703270b17021ba82b672b5a0b571a5b0a5ba758753865365725370 box30328_30_gram505_run0_eq (box30328_30_gram505_run32_eq)

def box30328_30_gram505 : Tree 12 := .close 63 0xa08440838073a85387a243a280a2a842a2b1a0b142a1a461a4514051a1b06470a370741064a942a961a9a8b782b692a6a0b5a8538653825365b2b1a2b0a2a672637291726172607274b1a2b1a0b154a1b071a451ba21a6b076b0a1b071b0b2a072a0a2703270b17021ba82b672b5a0b571a5b0a5ba758753865365725370
private theorem box30328_30_gram505_checked : box30328_30_gram505.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram503_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram505_run (by decide +kernel)

def box30328_30_gram503 : Tree 12 := .split 77 0x63b897a0b2a072a0b3706372a0726072b052a051405176b0a1b0b2a072a03270b310421092a6a2b5b1a5865365b290a26372a0726072b05254b1b071a051ba2176b065b0a1b071b0b2a072a0a67032703170312063b892a6a2b5b1a5865365b2a6726372a072b352b052b071a051ba2176b0a1b071b0b2a072a0a670b3703270a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a063705370 5 7 (-199598293162056) box30328_30_gram504 box30328_30_gram505
private theorem box30328_30_gram503_checked : box30328_30_gram503.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram501_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram503_run box30328_30_gram503_left_eq box30328_30_gram503_right_eq box30328_30_gram504_checked box30328_30_gram505_checked

def box30328_30_gram501 : Tree 12 := .split 12 0xa072b052b071a051a1b0b2a0a2b5b1a5a072a2b1ba212150 0 7 (41103732437500) box30328_30_gram502 box30328_30_gram503
private theorem box30328_30_gram501_checked : box30328_30_gram501.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram499_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram501_run box30328_30_gram501_left_eq box30328_30_gram501_right_eq box30328_30_gram502_checked box30328_30_gram503_checked

def box30328_30_gram499 : Tree 12 := .split 67 0xa0726072b052b071a051ba2176b0a1b071b0b2a072a0a270b170a0726072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b052b071a051ba21a1b071b0b2a0a072b052b071a051ba21a1b071b0b2a072a072b571a5a072b052b271b071a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (175832058244277) box30328_30_gram500 box30328_30_gram501
private theorem box30328_30_gram499_checked : box30328_30_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram498_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram499_run box30328_30_gram499_left_eq box30328_30_gram499_right_eq box30328_30_gram500_checked box30328_30_gram501_checked

private def box30328_30_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram498_right.bind (run row30328Orientation.signs 32 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0b2a072a0ba706470a270b170741090a2a672a0726072b05274b154a1b071a451a0514051ba2176b0a1b071b0b2a072a0ba70a270b170217072b5a0726072b05254b1b271b071a051a1b071b072a0a270b170217092a672b571a5a672a072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram506_run0 : Option (Grid 12) := box30328_30_gram506_run0Rows.map Grid.ofRows
private theorem box30328_30_gram506_run0_eq : (box30328_30_gram498_right.bind (run row30328Orientation.signs 32 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0b2a072a0ba706470a270b170741090a2a672a0726072b05274b154a1b071a451a0514051ba2176b0a1b071b0b2a072a0ba70a270b170217072b5a0726072b05254b1b271b071a051a1b071b072a0a270b170217092a672b571a5a672a072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75)) = box30328_30_gram506_run0 := by decide +kernel

private def box30328_30_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram506_run0.bind (run row30328Orientation.signs 32 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0b2a072a0ba706470a270b170741090a2a672a0726072b05274b154a1b071a451a0514051ba2176b0a1b071b0b2a072a0ba70a270b170217072b5a0726072b052))).map Grid.toRows)
private def box30328_30_gram506_run32 : Option (Grid 12) := box30328_30_gram506_run32Rows.map Grid.ofRows
private theorem box30328_30_gram506_run32_eq : (box30328_30_gram506_run0.bind (run row30328Orientation.signs 32 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0b2a072a0ba706470a270b170741090a2a672a0726072b05274b154a1b071a451a0514051ba2176b0a1b071b0b2a072a0ba70a270b170217072b5a0726072b052)) = box30328_30_gram506_run32 := by decide +kernel

private def box30328_30_gram506_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram506_run32.bind (run row30328Orientation.signs 21 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0))).map Grid.toRows)
private def box30328_30_gram506_run64 : Option (Grid 12) := box30328_30_gram506_run64Rows.map Grid.ofRows
private theorem box30328_30_gram506_run64_eq : (box30328_30_gram506_run32.bind (run row30328Orientation.signs 21 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0)) = box30328_30_gram506_run64 := by decide +kernel

private theorem box30328_30_gram506_run : box30328_30_gram498_right.bind (run row30328Orientation.signs 85 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0b2a072a0ba706470a270b170741090a2a672a0726072b05274b154a1b071a451a0514051ba2176b0a1b071b0b2a072a0ba70a270b170217072b5a0726072b05254b1b271b071a051a1b071b072a0a270b170217092a672b571a5a672a072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75) = box30328_30_gram506_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0b2a072a0ba706470a270b170741090a2a672a0726072b05274b154a1b071a451a0514051ba2176b0a1b071b0b2a072a0ba70a270b170217072b5a0726072b05254b1b271b071a051a1b071b072a0a270b170217092a672b571a5a672a072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75 box30328_30_gram506_run0_eq (run_from_eq row30328Orientation.signs 32 21 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0b2a072a0ba706470a270b170741090a2a672a0726072b05274b154a1b071a451a0514051ba2176b0a1b071b0b2a072a0ba70a270b170217072b5a0726072b052 box30328_30_gram506_run32_eq (box30328_30_gram506_run64_eq))

def box30328_30_gram506 : Tree 12 := .close 85 0xa641a1b0ba70b170a460a61064a961a991726172a0726072b052b071a451a0514051a6b076b0a1b097a0b2a072a0ba706470a270b170741090a2a672a0726072b05274b154a1b071a451a0514051ba2176b0a1b071b0b2a072a0ba70a270b170217072b5a0726072b05254b1b271b071a051a1b071b072a0a270b170217092a672b571a5a672a072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5b2a5ba75
private theorem box30328_30_gram506_checked : box30328_30_gram506.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram498_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram506_run (by decide +kernel)

def box30328_30_gram498 : Tree 12 := .split 0 0x0 5 7 (-189682446628139) box30328_30_gram499 box30328_30_gram506
theorem box30328_30_gram498_checked : box30328_30_gram498.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram497_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram498_run box30328_30_gram498_left_eq box30328_30_gram498_right_eq box30328_30_gram499_checked box30328_30_gram506_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
