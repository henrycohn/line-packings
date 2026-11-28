module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_29_gram454_run : box30328_29_gram453_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram453_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram453_left

private def box30328_29_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram453_left 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram454_left : Option (Grid 12) := box30328_29_gram454_leftRows.map Grid.ofRows
private theorem box30328_29_gram454_left_eq : splitChild? row30328Orientation.signs box30328_29_gram453_left 0 0 5 7 (-189358586733260) false = box30328_29_gram454_left := by decide +kernel

private def box30328_29_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram453_left 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram454_right : Option (Grid 12) := box30328_29_gram454_rightRows.map Grid.ofRows
private theorem box30328_29_gram454_right_eq : splitChild? row30328Orientation.signs box30328_29_gram453_left 0 0 5 7 (-189358586733260) true = box30328_29_gram454_right := by decide +kernel

private def box30328_29_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram454_left.bind (run row30328Orientation.signs 32 0xa072b052b071a051ba21a1b071b0b2a072a0a270b170b052b071a051a1b071b0b2a0a072b052b07171b0b2a072a072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram455_run0 : Option (Grid 12) := box30328_29_gram455_run0Rows.map Grid.ofRows
private theorem box30328_29_gram455_run0_eq : (box30328_29_gram454_left.bind (run row30328Orientation.signs 32 0xa072b052b071a051ba21a1b071b0b2a072a0a270b170b052b071a051a1b071b0b2a0a072b052b07171b0b2a072a072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_29_gram455_run0 := by decide +kernel

private def box30328_29_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram455_run0.bind (run row30328Orientation.signs 8 0xa072b052b071a051ba21a1b071b0b2a0))).map Grid.toRows)
private def box30328_29_gram455_run32 : Option (Grid 12) := box30328_29_gram455_run32Rows.map Grid.ofRows
private theorem box30328_29_gram455_run32_eq : (box30328_29_gram455_run0.bind (run row30328Orientation.signs 8 0xa072b052b071a051ba21a1b071b0b2a0)) = box30328_29_gram455_run32 := by decide +kernel

private theorem box30328_29_gram455_run : box30328_29_gram454_left.bind (run row30328Orientation.signs 40 0xa072b052b071a051ba21a1b071b0b2a072a0a270b170b052b071a051a1b071b0b2a0a072b052b07171b0b2a072a072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_29_gram455_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa072b052b071a051ba21a1b071b0b2a072a0a270b170b052b071a051a1b071b0b2a0a072b052b07171b0b2a072a072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_29_gram455_run0_eq (box30328_29_gram455_run32_eq)

private def box30328_29_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram455_run32 0 0 0 5 (175578991040255) false).map Grid.toRows)
private def box30328_29_gram455_left : Option (Grid 12) := box30328_29_gram455_leftRows.map Grid.ofRows
private theorem box30328_29_gram455_left_eq : splitChild? row30328Orientation.signs box30328_29_gram455_run32 0 0 0 5 (175578991040255) false = box30328_29_gram455_left := by decide +kernel

private def box30328_29_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram455_run32 0 0 0 5 (175578991040255) true).map Grid.toRows)
private def box30328_29_gram455_right : Option (Grid 12) := box30328_29_gram455_rightRows.map Grid.ofRows
private theorem box30328_29_gram455_right_eq : splitChild? row30328Orientation.signs box30328_29_gram455_run32 0 0 0 5 (175578991040255) true = box30328_29_gram455_right := by decide +kernel

private def box30328_29_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram455_left.bind (run row30328Orientation.signs 32 0xa641a1b0ba70a46064506510541064a961a940a990a691769076a0b5b0a565b297a2b1a2b0a290a2a672917261726072a2b1a451a0514051a6b076b0a1b097a0b2a072a0ba7021ba92a6a0b5b0a5b1a290a2a6726072b052a2b154a1a451a051ba21a6b076b0a1b0b2a072a0ba70a270b17092a6a0726072b052b071a051ba21a1b071b0b2a072a0a270b1702150))).map Grid.toRows)
private def box30328_29_gram456_run0 : Option (Grid 12) := box30328_29_gram456_run0Rows.map Grid.ofRows
private theorem box30328_29_gram456_run0_eq : (box30328_29_gram455_left.bind (run row30328Orientation.signs 32 0xa641a1b0ba70a46064506510541064a961a940a990a691769076a0b5b0a565b297a2b1a2b0a290a2a672917261726072a2b1a451a0514051a6b076b0a1b097a0b2a072a0ba7021ba92a6a0b5b0a5b1a290a2a6726072b052a2b154a1a451a051ba21a6b076b0a1b0b2a072a0ba70a270b17092a6a0726072b052b071a051ba21a1b071b0b2a072a0a270b1702150)) = box30328_29_gram456_run0 := by decide +kernel

private def box30328_29_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram456_run0.bind (run row30328Orientation.signs 32 0xa641a1b0ba70a46064506510541064a961a940a990a691769076a0b5b0a565b297a2b1a2b0a290a2a672917261726072a2b1a451a0514051a6b076b0a1b097a0b2a072a0ba7021ba92a6a0b5b0a5))).map Grid.toRows)
private def box30328_29_gram456_run32 : Option (Grid 12) := box30328_29_gram456_run32Rows.map Grid.ofRows
private theorem box30328_29_gram456_run32_eq : (box30328_29_gram456_run0.bind (run row30328Orientation.signs 32 0xa641a1b0ba70a46064506510541064a961a940a990a691769076a0b5b0a565b297a2b1a2b0a290a2a672917261726072a2b1a451a0514051a6b076b0a1b097a0b2a072a0ba7021ba92a6a0b5b0a5)) = box30328_29_gram456_run32 := by decide +kernel

private def box30328_29_gram456_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram456_run32.bind (run row30328Orientation.signs 7 0xa641a1b0ba70a460645065105410))).map Grid.toRows)
private def box30328_29_gram456_run64 : Option (Grid 12) := box30328_29_gram456_run64Rows.map Grid.ofRows
private theorem box30328_29_gram456_run64_eq : (box30328_29_gram456_run32.bind (run row30328Orientation.signs 7 0xa641a1b0ba70a460645065105410)) = box30328_29_gram456_run64 := by decide +kernel

private theorem box30328_29_gram456_run : box30328_29_gram455_left.bind (run row30328Orientation.signs 71 0xa641a1b0ba70a46064506510541064a961a940a990a691769076a0b5b0a565b297a2b1a2b0a290a2a672917261726072a2b1a451a0514051a6b076b0a1b097a0b2a072a0ba7021ba92a6a0b5b0a5b1a290a2a6726072b052a2b154a1a451a051ba21a6b076b0a1b0b2a072a0ba70a270b17092a6a0726072b052b071a051ba21a1b071b0b2a072a0a270b1702150) = box30328_29_gram456_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0xa641a1b0ba70a46064506510541064a961a940a990a691769076a0b5b0a565b297a2b1a2b0a290a2a672917261726072a2b1a451a0514051a6b076b0a1b097a0b2a072a0ba7021ba92a6a0b5b0a5b1a290a2a6726072b052a2b154a1a451a051ba21a6b076b0a1b0b2a072a0ba70a270b17092a6a0726072b052b071a051ba21a1b071b0b2a072a0a270b1702150 box30328_29_gram456_run0_eq (run_from_eq row30328Orientation.signs 32 7 0xa641a1b0ba70a46064506510541064a961a940a990a691769076a0b5b0a565b297a2b1a2b0a290a2a672917261726072a2b1a451a0514051a6b076b0a1b097a0b2a072a0ba7021ba92a6a0b5b0a5 box30328_29_gram456_run32_eq (box30328_29_gram456_run64_eq))

def box30328_29_gram456 : Tree 12 := .close 71 0xa641a1b0ba70a46064506510541064a961a940a990a691769076a0b5b0a565b297a2b1a2b0a290a2a672917261726072a2b1a451a0514051a6b076b0a1b097a0b2a072a0ba7021ba92a6a0b5b0a5b1a290a2a6726072b052a2b154a1a451a051ba21a6b076b0a1b0b2a072a0ba70a270b17092a6a0726072b052b071a051ba21a1b071b0b2a072a0a270b1702150
private theorem box30328_29_gram456_checked : box30328_29_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram455_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram456_run (by decide +kernel)

private def box30328_29_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram455_right.bind (run row30328Orientation.signs 32 0x6072b052a05176b0a1b0b2a072a0ba70a2b5b1a590a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba7092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0ba70a2b5b1a5b2a0a0726072a2b1b071a051ba21a1b071b0b170ba502150))).map Grid.toRows)
private def box30328_29_gram457_run0 : Option (Grid 12) := box30328_29_gram457_run0Rows.map Grid.ofRows
private theorem box30328_29_gram457_run0_eq : (box30328_29_gram455_right.bind (run row30328Orientation.signs 32 0x6072b052a05176b0a1b0b2a072a0ba70a2b5b1a590a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba7092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0ba70a2b5b1a5b2a0a0726072a2b1b071a051ba21a1b071b0b170ba502150)) = box30328_29_gram457_run0 := by decide +kernel

private def box30328_29_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram457_run0.bind (run row30328Orientation.signs 19 0x6072b052a05176b0a1b0b2a072a0ba70a2b5b1a590a2a0726072b052b071a051ba2176b0a1b0))).map Grid.toRows)
private def box30328_29_gram457_run32 : Option (Grid 12) := box30328_29_gram457_run32Rows.map Grid.ofRows
private theorem box30328_29_gram457_run32_eq : (box30328_29_gram457_run0.bind (run row30328Orientation.signs 19 0x6072b052a05176b0a1b0b2a072a0ba70a2b5b1a590a2a0726072b052b071a051ba2176b0a1b0)) = box30328_29_gram457_run32 := by decide +kernel

private theorem box30328_29_gram457_run : box30328_29_gram455_right.bind (run row30328Orientation.signs 51 0x6072b052a05176b0a1b0b2a072a0ba70a2b5b1a590a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba7092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0ba70a2b5b1a5b2a0a0726072a2b1b071a051ba21a1b071b0b170ba502150) = box30328_29_gram457_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x6072b052a05176b0a1b0b2a072a0ba70a2b5b1a590a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba7092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0ba70a2b5b1a5b2a0a0726072a2b1b071a051ba21a1b071b0b170ba502150 box30328_29_gram457_run0_eq (box30328_29_gram457_run32_eq)

private def box30328_29_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram457_run32 0 0 0 7 (40577268231256) false).map Grid.toRows)
private def box30328_29_gram457_left : Option (Grid 12) := box30328_29_gram457_leftRows.map Grid.ofRows
private theorem box30328_29_gram457_left_eq : splitChild? row30328Orientation.signs box30328_29_gram457_run32 0 0 0 7 (40577268231256) false = box30328_29_gram457_left := by decide +kernel

private def box30328_29_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram457_run32 0 0 0 7 (40577268231256) true).map Grid.toRows)
private def box30328_29_gram457_right : Option (Grid 12) := box30328_29_gram457_rightRows.map Grid.ofRows
private theorem box30328_29_gram457_right_eq : splitChild? row30328Orientation.signs box30328_29_gram457_run32 0 0 0 7 (40577268231256) true = box30328_29_gram457_right := by decide +kernel

private def box30328_29_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram457_left.bind (run row30328Orientation.signs 29 0x762176b071b072a0b1a021ba61a9a0b5b0a571a2b0a2a672a172917261726072a2b172b1a0b1b271ba2176b0a1b071b097a072a0ba70a270b170))).map Grid.toRows)
private def box30328_29_gram458_run0 : Option (Grid 12) := box30328_29_gram458_run0Rows.map Grid.ofRows
private theorem box30328_29_gram458_run0_eq : (box30328_29_gram457_left.bind (run row30328Orientation.signs 29 0x762176b071b072a0b1a021ba61a9a0b5b0a571a2b0a2a672a172917261726072a2b172b1a0b1b271ba2176b0a1b071b097a072a0ba70a270b170)) = box30328_29_gram458_run0 := by decide +kernel

private theorem box30328_29_gram458_run : box30328_29_gram457_left.bind (run row30328Orientation.signs 29 0x762176b071b072a0b1a021ba61a9a0b5b0a571a2b0a2a672a172917261726072a2b172b1a0b1b271ba2176b0a1b071b097a072a0ba70a270b170) = box30328_29_gram458_run0 :=
  box30328_29_gram458_run0_eq

def box30328_29_gram458 : Tree 12 := .close 29 0x762176b071b072a0b1a021ba61a9a0b5b0a571a2b0a2a672a172917261726072a2b172b1a0b1b271ba2176b0a1b071b097a072a0ba70a270b170
private theorem box30328_29_gram458_checked : box30328_29_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram457_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram458_run (by decide +kernel)

private def box30328_29_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram457_right.bind (run row30328Orientation.signs 6 0xa2b5a0b5b1a5b0a5b2a0ba70))).map Grid.toRows)
private def box30328_29_gram459_run0 : Option (Grid 12) := box30328_29_gram459_run0Rows.map Grid.ofRows
private theorem box30328_29_gram459_run0_eq : (box30328_29_gram457_right.bind (run row30328Orientation.signs 6 0xa2b5a0b5b1a5b0a5b2a0ba70)) = box30328_29_gram459_run0 := by decide +kernel

private theorem box30328_29_gram459_run : box30328_29_gram457_right.bind (run row30328Orientation.signs 6 0xa2b5a0b5b1a5b0a5b2a0ba70) = box30328_29_gram459_run0 :=
  box30328_29_gram459_run0_eq

private def box30328_29_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram459_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram459_left : Option (Grid 12) := box30328_29_gram459_leftRows.map Grid.ofRows
private theorem box30328_29_gram459_left_eq : splitChild? row30328Orientation.signs box30328_29_gram459_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram459_left := by decide +kernel

private def box30328_29_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram459_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram459_right : Option (Grid 12) := box30328_29_gram459_rightRows.map Grid.ofRows
private theorem box30328_29_gram459_right_eq : splitChild? row30328Orientation.signs box30328_29_gram459_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram459_right := by decide +kernel

private def box30328_29_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram459_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram460_run0 : Option (Grid 12) := box30328_29_gram460_run0Rows.map Grid.ofRows
private theorem box30328_29_gram460_run0_eq : (box30328_29_gram459_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram460_run0 := by decide +kernel

private theorem box30328_29_gram460_run : box30328_29_gram459_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram460_run0 :=
  box30328_29_gram460_run0_eq

def box30328_29_gram460 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram460_checked : box30328_29_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram459_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram460_run (by decide +kernel)

private def box30328_29_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram459_right.bind (run row30328Orientation.signs 32 0x726176b072a061a9a0b5b0a2a672917261726072a2b1a0b1b071a6b076b0a1b071b097a0b2a072a0a270b17021ba72b5a0b571a5b0a5ba756072b052a051ba2176b0a1b0b2a072a0))).map Grid.toRows)
private def box30328_29_gram461_run0 : Option (Grid 12) := box30328_29_gram461_run0Rows.map Grid.ofRows
private theorem box30328_29_gram461_run0_eq : (box30328_29_gram459_right.bind (run row30328Orientation.signs 32 0x726176b072a061a9a0b5b0a2a672917261726072a2b1a0b1b071a6b076b0a1b071b097a0b2a072a0a270b17021ba72b5a0b571a5b0a5ba756072b052a051ba2176b0a1b0b2a072a0)) = box30328_29_gram461_run0 := by decide +kernel

private def box30328_29_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram461_run0.bind (run row30328Orientation.signs 4 0x726176b072a061a9))).map Grid.toRows)
private def box30328_29_gram461_run32 : Option (Grid 12) := box30328_29_gram461_run32Rows.map Grid.ofRows
private theorem box30328_29_gram461_run32_eq : (box30328_29_gram461_run0.bind (run row30328Orientation.signs 4 0x726176b072a061a9)) = box30328_29_gram461_run32 := by decide +kernel

private theorem box30328_29_gram461_run : box30328_29_gram459_right.bind (run row30328Orientation.signs 36 0x726176b072a061a9a0b5b0a2a672917261726072a2b1a0b1b071a6b076b0a1b071b097a0b2a072a0a270b17021ba72b5a0b571a5b0a5ba756072b052a051ba2176b0a1b0b2a072a0) = box30328_29_gram461_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x726176b072a061a9a0b5b0a2a672917261726072a2b1a0b1b071a6b076b0a1b071b097a0b2a072a0a270b17021ba72b5a0b571a5b0a5ba756072b052a051ba2176b0a1b0b2a072a0 box30328_29_gram461_run0_eq (box30328_29_gram461_run32_eq)

def box30328_29_gram461 : Tree 12 := .close 36 0x726176b072a061a9a0b5b0a2a672917261726072a2b1a0b1b071a6b076b0a1b071b097a0b2a072a0a270b17021ba72b5a0b571a5b0a5ba756072b052a051ba2176b0a1b0b2a072a0
private theorem box30328_29_gram461_checked : box30328_29_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram459_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram461_run (by decide +kernel)

def box30328_29_gram459 : Tree 12 := .split 6 0xa2b5a0b5b1a5b0a5b2a0ba70 5 7 (-199344004237883) box30328_29_gram460 box30328_29_gram461
private theorem box30328_29_gram459_checked : box30328_29_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram457_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram459_run box30328_29_gram459_left_eq box30328_29_gram459_right_eq box30328_29_gram460_checked box30328_29_gram461_checked

def box30328_29_gram457 : Tree 12 := .split 51 0x6072b052a05176b0a1b0b2a072a0ba70a2b5b1a590a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba7092a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0ba70a2b5b1a5b2a0a0726072a2b1b071a051ba21a1b071b0b170ba502150 0 7 (40577268231256) box30328_29_gram458 box30328_29_gram459
private theorem box30328_29_gram457_checked : box30328_29_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram455_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram457_run box30328_29_gram457_left_eq box30328_29_gram457_right_eq box30328_29_gram458_checked box30328_29_gram459_checked

def box30328_29_gram455 : Tree 12 := .split 40 0xa072b052b071a051ba21a1b071b0b2a072a0a270b170b052b071a051a1b071b0b2a0a072b052b07171b0b2a072a072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (175578991040255) box30328_29_gram456 box30328_29_gram457
private theorem box30328_29_gram455_checked : box30328_29_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram454_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram455_run box30328_29_gram455_left_eq box30328_29_gram455_right_eq box30328_29_gram456_checked box30328_29_gram457_checked

private def box30328_29_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram454_right.bind (run row30328Orientation.signs 32 0x61a9a67291726172a6b076b0a1b071b097a072a0ba70a270b17021ba92a690a2a0726072b052a051ba21a6b076b0a1b0b2a072a0ba70a0726072b052b271b071a051ba21a1b071b072a0a270b170217092a672b571a5a672b052b071a051a1b071b0b2a0a072b052b071a05172a0712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram462_run0 : Option (Grid 12) := box30328_29_gram462_run0Rows.map Grid.ofRows
private theorem box30328_29_gram462_run0_eq : (box30328_29_gram454_right.bind (run row30328Orientation.signs 32 0x61a9a67291726172a6b076b0a1b071b097a072a0ba70a270b17021ba92a690a2a0726072b052a051ba21a6b076b0a1b0b2a072a0ba70a0726072b052b271b071a051ba21a1b071b072a0a270b170217092a672b571a5a672b052b071a051a1b071b0b2a0a072b052b071a05172a0712072b5a1b5b2a571a5b0a5ba75)) = box30328_29_gram462_run0 := by decide +kernel

private def box30328_29_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram462_run0.bind (run row30328Orientation.signs 30 0x61a9a67291726172a6b076b0a1b071b097a072a0ba70a270b17021ba92a690a2a0726072b052a051ba21a6b076b0a1b0b2a072a0ba70a0726072b052))).map Grid.toRows)
private def box30328_29_gram462_run32 : Option (Grid 12) := box30328_29_gram462_run32Rows.map Grid.ofRows
private theorem box30328_29_gram462_run32_eq : (box30328_29_gram462_run0.bind (run row30328Orientation.signs 30 0x61a9a67291726172a6b076b0a1b071b097a072a0ba70a270b17021ba92a690a2a0726072b052a051ba21a6b076b0a1b0b2a072a0ba70a0726072b052)) = box30328_29_gram462_run32 := by decide +kernel

private theorem box30328_29_gram462_run : box30328_29_gram454_right.bind (run row30328Orientation.signs 62 0x61a9a67291726172a6b076b0a1b071b097a072a0ba70a270b17021ba92a690a2a0726072b052a051ba21a6b076b0a1b0b2a072a0ba70a0726072b052b271b071a051ba21a1b071b072a0a270b170217092a672b571a5a672b052b071a051a1b071b0b2a0a072b052b071a05172a0712072b5a1b5b2a571a5b0a5ba75) = box30328_29_gram462_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x61a9a67291726172a6b076b0a1b071b097a072a0ba70a270b17021ba92a690a2a0726072b052a051ba21a6b076b0a1b0b2a072a0ba70a0726072b052b271b071a051ba21a1b071b072a0a270b170217092a672b571a5a672b052b071a051a1b071b0b2a0a072b052b071a05172a0712072b5a1b5b2a571a5b0a5ba75 box30328_29_gram462_run0_eq (box30328_29_gram462_run32_eq)

def box30328_29_gram462 : Tree 12 := .close 62 0x61a9a67291726172a6b076b0a1b071b097a072a0ba70a270b17021ba92a690a2a0726072b052a051ba21a6b076b0a1b0b2a072a0ba70a0726072b052b271b071a051ba21a1b071b072a0a270b170217092a672b571a5a672b052b071a051a1b071b0b2a0a072b052b071a05172a0712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_29_gram462_checked : box30328_29_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram454_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram462_run (by decide +kernel)

def box30328_29_gram454 : Tree 12 := .split 0 0x0 5 7 (-189358586733260) box30328_29_gram455 box30328_29_gram462
theorem box30328_29_gram454_checked : box30328_29_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram453_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram454_run box30328_29_gram454_left_eq box30328_29_gram454_right_eq box30328_29_gram455_checked box30328_29_gram462_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
