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
private def box30328_29_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram463_left.bind (run row30328Orientation.signs 9 0x72b5b2a0a0b5b052a051a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram464_run0 : Option (Grid 12) := box30328_29_gram464_run0Rows.map Grid.ofRows
private theorem box30328_29_gram464_run0_eq : (box30328_29_gram463_left.bind (run row30328Orientation.signs 9 0x72b5b2a0a0b5b052a051a1b5b2a5b0a5ba75)) = box30328_29_gram464_run0 := by decide +kernel

private theorem box30328_29_gram464_run : box30328_29_gram463_left.bind (run row30328Orientation.signs 9 0x72b5b2a0a0b5b052a051a1b5b2a5b0a5ba75) = box30328_29_gram464_run0 :=
  box30328_29_gram464_run0_eq

private def box30328_29_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram464_run0 0 0 0 5 (175578991040255) false).map Grid.toRows)
private def box30328_29_gram464_left : Option (Grid 12) := box30328_29_gram464_leftRows.map Grid.ofRows
private theorem box30328_29_gram464_left_eq : splitChild? row30328Orientation.signs box30328_29_gram464_run0 0 0 0 5 (175578991040255) false = box30328_29_gram464_left := by decide +kernel

private def box30328_29_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram464_run0 0 0 0 5 (175578991040255) true).map Grid.toRows)
private def box30328_29_gram464_right : Option (Grid 12) := box30328_29_gram464_rightRows.map Grid.ofRows
private theorem box30328_29_gram464_right_eq : splitChild? row30328Orientation.signs box30328_29_gram464_run0 0 0 0 5 (175578991040255) true = box30328_29_gram464_right := by decide +kernel

private def box30328_29_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram464_left.bind (run row30328Orientation.signs 16 0xa051a1b0b2a0a8b7a0b5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_29_gram465_run0 : Option (Grid 12) := box30328_29_gram465_run0Rows.map Grid.ofRows
private theorem box30328_29_gram465_run0_eq : (box30328_29_gram464_left.bind (run row30328Orientation.signs 16 0xa051a1b0b2a0a8b7a0b5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a0512150)) = box30328_29_gram465_run0 := by decide +kernel

private theorem box30328_29_gram465_run : box30328_29_gram464_left.bind (run row30328Orientation.signs 16 0xa051a1b0b2a0a8b7a0b5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a0512150) = box30328_29_gram465_run0 :=
  box30328_29_gram465_run0_eq

private def box30328_29_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram465_run0 0 0 0 7 (63077555366089) false).map Grid.toRows)
private def box30328_29_gram465_left : Option (Grid 12) := box30328_29_gram465_leftRows.map Grid.ofRows
private theorem box30328_29_gram465_left_eq : splitChild? row30328Orientation.signs box30328_29_gram465_run0 0 0 0 7 (63077555366089) false = box30328_29_gram465_left := by decide +kernel

private def box30328_29_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram465_run0 0 0 0 7 (63077555366089) true).map Grid.toRows)
private def box30328_29_gram465_right : Option (Grid 12) := box30328_29_gram465_rightRows.map Grid.ofRows
private theorem box30328_29_gram465_right_eq : splitChild? row30328Orientation.signs box30328_29_gram465_run0 0 0 0 7 (63077555366089) true = box30328_29_gram465_right := by decide +kernel

private def box30328_29_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram465_left.bind (run row30328Orientation.signs 11 0x92a66372a6b072a06370327082b5a0b56072b05272a0))).map Grid.toRows)
private def box30328_29_gram466_run0 : Option (Grid 12) := box30328_29_gram466_run0Rows.map Grid.ofRows
private theorem box30328_29_gram466_run0_eq : (box30328_29_gram465_left.bind (run row30328Orientation.signs 11 0x92a66372a6b072a06370327082b5a0b56072b05272a0)) = box30328_29_gram466_run0 := by decide +kernel

private theorem box30328_29_gram466_run : box30328_29_gram465_left.bind (run row30328Orientation.signs 11 0x92a66372a6b072a06370327082b5a0b56072b05272a0) = box30328_29_gram466_run0 :=
  box30328_29_gram466_run0_eq

private def box30328_29_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram466_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram466_left : Option (Grid 12) := box30328_29_gram466_leftRows.map Grid.ofRows
private theorem box30328_29_gram466_left_eq : splitChild? row30328Orientation.signs box30328_29_gram466_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram466_left := by decide +kernel

private def box30328_29_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram466_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram466_right : Option (Grid 12) := box30328_29_gram466_rightRows.map Grid.ofRows
private theorem box30328_29_gram466_right_eq : splitChild? row30328Orientation.signs box30328_29_gram466_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram466_right := by decide +kernel

private def box30328_29_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram466_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram467_run0 : Option (Grid 12) := box30328_29_gram467_run0Rows.map Grid.ofRows
private theorem box30328_29_gram467_run0_eq : (box30328_29_gram466_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram467_run0 := by decide +kernel

private theorem box30328_29_gram467_run : box30328_29_gram466_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram467_run0 :=
  box30328_29_gram467_run0_eq

def box30328_29_gram467 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram467_checked : box30328_29_gram467.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram466_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram467_run (by decide +kernel)

private def box30328_29_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram466_right.bind (run row30328Orientation.signs 32 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a68653825390a2a67291726172a0726072b0528052a2b1a451a051a6b076b065b0a1b097a0b2a072a032a0b370a3706370a270b170317063b831b7b3a782b692a68653825365b290a2a672a0726072b052a2b1b071a051a6b076b0a1b071b0b2a082a072a0b370a370a2703270b17072b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_29_gram468_run0 : Option (Grid 12) := box30328_29_gram468_run0Rows.map Grid.ofRows
private theorem box30328_29_gram468_run0_eq : (box30328_29_gram466_right.bind (run row30328Orientation.signs 32 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a68653825390a2a67291726172a0726072b0528052a2b1a451a051a6b076b065b0a1b097a0b2a072a032a0b370a3706370a270b170317063b831b7b3a782b692a68653825365b290a2a672a0726072b052a2b1b071a051a6b076b0a1b071b0b2a082a072a0b370a370a2703270b17072b5a0b571a5b0a5ba758073a85387535370)) = box30328_29_gram468_run0 := by decide +kernel

private def box30328_29_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram468_run0.bind (run row30328Orientation.signs 32 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a68653825390a2a67291726172a0726072b0528052a2b1a451a051a6b076b065b0a1b097a0b2a072a032a0b370a3706370a270b170317063b831b7b3a782b692a6))).map Grid.toRows)
private def box30328_29_gram468_run32 : Option (Grid 12) := box30328_29_gram468_run32Rows.map Grid.ofRows
private theorem box30328_29_gram468_run32_eq : (box30328_29_gram468_run0.bind (run row30328Orientation.signs 32 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a68653825390a2a67291726172a0726072b0528052a2b1a451a051a6b076b065b0a1b097a0b2a072a032a0b370a3706370a270b170317063b831b7b3a782b692a6)) = box30328_29_gram468_run32 := by decide +kernel

private def box30328_29_gram468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram468_run32.bind (run row30328Orientation.signs 19 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a6))).map Grid.toRows)
private def box30328_29_gram468_run64 : Option (Grid 12) := box30328_29_gram468_run64Rows.map Grid.ofRows
private theorem box30328_29_gram468_run64_eq : (box30328_29_gram468_run32.bind (run row30328Orientation.signs 19 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a6)) = box30328_29_gram468_run64 := by decide +kernel

private theorem box30328_29_gram468_run : box30328_29_gram466_right.bind (run row30328Orientation.signs 83 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a68653825390a2a67291726172a0726072b0528052a2b1a451a051a6b076b065b0a1b097a0b2a072a032a0b370a3706370a270b170317063b831b7b3a782b692a68653825365b290a2a672a0726072b052a2b1b071a051a6b076b0a1b071b0b2a082a072a0b370a370a2703270b17072b5a0b571a5b0a5ba758073a85387535370) = box30328_29_gram468_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a68653825390a2a67291726172a0726072b0528052a2b1a451a051a6b076b065b0a1b097a0b2a072a032a0b370a3706370a270b170317063b831b7b3a782b692a68653825365b290a2a672a0726072b052a2b1b071a051a6b076b0a1b071b0b2a082a072a0b370a370a2703270b17072b5a0b571a5b0a5ba758073a85387535370 box30328_29_gram468_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a68653825390a2a67291726172a0726072b0528052a2b1a451a051a6b076b065b0a1b097a0b2a072a032a0b370a3706370a270b170317063b831b7b3a782b692a6 box30328_29_gram468_run32_eq (box30328_29_gram468_run64_eq))

def box30328_29_gram468 : Tree 12 := .close 83 0x918491649872917261728732643176b097a072a032703160813064a961a963b843b882b692a68653825390a2a67291726172a0726072b0528052a2b1a451a051a6b076b065b0a1b097a0b2a072a032a0b370a3706370a270b170317063b831b7b3a782b692a68653825365b290a2a672a0726072b052a2b1b071a051a6b076b0a1b071b0b2a082a072a0b370a370a2703270b17072b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_29_gram468_checked : box30328_29_gram468.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram466_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram468_run (by decide +kernel)

def box30328_29_gram466 : Tree 12 := .split 11 0x92a66372a6b072a06370327082b5a0b56072b05272a0 5 7 (-199344004237883) box30328_29_gram467 box30328_29_gram468
private theorem box30328_29_gram466_checked : box30328_29_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram465_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram466_run box30328_29_gram466_left_eq box30328_29_gram466_right_eq box30328_29_gram467_checked box30328_29_gram468_checked

private def box30328_29_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram465_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram469_run0 : Option (Grid 12) := box30328_29_gram469_run0Rows.map Grid.ofRows
private theorem box30328_29_gram469_run0_eq : (box30328_29_gram465_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram469_run0 := by decide +kernel

private theorem box30328_29_gram469_run : box30328_29_gram465_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram469_run0 :=
  box30328_29_gram469_run0_eq

def box30328_29_gram469 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram469_checked : box30328_29_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram465_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram469_run (by decide +kernel)

def box30328_29_gram465 : Tree 12 := .split 16 0xa051a1b0b2a0a8b7a0b5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a0512150 0 7 (63077555366089) box30328_29_gram466 box30328_29_gram469
private theorem box30328_29_gram465_checked : box30328_29_gram465.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram464_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram465_run box30328_29_gram465_left_eq box30328_29_gram465_right_eq box30328_29_gram466_checked box30328_29_gram469_checked

private def box30328_29_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram464_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram470_run0 : Option (Grid 12) := box30328_29_gram470_run0Rows.map Grid.ofRows
private theorem box30328_29_gram470_run0_eq : (box30328_29_gram464_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram470_run0 := by decide +kernel

private theorem box30328_29_gram470_run : box30328_29_gram464_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram470_run0 :=
  box30328_29_gram470_run0_eq

def box30328_29_gram470 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram470_checked : box30328_29_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram464_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram470_run (by decide +kernel)

def box30328_29_gram464 : Tree 12 := .split 9 0x72b5b2a0a0b5b052a051a1b5b2a5b0a5ba75 0 5 (175578991040255) box30328_29_gram465 box30328_29_gram470
theorem box30328_29_gram464_checked : box30328_29_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram463_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram464_run box30328_29_gram464_left_eq box30328_29_gram464_right_eq box30328_29_gram465_checked box30328_29_gram470_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
