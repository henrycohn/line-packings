module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram386_right.bind (run row30328Orientation.signs 3 0x65a772a6a672))).map Grid.toRows)
private def box30328_19_gram456_run0 : Option (Grid 12) := box30328_19_gram456_run0Rows.map Grid.ofRows
private theorem box30328_19_gram456_run0_eq : (box30328_19_gram386_right.bind (run row30328Orientation.signs 3 0x65a772a6a672)) = box30328_19_gram456_run0 := by decide +kernel

private theorem box30328_19_gram456_run : box30328_19_gram386_right.bind (run row30328Orientation.signs 3 0x65a772a6a672) = box30328_19_gram456_run0 :=
  box30328_19_gram456_run0_eq

private def box30328_19_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram456_run0 0 0 0 5 (161577011761072) false).map Grid.toRows)
private def box30328_19_gram456_left : Option (Grid 12) := box30328_19_gram456_leftRows.map Grid.ofRows
private theorem box30328_19_gram456_left_eq : splitChild? row30328Orientation.signs box30328_19_gram456_run0 0 0 0 5 (161577011761072) false = box30328_19_gram456_left := by decide +kernel

private def box30328_19_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram456_run0 0 0 0 5 (161577011761072) true).map Grid.toRows)
private def box30328_19_gram456_right : Option (Grid 12) := box30328_19_gram456_rightRows.map Grid.ofRows
private theorem box30328_19_gram456_right_eq : splitChild? row30328Orientation.signs box30328_19_gram456_run0 0 0 0 5 (161577011761072) true = box30328_19_gram456_right := by decide +kernel

private theorem box30328_19_gram457_run : box30328_19_gram456_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram456_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram456_left

private def box30328_19_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram456_left 0 0 0 7 (161577011761072) false).map Grid.toRows)
private def box30328_19_gram457_left : Option (Grid 12) := box30328_19_gram457_leftRows.map Grid.ofRows
private theorem box30328_19_gram457_left_eq : splitChild? row30328Orientation.signs box30328_19_gram456_left 0 0 0 7 (161577011761072) false = box30328_19_gram457_left := by decide +kernel

private def box30328_19_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram456_left 0 0 0 7 (161577011761072) true).map Grid.toRows)
private def box30328_19_gram457_right : Option (Grid 12) := box30328_19_gram457_rightRows.map Grid.ofRows
private theorem box30328_19_gram457_right_eq : splitChild? row30328Orientation.signs box30328_19_gram456_left 0 0 0 7 (161577011761072) true = box30328_19_gram457_right := by decide +kernel

private theorem box30328_19_gram458_run : box30328_19_gram457_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram457_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram457_left

private def box30328_19_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram457_left 0 0 5 7 (-83486005438292) false).map Grid.toRows)
private def box30328_19_gram458_left : Option (Grid 12) := box30328_19_gram458_leftRows.map Grid.ofRows
private theorem box30328_19_gram458_left_eq : splitChild? row30328Orientation.signs box30328_19_gram457_left 0 0 5 7 (-83486005438292) false = box30328_19_gram458_left := by decide +kernel

private def box30328_19_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram457_left 0 0 5 7 (-83486005438292) true).map Grid.toRows)
private def box30328_19_gram458_right : Option (Grid 12) := box30328_19_gram458_rightRows.map Grid.ofRows
private theorem box30328_19_gram458_right_eq : splitChild? row30328Orientation.signs box30328_19_gram457_left 0 0 5 7 (-83486005438292) true = box30328_19_gram458_right := by decide +kernel

private def box30328_19_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram458_left.bind (run row30328Orientation.signs 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_19_gram459_run0 : Option (Grid 12) := box30328_19_gram459_run0Rows.map Grid.ofRows
private theorem box30328_19_gram459_run0_eq : (box30328_19_gram458_left.bind (run row30328Orientation.signs 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75)) = box30328_19_gram459_run0 := by decide +kernel

private theorem box30328_19_gram459_run : box30328_19_gram458_left.bind (run row30328Orientation.signs 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75) = box30328_19_gram459_run0 :=
  box30328_19_gram459_run0_eq

private def box30328_19_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram459_run0 0 0 0 5 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram459_left : Option (Grid 12) := box30328_19_gram459_leftRows.map Grid.ofRows
private theorem box30328_19_gram459_left_eq : splitChild? row30328Orientation.signs box30328_19_gram459_run0 0 0 0 5 (138624396537688) false = box30328_19_gram459_left := by decide +kernel

private def box30328_19_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram459_run0 0 0 0 5 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram459_right : Option (Grid 12) := box30328_19_gram459_rightRows.map Grid.ofRows
private theorem box30328_19_gram459_right_eq : splitChild? row30328Orientation.signs box30328_19_gram459_run0 0 0 0 5 (138624396537688) true = box30328_19_gram459_right := by decide +kernel

private def box30328_19_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram459_left.bind (run row30328Orientation.signs 5 0x312082b6b05286502150))).map Grid.toRows)
private def box30328_19_gram460_run0 : Option (Grid 12) := box30328_19_gram460_run0Rows.map Grid.ofRows
private theorem box30328_19_gram460_run0_eq : (box30328_19_gram459_left.bind (run row30328Orientation.signs 5 0x312082b6b05286502150)) = box30328_19_gram460_run0 := by decide +kernel

private theorem box30328_19_gram460_run : box30328_19_gram459_left.bind (run row30328Orientation.signs 5 0x312082b6b05286502150) = box30328_19_gram460_run0 :=
  box30328_19_gram460_run0_eq

private def box30328_19_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram460_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram460_left : Option (Grid 12) := box30328_19_gram460_leftRows.map Grid.ofRows
private theorem box30328_19_gram460_left_eq : splitChild? row30328Orientation.signs box30328_19_gram460_run0 0 0 0 7 (138624396537688) false = box30328_19_gram460_left := by decide +kernel

private def box30328_19_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram460_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram460_right : Option (Grid 12) := box30328_19_gram460_rightRows.map Grid.ofRows
private theorem box30328_19_gram460_right_eq : splitChild? row30328Orientation.signs box30328_19_gram460_run0 0 0 0 7 (138624396537688) true = box30328_19_gram460_right := by decide +kernel

private def box30328_19_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram460_left.bind (run row30328Orientation.signs 24 0x6352657032507630531063b860b853b731b7b38787b5867580758570873071a5805282508230a1b7b0a7a07232707120))).map Grid.toRows)
private def box30328_19_gram461_run0 : Option (Grid 12) := box30328_19_gram461_run0Rows.map Grid.ofRows
private theorem box30328_19_gram461_run0_eq : (box30328_19_gram460_left.bind (run row30328Orientation.signs 24 0x6352657032507630531063b860b853b731b7b38787b5867580758570873071a5805282508230a1b7b0a7a07232707120)) = box30328_19_gram461_run0 := by decide +kernel

private theorem box30328_19_gram461_run : box30328_19_gram460_left.bind (run row30328Orientation.signs 24 0x6352657032507630531063b860b853b731b7b38787b5867580758570873071a5805282508230a1b7b0a7a07232707120) = box30328_19_gram461_run0 :=
  box30328_19_gram461_run0_eq

def box30328_19_gram461 : Tree 12 := .close 24 0x6352657032507630531063b860b853b731b7b38787b5867580758570873071a5805282508230a1b7b0a7a07232707120
private theorem box30328_19_gram461_checked : box30328_19_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram460_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram461_run (by decide +kernel)

private def box30328_19_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram460_right.bind (run row30328Orientation.signs 24 0x87656573538087306520532063b860b8b376b052805263708250b0a782b6b2a68273a0738073a6726372a07232707230))).map Grid.toRows)
private def box30328_19_gram462_run0 : Option (Grid 12) := box30328_19_gram462_run0Rows.map Grid.ofRows
private theorem box30328_19_gram462_run0_eq : (box30328_19_gram460_right.bind (run row30328Orientation.signs 24 0x87656573538087306520532063b860b8b376b052805263708250b0a782b6b2a68273a0738073a6726372a07232707230)) = box30328_19_gram462_run0 := by decide +kernel

private theorem box30328_19_gram462_run : box30328_19_gram460_right.bind (run row30328Orientation.signs 24 0x87656573538087306520532063b860b8b376b052805263708250b0a782b6b2a68273a0738073a6726372a07232707230) = box30328_19_gram462_run0 :=
  box30328_19_gram462_run0_eq

def box30328_19_gram462 : Tree 12 := .close 24 0x87656573538087306520532063b860b8b376b052805263708250b0a782b6b2a68273a0738073a6726372a07232707230
private theorem box30328_19_gram462_checked : box30328_19_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram460_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram462_run (by decide +kernel)

def box30328_19_gram460 : Tree 12 := .split 5 0x312082b6b05286502150 0 7 (138624396537688) box30328_19_gram461 box30328_19_gram462
private theorem box30328_19_gram460_checked : box30328_19_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram459_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram460_run box30328_19_gram460_left_eq box30328_19_gram460_right_eq box30328_19_gram461_checked box30328_19_gram462_checked

private def box30328_19_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram459_right.bind (run row30328Orientation.signs 15 0x763063b8b387867587308052821080528210805282b68650605281502150))).map Grid.toRows)
private def box30328_19_gram463_run0 : Option (Grid 12) := box30328_19_gram463_run0Rows.map Grid.ofRows
private theorem box30328_19_gram463_run0_eq : (box30328_19_gram459_right.bind (run row30328Orientation.signs 15 0x763063b8b387867587308052821080528210805282b68650605281502150)) = box30328_19_gram463_run0 := by decide +kernel

private theorem box30328_19_gram463_run : box30328_19_gram459_right.bind (run row30328Orientation.signs 15 0x763063b8b387867587308052821080528210805282b68650605281502150) = box30328_19_gram463_run0 :=
  box30328_19_gram463_run0_eq

def box30328_19_gram463 : Tree 12 := .close 15 0x763063b8b387867587308052821080528210805282b68650605281502150
private theorem box30328_19_gram463_checked : box30328_19_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram459_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram463_run (by decide +kernel)

def box30328_19_gram459 : Tree 12 := .split 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75 0 5 (138624396537688) box30328_19_gram460 box30328_19_gram463
private theorem box30328_19_gram459_checked : box30328_19_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram458_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram459_run box30328_19_gram459_left_eq box30328_19_gram459_right_eq box30328_19_gram460_checked box30328_19_gram463_checked

private def box30328_19_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram458_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_19_gram464_run0 : Option (Grid 12) := box30328_19_gram464_run0Rows.map Grid.ofRows
private theorem box30328_19_gram464_run0_eq : (box30328_19_gram458_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_19_gram464_run0 := by decide +kernel

private theorem box30328_19_gram464_run : box30328_19_gram458_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_19_gram464_run0 :=
  box30328_19_gram464_run0_eq

def box30328_19_gram464 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_19_gram464_checked : box30328_19_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram458_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram464_run (by decide +kernel)

def box30328_19_gram458 : Tree 12 := .split 0 0x0 5 7 (-83486005438292) box30328_19_gram459 box30328_19_gram464
private theorem box30328_19_gram458_checked : box30328_19_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram457_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram458_run box30328_19_gram458_left_eq box30328_19_gram458_right_eq box30328_19_gram459_checked box30328_19_gram464_checked

private def box30328_19_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram457_right.bind (run row30328Orientation.signs 7 0xa2733270723032a7a37232707230))).map Grid.toRows)
private def box30328_19_gram465_run0 : Option (Grid 12) := box30328_19_gram465_run0Rows.map Grid.ofRows
private theorem box30328_19_gram465_run0_eq : (box30328_19_gram457_right.bind (run row30328Orientation.signs 7 0xa2733270723032a7a37232707230)) = box30328_19_gram465_run0 := by decide +kernel

private theorem box30328_19_gram465_run : box30328_19_gram457_right.bind (run row30328Orientation.signs 7 0xa2733270723032a7a37232707230) = box30328_19_gram465_run0 :=
  box30328_19_gram465_run0_eq

def box30328_19_gram465 : Tree 12 := .close 7 0xa2733270723032a7a37232707230
private theorem box30328_19_gram465_checked : box30328_19_gram465.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram457_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram465_run (by decide +kernel)

def box30328_19_gram457 : Tree 12 := .split 0 0x0 0 7 (161577011761072) box30328_19_gram458 box30328_19_gram465
private theorem box30328_19_gram457_checked : box30328_19_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram456_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram457_run box30328_19_gram457_left_eq box30328_19_gram457_right_eq box30328_19_gram458_checked box30328_19_gram465_checked

private def box30328_19_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram456_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_19_gram466_run0 : Option (Grid 12) := box30328_19_gram466_run0Rows.map Grid.ofRows
private theorem box30328_19_gram466_run0_eq : (box30328_19_gram456_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_19_gram466_run0 := by decide +kernel

private theorem box30328_19_gram466_run : box30328_19_gram456_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_19_gram466_run0 :=
  box30328_19_gram466_run0_eq

private def box30328_19_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram466_run0 0 0 0 7 (161577011761072) false).map Grid.toRows)
private def box30328_19_gram466_left : Option (Grid 12) := box30328_19_gram466_leftRows.map Grid.ofRows
private theorem box30328_19_gram466_left_eq : splitChild? row30328Orientation.signs box30328_19_gram466_run0 0 0 0 7 (161577011761072) false = box30328_19_gram466_left := by decide +kernel

private def box30328_19_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram466_run0 0 0 0 7 (161577011761072) true).map Grid.toRows)
private def box30328_19_gram466_right : Option (Grid 12) := box30328_19_gram466_rightRows.map Grid.ofRows
private theorem box30328_19_gram466_right_eq : splitChild? row30328Orientation.signs box30328_19_gram466_run0 0 0 0 7 (161577011761072) true = box30328_19_gram466_right := by decide +kernel

private theorem box30328_19_gram467_run : box30328_19_gram466_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram466_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram466_left

private def box30328_19_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram466_left 0 0 5 7 (-83486005438292) false).map Grid.toRows)
private def box30328_19_gram467_left : Option (Grid 12) := box30328_19_gram467_leftRows.map Grid.ofRows
private theorem box30328_19_gram467_left_eq : splitChild? row30328Orientation.signs box30328_19_gram466_left 0 0 5 7 (-83486005438292) false = box30328_19_gram467_left := by decide +kernel

private def box30328_19_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram466_left 0 0 5 7 (-83486005438292) true).map Grid.toRows)
private def box30328_19_gram467_right : Option (Grid 12) := box30328_19_gram467_rightRows.map Grid.ofRows
private theorem box30328_19_gram467_right_eq : splitChild? row30328Orientation.signs box30328_19_gram466_left 0 0 5 7 (-83486005438292) true = box30328_19_gram467_right := by decide +kernel

private def box30328_19_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram467_left.bind (run row30328Orientation.signs 7 0x8675807365b7b3a7b2a687b5ba75))).map Grid.toRows)
private def box30328_19_gram468_run0 : Option (Grid 12) := box30328_19_gram468_run0Rows.map Grid.ofRows
private theorem box30328_19_gram468_run0_eq : (box30328_19_gram467_left.bind (run row30328Orientation.signs 7 0x8675807365b7b3a7b2a687b5ba75)) = box30328_19_gram468_run0 := by decide +kernel

private theorem box30328_19_gram468_run : box30328_19_gram467_left.bind (run row30328Orientation.signs 7 0x8675807365b7b3a7b2a687b5ba75) = box30328_19_gram468_run0 :=
  box30328_19_gram468_run0_eq

private def box30328_19_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram468_run0 0 0 0 5 (184529626984456) false).map Grid.toRows)
private def box30328_19_gram468_left : Option (Grid 12) := box30328_19_gram468_leftRows.map Grid.ofRows
private theorem box30328_19_gram468_left_eq : splitChild? row30328Orientation.signs box30328_19_gram468_run0 0 0 0 5 (184529626984456) false = box30328_19_gram468_left := by decide +kernel

private def box30328_19_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram468_run0 0 0 0 5 (184529626984456) true).map Grid.toRows)
private def box30328_19_gram468_right : Option (Grid 12) := box30328_19_gram468_rightRows.map Grid.ofRows
private theorem box30328_19_gram468_right_eq : splitChild? row30328Orientation.signs box30328_19_gram468_run0 0 0 0 5 (184529626984456) true = box30328_19_gram468_right := by decide +kernel

private def box30328_19_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram468_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_19_gram469_run0 : Option (Grid 12) := box30328_19_gram469_run0Rows.map Grid.ofRows
private theorem box30328_19_gram469_run0_eq : (box30328_19_gram468_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_19_gram469_run0 := by decide +kernel

private theorem box30328_19_gram469_run : box30328_19_gram468_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_19_gram469_run0 :=
  box30328_19_gram469_run0_eq

private def box30328_19_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram469_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram469_left : Option (Grid 12) := box30328_19_gram469_leftRows.map Grid.ofRows
private theorem box30328_19_gram469_left_eq : splitChild? row30328Orientation.signs box30328_19_gram469_run0 0 0 0 7 (138624396537688) false = box30328_19_gram469_left := by decide +kernel

private def box30328_19_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram469_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram469_right : Option (Grid 12) := box30328_19_gram469_rightRows.map Grid.ofRows
private theorem box30328_19_gram469_right_eq : splitChild? row30328Orientation.signs box30328_19_gram469_run0 0 0 0 7 (138624396537688) true = box30328_19_gram469_right := by decide +kernel

private def box30328_19_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram469_left.bind (run row30328Orientation.signs 15 0x763063b8b37660738670873063b8b37680526370823082b6637286703270))).map Grid.toRows)
private def box30328_19_gram470_run0 : Option (Grid 12) := box30328_19_gram470_run0Rows.map Grid.ofRows
private theorem box30328_19_gram470_run0_eq : (box30328_19_gram469_left.bind (run row30328Orientation.signs 15 0x763063b8b37660738670873063b8b37680526370823082b6637286703270)) = box30328_19_gram470_run0 := by decide +kernel

private theorem box30328_19_gram470_run : box30328_19_gram469_left.bind (run row30328Orientation.signs 15 0x763063b8b37660738670873063b8b37680526370823082b6637286703270) = box30328_19_gram470_run0 :=
  box30328_19_gram470_run0_eq

def box30328_19_gram470 : Tree 12 := .close 15 0x763063b8b37660738670873063b8b37680526370823082b6637286703270
private theorem box30328_19_gram470_checked : box30328_19_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram469_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram470_run (by decide +kernel)

private def box30328_19_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram469_right.bind (run row30328Orientation.signs 17 0x87608730763063b8b3768652805263708250823082b6b2a68073a672637232707230))).map Grid.toRows)
private def box30328_19_gram471_run0 : Option (Grid 12) := box30328_19_gram471_run0Rows.map Grid.ofRows
private theorem box30328_19_gram471_run0_eq : (box30328_19_gram469_right.bind (run row30328Orientation.signs 17 0x87608730763063b8b3768652805263708250823082b6b2a68073a672637232707230)) = box30328_19_gram471_run0 := by decide +kernel

private theorem box30328_19_gram471_run : box30328_19_gram469_right.bind (run row30328Orientation.signs 17 0x87608730763063b8b3768652805263708250823082b6b2a68073a672637232707230) = box30328_19_gram471_run0 :=
  box30328_19_gram471_run0_eq

def box30328_19_gram471 : Tree 12 := .close 17 0x87608730763063b8b3768652805263708250823082b6b2a68073a672637232707230
private theorem box30328_19_gram471_checked : box30328_19_gram471.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram469_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram471_run (by decide +kernel)

def box30328_19_gram469 : Tree 12 := .split 1 0x6052 0 7 (138624396537688) box30328_19_gram470 box30328_19_gram471
private theorem box30328_19_gram469_checked : box30328_19_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram468_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram469_run box30328_19_gram469_left_eq box30328_19_gram469_right_eq box30328_19_gram470_checked box30328_19_gram471_checked

private def box30328_19_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram468_right.bind (run row30328Orientation.signs 8 0x876565a0605265a0605265a0a0526052))).map Grid.toRows)
private def box30328_19_gram472_run0 : Option (Grid 12) := box30328_19_gram472_run0Rows.map Grid.ofRows
private theorem box30328_19_gram472_run0_eq : (box30328_19_gram468_right.bind (run row30328Orientation.signs 8 0x876565a0605265a0605265a0a0526052)) = box30328_19_gram472_run0 := by decide +kernel

private theorem box30328_19_gram472_run : box30328_19_gram468_right.bind (run row30328Orientation.signs 8 0x876565a0605265a0605265a0a0526052) = box30328_19_gram472_run0 :=
  box30328_19_gram472_run0_eq

private def box30328_19_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram472_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram472_left : Option (Grid 12) := box30328_19_gram472_leftRows.map Grid.ofRows
private theorem box30328_19_gram472_left_eq : splitChild? row30328Orientation.signs box30328_19_gram472_run0 0 0 0 7 (138624396537688) false = box30328_19_gram472_left := by decide +kernel

private def box30328_19_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram472_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram472_right : Option (Grid 12) := box30328_19_gram472_rightRows.map Grid.ofRows
private theorem box30328_19_gram472_right_eq : splitChild? row30328Orientation.signs box30328_19_gram472_run0 0 0 0 7 (138624396537688) true = box30328_19_gram472_right := by decide +kernel

private def box30328_19_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram472_left.bind (run row30328Orientation.signs 16 0x60526520607363b8b37660528670637063b8b3768073637272a032a08670a370))).map Grid.toRows)
private def box30328_19_gram473_run0 : Option (Grid 12) := box30328_19_gram473_run0Rows.map Grid.ofRows
private theorem box30328_19_gram473_run0_eq : (box30328_19_gram472_left.bind (run row30328Orientation.signs 16 0x60526520607363b8b37660528670637063b8b3768073637272a032a08670a370)) = box30328_19_gram473_run0 := by decide +kernel

private theorem box30328_19_gram473_run : box30328_19_gram472_left.bind (run row30328Orientation.signs 16 0x60526520607363b8b37660528670637063b8b3768073637272a032a08670a370) = box30328_19_gram473_run0 :=
  box30328_19_gram473_run0_eq

def box30328_19_gram473 : Tree 12 := .close 16 0x60526520607363b8b37660528670637063b8b3768073637272a032a08670a370
private theorem box30328_19_gram473_checked : box30328_19_gram473.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram472_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram473_run (by decide +kernel)

private def box30328_19_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram472_right.bind (run row30328Orientation.signs 13 0x80b6b076b0a5608586758073605287b065a0ba60b076b0a5a073))).map Grid.toRows)
private def box30328_19_gram474_run0 : Option (Grid 12) := box30328_19_gram474_run0Rows.map Grid.ofRows
private theorem box30328_19_gram474_run0_eq : (box30328_19_gram472_right.bind (run row30328Orientation.signs 13 0x80b6b076b0a5608586758073605287b065a0ba60b076b0a5a073)) = box30328_19_gram474_run0 := by decide +kernel

private theorem box30328_19_gram474_run : box30328_19_gram472_right.bind (run row30328Orientation.signs 13 0x80b6b076b0a5608586758073605287b065a0ba60b076b0a5a073) = box30328_19_gram474_run0 :=
  box30328_19_gram474_run0_eq

def box30328_19_gram474 : Tree 12 := .close 13 0x80b6b076b0a5608586758073605287b065a0ba60b076b0a5a073
private theorem box30328_19_gram474_checked : box30328_19_gram474.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram472_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram474_run (by decide +kernel)

def box30328_19_gram472 : Tree 12 := .split 8 0x876565a0605265a0605265a0a0526052 0 7 (138624396537688) box30328_19_gram473 box30328_19_gram474
private theorem box30328_19_gram472_checked : box30328_19_gram472.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram468_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram472_run box30328_19_gram472_left_eq box30328_19_gram472_right_eq box30328_19_gram473_checked box30328_19_gram474_checked

def box30328_19_gram468 : Tree 12 := .split 7 0x8675807365b7b3a7b2a687b5ba75 0 5 (184529626984456) box30328_19_gram469 box30328_19_gram472
private theorem box30328_19_gram468_checked : box30328_19_gram468.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram467_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram468_run box30328_19_gram468_left_eq box30328_19_gram468_right_eq box30328_19_gram469_checked box30328_19_gram472_checked

private def box30328_19_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram467_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_19_gram475_run0 : Option (Grid 12) := box30328_19_gram475_run0Rows.map Grid.ofRows
private theorem box30328_19_gram475_run0_eq : (box30328_19_gram467_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_19_gram475_run0 := by decide +kernel

private theorem box30328_19_gram475_run : box30328_19_gram467_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_19_gram475_run0 :=
  box30328_19_gram475_run0_eq

def box30328_19_gram475 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_19_gram475_checked : box30328_19_gram475.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram467_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram475_run (by decide +kernel)

def box30328_19_gram467 : Tree 12 := .split 0 0x0 5 7 (-83486005438292) box30328_19_gram468 box30328_19_gram475
private theorem box30328_19_gram467_checked : box30328_19_gram467.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram466_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram467_run box30328_19_gram467_left_eq box30328_19_gram467_right_eq box30328_19_gram468_checked box30328_19_gram475_checked

private def box30328_19_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram466_right.bind (run row30328Orientation.signs 13 0xa37232a0a2707230a32032a772a670a3a073a672a37232707230))).map Grid.toRows)
private def box30328_19_gram476_run0 : Option (Grid 12) := box30328_19_gram476_run0Rows.map Grid.ofRows
private theorem box30328_19_gram476_run0_eq : (box30328_19_gram466_right.bind (run row30328Orientation.signs 13 0xa37232a0a2707230a32032a772a670a3a073a672a37232707230)) = box30328_19_gram476_run0 := by decide +kernel

private theorem box30328_19_gram476_run : box30328_19_gram466_right.bind (run row30328Orientation.signs 13 0xa37232a0a2707230a32032a772a670a3a073a672a37232707230) = box30328_19_gram476_run0 :=
  box30328_19_gram476_run0_eq

def box30328_19_gram476 : Tree 12 := .close 13 0xa37232a0a2707230a32032a772a670a3a073a672a37232707230
private theorem box30328_19_gram476_checked : box30328_19_gram476.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram466_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram476_run (by decide +kernel)

def box30328_19_gram466 : Tree 12 := .split 1 0xa052 0 7 (161577011761072) box30328_19_gram467 box30328_19_gram476
private theorem box30328_19_gram466_checked : box30328_19_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram456_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram466_run box30328_19_gram466_left_eq box30328_19_gram466_right_eq box30328_19_gram467_checked box30328_19_gram476_checked

def box30328_19_gram456 : Tree 12 := .split 3 0x65a772a6a672 0 5 (161577011761072) box30328_19_gram457 box30328_19_gram466
theorem box30328_19_gram456_checked : box30328_19_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram386_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram456_run box30328_19_gram456_left_eq box30328_19_gram456_right_eq box30328_19_gram457_checked box30328_19_gram466_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
