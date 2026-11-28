module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram418_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_20_gram486_run0 : Option (Grid 12) := box30328_20_gram486_run0Rows.map Grid.ofRows
private theorem box30328_20_gram486_run0_eq : (box30328_20_gram418_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_20_gram486_run0 := by decide +kernel

private theorem box30328_20_gram486_run : box30328_20_gram418_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_20_gram486_run0 :=
  box30328_20_gram486_run0_eq

private def box30328_20_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram486_run0 0 0 0 5 (161851649837042) false).map Grid.toRows)
private def box30328_20_gram486_left : Option (Grid 12) := box30328_20_gram486_leftRows.map Grid.ofRows
private theorem box30328_20_gram486_left_eq : splitChild? row30328Orientation.signs box30328_20_gram486_run0 0 0 0 5 (161851649837042) false = box30328_20_gram486_left := by decide +kernel

private def box30328_20_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram486_run0 0 0 0 5 (161851649837042) true).map Grid.toRows)
private def box30328_20_gram486_right : Option (Grid 12) := box30328_20_gram486_rightRows.map Grid.ofRows
private theorem box30328_20_gram486_right_eq : splitChild? row30328Orientation.signs box30328_20_gram486_run0 0 0 0 5 (161851649837042) true = box30328_20_gram486_right := by decide +kernel

private theorem box30328_20_gram487_run : box30328_20_gram486_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram486_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram486_left

private def box30328_20_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram486_left 0 0 0 7 (161851649837042) false).map Grid.toRows)
private def box30328_20_gram487_left : Option (Grid 12) := box30328_20_gram487_leftRows.map Grid.ofRows
private theorem box30328_20_gram487_left_eq : splitChild? row30328Orientation.signs box30328_20_gram486_left 0 0 0 7 (161851649837042) false = box30328_20_gram487_left := by decide +kernel

private def box30328_20_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram486_left 0 0 0 7 (161851649837042) true).map Grid.toRows)
private def box30328_20_gram487_right : Option (Grid 12) := box30328_20_gram487_rightRows.map Grid.ofRows
private theorem box30328_20_gram487_right_eq : splitChild? row30328Orientation.signs box30328_20_gram486_left 0 0 0 7 (161851649837042) true = box30328_20_gram487_right := by decide +kernel

private theorem box30328_20_gram488_run : box30328_20_gram487_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram487_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram487_left

private def box30328_20_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram487_left 0 0 5 7 (-84341197657057) false).map Grid.toRows)
private def box30328_20_gram488_left : Option (Grid 12) := box30328_20_gram488_leftRows.map Grid.ofRows
private theorem box30328_20_gram488_left_eq : splitChild? row30328Orientation.signs box30328_20_gram487_left 0 0 5 7 (-84341197657057) false = box30328_20_gram488_left := by decide +kernel

private def box30328_20_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram487_left 0 0 5 7 (-84341197657057) true).map Grid.toRows)
private def box30328_20_gram488_right : Option (Grid 12) := box30328_20_gram488_rightRows.map Grid.ofRows
private theorem box30328_20_gram488_right_eq : splitChild? row30328Orientation.signs box30328_20_gram487_left 0 0 5 7 (-84341197657057) true = box30328_20_gram488_right := by decide +kernel

private def box30328_20_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram488_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_20_gram489_run0 : Option (Grid 12) := box30328_20_gram489_run0Rows.map Grid.ofRows
private theorem box30328_20_gram489_run0_eq : (box30328_20_gram488_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75)) = box30328_20_gram489_run0 := by decide +kernel

private theorem box30328_20_gram489_run : box30328_20_gram488_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75) = box30328_20_gram489_run0 :=
  box30328_20_gram489_run0_eq

private def box30328_20_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram489_run0 0 0 0 5 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram489_left : Option (Grid 12) := box30328_20_gram489_leftRows.map Grid.ofRows
private theorem box30328_20_gram489_left_eq : splitChild? row30328Orientation.signs box30328_20_gram489_run0 0 0 0 5 (138943994674910) false = box30328_20_gram489_left := by decide +kernel

private def box30328_20_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram489_run0 0 0 0 5 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram489_right : Option (Grid 12) := box30328_20_gram489_rightRows.map Grid.ofRows
private theorem box30328_20_gram489_right_eq : splitChild? row30328Orientation.signs box30328_20_gram489_run0 0 0 0 5 (138943994674910) true = box30328_20_gram489_right := by decide +kernel

private def box30328_20_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram489_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_20_gram490_run0 : Option (Grid 12) := box30328_20_gram490_run0Rows.map Grid.ofRows
private theorem box30328_20_gram490_run0_eq : (box30328_20_gram489_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_20_gram490_run0 := by decide +kernel

private theorem box30328_20_gram490_run : box30328_20_gram489_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_20_gram490_run0 :=
  box30328_20_gram490_run0_eq

private def box30328_20_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram490_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram490_left : Option (Grid 12) := box30328_20_gram490_leftRows.map Grid.ofRows
private theorem box30328_20_gram490_left_eq : splitChild? row30328Orientation.signs box30328_20_gram490_run0 0 0 0 7 (138943994674910) false = box30328_20_gram490_left := by decide +kernel

private def box30328_20_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram490_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram490_right : Option (Grid 12) := box30328_20_gram490_rightRows.map Grid.ofRows
private theorem box30328_20_gram490_right_eq : splitChild? row30328Orientation.signs box30328_20_gram490_run0 0 0 0 7 (138943994674910) true = box30328_20_gram490_right := by decide +kernel

private def box30328_20_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram490_left.bind (run row30328Orientation.signs 17 0x605353626352605265326570325063b853b76587b387873080528250823053203270))).map Grid.toRows)
private def box30328_20_gram491_run0 : Option (Grid 12) := box30328_20_gram491_run0Rows.map Grid.ofRows
private theorem box30328_20_gram491_run0_eq : (box30328_20_gram490_left.bind (run row30328Orientation.signs 17 0x605353626352605265326570325063b853b76587b387873080528250823053203270)) = box30328_20_gram491_run0 := by decide +kernel

private theorem box30328_20_gram491_run : box30328_20_gram490_left.bind (run row30328Orientation.signs 17 0x605353626352605265326570325063b853b76587b387873080528250823053203270) = box30328_20_gram491_run0 :=
  box30328_20_gram491_run0_eq

def box30328_20_gram491 : Tree 12 := .close 17 0x605353626352605265326570325063b853b76587b387873080528250823053203270
private theorem box30328_20_gram491_checked : box30328_20_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram490_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram491_run (by decide +kernel)

private def box30328_20_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram490_right.bind (run row30328Orientation.signs 18 0x768586758730652060b8b052805286508250b0a782b6b2a68273a0738073a67232707230))).map Grid.toRows)
private def box30328_20_gram492_run0 : Option (Grid 12) := box30328_20_gram492_run0Rows.map Grid.ofRows
private theorem box30328_20_gram492_run0_eq : (box30328_20_gram490_right.bind (run row30328Orientation.signs 18 0x768586758730652060b8b052805286508250b0a782b6b2a68273a0738073a67232707230)) = box30328_20_gram492_run0 := by decide +kernel

private theorem box30328_20_gram492_run : box30328_20_gram490_right.bind (run row30328Orientation.signs 18 0x768586758730652060b8b052805286508250b0a782b6b2a68273a0738073a67232707230) = box30328_20_gram492_run0 :=
  box30328_20_gram492_run0_eq

def box30328_20_gram492 : Tree 12 := .close 18 0x768586758730652060b8b052805286508250b0a782b6b2a68273a0738073a67232707230
private theorem box30328_20_gram492_checked : box30328_20_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram490_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram492_run (by decide +kernel)

def box30328_20_gram490 : Tree 12 := .split 2 0x82b68650 0 7 (138943994674910) box30328_20_gram491 box30328_20_gram492
private theorem box30328_20_gram490_checked : box30328_20_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram489_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram490_run box30328_20_gram490_left_eq box30328_20_gram490_right_eq box30328_20_gram491_checked box30328_20_gram492_checked

private def box30328_20_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram489_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_20_gram493_run0 : Option (Grid 12) := box30328_20_gram493_run0Rows.map Grid.ofRows
private theorem box30328_20_gram493_run0_eq : (box30328_20_gram489_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_20_gram493_run0 := by decide +kernel

private theorem box30328_20_gram493_run : box30328_20_gram489_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_20_gram493_run0 :=
  box30328_20_gram493_run0_eq

private def box30328_20_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram493_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram493_left : Option (Grid 12) := box30328_20_gram493_leftRows.map Grid.ofRows
private theorem box30328_20_gram493_left_eq : splitChild? row30328Orientation.signs box30328_20_gram493_run0 0 0 0 7 (138943994674910) false = box30328_20_gram493_left := by decide +kernel

private def box30328_20_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram493_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram493_right : Option (Grid 12) := box30328_20_gram493_rightRows.map Grid.ofRows
private theorem box30328_20_gram493_right_eq : splitChild? row30328Orientation.signs box30328_20_gram493_run0 0 0 0 7 (138943994674910) true = box30328_20_gram493_right := by decide +kernel

private def box30328_20_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram493_left.bind (run row30328Orientation.signs 11 0x652065876073873063b8b37680526370823063723270))).map Grid.toRows)
private def box30328_20_gram494_run0 : Option (Grid 12) := box30328_20_gram494_run0Rows.map Grid.ofRows
private theorem box30328_20_gram494_run0_eq : (box30328_20_gram493_left.bind (run row30328Orientation.signs 11 0x652065876073873063b8b37680526370823063723270)) = box30328_20_gram494_run0 := by decide +kernel

private theorem box30328_20_gram494_run : box30328_20_gram493_left.bind (run row30328Orientation.signs 11 0x652065876073873063b8b37680526370823063723270) = box30328_20_gram494_run0 :=
  box30328_20_gram494_run0_eq

def box30328_20_gram494 : Tree 12 := .close 11 0x652065876073873063b8b37680526370823063723270
private theorem box30328_20_gram494_checked : box30328_20_gram494.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram493_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram494_run (by decide +kernel)

private def box30328_20_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram493_right.bind (run row30328Orientation.signs 22 0xb65265808520652060b8b0a782b6b2a6a672b05280528650825082b6b2a672a68273a0738073a67232707230))).map Grid.toRows)
private def box30328_20_gram495_run0 : Option (Grid 12) := box30328_20_gram495_run0Rows.map Grid.ofRows
private theorem box30328_20_gram495_run0_eq : (box30328_20_gram493_right.bind (run row30328Orientation.signs 22 0xb65265808520652060b8b0a782b6b2a6a672b05280528650825082b6b2a672a68273a0738073a67232707230)) = box30328_20_gram495_run0 := by decide +kernel

private theorem box30328_20_gram495_run : box30328_20_gram493_right.bind (run row30328Orientation.signs 22 0xb65265808520652060b8b0a782b6b2a6a672b05280528650825082b6b2a672a68273a0738073a67232707230) = box30328_20_gram495_run0 :=
  box30328_20_gram495_run0_eq

def box30328_20_gram495 : Tree 12 := .close 22 0xb65265808520652060b8b0a782b6b2a6a672b05280528650825082b6b2a672a68273a0738073a67232707230
private theorem box30328_20_gram495_checked : box30328_20_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram493_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram495_run (by decide +kernel)

def box30328_20_gram493 : Tree 12 := .split 3 0x82b686506052 0 7 (138943994674910) box30328_20_gram494 box30328_20_gram495
private theorem box30328_20_gram493_checked : box30328_20_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram489_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram493_run box30328_20_gram493_left_eq box30328_20_gram493_right_eq box30328_20_gram494_checked box30328_20_gram495_checked

def box30328_20_gram489 : Tree 12 := .split 9 0xb2a672a680736052a6b765b7b3a787b5ba75 0 5 (138943994674910) box30328_20_gram490 box30328_20_gram493
private theorem box30328_20_gram489_checked : box30328_20_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram488_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram489_run box30328_20_gram489_left_eq box30328_20_gram489_right_eq box30328_20_gram490_checked box30328_20_gram493_checked

private def box30328_20_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram488_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_20_gram496_run0 : Option (Grid 12) := box30328_20_gram496_run0Rows.map Grid.ofRows
private theorem box30328_20_gram496_run0_eq : (box30328_20_gram488_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_20_gram496_run0 := by decide +kernel

private theorem box30328_20_gram496_run : box30328_20_gram488_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_20_gram496_run0 :=
  box30328_20_gram496_run0_eq

def box30328_20_gram496 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_20_gram496_checked : box30328_20_gram496.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram488_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram496_run (by decide +kernel)

def box30328_20_gram488 : Tree 12 := .split 0 0x0 5 7 (-84341197657057) box30328_20_gram489 box30328_20_gram496
private theorem box30328_20_gram488_checked : box30328_20_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram487_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram488_run box30328_20_gram488_left_eq box30328_20_gram488_right_eq box30328_20_gram489_checked box30328_20_gram496_checked

private def box30328_20_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram487_right.bind (run row30328Orientation.signs 6 0xa762723032a7a37232707230))).map Grid.toRows)
private def box30328_20_gram497_run0 : Option (Grid 12) := box30328_20_gram497_run0Rows.map Grid.ofRows
private theorem box30328_20_gram497_run0_eq : (box30328_20_gram487_right.bind (run row30328Orientation.signs 6 0xa762723032a7a37232707230)) = box30328_20_gram497_run0 := by decide +kernel

private theorem box30328_20_gram497_run : box30328_20_gram487_right.bind (run row30328Orientation.signs 6 0xa762723032a7a37232707230) = box30328_20_gram497_run0 :=
  box30328_20_gram497_run0_eq

def box30328_20_gram497 : Tree 12 := .close 6 0xa762723032a7a37232707230
private theorem box30328_20_gram497_checked : box30328_20_gram497.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram487_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram497_run (by decide +kernel)

def box30328_20_gram487 : Tree 12 := .split 0 0x0 0 7 (161851649837042) box30328_20_gram488 box30328_20_gram497
private theorem box30328_20_gram487_checked : box30328_20_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram486_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram487_run box30328_20_gram487_left_eq box30328_20_gram487_right_eq box30328_20_gram488_checked box30328_20_gram497_checked

private def box30328_20_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram486_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_20_gram498_run0 : Option (Grid 12) := box30328_20_gram498_run0Rows.map Grid.ofRows
private theorem box30328_20_gram498_run0_eq : (box30328_20_gram486_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_20_gram498_run0 := by decide +kernel

private theorem box30328_20_gram498_run : box30328_20_gram486_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_20_gram498_run0 :=
  box30328_20_gram498_run0_eq

private def box30328_20_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram498_run0 0 0 0 7 (161851649837042) false).map Grid.toRows)
private def box30328_20_gram498_left : Option (Grid 12) := box30328_20_gram498_leftRows.map Grid.ofRows
private theorem box30328_20_gram498_left_eq : splitChild? row30328Orientation.signs box30328_20_gram498_run0 0 0 0 7 (161851649837042) false = box30328_20_gram498_left := by decide +kernel

private def box30328_20_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram498_run0 0 0 0 7 (161851649837042) true).map Grid.toRows)
private def box30328_20_gram498_right : Option (Grid 12) := box30328_20_gram498_rightRows.map Grid.ofRows
private theorem box30328_20_gram498_right_eq : splitChild? row30328Orientation.signs box30328_20_gram498_run0 0 0 0 7 (161851649837042) true = box30328_20_gram498_right := by decide +kernel

private theorem box30328_20_gram499_run : box30328_20_gram498_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram498_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram498_left

private def box30328_20_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram498_left 0 0 5 7 (-84341197657057) false).map Grid.toRows)
private def box30328_20_gram499_left : Option (Grid 12) := box30328_20_gram499_leftRows.map Grid.ofRows
private theorem box30328_20_gram499_left_eq : splitChild? row30328Orientation.signs box30328_20_gram498_left 0 0 5 7 (-84341197657057) false = box30328_20_gram499_left := by decide +kernel

private def box30328_20_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram498_left 0 0 5 7 (-84341197657057) true).map Grid.toRows)
private def box30328_20_gram499_right : Option (Grid 12) := box30328_20_gram499_rightRows.map Grid.ofRows
private theorem box30328_20_gram499_right_eq : splitChild? row30328Orientation.signs box30328_20_gram498_left 0 0 5 7 (-84341197657057) true = box30328_20_gram499_right := by decide +kernel

private def box30328_20_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram499_left.bind (run row30328Orientation.signs 7 0x8675807365b7b3a7b2a687b5ba75))).map Grid.toRows)
private def box30328_20_gram500_run0 : Option (Grid 12) := box30328_20_gram500_run0Rows.map Grid.ofRows
private theorem box30328_20_gram500_run0_eq : (box30328_20_gram499_left.bind (run row30328Orientation.signs 7 0x8675807365b7b3a7b2a687b5ba75)) = box30328_20_gram500_run0 := by decide +kernel

private theorem box30328_20_gram500_run : box30328_20_gram499_left.bind (run row30328Orientation.signs 7 0x8675807365b7b3a7b2a687b5ba75) = box30328_20_gram500_run0 :=
  box30328_20_gram500_run0_eq

private def box30328_20_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram500_run0 0 0 0 5 (184759304999174) false).map Grid.toRows)
private def box30328_20_gram500_left : Option (Grid 12) := box30328_20_gram500_leftRows.map Grid.ofRows
private theorem box30328_20_gram500_left_eq : splitChild? row30328Orientation.signs box30328_20_gram500_run0 0 0 0 5 (184759304999174) false = box30328_20_gram500_left := by decide +kernel

private def box30328_20_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram500_run0 0 0 0 5 (184759304999174) true).map Grid.toRows)
private def box30328_20_gram500_right : Option (Grid 12) := box30328_20_gram500_rightRows.map Grid.ofRows
private theorem box30328_20_gram500_right_eq : splitChild? row30328Orientation.signs box30328_20_gram500_run0 0 0 0 5 (184759304999174) true = box30328_20_gram500_right := by decide +kernel

private def box30328_20_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram500_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_20_gram501_run0 : Option (Grid 12) := box30328_20_gram501_run0Rows.map Grid.ofRows
private theorem box30328_20_gram501_run0_eq : (box30328_20_gram500_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_20_gram501_run0 := by decide +kernel

private theorem box30328_20_gram501_run : box30328_20_gram500_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_20_gram501_run0 :=
  box30328_20_gram501_run0_eq

private def box30328_20_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram501_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram501_left : Option (Grid 12) := box30328_20_gram501_leftRows.map Grid.ofRows
private theorem box30328_20_gram501_left_eq : splitChild? row30328Orientation.signs box30328_20_gram501_run0 0 0 0 7 (138943994674910) false = box30328_20_gram501_left := by decide +kernel

private def box30328_20_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram501_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram501_right : Option (Grid 12) := box30328_20_gram501_rightRows.map Grid.ofRows
private theorem box30328_20_gram501_right_eq : splitChild? row30328Orientation.signs box30328_20_gram501_run0 0 0 0 7 (138943994674910) true = box30328_20_gram501_right := by decide +kernel

private def box30328_20_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram501_left.bind (run row30328Orientation.signs 17 0x70636052652063b8b37660738670873063b8b37680526370823082b6637286703270))).map Grid.toRows)
private def box30328_20_gram502_run0 : Option (Grid 12) := box30328_20_gram502_run0Rows.map Grid.ofRows
private theorem box30328_20_gram502_run0_eq : (box30328_20_gram501_left.bind (run row30328Orientation.signs 17 0x70636052652063b8b37660738670873063b8b37680526370823082b6637286703270)) = box30328_20_gram502_run0 := by decide +kernel

private theorem box30328_20_gram502_run : box30328_20_gram501_left.bind (run row30328Orientation.signs 17 0x70636052652063b8b37660738670873063b8b37680526370823082b6637286703270) = box30328_20_gram502_run0 :=
  box30328_20_gram502_run0_eq

def box30328_20_gram502 : Tree 12 := .close 17 0x70636052652063b8b37660738670873063b8b37680526370823082b6637286703270
private theorem box30328_20_gram502_checked : box30328_20_gram502.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram501_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram502_run (by decide +kernel)

private def box30328_20_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram501_right.bind (run row30328Orientation.signs 21 0x876086508730763063b8b37686528052605265a063708250823082b6b2a6a0738073a672637232707230))).map Grid.toRows)
private def box30328_20_gram503_run0 : Option (Grid 12) := box30328_20_gram503_run0Rows.map Grid.ofRows
private theorem box30328_20_gram503_run0_eq : (box30328_20_gram501_right.bind (run row30328Orientation.signs 21 0x876086508730763063b8b37686528052605265a063708250823082b6b2a6a0738073a672637232707230)) = box30328_20_gram503_run0 := by decide +kernel

private theorem box30328_20_gram503_run : box30328_20_gram501_right.bind (run row30328Orientation.signs 21 0x876086508730763063b8b37686528052605265a063708250823082b6b2a6a0738073a672637232707230) = box30328_20_gram503_run0 :=
  box30328_20_gram503_run0_eq

def box30328_20_gram503 : Tree 12 := .close 21 0x876086508730763063b8b37686528052605265a063708250823082b6b2a6a0738073a672637232707230
private theorem box30328_20_gram503_checked : box30328_20_gram503.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram501_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram503_run (by decide +kernel)

def box30328_20_gram501 : Tree 12 := .split 1 0x6052 0 7 (138943994674910) box30328_20_gram502 box30328_20_gram503
private theorem box30328_20_gram501_checked : box30328_20_gram501.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram500_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram501_run box30328_20_gram501_left_eq box30328_20_gram501_right_eq box30328_20_gram502_checked box30328_20_gram503_checked

private def box30328_20_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram500_right.bind (run row30328Orientation.signs 2 0x6052a052))).map Grid.toRows)
private def box30328_20_gram504_run0 : Option (Grid 12) := box30328_20_gram504_run0Rows.map Grid.ofRows
private theorem box30328_20_gram504_run0_eq : (box30328_20_gram500_right.bind (run row30328Orientation.signs 2 0x6052a052)) = box30328_20_gram504_run0 := by decide +kernel

private theorem box30328_20_gram504_run : box30328_20_gram500_right.bind (run row30328Orientation.signs 2 0x6052a052) = box30328_20_gram504_run0 :=
  box30328_20_gram504_run0_eq

private def box30328_20_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram504_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram504_left : Option (Grid 12) := box30328_20_gram504_leftRows.map Grid.ofRows
private theorem box30328_20_gram504_left_eq : splitChild? row30328Orientation.signs box30328_20_gram504_run0 0 0 0 7 (138943994674910) false = box30328_20_gram504_left := by decide +kernel

private def box30328_20_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram504_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram504_right : Option (Grid 12) := box30328_20_gram504_rightRows.map Grid.ofRows
private theorem box30328_20_gram504_right_eq : splitChild? row30328Orientation.signs box30328_20_gram504_run0 0 0 0 7 (138943994674910) true = box30328_20_gram504_right := by decide +kernel

private def box30328_20_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram504_left.bind (run row30328Orientation.signs 14 0x5062607363b8b3768670637063b8b3766372605265a072a032a0a370))).map Grid.toRows)
private def box30328_20_gram505_run0 : Option (Grid 12) := box30328_20_gram505_run0Rows.map Grid.ofRows
private theorem box30328_20_gram505_run0_eq : (box30328_20_gram504_left.bind (run row30328Orientation.signs 14 0x5062607363b8b3768670637063b8b3766372605265a072a032a0a370)) = box30328_20_gram505_run0 := by decide +kernel

private theorem box30328_20_gram505_run : box30328_20_gram504_left.bind (run row30328Orientation.signs 14 0x5062607363b8b3768670637063b8b3766372605265a072a032a0a370) = box30328_20_gram505_run0 :=
  box30328_20_gram505_run0_eq

def box30328_20_gram505 : Tree 12 := .close 14 0x5062607363b8b3768670637063b8b3766372605265a072a032a0a370
private theorem box30328_20_gram505_checked : box30328_20_gram505.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram504_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram505_run (by decide +kernel)

private def box30328_20_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram504_right.bind (run row30328Orientation.signs 10 0x80b6b076608586758073605287b065a0b0a5a073))).map Grid.toRows)
private def box30328_20_gram506_run0 : Option (Grid 12) := box30328_20_gram506_run0Rows.map Grid.ofRows
private theorem box30328_20_gram506_run0_eq : (box30328_20_gram504_right.bind (run row30328Orientation.signs 10 0x80b6b076608586758073605287b065a0b0a5a073)) = box30328_20_gram506_run0 := by decide +kernel

private theorem box30328_20_gram506_run : box30328_20_gram504_right.bind (run row30328Orientation.signs 10 0x80b6b076608586758073605287b065a0b0a5a073) = box30328_20_gram506_run0 :=
  box30328_20_gram506_run0_eq

def box30328_20_gram506 : Tree 12 := .close 10 0x80b6b076608586758073605287b065a0b0a5a073
private theorem box30328_20_gram506_checked : box30328_20_gram506.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram504_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram506_run (by decide +kernel)

def box30328_20_gram504 : Tree 12 := .split 2 0x6052a052 0 7 (138943994674910) box30328_20_gram505 box30328_20_gram506
private theorem box30328_20_gram504_checked : box30328_20_gram504.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram500_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram504_run box30328_20_gram504_left_eq box30328_20_gram504_right_eq box30328_20_gram505_checked box30328_20_gram506_checked

def box30328_20_gram500 : Tree 12 := .split 7 0x8675807365b7b3a7b2a687b5ba75 0 5 (184759304999174) box30328_20_gram501 box30328_20_gram504
private theorem box30328_20_gram500_checked : box30328_20_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram499_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram500_run box30328_20_gram500_left_eq box30328_20_gram500_right_eq box30328_20_gram501_checked box30328_20_gram504_checked

private def box30328_20_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram499_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_20_gram507_run0 : Option (Grid 12) := box30328_20_gram507_run0Rows.map Grid.ofRows
private theorem box30328_20_gram507_run0_eq : (box30328_20_gram499_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_20_gram507_run0 := by decide +kernel

private theorem box30328_20_gram507_run : box30328_20_gram499_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_20_gram507_run0 :=
  box30328_20_gram507_run0_eq

def box30328_20_gram507 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_20_gram507_checked : box30328_20_gram507.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram499_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram507_run (by decide +kernel)

def box30328_20_gram499 : Tree 12 := .split 0 0x0 5 7 (-84341197657057) box30328_20_gram500 box30328_20_gram507
private theorem box30328_20_gram499_checked : box30328_20_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram498_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram499_run box30328_20_gram499_left_eq box30328_20_gram499_right_eq box30328_20_gram500_checked box30328_20_gram507_checked

private def box30328_20_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram498_right.bind (run row30328Orientation.signs 7 0xa052a23032a7a073a37232707230))).map Grid.toRows)
private def box30328_20_gram508_run0 : Option (Grid 12) := box30328_20_gram508_run0Rows.map Grid.ofRows
private theorem box30328_20_gram508_run0_eq : (box30328_20_gram498_right.bind (run row30328Orientation.signs 7 0xa052a23032a7a073a37232707230)) = box30328_20_gram508_run0 := by decide +kernel

private theorem box30328_20_gram508_run : box30328_20_gram498_right.bind (run row30328Orientation.signs 7 0xa052a23032a7a073a37232707230) = box30328_20_gram508_run0 :=
  box30328_20_gram508_run0_eq

def box30328_20_gram508 : Tree 12 := .close 7 0xa052a23032a7a073a37232707230
private theorem box30328_20_gram508_checked : box30328_20_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram498_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram508_run (by decide +kernel)

def box30328_20_gram498 : Tree 12 := .split 1 0xa052 0 7 (161851649837042) box30328_20_gram499 box30328_20_gram508
private theorem box30328_20_gram498_checked : box30328_20_gram498.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram486_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram498_run box30328_20_gram498_left_eq box30328_20_gram498_right_eq box30328_20_gram499_checked box30328_20_gram508_checked

def box30328_20_gram486 : Tree 12 := .split 1 0x65a7 0 5 (161851649837042) box30328_20_gram487 box30328_20_gram498
theorem box30328_20_gram486_checked : box30328_20_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram418_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram486_run box30328_20_gram486_left_eq box30328_20_gram486_right_eq box30328_20_gram487_checked box30328_20_gram498_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
