module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_12_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram486_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
private def box36653_12_gram487_run0 : Option (Grid 11) := box36653_12_gram487_run0Rows.map Grid.ofRows
private theorem box36653_12_gram487_run0_eq : (box36653_12_gram486_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_12_gram487_run0 := by decide +kernel

private theorem box36653_12_gram487_run : box36653_12_gram486_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_12_gram487_run0 :=
  box36653_12_gram487_run0_eq

private def box36653_12_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram487_run0 0 0 0 8 (150097408503960) false).map Grid.toRows)
private def box36653_12_gram487_left : Option (Grid 11) := box36653_12_gram487_leftRows.map Grid.ofRows
private theorem box36653_12_gram487_left_eq : splitChild? row36653Orientation.signs box36653_12_gram487_run0 0 0 0 8 (150097408503960) false = box36653_12_gram487_left := by decide +kernel

private def box36653_12_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram487_run0 0 0 0 8 (150097408503960) true).map Grid.toRows)
private def box36653_12_gram487_right : Option (Grid 11) := box36653_12_gram487_rightRows.map Grid.ofRows
private theorem box36653_12_gram487_right_eq : splitChild? row36653Orientation.signs box36653_12_gram487_run0 0 0 0 8 (150097408503960) true = box36653_12_gram487_right := by decide +kernel

private theorem box36653_12_gram488_run : box36653_12_gram487_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram487_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram487_left

private def box36653_12_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram487_left 0 0 5 8 (-50680265935301) false).map Grid.toRows)
private def box36653_12_gram488_left : Option (Grid 11) := box36653_12_gram488_leftRows.map Grid.ofRows
private theorem box36653_12_gram488_left_eq : splitChild? row36653Orientation.signs box36653_12_gram487_left 0 0 5 8 (-50680265935301) false = box36653_12_gram488_left := by decide +kernel

private def box36653_12_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram487_left 0 0 5 8 (-50680265935301) true).map Grid.toRows)
private def box36653_12_gram488_right : Option (Grid 11) := box36653_12_gram488_rightRows.map Grid.ofRows
private theorem box36653_12_gram488_right_eq : splitChild? row36653Orientation.signs box36653_12_gram487_left 0 0 5 8 (-50680265935301) true = box36653_12_gram488_right := by decide +kernel

private def box36653_12_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram488_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram489_run0 : Option (Grid 11) := box36653_12_gram489_run0Rows.map Grid.ofRows
private theorem box36653_12_gram489_run0_eq : (box36653_12_gram488_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram489_run0 := by decide +kernel

private theorem box36653_12_gram489_run : box36653_12_gram488_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram489_run0 :=
  box36653_12_gram489_run0_eq

private def box36653_12_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram489_run0 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram489_left : Option (Grid 11) := box36653_12_gram489_leftRows.map Grid.ofRows
private theorem box36653_12_gram489_left_eq : splitChild? row36653Orientation.signs box36653_12_gram489_run0 0 0 0 5 (125243122861795) false = box36653_12_gram489_left := by decide +kernel

private def box36653_12_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram489_run0 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram489_right : Option (Grid 11) := box36653_12_gram489_rightRows.map Grid.ofRows
private theorem box36653_12_gram489_right_eq : splitChild? row36653Orientation.signs box36653_12_gram489_run0 0 0 0 5 (125243122861795) true = box36653_12_gram489_right := by decide +kernel

private def box36653_12_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram489_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram490_run0 : Option (Grid 11) := box36653_12_gram490_run0Rows.map Grid.ofRows
private theorem box36653_12_gram490_run0_eq : (box36653_12_gram489_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram490_run0 := by decide +kernel

private theorem box36653_12_gram490_run : box36653_12_gram489_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram490_run0 :=
  box36653_12_gram490_run0_eq

private def box36653_12_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram490_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram490_left : Option (Grid 11) := box36653_12_gram490_leftRows.map Grid.ofRows
private theorem box36653_12_gram490_left_eq : splitChild? row36653Orientation.signs box36653_12_gram490_run0 0 0 0 8 (125243122861795) false = box36653_12_gram490_left := by decide +kernel

private def box36653_12_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram490_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram490_right : Option (Grid 11) := box36653_12_gram490_rightRows.map Grid.ofRows
private theorem box36653_12_gram490_right_eq : splitChild? row36653Orientation.signs box36653_12_gram490_run0 0 0 0 8 (125243122861795) true = box36653_12_gram490_right := by decide +kernel

private def box36653_12_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram490_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_12_gram491_run0 : Option (Grid 11) := box36653_12_gram491_run0Rows.map Grid.ofRows
private theorem box36653_12_gram491_run0_eq : (box36653_12_gram490_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_12_gram491_run0 := by decide +kernel

private theorem box36653_12_gram491_run : box36653_12_gram490_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_12_gram491_run0 :=
  box36653_12_gram491_run0_eq

private def box36653_12_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram491_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram491_left : Option (Grid 11) := box36653_12_gram491_leftRows.map Grid.ofRows
private theorem box36653_12_gram491_left_eq : splitChild? row36653Orientation.signs box36653_12_gram491_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram491_left := by decide +kernel

private def box36653_12_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram491_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram491_right : Option (Grid 11) := box36653_12_gram491_rightRows.map Grid.ofRows
private theorem box36653_12_gram491_right_eq : splitChild? row36653Orientation.signs box36653_12_gram491_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram491_right := by decide +kernel

private def box36653_12_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram491_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_12_gram492_run0 : Option (Grid 11) := box36653_12_gram492_run0Rows.map Grid.ofRows
private theorem box36653_12_gram492_run0_eq : (box36653_12_gram491_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250)) = box36653_12_gram492_run0 := by decide +kernel

private theorem box36653_12_gram492_run : box36653_12_gram491_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250) = box36653_12_gram492_run0 :=
  box36653_12_gram492_run0_eq

def box36653_12_gram492 : Tree 11 := .close 7 0xa083a350a085a052a28553808250
private theorem box36653_12_gram492_checked : box36653_12_gram492.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram491_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram492_run (by decide +kernel)

private def box36653_12_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram491_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_12_gram493_run0 : Option (Grid 11) := box36653_12_gram493_run0Rows.map Grid.ofRows
private theorem box36653_12_gram493_run0_eq : (box36653_12_gram491_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_12_gram493_run0 := by decide +kernel

private theorem box36653_12_gram493_run : box36653_12_gram491_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_12_gram493_run0 :=
  box36653_12_gram493_run0_eq

def box36653_12_gram493 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_12_gram493_checked : box36653_12_gram493.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram491_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram493_run (by decide +kernel)

def box36653_12_gram491 : Tree 11 := .split 3 0x531031808150 5 8 (-75534551577466) box36653_12_gram492 box36653_12_gram493
private theorem box36653_12_gram491_checked : box36653_12_gram491.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram490_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram491_run box36653_12_gram491_left_eq box36653_12_gram491_right_eq box36653_12_gram492_checked box36653_12_gram493_checked

private def box36653_12_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram490_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_12_gram494_run0 : Option (Grid 11) := box36653_12_gram494_run0Rows.map Grid.ofRows
private theorem box36653_12_gram494_run0_eq : (box36653_12_gram490_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_12_gram494_run0 := by decide +kernel

private theorem box36653_12_gram494_run : box36653_12_gram490_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_12_gram494_run0 :=
  box36653_12_gram494_run0_eq

private def box36653_12_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram494_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram494_left : Option (Grid 11) := box36653_12_gram494_leftRows.map Grid.ofRows
private theorem box36653_12_gram494_left_eq : splitChild? row36653Orientation.signs box36653_12_gram494_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram494_left := by decide +kernel

private def box36653_12_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram494_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram494_right : Option (Grid 11) := box36653_12_gram494_rightRows.map Grid.ofRows
private theorem box36653_12_gram494_right_eq : splitChild? row36653Orientation.signs box36653_12_gram494_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram494_right := by decide +kernel

private def box36653_12_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram494_left.bind (run row36653Orientation.signs 6 0xa28553108210a18531808150))).map Grid.toRows)
private def box36653_12_gram495_run0 : Option (Grid 11) := box36653_12_gram495_run0Rows.map Grid.ofRows
private theorem box36653_12_gram495_run0_eq : (box36653_12_gram494_left.bind (run row36653Orientation.signs 6 0xa28553108210a18531808150)) = box36653_12_gram495_run0 := by decide +kernel

private theorem box36653_12_gram495_run : box36653_12_gram494_left.bind (run row36653Orientation.signs 6 0xa28553108210a18531808150) = box36653_12_gram495_run0 :=
  box36653_12_gram495_run0_eq

private def box36653_12_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram495_run0 0 0 0 5 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram495_left : Option (Grid 11) := box36653_12_gram495_leftRows.map Grid.ofRows
private theorem box36653_12_gram495_left_eq : splitChild? row36653Orientation.signs box36653_12_gram495_run0 0 0 0 5 (112815980040712) false = box36653_12_gram495_left := by decide +kernel

private def box36653_12_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram495_run0 0 0 0 5 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram495_right : Option (Grid 11) := box36653_12_gram495_rightRows.map Grid.ofRows
private theorem box36653_12_gram495_right_eq : splitChild? row36653Orientation.signs box36653_12_gram495_run0 0 0 0 5 (112815980040712) true = box36653_12_gram495_right := by decide +kernel

private def box36653_12_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram495_left.bind (run row36653Orientation.signs 8 0x50838053853053a8a3215380318081502150))).map Grid.toRows)
private def box36653_12_gram496_run0 : Option (Grid 11) := box36653_12_gram496_run0Rows.map Grid.ofRows
private theorem box36653_12_gram496_run0_eq : (box36653_12_gram495_left.bind (run row36653Orientation.signs 8 0x50838053853053a8a3215380318081502150)) = box36653_12_gram496_run0 := by decide +kernel

private def box36653_12_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram496_run0.bind (run row36653Orientation.signs 1 0x5083))).map Grid.toRows)
private def box36653_12_gram496_run8 : Option (Grid 11) := box36653_12_gram496_run8Rows.map Grid.ofRows
private theorem box36653_12_gram496_run8_eq : (box36653_12_gram496_run0.bind (run row36653Orientation.signs 1 0x5083)) = box36653_12_gram496_run8 := by decide +kernel

private theorem box36653_12_gram496_run : box36653_12_gram495_left.bind (run row36653Orientation.signs 9 0x50838053853053a8a3215380318081502150) = box36653_12_gram496_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x50838053853053a8a3215380318081502150 box36653_12_gram496_run0_eq (box36653_12_gram496_run8_eq)

def box36653_12_gram496 : Tree 11 := .close 9 0x50838053853053a8a3215380318081502150
private theorem box36653_12_gram496_checked : box36653_12_gram496.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram495_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram496_run (by decide +kernel)

private def box36653_12_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram495_right.bind (run row36653Orientation.signs 8 0x853053a8a321a1855380318081502150))).map Grid.toRows)
private def box36653_12_gram497_run0 : Option (Grid 11) := box36653_12_gram497_run0Rows.map Grid.ofRows
private theorem box36653_12_gram497_run0_eq : (box36653_12_gram495_right.bind (run row36653Orientation.signs 8 0x853053a8a321a1855380318081502150)) = box36653_12_gram497_run0 := by decide +kernel

private theorem box36653_12_gram497_run : box36653_12_gram495_right.bind (run row36653Orientation.signs 8 0x853053a8a321a1855380318081502150) = box36653_12_gram497_run0 :=
  box36653_12_gram497_run0_eq

def box36653_12_gram497 : Tree 11 := .close 8 0x853053a8a321a1855380318081502150
private theorem box36653_12_gram497_checked : box36653_12_gram497.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram495_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram497_run (by decide +kernel)

def box36653_12_gram495 : Tree 11 := .split 6 0xa28553108210a18531808150 0 5 (112815980040712) box36653_12_gram496 box36653_12_gram497
private theorem box36653_12_gram495_checked : box36653_12_gram495.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram494_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram495_run box36653_12_gram495_left_eq box36653_12_gram495_right_eq box36653_12_gram496_checked box36653_12_gram497_checked

private def box36653_12_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram494_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_12_gram498_run0 : Option (Grid 11) := box36653_12_gram498_run0Rows.map Grid.ofRows
private theorem box36653_12_gram498_run0_eq : (box36653_12_gram494_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_12_gram498_run0 := by decide +kernel

private theorem box36653_12_gram498_run : box36653_12_gram494_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_12_gram498_run0 :=
  box36653_12_gram498_run0_eq

def box36653_12_gram498 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_12_gram498_checked : box36653_12_gram498.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram494_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram498_run (by decide +kernel)

def box36653_12_gram494 : Tree 11 := .split 2 0x53103180 5 8 (-75534551577466) box36653_12_gram495 box36653_12_gram498
private theorem box36653_12_gram494_checked : box36653_12_gram494.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram490_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram494_run box36653_12_gram494_left_eq box36653_12_gram494_right_eq box36653_12_gram495_checked box36653_12_gram498_checked

def box36653_12_gram490 : Tree 11 := .split 1 0x2150 0 8 (125243122861795) box36653_12_gram491 box36653_12_gram494
private theorem box36653_12_gram490_checked : box36653_12_gram490.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram489_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram490_run box36653_12_gram490_left_eq box36653_12_gram490_right_eq box36653_12_gram491_checked box36653_12_gram494_checked

private def box36653_12_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram489_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_12_gram499_run0 : Option (Grid 11) := box36653_12_gram499_run0Rows.map Grid.ofRows
private theorem box36653_12_gram499_run0_eq : (box36653_12_gram489_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_12_gram499_run0 := by decide +kernel

private theorem box36653_12_gram499_run : box36653_12_gram489_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_12_gram499_run0 :=
  box36653_12_gram499_run0_eq

private def box36653_12_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram499_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram499_left : Option (Grid 11) := box36653_12_gram499_leftRows.map Grid.ofRows
private theorem box36653_12_gram499_left_eq : splitChild? row36653Orientation.signs box36653_12_gram499_run0 0 0 0 8 (125243122861795) false = box36653_12_gram499_left := by decide +kernel

private def box36653_12_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram499_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram499_right : Option (Grid 11) := box36653_12_gram499_rightRows.map Grid.ofRows
private theorem box36653_12_gram499_right_eq : splitChild? row36653Orientation.signs box36653_12_gram499_run0 0 0 0 8 (125243122861795) true = box36653_12_gram499_right := by decide +kernel

private def box36653_12_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram499_left.bind (run row36653Orientation.signs 2 0xa0834380))).map Grid.toRows)
private def box36653_12_gram500_run0 : Option (Grid 11) := box36653_12_gram500_run0Rows.map Grid.ofRows
private theorem box36653_12_gram500_run0_eq : (box36653_12_gram499_left.bind (run row36653Orientation.signs 2 0xa0834380)) = box36653_12_gram500_run0 := by decide +kernel

private theorem box36653_12_gram500_run : box36653_12_gram499_left.bind (run row36653Orientation.signs 2 0xa0834380) = box36653_12_gram500_run0 :=
  box36653_12_gram500_run0_eq

private def box36653_12_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram500_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram500_left : Option (Grid 11) := box36653_12_gram500_leftRows.map Grid.ofRows
private theorem box36653_12_gram500_left_eq : splitChild? row36653Orientation.signs box36653_12_gram500_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram500_left := by decide +kernel

private def box36653_12_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram500_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram500_right : Option (Grid 11) := box36653_12_gram500_rightRows.map Grid.ofRows
private theorem box36653_12_gram500_right_eq : splitChild? row36653Orientation.signs box36653_12_gram500_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram500_right := by decide +kernel

private theorem box36653_12_gram501_run : box36653_12_gram500_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram500_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram500_left

private def box36653_12_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram500_left 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram501_left : Option (Grid 11) := box36653_12_gram501_leftRows.map Grid.ofRows
private theorem box36653_12_gram501_left_eq : splitChild? row36653Orientation.signs box36653_12_gram500_left 0 0 0 5 (137670265682877) false = box36653_12_gram501_left := by decide +kernel

private def box36653_12_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram500_left 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram501_right : Option (Grid 11) := box36653_12_gram501_rightRows.map Grid.ofRows
private theorem box36653_12_gram501_right_eq : splitChild? row36653Orientation.signs box36653_12_gram500_left 0 0 0 5 (137670265682877) true = box36653_12_gram501_right := by decide +kernel

private def box36653_12_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram501_left.bind (run row36653Orientation.signs 8 0xa083a340a085a384a0524380a285408182508150))).map Grid.toRows)
private def box36653_12_gram502_run0 : Option (Grid 11) := box36653_12_gram502_run0Rows.map Grid.ofRows
private theorem box36653_12_gram502_run0_eq : (box36653_12_gram501_left.bind (run row36653Orientation.signs 8 0xa083a340a085a384a0524380a285408182508150)) = box36653_12_gram502_run0 := by decide +kernel

private def box36653_12_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram502_run0.bind (run row36653Orientation.signs 2 0xa083a340))).map Grid.toRows)
private def box36653_12_gram502_run8 : Option (Grid 11) := box36653_12_gram502_run8Rows.map Grid.ofRows
private theorem box36653_12_gram502_run8_eq : (box36653_12_gram502_run0.bind (run row36653Orientation.signs 2 0xa083a340)) = box36653_12_gram502_run8 := by decide +kernel

private theorem box36653_12_gram502_run : box36653_12_gram501_left.bind (run row36653Orientation.signs 10 0xa083a340a085a384a0524380a285408182508150) = box36653_12_gram502_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a340a085a384a0524380a285408182508150 box36653_12_gram502_run0_eq (box36653_12_gram502_run8_eq)

def box36653_12_gram502 : Tree 11 := .close 10 0xa083a340a085a384a0524380a285408182508150
private theorem box36653_12_gram502_checked : box36653_12_gram502.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram501_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram502_run (by decide +kernel)

private def box36653_12_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram501_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a384a0524380a28540518250))).map Grid.toRows)
private def box36653_12_gram503_run0 : Option (Grid 11) := box36653_12_gram503_run0Rows.map Grid.ofRows
private theorem box36653_12_gram503_run0_eq : (box36653_12_gram501_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a384a0524380a28540518250)) = box36653_12_gram503_run0 := by decide +kernel

private def box36653_12_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram503_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_12_gram503_run8 : Option (Grid 11) := box36653_12_gram503_run8Rows.map Grid.ofRows
private theorem box36653_12_gram503_run8_eq : (box36653_12_gram503_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_12_gram503_run8 := by decide +kernel

private theorem box36653_12_gram503_run : box36653_12_gram501_right.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a384a0524380a28540518250) = box36653_12_gram503_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a384a0524380a28540518250 box36653_12_gram503_run0_eq (box36653_12_gram503_run8_eq)

def box36653_12_gram503 : Tree 11 := .close 10 0x80a5a083a340a085a384a0524380a28540518250
private theorem box36653_12_gram503_checked : box36653_12_gram503.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram501_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram503_run (by decide +kernel)

def box36653_12_gram501 : Tree 11 := .split 0 0x0 0 5 (137670265682877) box36653_12_gram502 box36653_12_gram503
private theorem box36653_12_gram501_checked : box36653_12_gram501.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram500_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram501_run box36653_12_gram501_left_eq box36653_12_gram501_right_eq box36653_12_gram502_checked box36653_12_gram503_checked

private def box36653_12_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram500_right.bind (run row36653Orientation.signs 8 0xa3855380531053a8a285318082508150))).map Grid.toRows)
private def box36653_12_gram504_run0 : Option (Grid 11) := box36653_12_gram504_run0Rows.map Grid.ofRows
private theorem box36653_12_gram504_run0_eq : (box36653_12_gram500_right.bind (run row36653Orientation.signs 8 0xa3855380531053a8a285318082508150)) = box36653_12_gram504_run0 := by decide +kernel

private theorem box36653_12_gram504_run : box36653_12_gram500_right.bind (run row36653Orientation.signs 8 0xa3855380531053a8a285318082508150) = box36653_12_gram504_run0 :=
  box36653_12_gram504_run0_eq

private def box36653_12_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram504_run0 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram504_left : Option (Grid 11) := box36653_12_gram504_leftRows.map Grid.ofRows
private theorem box36653_12_gram504_left_eq : splitChild? row36653Orientation.signs box36653_12_gram504_run0 0 0 0 5 (137670265682877) false = box36653_12_gram504_left := by decide +kernel

private def box36653_12_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram504_run0 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram504_right : Option (Grid 11) := box36653_12_gram504_rightRows.map Grid.ofRows
private theorem box36653_12_gram504_right_eq : splitChild? row36653Orientation.signs box36653_12_gram504_run0 0 0 0 5 (137670265682877) true = box36653_12_gram504_right := by decide +kernel

private def box36653_12_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram504_left.bind (run row36653Orientation.signs 7 0xa083a340a085a083a05240818150))).map Grid.toRows)
private def box36653_12_gram505_run0 : Option (Grid 11) := box36653_12_gram505_run0Rows.map Grid.ofRows
private theorem box36653_12_gram505_run0_eq : (box36653_12_gram504_left.bind (run row36653Orientation.signs 7 0xa083a340a085a083a05240818150)) = box36653_12_gram505_run0 := by decide +kernel

private theorem box36653_12_gram505_run : box36653_12_gram504_left.bind (run row36653Orientation.signs 7 0xa083a340a085a083a05240818150) = box36653_12_gram505_run0 :=
  box36653_12_gram505_run0_eq

def box36653_12_gram505 : Tree 11 := .close 7 0xa083a340a085a083a05240818150
private theorem box36653_12_gram505_checked : box36653_12_gram505.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram504_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram505_run (by decide +kernel)

private def box36653_12_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram504_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a05240818150))).map Grid.toRows)
private def box36653_12_gram506_run0 : Option (Grid 11) := box36653_12_gram506_run0Rows.map Grid.ofRows
private theorem box36653_12_gram506_run0_eq : (box36653_12_gram504_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a05240818150)) = box36653_12_gram506_run0 := by decide +kernel

private theorem box36653_12_gram506_run : box36653_12_gram504_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a05240818150) = box36653_12_gram506_run0 :=
  box36653_12_gram506_run0_eq

def box36653_12_gram506 : Tree 11 := .close 8 0x80a5a083a340a085a083a05240818150
private theorem box36653_12_gram506_checked : box36653_12_gram506.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram504_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram506_run (by decide +kernel)

def box36653_12_gram504 : Tree 11 := .split 8 0xa3855380531053a8a285318082508150 0 5 (137670265682877) box36653_12_gram505 box36653_12_gram506
private theorem box36653_12_gram504_checked : box36653_12_gram504.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram500_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram504_run box36653_12_gram504_left_eq box36653_12_gram504_right_eq box36653_12_gram505_checked box36653_12_gram506_checked

def box36653_12_gram500 : Tree 11 := .split 2 0xa0834380 5 8 (-75534551577466) box36653_12_gram501 box36653_12_gram504
private theorem box36653_12_gram500_checked : box36653_12_gram500.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram499_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram500_run box36653_12_gram500_left_eq box36653_12_gram500_right_eq box36653_12_gram501_checked box36653_12_gram504_checked

private def box36653_12_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram499_right.bind (run row36653Orientation.signs 7 0xa083a38464834380321040833180))).map Grid.toRows)
private def box36653_12_gram507_run0 : Option (Grid 11) := box36653_12_gram507_run0Rows.map Grid.ofRows
private theorem box36653_12_gram507_run0_eq : (box36653_12_gram499_right.bind (run row36653Orientation.signs 7 0xa083a38464834380321040833180)) = box36653_12_gram507_run0 := by decide +kernel

private theorem box36653_12_gram507_run : box36653_12_gram499_right.bind (run row36653Orientation.signs 7 0xa083a38464834380321040833180) = box36653_12_gram507_run0 :=
  box36653_12_gram507_run0_eq

private def box36653_12_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram507_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram507_left : Option (Grid 11) := box36653_12_gram507_leftRows.map Grid.ofRows
private theorem box36653_12_gram507_left_eq : splitChild? row36653Orientation.signs box36653_12_gram507_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram507_left := by decide +kernel

private def box36653_12_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram507_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram507_right : Option (Grid 11) := box36653_12_gram507_rightRows.map Grid.ofRows
private theorem box36653_12_gram507_right_eq : splitChild? row36653Orientation.signs box36653_12_gram507_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram507_right := by decide +kernel

private theorem box36653_12_gram508_run : box36653_12_gram507_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram507_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram507_left

private def box36653_12_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram507_left 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram508_left : Option (Grid 11) := box36653_12_gram508_leftRows.map Grid.ofRows
private theorem box36653_12_gram508_left_eq : splitChild? row36653Orientation.signs box36653_12_gram507_left 0 0 0 5 (137670265682877) false = box36653_12_gram508_left := by decide +kernel

private def box36653_12_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram507_left 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram508_right : Option (Grid 11) := box36653_12_gram508_rightRows.map Grid.ofRows
private theorem box36653_12_gram508_right_eq : splitChild? row36653Orientation.signs box36653_12_gram507_left 0 0 0 5 (137670265682877) true = box36653_12_gram508_right := by decide +kernel

private def box36653_12_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram508_left.bind (run row36653Orientation.signs 8 0x80a5a085a054a08350835431a321315053a8a34253805320421032104286a285a1853180825081502150))).map Grid.toRows)
private def box36653_12_gram509_run0 : Option (Grid 11) := box36653_12_gram509_run0Rows.map Grid.ofRows
private theorem box36653_12_gram509_run0_eq : (box36653_12_gram508_left.bind (run row36653Orientation.signs 8 0x80a5a085a054a08350835431a321315053a8a34253805320421032104286a285a1853180825081502150)) = box36653_12_gram509_run0 := by decide +kernel

private def box36653_12_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram509_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a08350835431a321315053a8a342538053204210))).map Grid.toRows)
private def box36653_12_gram509_run8 : Option (Grid 11) := box36653_12_gram509_run8Rows.map Grid.ofRows
private theorem box36653_12_gram509_run8_eq : (box36653_12_gram509_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a08350835431a321315053a8a342538053204210)) = box36653_12_gram509_run8 := by decide +kernel

private def box36653_12_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram509_run8.bind (run row36653Orientation.signs 5 0x80a5a085a054a0835083))).map Grid.toRows)
private def box36653_12_gram509_run16 : Option (Grid 11) := box36653_12_gram509_run16Rows.map Grid.ofRows
private theorem box36653_12_gram509_run16_eq : (box36653_12_gram509_run8.bind (run row36653Orientation.signs 5 0x80a5a085a054a0835083)) = box36653_12_gram509_run16 := by decide +kernel

private theorem box36653_12_gram509_run : box36653_12_gram508_left.bind (run row36653Orientation.signs 21 0x80a5a085a054a08350835431a321315053a8a34253805320421032104286a285a1853180825081502150) = box36653_12_gram509_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x80a5a085a054a08350835431a321315053a8a34253805320421032104286a285a1853180825081502150 box36653_12_gram509_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x80a5a085a054a08350835431a321315053a8a342538053204210 box36653_12_gram509_run8_eq (box36653_12_gram509_run16_eq))

def box36653_12_gram509 : Tree 11 := .close 21 0x80a5a085a054a08350835431a321315053a8a34253805320421032104286a285a1853180825081502150
private theorem box36653_12_gram509_checked : box36653_12_gram509.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram508_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram509_run (by decide +kernel)

private def box36653_12_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram508_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a38453804380532032104051318081502150))).map Grid.toRows)
private def box36653_12_gram510_run0 : Option (Grid 11) := box36653_12_gram510_run0Rows.map Grid.ofRows
private theorem box36653_12_gram510_run0_eq : (box36653_12_gram508_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a38453804380532032104051318081502150)) = box36653_12_gram510_run0 := by decide +kernel

private def box36653_12_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram510_run0.bind (run row36653Orientation.signs 7 0x8350853053a8a354543153a8a384))).map Grid.toRows)
private def box36653_12_gram510_run8 : Option (Grid 11) := box36653_12_gram510_run8Rows.map Grid.ofRows
private theorem box36653_12_gram510_run8_eq : (box36653_12_gram510_run0.bind (run row36653Orientation.signs 7 0x8350853053a8a354543153a8a384)) = box36653_12_gram510_run8 := by decide +kernel

private theorem box36653_12_gram510_run : box36653_12_gram508_right.bind (run row36653Orientation.signs 15 0x8350853053a8a354543153a8a38453804380532032104051318081502150) = box36653_12_gram510_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x8350853053a8a354543153a8a38453804380532032104051318081502150 box36653_12_gram510_run0_eq (box36653_12_gram510_run8_eq)

def box36653_12_gram510 : Tree 11 := .close 15 0x8350853053a8a354543153a8a38453804380532032104051318081502150
private theorem box36653_12_gram510_checked : box36653_12_gram510.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram508_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram510_run (by decide +kernel)

def box36653_12_gram508 : Tree 11 := .split 0 0x0 0 5 (137670265682877) box36653_12_gram509 box36653_12_gram510
private theorem box36653_12_gram508_checked : box36653_12_gram508.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram507_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram508_run box36653_12_gram508_left_eq box36653_12_gram508_right_eq box36653_12_gram509_checked box36653_12_gram510_checked

private def box36653_12_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram507_right.bind (run row36653Orientation.signs 3 0x53a8a2858250))).map Grid.toRows)
private def box36653_12_gram511_run0 : Option (Grid 11) := box36653_12_gram511_run0Rows.map Grid.ofRows
private theorem box36653_12_gram511_run0_eq : (box36653_12_gram507_right.bind (run row36653Orientation.signs 3 0x53a8a2858250)) = box36653_12_gram511_run0 := by decide +kernel

private theorem box36653_12_gram511_run : box36653_12_gram507_right.bind (run row36653Orientation.signs 3 0x53a8a2858250) = box36653_12_gram511_run0 :=
  box36653_12_gram511_run0_eq

private def box36653_12_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram511_run0 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram511_left : Option (Grid 11) := box36653_12_gram511_leftRows.map Grid.ofRows
private theorem box36653_12_gram511_left_eq : splitChild? row36653Orientation.signs box36653_12_gram511_run0 0 0 0 5 (137670265682877) false = box36653_12_gram511_left := by decide +kernel

private def box36653_12_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram511_run0 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram511_right : Option (Grid 11) := box36653_12_gram511_rightRows.map Grid.ofRows
private theorem box36653_12_gram511_right_eq : splitChild? row36653Orientation.signs box36653_12_gram511_run0 0 0 0 5 (137670265682877) true = box36653_12_gram511_right := by decide +kernel

private def box36653_12_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram511_left.bind (run row36653Orientation.signs 8 0x8350853053a8508380535380a340853053a8a3855083a05253805320))).map Grid.toRows)
private def box36653_12_gram512_run0 : Option (Grid 11) := box36653_12_gram512_run0Rows.map Grid.ofRows
private theorem box36653_12_gram512_run0_eq : (box36653_12_gram511_left.bind (run row36653Orientation.signs 8 0x8350853053a8508380535380a340853053a8a3855083a05253805320)) = box36653_12_gram512_run0 := by decide +kernel

private def box36653_12_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram512_run0.bind (run row36653Orientation.signs 6 0x8350853053a8508380535380))).map Grid.toRows)
private def box36653_12_gram512_run8 : Option (Grid 11) := box36653_12_gram512_run8Rows.map Grid.ofRows
private theorem box36653_12_gram512_run8_eq : (box36653_12_gram512_run0.bind (run row36653Orientation.signs 6 0x8350853053a8508380535380)) = box36653_12_gram512_run8 := by decide +kernel

private theorem box36653_12_gram512_run : box36653_12_gram511_left.bind (run row36653Orientation.signs 14 0x8350853053a8508380535380a340853053a8a3855083a05253805320) = box36653_12_gram512_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x8350853053a8508380535380a340853053a8a3855083a05253805320 box36653_12_gram512_run0_eq (box36653_12_gram512_run8_eq)

def box36653_12_gram512 : Tree 11 := .close 14 0x8350853053a8508380535380a340853053a8a3855083a05253805320
private theorem box36653_12_gram512_checked : box36653_12_gram512.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram511_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram512_run (by decide +kernel)

private def box36653_12_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram511_right.bind (run row36653Orientation.signs 8 0x8350853053a8a340a0524380a2854051538082505320))).map Grid.toRows)
private def box36653_12_gram513_run0 : Option (Grid 11) := box36653_12_gram513_run0Rows.map Grid.ofRows
private theorem box36653_12_gram513_run0_eq : (box36653_12_gram511_right.bind (run row36653Orientation.signs 8 0x8350853053a8a340a0524380a2854051538082505320)) = box36653_12_gram513_run0 := by decide +kernel

private def box36653_12_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram513_run0.bind (run row36653Orientation.signs 3 0x8350853053a8))).map Grid.toRows)
private def box36653_12_gram513_run8 : Option (Grid 11) := box36653_12_gram513_run8Rows.map Grid.ofRows
private theorem box36653_12_gram513_run8_eq : (box36653_12_gram513_run0.bind (run row36653Orientation.signs 3 0x8350853053a8)) = box36653_12_gram513_run8 := by decide +kernel

private theorem box36653_12_gram513_run : box36653_12_gram511_right.bind (run row36653Orientation.signs 11 0x8350853053a8a340a0524380a2854051538082505320) = box36653_12_gram513_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x8350853053a8a340a0524380a2854051538082505320 box36653_12_gram513_run0_eq (box36653_12_gram513_run8_eq)

def box36653_12_gram513 : Tree 11 := .close 11 0x8350853053a8a340a0524380a2854051538082505320
private theorem box36653_12_gram513_checked : box36653_12_gram513.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram511_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram513_run (by decide +kernel)

def box36653_12_gram511 : Tree 11 := .split 3 0x53a8a2858250 0 5 (137670265682877) box36653_12_gram512 box36653_12_gram513
private theorem box36653_12_gram511_checked : box36653_12_gram511.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram507_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram511_run box36653_12_gram511_left_eq box36653_12_gram511_right_eq box36653_12_gram512_checked box36653_12_gram513_checked

def box36653_12_gram507 : Tree 11 := .split 7 0xa083a38464834380321040833180 5 8 (-75534551577466) box36653_12_gram508 box36653_12_gram511
private theorem box36653_12_gram507_checked : box36653_12_gram507.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram499_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram507_run box36653_12_gram507_left_eq box36653_12_gram507_right_eq box36653_12_gram508_checked box36653_12_gram511_checked

def box36653_12_gram499 : Tree 11 := .split 2 0x40512150 0 8 (125243122861795) box36653_12_gram500 box36653_12_gram507
private theorem box36653_12_gram499_checked : box36653_12_gram499.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram489_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram499_run box36653_12_gram499_left_eq box36653_12_gram499_right_eq box36653_12_gram500_checked box36653_12_gram507_checked

def box36653_12_gram489 : Tree 11 := .split 1 0x53a8 0 5 (125243122861795) box36653_12_gram490 box36653_12_gram499
private theorem box36653_12_gram489_checked : box36653_12_gram489.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram488_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram489_run box36653_12_gram489_left_eq box36653_12_gram489_right_eq box36653_12_gram490_checked box36653_12_gram499_checked

private theorem box36653_12_gram514_run : box36653_12_gram488_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram488_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram488_right

private def box36653_12_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram488_right 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram514_left : Option (Grid 11) := box36653_12_gram514_leftRows.map Grid.ofRows
private theorem box36653_12_gram514_left_eq : splitChild? row36653Orientation.signs box36653_12_gram488_right 0 0 5 8 (-25825980293136) false = box36653_12_gram514_left := by decide +kernel

private def box36653_12_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram488_right 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram514_right : Option (Grid 11) := box36653_12_gram514_rightRows.map Grid.ofRows
private theorem box36653_12_gram514_right_eq : splitChild? row36653Orientation.signs box36653_12_gram488_right 0 0 5 8 (-25825980293136) true = box36653_12_gram514_right := by decide +kernel

private theorem box36653_12_gram515_run : box36653_12_gram514_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram514_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram514_left

private def box36653_12_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram514_left 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram515_left : Option (Grid 11) := box36653_12_gram515_leftRows.map Grid.ofRows
private theorem box36653_12_gram515_left_eq : splitChild? row36653Orientation.signs box36653_12_gram514_left 0 0 0 5 (125243122861795) false = box36653_12_gram515_left := by decide +kernel

private def box36653_12_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram514_left 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram515_right : Option (Grid 11) := box36653_12_gram515_rightRows.map Grid.ofRows
private theorem box36653_12_gram515_right_eq : splitChild? row36653Orientation.signs box36653_12_gram514_left 0 0 0 5 (125243122861795) true = box36653_12_gram515_right := by decide +kernel

private theorem box36653_12_gram516_run : box36653_12_gram515_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram515_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram515_left

private def box36653_12_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram515_left 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram516_left : Option (Grid 11) := box36653_12_gram516_leftRows.map Grid.ofRows
private theorem box36653_12_gram516_left_eq : splitChild? row36653Orientation.signs box36653_12_gram515_left 0 0 0 8 (125243122861795) false = box36653_12_gram516_left := by decide +kernel

private def box36653_12_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram515_left 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram516_right : Option (Grid 11) := box36653_12_gram516_rightRows.map Grid.ofRows
private theorem box36653_12_gram516_right_eq : splitChild? row36653Orientation.signs box36653_12_gram515_left 0 0 0 8 (125243122861795) true = box36653_12_gram516_right := by decide +kernel

private def box36653_12_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram516_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_12_gram517_run0 : Option (Grid 11) := box36653_12_gram517_run0Rows.map Grid.ofRows
private theorem box36653_12_gram517_run0_eq : (box36653_12_gram516_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_12_gram517_run0 := by decide +kernel

private theorem box36653_12_gram517_run : box36653_12_gram516_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_12_gram517_run0 :=
  box36653_12_gram517_run0_eq

def box36653_12_gram517 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_12_gram517_checked : box36653_12_gram517.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram516_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram517_run (by decide +kernel)

private def box36653_12_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram516_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_12_gram518_run0 : Option (Grid 11) := box36653_12_gram518_run0Rows.map Grid.ofRows
private theorem box36653_12_gram518_run0_eq : (box36653_12_gram516_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_12_gram518_run0 := by decide +kernel

private theorem box36653_12_gram518_run : box36653_12_gram516_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_12_gram518_run0 :=
  box36653_12_gram518_run0_eq

def box36653_12_gram518 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_12_gram518_checked : box36653_12_gram518.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram516_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram518_run (by decide +kernel)

def box36653_12_gram516 : Tree 11 := .split 0 0x0 0 8 (125243122861795) box36653_12_gram517 box36653_12_gram518
private theorem box36653_12_gram516_checked : box36653_12_gram516.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram515_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram516_run box36653_12_gram516_left_eq box36653_12_gram516_right_eq box36653_12_gram517_checked box36653_12_gram518_checked

private def box36653_12_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram515_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_12_gram519_run0 : Option (Grid 11) := box36653_12_gram519_run0Rows.map Grid.ofRows
private theorem box36653_12_gram519_run0_eq : (box36653_12_gram515_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_12_gram519_run0 := by decide +kernel

private theorem box36653_12_gram519_run : box36653_12_gram515_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_12_gram519_run0 :=
  box36653_12_gram519_run0_eq

private def box36653_12_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram519_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram519_left : Option (Grid 11) := box36653_12_gram519_leftRows.map Grid.ofRows
private theorem box36653_12_gram519_left_eq : splitChild? row36653Orientation.signs box36653_12_gram519_run0 0 0 0 8 (125243122861795) false = box36653_12_gram519_left := by decide +kernel

private def box36653_12_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram519_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram519_right : Option (Grid 11) := box36653_12_gram519_rightRows.map Grid.ofRows
private theorem box36653_12_gram519_right_eq : splitChild? row36653Orientation.signs box36653_12_gram519_run0 0 0 0 8 (125243122861795) true = box36653_12_gram519_right := by decide +kernel

private def box36653_12_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram519_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a34053a8a384a0524380a2854051548053808250))).map Grid.toRows)
private def box36653_12_gram520_run0 : Option (Grid 11) := box36653_12_gram520_run0Rows.map Grid.ofRows
private theorem box36653_12_gram520_run0_eq : (box36653_12_gram519_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a34053a8a384a0524380a2854051548053808250)) = box36653_12_gram520_run0 := by decide +kernel

private def box36653_12_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram520_run0.bind (run row36653Orientation.signs 6 0x80a5a085a0835083a34053a8))).map Grid.toRows)
private def box36653_12_gram520_run8 : Option (Grid 11) := box36653_12_gram520_run8Rows.map Grid.ofRows
private theorem box36653_12_gram520_run8_eq : (box36653_12_gram520_run0.bind (run row36653Orientation.signs 6 0x80a5a085a0835083a34053a8)) = box36653_12_gram520_run8 := by decide +kernel

private theorem box36653_12_gram520_run : box36653_12_gram519_left.bind (run row36653Orientation.signs 14 0x80a5a085a0835083a34053a8a384a0524380a2854051548053808250) = box36653_12_gram520_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x80a5a085a0835083a34053a8a384a0524380a2854051548053808250 box36653_12_gram520_run0_eq (box36653_12_gram520_run8_eq)

def box36653_12_gram520 : Tree 11 := .close 14 0x80a5a085a0835083a34053a8a384a0524380a2854051548053808250
private theorem box36653_12_gram520_checked : box36653_12_gram520.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram519_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram520_run (by decide +kernel)

private def box36653_12_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram519_right.bind (run row36653Orientation.signs 8 0x853053a85083a34053a8a3854385a083a052438053a8a385a28540834081538082508150))).map Grid.toRows)
private def box36653_12_gram521_run0 : Option (Grid 11) := box36653_12_gram521_run0Rows.map Grid.ofRows
private theorem box36653_12_gram521_run0_eq : (box36653_12_gram519_right.bind (run row36653Orientation.signs 8 0x853053a85083a34053a8a3854385a083a052438053a8a385a28540834081538082508150)) = box36653_12_gram521_run0 := by decide +kernel

private def box36653_12_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram521_run0.bind (run row36653Orientation.signs 8 0x853053a85083a34053a8a3854385a083a0524380))).map Grid.toRows)
private def box36653_12_gram521_run8 : Option (Grid 11) := box36653_12_gram521_run8Rows.map Grid.ofRows
private theorem box36653_12_gram521_run8_eq : (box36653_12_gram521_run0.bind (run row36653Orientation.signs 8 0x853053a85083a34053a8a3854385a083a0524380)) = box36653_12_gram521_run8 := by decide +kernel

private def box36653_12_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram521_run8.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_12_gram521_run16 : Option (Grid 11) := box36653_12_gram521_run16Rows.map Grid.ofRows
private theorem box36653_12_gram521_run16_eq : (box36653_12_gram521_run8.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_12_gram521_run16 := by decide +kernel

private theorem box36653_12_gram521_run : box36653_12_gram519_right.bind (run row36653Orientation.signs 18 0x853053a85083a34053a8a3854385a083a052438053a8a385a28540834081538082508150) = box36653_12_gram521_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x853053a85083a34053a8a3854385a083a052438053a8a385a28540834081538082508150 box36653_12_gram521_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x853053a85083a34053a8a3854385a083a0524380 box36653_12_gram521_run8_eq (box36653_12_gram521_run16_eq))

def box36653_12_gram521 : Tree 11 := .close 18 0x853053a85083a34053a8a3854385a083a052438053a8a385a28540834081538082508150
private theorem box36653_12_gram521_checked : box36653_12_gram521.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram519_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram521_run (by decide +kernel)

def box36653_12_gram519 : Tree 11 := .split 1 0x4051 0 8 (125243122861795) box36653_12_gram520 box36653_12_gram521
private theorem box36653_12_gram519_checked : box36653_12_gram519.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram515_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram519_run box36653_12_gram519_left_eq box36653_12_gram519_right_eq box36653_12_gram520_checked box36653_12_gram521_checked

def box36653_12_gram515 : Tree 11 := .split 0 0x0 0 5 (125243122861795) box36653_12_gram516 box36653_12_gram519
private theorem box36653_12_gram515_checked : box36653_12_gram515.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram514_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram515_run box36653_12_gram515_left_eq box36653_12_gram515_right_eq box36653_12_gram516_checked box36653_12_gram519_checked

private def box36653_12_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram514_right.bind (run row36653Orientation.signs 8 0x405154a0a083405154a0a3404385a08354a15380a3405340a185438081508140a052405154a853a8a285a085))).map Grid.toRows)
private def box36653_12_gram522_run0 : Option (Grid 11) := box36653_12_gram522_run0Rows.map Grid.ofRows
private theorem box36653_12_gram522_run0_eq : (box36653_12_gram514_right.bind (run row36653Orientation.signs 8 0x405154a0a083405154a0a3404385a08354a15380a3405340a185438081508140a052405154a853a8a285a085)) = box36653_12_gram522_run0 := by decide +kernel

private def box36653_12_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram522_run0.bind (run row36653Orientation.signs 8 0x405154a0a083405154a0a3404385a08354a15380a3405340a1854380))).map Grid.toRows)
private def box36653_12_gram522_run8 : Option (Grid 11) := box36653_12_gram522_run8Rows.map Grid.ofRows
private theorem box36653_12_gram522_run8_eq : (box36653_12_gram522_run0.bind (run row36653Orientation.signs 8 0x405154a0a083405154a0a3404385a08354a15380a3405340a1854380)) = box36653_12_gram522_run8 := by decide +kernel

private def box36653_12_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram522_run8.bind (run row36653Orientation.signs 6 0x405154a0a083405154a0a340))).map Grid.toRows)
private def box36653_12_gram522_run16 : Option (Grid 11) := box36653_12_gram522_run16Rows.map Grid.ofRows
private theorem box36653_12_gram522_run16_eq : (box36653_12_gram522_run8.bind (run row36653Orientation.signs 6 0x405154a0a083405154a0a340)) = box36653_12_gram522_run16 := by decide +kernel

private theorem box36653_12_gram522_run : box36653_12_gram514_right.bind (run row36653Orientation.signs 22 0x405154a0a083405154a0a3404385a08354a15380a3405340a185438081508140a052405154a853a8a285a085) = box36653_12_gram522_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x405154a0a083405154a0a3404385a08354a15380a3405340a185438081508140a052405154a853a8a285a085 box36653_12_gram522_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x405154a0a083405154a0a3404385a08354a15380a3405340a1854380 box36653_12_gram522_run8_eq (box36653_12_gram522_run16_eq))

private def box36653_12_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram522_run16 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram522_left : Option (Grid 11) := box36653_12_gram522_leftRows.map Grid.ofRows
private theorem box36653_12_gram522_left_eq : splitChild? row36653Orientation.signs box36653_12_gram522_run16 0 0 0 5 (125243122861795) false = box36653_12_gram522_left := by decide +kernel

private def box36653_12_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram522_run16 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram522_right : Option (Grid 11) := box36653_12_gram522_rightRows.map Grid.ofRows
private theorem box36653_12_gram522_right_eq : splitChild? row36653Orientation.signs box36653_12_gram522_run16 0 0 0 5 (125243122861795) true = box36653_12_gram522_right := by decide +kernel

private def box36653_12_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram522_left.bind (run row36653Orientation.signs 8 0x436242513240542042636432405154a03240428643854251405164a054a0538082502150))).map Grid.toRows)
private def box36653_12_gram523_run0 : Option (Grid 11) := box36653_12_gram523_run0Rows.map Grid.ofRows
private theorem box36653_12_gram523_run0_eq : (box36653_12_gram522_left.bind (run row36653Orientation.signs 8 0x436242513240542042636432405154a03240428643854251405164a054a0538082502150)) = box36653_12_gram523_run0 := by decide +kernel

private def box36653_12_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram523_run0.bind (run row36653Orientation.signs 8 0x436242513240542042636432405154a032404286))).map Grid.toRows)
private def box36653_12_gram523_run8 : Option (Grid 11) := box36653_12_gram523_run8Rows.map Grid.ofRows
private theorem box36653_12_gram523_run8_eq : (box36653_12_gram523_run0.bind (run row36653Orientation.signs 8 0x436242513240542042636432405154a032404286)) = box36653_12_gram523_run8 := by decide +kernel

private def box36653_12_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram523_run8.bind (run row36653Orientation.signs 2 0x43624251))).map Grid.toRows)
private def box36653_12_gram523_run16 : Option (Grid 11) := box36653_12_gram523_run16Rows.map Grid.ofRows
private theorem box36653_12_gram523_run16_eq : (box36653_12_gram523_run8.bind (run row36653Orientation.signs 2 0x43624251)) = box36653_12_gram523_run16 := by decide +kernel

private theorem box36653_12_gram523_run : box36653_12_gram522_left.bind (run row36653Orientation.signs 18 0x436242513240542042636432405154a03240428643854251405164a054a0538082502150) = box36653_12_gram523_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x436242513240542042636432405154a03240428643854251405164a054a0538082502150 box36653_12_gram523_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x436242513240542042636432405154a032404286 box36653_12_gram523_run8_eq (box36653_12_gram523_run16_eq))

def box36653_12_gram523 : Tree 11 := .close 18 0x436242513240542042636432405154a03240428643854251405164a054a0538082502150
private theorem box36653_12_gram523_checked : box36653_12_gram523.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram522_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram523_run (by decide +kernel)

private def box36653_12_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram522_right.bind (run row36653Orientation.signs 8 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240652042864385a185a0836043a0524251405164a054a05380825081502150a340))).map Grid.toRows)
private def box36653_12_gram524_run0 : Option (Grid 11) := box36653_12_gram524_run0Rows.map Grid.ofRows
private theorem box36653_12_gram524_run0_eq : (box36653_12_gram522_right.bind (run row36653Orientation.signs 8 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240652042864385a185a0836043a0524251405164a054a05380825081502150a340)) = box36653_12_gram524_run0 := by decide +kernel

private def box36653_12_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram524_run0.bind (run row36653Orientation.signs 8 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240652042864385a185a0836043a0524251))).map Grid.toRows)
private def box36653_12_gram524_run8 : Option (Grid 11) := box36653_12_gram524_run8Rows.map Grid.ofRows
private theorem box36653_12_gram524_run8_eq : (box36653_12_gram524_run0.bind (run row36653Orientation.signs 8 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240652042864385a185a0836043a0524251)) = box36653_12_gram524_run8 := by decide +kernel

private def box36653_12_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram524_run8.bind (run row36653Orientation.signs 8 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240))).map Grid.toRows)
private def box36653_12_gram524_run16 : Option (Grid 11) := box36653_12_gram524_run16Rows.map Grid.ofRows
private theorem box36653_12_gram524_run16_eq : (box36653_12_gram524_run8.bind (run row36653Orientation.signs 8 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240)) = box36653_12_gram524_run16 := by decide +kernel

private def box36653_12_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram524_run16.bind (run row36653Orientation.signs 8 0x632131602160634032403140612061844263406360436052324042866485))).map Grid.toRows)
private def box36653_12_gram524_run24 : Option (Grid 11) := box36653_12_gram524_run24Rows.map Grid.ofRows
private theorem box36653_12_gram524_run24_eq : (box36653_12_gram524_run16.bind (run row36653Orientation.signs 8 0x632131602160634032403140612061844263406360436052324042866485)) = box36653_12_gram524_run24 := by decide +kernel

private def box36653_12_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram524_run24.bind (run row36653Orientation.signs 7 0x6321316021606340324031406120))).map Grid.toRows)
private def box36653_12_gram524_run32 : Option (Grid 11) := box36653_12_gram524_run32Rows.map Grid.ofRows
private theorem box36653_12_gram524_run32_eq : (box36653_12_gram524_run24.bind (run row36653Orientation.signs 7 0x6321316021606340324031406120)) = box36653_12_gram524_run32 := by decide +kernel

private theorem box36653_12_gram524_run : box36653_12_gram522_right.bind (run row36653Orientation.signs 39 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240652042864385a185a0836043a0524251405164a054a05380825081502150a340) = box36653_12_gram524_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240652042864385a185a0836043a0524251405164a054a05380825081502150a340 box36653_12_gram524_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240652042864385a185a0836043a0524251 box36653_12_gram524_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240 box36653_12_gram524_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x632131602160634032403140612061844263406360436052324042866485 box36653_12_gram524_run24_eq (box36653_12_gram524_run32_eq))))

def box36653_12_gram524 : Tree 11 := .close 39 0x6321316021606340324031406120618442634063604360523240428664856584643254a14251405164a054a03240652042864385a185a0836043a0524251405164a054a05380825081502150a340
private theorem box36653_12_gram524_checked : box36653_12_gram524.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram522_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram524_run (by decide +kernel)

def box36653_12_gram522 : Tree 11 := .split 22 0x405154a0a083405154a0a3404385a08354a15380a3405340a185438081508140a052405154a853a8a285a085 0 5 (125243122861795) box36653_12_gram523 box36653_12_gram524
private theorem box36653_12_gram522_checked : box36653_12_gram522.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram514_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram522_run box36653_12_gram522_left_eq box36653_12_gram522_right_eq box36653_12_gram523_checked box36653_12_gram524_checked

def box36653_12_gram514 : Tree 11 := .split 0 0x0 5 8 (-25825980293136) box36653_12_gram515 box36653_12_gram522
private theorem box36653_12_gram514_checked : box36653_12_gram514.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram488_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram514_run box36653_12_gram514_left_eq box36653_12_gram514_right_eq box36653_12_gram515_checked box36653_12_gram522_checked

def box36653_12_gram488 : Tree 11 := .split 0 0x0 5 8 (-50680265935301) box36653_12_gram489 box36653_12_gram514
private theorem box36653_12_gram488_checked : box36653_12_gram488.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram487_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram488_run box36653_12_gram488_left_eq box36653_12_gram488_right_eq box36653_12_gram489_checked box36653_12_gram514_checked

private def box36653_12_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram487_right.bind (run row36653Orientation.signs 1 0x8130))).map Grid.toRows)
private def box36653_12_gram525_run0 : Option (Grid 11) := box36653_12_gram525_run0Rows.map Grid.ofRows
private theorem box36653_12_gram525_run0_eq : (box36653_12_gram487_right.bind (run row36653Orientation.signs 1 0x8130)) = box36653_12_gram525_run0 := by decide +kernel

private theorem box36653_12_gram525_run : box36653_12_gram487_right.bind (run row36653Orientation.signs 1 0x8130) = box36653_12_gram525_run0 :=
  box36653_12_gram525_run0_eq

private def box36653_12_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram525_run0 0 0 5 8 (-50680265935301) false).map Grid.toRows)
private def box36653_12_gram525_left : Option (Grid 11) := box36653_12_gram525_leftRows.map Grid.ofRows
private theorem box36653_12_gram525_left_eq : splitChild? row36653Orientation.signs box36653_12_gram525_run0 0 0 5 8 (-50680265935301) false = box36653_12_gram525_left := by decide +kernel

private def box36653_12_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram525_run0 0 0 5 8 (-50680265935301) true).map Grid.toRows)
private def box36653_12_gram525_right : Option (Grid 11) := box36653_12_gram525_rightRows.map Grid.ofRows
private theorem box36653_12_gram525_right_eq : splitChild? row36653Orientation.signs box36653_12_gram525_run0 0 0 5 8 (-50680265935301) true = box36653_12_gram525_right := by decide +kernel

private theorem box36653_12_gram526_run : box36653_12_gram525_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram525_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram525_left

private def box36653_12_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram525_left 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram526_left : Option (Grid 11) := box36653_12_gram526_leftRows.map Grid.ofRows
private theorem box36653_12_gram526_left_eq : splitChild? row36653Orientation.signs box36653_12_gram525_left 0 0 0 8 (174951694146125) false = box36653_12_gram526_left := by decide +kernel

private def box36653_12_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram525_left 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram526_right : Option (Grid 11) := box36653_12_gram526_rightRows.map Grid.ofRows
private theorem box36653_12_gram526_right_eq : splitChild? row36653Orientation.signs box36653_12_gram525_left 0 0 0 8 (174951694146125) true = box36653_12_gram526_right := by decide +kernel

private def box36653_12_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram526_left.bind (run row36653Orientation.signs 5 0x53a84380408343804083))).map Grid.toRows)
private def box36653_12_gram527_run0 : Option (Grid 11) := box36653_12_gram527_run0Rows.map Grid.ofRows
private theorem box36653_12_gram527_run0_eq : (box36653_12_gram526_left.bind (run row36653Orientation.signs 5 0x53a84380408343804083)) = box36653_12_gram527_run0 := by decide +kernel

private theorem box36653_12_gram527_run : box36653_12_gram526_left.bind (run row36653Orientation.signs 5 0x53a84380408343804083) = box36653_12_gram527_run0 :=
  box36653_12_gram527_run0_eq

private def box36653_12_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram527_run0 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram527_left : Option (Grid 11) := box36653_12_gram527_leftRows.map Grid.ofRows
private theorem box36653_12_gram527_left_eq : splitChild? row36653Orientation.signs box36653_12_gram527_run0 0 0 0 5 (125243122861795) false = box36653_12_gram527_left := by decide +kernel

private def box36653_12_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram527_run0 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram527_right : Option (Grid 11) := box36653_12_gram527_rightRows.map Grid.ofRows
private theorem box36653_12_gram527_right_eq : splitChild? row36653Orientation.signs box36653_12_gram527_run0 0 0 0 5 (125243122861795) true = box36653_12_gram527_right := by decide +kernel

private def box36653_12_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram527_left.bind (run row36653Orientation.signs 4 0x5310318042102150))).map Grid.toRows)
private def box36653_12_gram528_run0 : Option (Grid 11) := box36653_12_gram528_run0Rows.map Grid.ofRows
private theorem box36653_12_gram528_run0_eq : (box36653_12_gram527_left.bind (run row36653Orientation.signs 4 0x5310318042102150)) = box36653_12_gram528_run0 := by decide +kernel

private theorem box36653_12_gram528_run : box36653_12_gram527_left.bind (run row36653Orientation.signs 4 0x5310318042102150) = box36653_12_gram528_run0 :=
  box36653_12_gram528_run0_eq

private def box36653_12_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram528_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram528_left : Option (Grid 11) := box36653_12_gram528_leftRows.map Grid.ofRows
private theorem box36653_12_gram528_left_eq : splitChild? row36653Orientation.signs box36653_12_gram528_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram528_left := by decide +kernel

private def box36653_12_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram528_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram528_right : Option (Grid 11) := box36653_12_gram528_rightRows.map Grid.ofRows
private theorem box36653_12_gram528_right_eq : splitChild? row36653Orientation.signs box36653_12_gram528_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram528_right := by decide +kernel

private def box36653_12_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram528_left.bind (run row36653Orientation.signs 8 0x853053a8a3545431538053603150531053a86052a342318032604286a2856582815282108150))).map Grid.toRows)
private def box36653_12_gram529_run0 : Option (Grid 11) := box36653_12_gram529_run0Rows.map Grid.ofRows
private theorem box36653_12_gram529_run0_eq : (box36653_12_gram528_left.bind (run row36653Orientation.signs 8 0x853053a8a3545431538053603150531053a86052a342318032604286a2856582815282108150)) = box36653_12_gram529_run0 := by decide +kernel

private def box36653_12_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram529_run0.bind (run row36653Orientation.signs 8 0x853053a8a3545431538053603150531053a86052a342))).map Grid.toRows)
private def box36653_12_gram529_run8 : Option (Grid 11) := box36653_12_gram529_run8Rows.map Grid.ofRows
private theorem box36653_12_gram529_run8_eq : (box36653_12_gram529_run0.bind (run row36653Orientation.signs 8 0x853053a8a3545431538053603150531053a86052a342)) = box36653_12_gram529_run8 := by decide +kernel

private def box36653_12_gram529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram529_run8.bind (run row36653Orientation.signs 3 0x853053a8a354))).map Grid.toRows)
private def box36653_12_gram529_run16 : Option (Grid 11) := box36653_12_gram529_run16Rows.map Grid.ofRows
private theorem box36653_12_gram529_run16_eq : (box36653_12_gram529_run8.bind (run row36653Orientation.signs 3 0x853053a8a354)) = box36653_12_gram529_run16 := by decide +kernel

private theorem box36653_12_gram529_run : box36653_12_gram528_left.bind (run row36653Orientation.signs 19 0x853053a8a3545431538053603150531053a86052a342318032604286a2856582815282108150) = box36653_12_gram529_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x853053a8a3545431538053603150531053a86052a342318032604286a2856582815282108150 box36653_12_gram529_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x853053a8a3545431538053603150531053a86052a342 box36653_12_gram529_run8_eq (box36653_12_gram529_run16_eq))

def box36653_12_gram529 : Tree 11 := .close 19 0x853053a8a3545431538053603150531053a86052a342318032604286a2856582815282108150
private theorem box36653_12_gram529_checked : box36653_12_gram529.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram528_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram529_run (by decide +kernel)

private def box36653_12_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram528_right.bind (run row36653Orientation.signs 8 0x8350853053a8a385508353a8a3855380))).map Grid.toRows)
private def box36653_12_gram530_run0 : Option (Grid 11) := box36653_12_gram530_run0Rows.map Grid.ofRows
private theorem box36653_12_gram530_run0_eq : (box36653_12_gram528_right.bind (run row36653Orientation.signs 8 0x8350853053a8a385508353a8a3855380)) = box36653_12_gram530_run0 := by decide +kernel

private theorem box36653_12_gram530_run : box36653_12_gram528_right.bind (run row36653Orientation.signs 8 0x8350853053a8a385508353a8a3855380) = box36653_12_gram530_run0 :=
  box36653_12_gram530_run0_eq

def box36653_12_gram530 : Tree 11 := .close 8 0x8350853053a8a385508353a8a3855380
private theorem box36653_12_gram530_checked : box36653_12_gram530.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram528_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram530_run (by decide +kernel)

def box36653_12_gram528 : Tree 11 := .split 4 0x5310318042102150 5 8 (-75534551577466) box36653_12_gram529 box36653_12_gram530
private theorem box36653_12_gram528_checked : box36653_12_gram528.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram527_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram528_run box36653_12_gram528_left_eq box36653_12_gram528_right_eq box36653_12_gram529_checked box36653_12_gram530_checked

private def box36653_12_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram527_right.bind (run row36653Orientation.signs 8 0xa3545340541053a8a38440834380821040512150))).map Grid.toRows)
private def box36653_12_gram531_run0 : Option (Grid 11) := box36653_12_gram531_run0Rows.map Grid.ofRows
private theorem box36653_12_gram531_run0_eq : (box36653_12_gram527_right.bind (run row36653Orientation.signs 8 0xa3545340541053a8a38440834380821040512150)) = box36653_12_gram531_run0 := by decide +kernel

private def box36653_12_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram531_run0.bind (run row36653Orientation.signs 2 0xa3545340))).map Grid.toRows)
private def box36653_12_gram531_run8 : Option (Grid 11) := box36653_12_gram531_run8Rows.map Grid.ofRows
private theorem box36653_12_gram531_run8_eq : (box36653_12_gram531_run0.bind (run row36653Orientation.signs 2 0xa3545340)) = box36653_12_gram531_run8 := by decide +kernel

private theorem box36653_12_gram531_run : box36653_12_gram527_right.bind (run row36653Orientation.signs 10 0xa3545340541053a8a38440834380821040512150) = box36653_12_gram531_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa3545340541053a8a38440834380821040512150 box36653_12_gram531_run0_eq (box36653_12_gram531_run8_eq)

private def box36653_12_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram531_run8 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram531_left : Option (Grid 11) := box36653_12_gram531_leftRows.map Grid.ofRows
private theorem box36653_12_gram531_left_eq : splitChild? row36653Orientation.signs box36653_12_gram531_run8 0 0 5 8 (-75534551577466) false = box36653_12_gram531_left := by decide +kernel

private def box36653_12_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram531_run8 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram531_right : Option (Grid 11) := box36653_12_gram531_rightRows.map Grid.ofRows
private theorem box36653_12_gram531_right_eq : splitChild? row36653Orientation.signs box36653_12_gram531_run8 0 0 5 8 (-75534551577466) true = box36653_12_gram531_right := by decide +kernel

private def box36653_12_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram531_left.bind (run row36653Orientation.signs 8 0x53203251315053a8a35454315360652053a86052658031808150))).map Grid.toRows)
private def box36653_12_gram532_run0 : Option (Grid 11) := box36653_12_gram532_run0Rows.map Grid.ofRows
private theorem box36653_12_gram532_run0_eq : (box36653_12_gram531_left.bind (run row36653Orientation.signs 8 0x53203251315053a8a35454315360652053a86052658031808150)) = box36653_12_gram532_run0 := by decide +kernel

private def box36653_12_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram532_run0.bind (run row36653Orientation.signs 5 0x53203251315053a8a354))).map Grid.toRows)
private def box36653_12_gram532_run8 : Option (Grid 11) := box36653_12_gram532_run8Rows.map Grid.ofRows
private theorem box36653_12_gram532_run8_eq : (box36653_12_gram532_run0.bind (run row36653Orientation.signs 5 0x53203251315053a8a354)) = box36653_12_gram532_run8 := by decide +kernel

private theorem box36653_12_gram532_run : box36653_12_gram531_left.bind (run row36653Orientation.signs 13 0x53203251315053a8a35454315360652053a86052658031808150) = box36653_12_gram532_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53203251315053a8a35454315360652053a86052658031808150 box36653_12_gram532_run0_eq (box36653_12_gram532_run8_eq)

def box36653_12_gram532 : Tree 11 := .close 13 0x53203251315053a8a35454315360652053a86052658031808150
private theorem box36653_12_gram532_checked : box36653_12_gram532.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram531_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram532_run (by decide +kernel)

private def box36653_12_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram531_right.bind (run row36653Orientation.signs 8 0x61202153614361526052315065306520312053a84385a354508360525431538053603260315053a8a35465436052543153a8a35465435431318053a88152))).map Grid.toRows)
private def box36653_12_gram533_run0 : Option (Grid 11) := box36653_12_gram533_run0Rows.map Grid.ofRows
private theorem box36653_12_gram533_run0_eq : (box36653_12_gram531_right.bind (run row36653Orientation.signs 8 0x61202153614361526052315065306520312053a84385a354508360525431538053603260315053a8a35465436052543153a8a35465435431318053a88152)) = box36653_12_gram533_run0 := by decide +kernel

private def box36653_12_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram533_run0.bind (run row36653Orientation.signs 8 0x61202153614361526052315065306520312053a84385a354508360525431538053603260315053a8a35465436052))).map Grid.toRows)
private def box36653_12_gram533_run8 : Option (Grid 11) := box36653_12_gram533_run8Rows.map Grid.ofRows
private theorem box36653_12_gram533_run8_eq : (box36653_12_gram533_run0.bind (run row36653Orientation.signs 8 0x61202153614361526052315065306520312053a84385a354508360525431538053603260315053a8a35465436052)) = box36653_12_gram533_run8 := by decide +kernel

private def box36653_12_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram533_run8.bind (run row36653Orientation.signs 8 0x61202153614361526052315065306520312053a84385a354508360525431))).map Grid.toRows)
private def box36653_12_gram533_run16 : Option (Grid 11) := box36653_12_gram533_run16Rows.map Grid.ofRows
private theorem box36653_12_gram533_run16_eq : (box36653_12_gram533_run8.bind (run row36653Orientation.signs 8 0x61202153614361526052315065306520312053a84385a354508360525431)) = box36653_12_gram533_run16 := by decide +kernel

private def box36653_12_gram533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram533_run16.bind (run row36653Orientation.signs 7 0x6120215361436152605231506530))).map Grid.toRows)
private def box36653_12_gram533_run24 : Option (Grid 11) := box36653_12_gram533_run24Rows.map Grid.ofRows
private theorem box36653_12_gram533_run24_eq : (box36653_12_gram533_run16.bind (run row36653Orientation.signs 7 0x6120215361436152605231506530)) = box36653_12_gram533_run24 := by decide +kernel

private theorem box36653_12_gram533_run : box36653_12_gram531_right.bind (run row36653Orientation.signs 31 0x61202153614361526052315065306520312053a84385a354508360525431538053603260315053a8a35465436052543153a8a35465435431318053a88152) = box36653_12_gram533_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x61202153614361526052315065306520312053a84385a354508360525431538053603260315053a8a35465436052543153a8a35465435431318053a88152 box36653_12_gram533_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x61202153614361526052315065306520312053a84385a354508360525431538053603260315053a8a35465436052 box36653_12_gram533_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x61202153614361526052315065306520312053a84385a354508360525431 box36653_12_gram533_run16_eq (box36653_12_gram533_run24_eq)))

def box36653_12_gram533 : Tree 11 := .close 31 0x61202153614361526052315065306520312053a84385a354508360525431538053603260315053a8a35465436052543153a8a35465435431318053a88152
private theorem box36653_12_gram533_checked : box36653_12_gram533.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram531_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram533_run (by decide +kernel)

def box36653_12_gram531 : Tree 11 := .split 10 0xa3545340541053a8a38440834380821040512150 5 8 (-75534551577466) box36653_12_gram532 box36653_12_gram533
private theorem box36653_12_gram531_checked : box36653_12_gram531.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram527_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram531_run box36653_12_gram531_left_eq box36653_12_gram531_right_eq box36653_12_gram532_checked box36653_12_gram533_checked

def box36653_12_gram527 : Tree 11 := .split 5 0x53a84380408343804083 0 5 (125243122861795) box36653_12_gram528 box36653_12_gram531
private theorem box36653_12_gram527_checked : box36653_12_gram527.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram526_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram527_run box36653_12_gram527_left_eq box36653_12_gram527_right_eq box36653_12_gram528_checked box36653_12_gram531_checked

private def box36653_12_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram526_right.bind (run row36653Orientation.signs 8 0x53a8a38443804083438040834380408343803260608340833180))).map Grid.toRows)
private def box36653_12_gram534_run0 : Option (Grid 11) := box36653_12_gram534_run0Rows.map Grid.ofRows
private theorem box36653_12_gram534_run0_eq : (box36653_12_gram526_right.bind (run row36653Orientation.signs 8 0x53a8a38443804083438040834380408343803260608340833180)) = box36653_12_gram534_run0 := by decide +kernel

private def box36653_12_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram534_run0.bind (run row36653Orientation.signs 5 0x53a8a384438040834380))).map Grid.toRows)
private def box36653_12_gram534_run8 : Option (Grid 11) := box36653_12_gram534_run8Rows.map Grid.ofRows
private theorem box36653_12_gram534_run8_eq : (box36653_12_gram534_run0.bind (run row36653Orientation.signs 5 0x53a8a384438040834380)) = box36653_12_gram534_run8 := by decide +kernel

private theorem box36653_12_gram534_run : box36653_12_gram526_right.bind (run row36653Orientation.signs 13 0x53a8a38443804083438040834380408343803260608340833180) = box36653_12_gram534_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53a8a38443804083438040834380408343803260608340833180 box36653_12_gram534_run0_eq (box36653_12_gram534_run8_eq)

private def box36653_12_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram534_run8 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram534_left : Option (Grid 11) := box36653_12_gram534_leftRows.map Grid.ofRows
private theorem box36653_12_gram534_left_eq : splitChild? row36653Orientation.signs box36653_12_gram534_run8 0 0 0 5 (125243122861795) false = box36653_12_gram534_left := by decide +kernel

private def box36653_12_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram534_run8 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram534_right : Option (Grid 11) := box36653_12_gram534_rightRows.map Grid.ofRows
private theorem box36653_12_gram534_right_eq : splitChild? row36653Orientation.signs box36653_12_gram534_run8 0 0 0 5 (125243122861795) true = box36653_12_gram534_right := by decide +kernel

private def box36653_12_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram534_left.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a34253604286a285658282104210215054105310))).map Grid.toRows)
private def box36653_12_gram535_run0 : Option (Grid 11) := box36653_12_gram535_run0Rows.map Grid.ofRows
private theorem box36653_12_gram535_run0_eq : (box36653_12_gram534_left.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a34253604286a285658282104210215054105310)) = box36653_12_gram535_run0 := by decide +kernel

private def box36653_12_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram535_run0.bind (run row36653Orientation.signs 7 0x5032325053a832a8a354a3425360))).map Grid.toRows)
private def box36653_12_gram535_run8 : Option (Grid 11) := box36653_12_gram535_run8Rows.map Grid.ofRows
private theorem box36653_12_gram535_run8_eq : (box36653_12_gram535_run0.bind (run row36653Orientation.signs 7 0x5032325053a832a8a354a3425360)) = box36653_12_gram535_run8 := by decide +kernel

private theorem box36653_12_gram535_run : box36653_12_gram534_left.bind (run row36653Orientation.signs 15 0x5032325053a832a8a354a34253604286a285658282104210215054105310) = box36653_12_gram535_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x5032325053a832a8a354a34253604286a285658282104210215054105310 box36653_12_gram535_run0_eq (box36653_12_gram535_run8_eq)

def box36653_12_gram535 : Tree 11 := .close 15 0x5032325053a832a8a354a34253604286a285658282104210215054105310
private theorem box36653_12_gram535_checked : box36653_12_gram535.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram534_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram535_run (by decide +kernel)

private def box36653_12_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram534_right.bind (run row36653Orientation.signs 8 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a86184a35440834380318053608260643081306520605240516580815021505410))).map Grid.toRows)
private def box36653_12_gram536_run0 : Option (Grid 11) := box36653_12_gram536_run0Rows.map Grid.ofRows
private theorem box36653_12_gram536_run0_eq : (box36653_12_gram534_right.bind (run row36653Orientation.signs 8 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a86184a35440834380318053608260643081306520605240516580815021505410)) = box36653_12_gram536_run0 := by decide +kernel

private def box36653_12_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram536_run0.bind (run row36653Orientation.signs 8 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a86184a354408343803180536082606430))).map Grid.toRows)
private def box36653_12_gram536_run8 : Option (Grid 11) := box36653_12_gram536_run8Rows.map Grid.ofRows
private theorem box36653_12_gram536_run8_eq : (box36653_12_gram536_run0.bind (run row36653Orientation.signs 8 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a86184a354408343803180536082606430)) = box36653_12_gram536_run8 := by decide +kernel

private def box36653_12_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram536_run8.bind (run row36653Orientation.signs 8 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a8))).map Grid.toRows)
private def box36653_12_gram536_run16 : Option (Grid 11) := box36653_12_gram536_run16Rows.map Grid.ofRows
private theorem box36653_12_gram536_run16_eq : (box36653_12_gram536_run8.bind (run row36653Orientation.signs 8 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a8)) = box36653_12_gram536_run16 := by decide +kernel

private def box36653_12_gram536_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram536_run16.bind (run row36653Orientation.signs 8 0x31848164645381536153614354318160316065205320612032a84385))).map Grid.toRows)
private def box36653_12_gram536_run24 : Option (Grid 11) := box36653_12_gram536_run24Rows.map Grid.ofRows
private theorem box36653_12_gram536_run24_eq : (box36653_12_gram536_run16.bind (run row36653Orientation.signs 8 0x31848164645381536153614354318160316065205320612032a84385)) = box36653_12_gram536_run24 := by decide +kernel

private def box36653_12_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram536_run24.bind (run row36653Orientation.signs 6 0x318481646453815361536143))).map Grid.toRows)
private def box36653_12_gram536_run32 : Option (Grid 11) := box36653_12_gram536_run32Rows.map Grid.ofRows
private theorem box36653_12_gram536_run32_eq : (box36653_12_gram536_run24.bind (run row36653Orientation.signs 6 0x318481646453815361536143)) = box36653_12_gram536_run32 := by decide +kernel

private theorem box36653_12_gram536_run : box36653_12_gram534_right.bind (run row36653Orientation.signs 38 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a86184a35440834380318053608260643081306520605240516580815021505410) = box36653_12_gram536_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a86184a35440834380318053608260643081306520605240516580815021505410 box36653_12_gram536_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a86184a354408343803180536082606430 box36653_12_gram536_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a8 box36653_12_gram536_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x31848164645381536153614354318160316065205320612032a84385 box36653_12_gram536_run24_eq (box36653_12_gram536_run32_eq))))

def box36653_12_gram536 : Tree 11 := .close 38 0x31848164645381536153614354318160316065205320612032a84385a28561436052543143803150653053a86184a35440834380318053608260643081306520605240516580815021505410
private theorem box36653_12_gram536_checked : box36653_12_gram536.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram534_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram536_run (by decide +kernel)

def box36653_12_gram534 : Tree 11 := .split 13 0x53a8a38443804083438040834380408343803260608340833180 0 5 (125243122861795) box36653_12_gram535 box36653_12_gram536
private theorem box36653_12_gram534_checked : box36653_12_gram534.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram526_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram534_run box36653_12_gram534_left_eq box36653_12_gram534_right_eq box36653_12_gram535_checked box36653_12_gram536_checked

def box36653_12_gram526 : Tree 11 := .split 0 0x0 0 8 (174951694146125) box36653_12_gram527 box36653_12_gram534
private theorem box36653_12_gram526_checked : box36653_12_gram526.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram525_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram526_run box36653_12_gram526_left_eq box36653_12_gram526_right_eq box36653_12_gram527_checked box36653_12_gram534_checked

private def box36653_12_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram525_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram537_run0 : Option (Grid 11) := box36653_12_gram537_run0Rows.map Grid.ofRows
private theorem box36653_12_gram537_run0_eq : (box36653_12_gram525_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram537_run0 := by decide +kernel

private theorem box36653_12_gram537_run : box36653_12_gram525_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram537_run0 :=
  box36653_12_gram537_run0_eq

private def box36653_12_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram537_run0 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram537_left : Option (Grid 11) := box36653_12_gram537_leftRows.map Grid.ofRows
private theorem box36653_12_gram537_left_eq : splitChild? row36653Orientation.signs box36653_12_gram537_run0 0 0 0 8 (174951694146125) false = box36653_12_gram537_left := by decide +kernel

private def box36653_12_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram537_run0 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram537_right : Option (Grid 11) := box36653_12_gram537_rightRows.map Grid.ofRows
private theorem box36653_12_gram537_right_eq : splitChild? row36653Orientation.signs box36653_12_gram537_run0 0 0 0 8 (174951694146125) true = box36653_12_gram537_right := by decide +kernel

private def box36653_12_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram537_left.bind (run row36653Orientation.signs 5 0x40834380531040833180))).map Grid.toRows)
private def box36653_12_gram538_run0 : Option (Grid 11) := box36653_12_gram538_run0Rows.map Grid.ofRows
private theorem box36653_12_gram538_run0_eq : (box36653_12_gram537_left.bind (run row36653Orientation.signs 5 0x40834380531040833180)) = box36653_12_gram538_run0 := by decide +kernel

private theorem box36653_12_gram538_run : box36653_12_gram537_left.bind (run row36653Orientation.signs 5 0x40834380531040833180) = box36653_12_gram538_run0 :=
  box36653_12_gram538_run0_eq

private def box36653_12_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram538_run0 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram538_left : Option (Grid 11) := box36653_12_gram538_leftRows.map Grid.ofRows
private theorem box36653_12_gram538_left_eq : splitChild? row36653Orientation.signs box36653_12_gram538_run0 0 0 5 8 (-25825980293136) false = box36653_12_gram538_left := by decide +kernel

private def box36653_12_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram538_run0 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram538_right : Option (Grid 11) := box36653_12_gram538_rightRows.map Grid.ofRows
private theorem box36653_12_gram538_right_eq : splitChild? row36653Orientation.signs box36653_12_gram538_run0 0 0 5 8 (-25825980293136) true = box36653_12_gram538_right := by decide +kernel

private def box36653_12_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram538_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram539_run0 : Option (Grid 11) := box36653_12_gram539_run0Rows.map Grid.ofRows
private theorem box36653_12_gram539_run0_eq : (box36653_12_gram538_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram539_run0 := by decide +kernel

private theorem box36653_12_gram539_run : box36653_12_gram538_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram539_run0 :=
  box36653_12_gram539_run0_eq

private def box36653_12_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram539_run0 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram539_left : Option (Grid 11) := box36653_12_gram539_leftRows.map Grid.ofRows
private theorem box36653_12_gram539_left_eq : splitChild? row36653Orientation.signs box36653_12_gram539_run0 0 0 0 5 (125243122861795) false = box36653_12_gram539_left := by decide +kernel

private def box36653_12_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram539_run0 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram539_right : Option (Grid 11) := box36653_12_gram539_rightRows.map Grid.ofRows
private theorem box36653_12_gram539_right_eq : splitChild? row36653Orientation.signs box36653_12_gram539_run0 0 0 0 5 (125243122861795) true = box36653_12_gram539_right := by decide +kernel

private def box36653_12_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram539_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_12_gram540_run0 : Option (Grid 11) := box36653_12_gram540_run0Rows.map Grid.ofRows
private theorem box36653_12_gram540_run0_eq : (box36653_12_gram539_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_12_gram540_run0 := by decide +kernel

private theorem box36653_12_gram540_run : box36653_12_gram539_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_12_gram540_run0 :=
  box36653_12_gram540_run0_eq

def box36653_12_gram540 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_12_gram540_checked : box36653_12_gram540.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram539_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram540_run (by decide +kernel)

private def box36653_12_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram539_right.bind (run row36653Orientation.signs 8 0x853053a85083853053a8a354541053a8a385438540515380))).map Grid.toRows)
private def box36653_12_gram541_run0 : Option (Grid 11) := box36653_12_gram541_run0Rows.map Grid.ofRows
private theorem box36653_12_gram541_run0_eq : (box36653_12_gram539_right.bind (run row36653Orientation.signs 8 0x853053a85083853053a8a354541053a8a385438540515380)) = box36653_12_gram541_run0 := by decide +kernel

private def box36653_12_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram541_run0.bind (run row36653Orientation.signs 4 0x853053a850838530))).map Grid.toRows)
private def box36653_12_gram541_run8 : Option (Grid 11) := box36653_12_gram541_run8Rows.map Grid.ofRows
private theorem box36653_12_gram541_run8_eq : (box36653_12_gram541_run0.bind (run row36653Orientation.signs 4 0x853053a850838530)) = box36653_12_gram541_run8 := by decide +kernel

private theorem box36653_12_gram541_run : box36653_12_gram539_right.bind (run row36653Orientation.signs 12 0x853053a85083853053a8a354541053a8a385438540515380) = box36653_12_gram541_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x853053a85083853053a8a354541053a8a385438540515380 box36653_12_gram541_run0_eq (box36653_12_gram541_run8_eq)

def box36653_12_gram541 : Tree 11 := .close 12 0x853053a85083853053a8a354541053a8a385438540515380
private theorem box36653_12_gram541_checked : box36653_12_gram541.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram539_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram541_run (by decide +kernel)

def box36653_12_gram539 : Tree 11 := .split 1 0x53a8 0 5 (125243122861795) box36653_12_gram540 box36653_12_gram541
private theorem box36653_12_gram539_checked : box36653_12_gram539.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram538_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram539_run box36653_12_gram539_left_eq box36653_12_gram539_right_eq box36653_12_gram540_checked box36653_12_gram541_checked

private def box36653_12_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram538_right.bind (run row36653Orientation.signs 8 0x40a5a043504154a043805410a0844083a043a0524051504154a8a3854385a2855380))).map Grid.toRows)
private def box36653_12_gram542_run0 : Option (Grid 11) := box36653_12_gram542_run0Rows.map Grid.ofRows
private theorem box36653_12_gram542_run0_eq : (box36653_12_gram538_right.bind (run row36653Orientation.signs 8 0x40a5a043504154a043805410a0844083a043a0524051504154a8a3854385a2855380)) = box36653_12_gram542_run0 := by decide +kernel

private def box36653_12_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram542_run0.bind (run row36653Orientation.signs 8 0x40a5a043504154a043805410a0844083a043))).map Grid.toRows)
private def box36653_12_gram542_run8 : Option (Grid 11) := box36653_12_gram542_run8Rows.map Grid.ofRows
private theorem box36653_12_gram542_run8_eq : (box36653_12_gram542_run0.bind (run row36653Orientation.signs 8 0x40a5a043504154a043805410a0844083a043)) = box36653_12_gram542_run8 := by decide +kernel

private def box36653_12_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram542_run8.bind (run row36653Orientation.signs 1 0x40a5))).map Grid.toRows)
private def box36653_12_gram542_run16 : Option (Grid 11) := box36653_12_gram542_run16Rows.map Grid.ofRows
private theorem box36653_12_gram542_run16_eq : (box36653_12_gram542_run8.bind (run row36653Orientation.signs 1 0x40a5)) = box36653_12_gram542_run16 := by decide +kernel

private theorem box36653_12_gram542_run : box36653_12_gram538_right.bind (run row36653Orientation.signs 17 0x40a5a043504154a043805410a0844083a043a0524051504154a8a3854385a2855380) = box36653_12_gram542_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x40a5a043504154a043805410a0844083a043a0524051504154a8a3854385a2855380 box36653_12_gram542_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x40a5a043504154a043805410a0844083a043 box36653_12_gram542_run8_eq (box36653_12_gram542_run16_eq))

def box36653_12_gram542 : Tree 11 := .close 17 0x40a5a043504154a043805410a0844083a043a0524051504154a8a3854385a2855380
private theorem box36653_12_gram542_checked : box36653_12_gram542.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram538_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram542_run (by decide +kernel)

def box36653_12_gram538 : Tree 11 := .split 5 0x40834380531040833180 5 8 (-25825980293136) box36653_12_gram539 box36653_12_gram542
private theorem box36653_12_gram538_checked : box36653_12_gram538.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram537_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram538_run box36653_12_gram538_left_eq box36653_12_gram538_right_eq box36653_12_gram539_checked box36653_12_gram542_checked

private def box36653_12_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram537_right.bind (run row36653Orientation.signs 8 0x43805410a38440834380408343806120531060834083318081308210))).map Grid.toRows)
private def box36653_12_gram543_run0 : Option (Grid 11) := box36653_12_gram543_run0Rows.map Grid.ofRows
private theorem box36653_12_gram543_run0_eq : (box36653_12_gram537_right.bind (run row36653Orientation.signs 8 0x43805410a38440834380408343806120531060834083318081308210)) = box36653_12_gram543_run0 := by decide +kernel

private def box36653_12_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram543_run0.bind (run row36653Orientation.signs 6 0x43805410a384408343804083))).map Grid.toRows)
private def box36653_12_gram543_run8 : Option (Grid 11) := box36653_12_gram543_run8Rows.map Grid.ofRows
private theorem box36653_12_gram543_run8_eq : (box36653_12_gram543_run0.bind (run row36653Orientation.signs 6 0x43805410a384408343804083)) = box36653_12_gram543_run8 := by decide +kernel

private theorem box36653_12_gram543_run : box36653_12_gram537_right.bind (run row36653Orientation.signs 14 0x43805410a38440834380408343806120531060834083318081308210) = box36653_12_gram543_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x43805410a38440834380408343806120531060834083318081308210 box36653_12_gram543_run0_eq (box36653_12_gram543_run8_eq)

private def box36653_12_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram543_run8 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram543_left : Option (Grid 11) := box36653_12_gram543_leftRows.map Grid.ofRows
private theorem box36653_12_gram543_left_eq : splitChild? row36653Orientation.signs box36653_12_gram543_run8 0 0 5 8 (-25825980293136) false = box36653_12_gram543_left := by decide +kernel

private def box36653_12_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram543_run8 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram543_right : Option (Grid 11) := box36653_12_gram543_rightRows.map Grid.ofRows
private theorem box36653_12_gram543_right_eq : splitChild? row36653Orientation.signs box36653_12_gram543_run8 0 0 5 8 (-25825980293136) true = box36653_12_gram543_right := by decide +kernel

private def box36653_12_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram543_left.bind (run row36653Orientation.signs 8 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a35450836143543153a843856184a354645365825431823053a843853285a3845431536053a86582))).map Grid.toRows)
private def box36653_12_gram544_run0 : Option (Grid 11) := box36653_12_gram544_run0Rows.map Grid.ofRows
private theorem box36653_12_gram544_run0_eq : (box36653_12_gram543_left.bind (run row36653Orientation.signs 8 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a35450836143543153a843856184a354645365825431823053a843853285a3845431536053a86582)) = box36653_12_gram544_run0 := by decide +kernel

private def box36653_12_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram544_run0.bind (run row36653Orientation.signs 8 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a35450836143543153a843856184a3546453658254318230))).map Grid.toRows)
private def box36653_12_gram544_run8 : Option (Grid 11) := box36653_12_gram544_run8Rows.map Grid.ofRows
private theorem box36653_12_gram544_run8_eq : (box36653_12_gram544_run0.bind (run row36653Orientation.signs 8 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a35450836143543153a843856184a3546453658254318230)) = box36653_12_gram544_run8 := by decide +kernel

private def box36653_12_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram544_run8.bind (run row36653Orientation.signs 8 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a354508361435431))).map Grid.toRows)
private def box36653_12_gram544_run16 : Option (Grid 11) := box36653_12_gram544_run16Rows.map Grid.ofRows
private theorem box36653_12_gram544_run16_eq : (box36653_12_gram544_run8.bind (run row36653Orientation.signs 8 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a354508361435431)) = box36653_12_gram544_run16 := by decide +kernel

private def box36653_12_gram544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram544_run16.bind (run row36653Orientation.signs 8 0x20535062605265313260316032506150532032855083614360523160653082305320))).map Grid.toRows)
private def box36653_12_gram544_run24 : Option (Grid 11) := box36653_12_gram544_run24Rows.map Grid.ofRows
private theorem box36653_12_gram544_run24_eq : (box36653_12_gram544_run16.bind (run row36653Orientation.signs 8 0x20535062605265313260316032506150532032855083614360523160653082305320)) = box36653_12_gram544_run24 := by decide +kernel

private def box36653_12_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram544_run24.bind (run row36653Orientation.signs 8 0x205350626052653132603160325061505320))).map Grid.toRows)
private def box36653_12_gram544_run32 : Option (Grid 11) := box36653_12_gram544_run32Rows.map Grid.ofRows
private theorem box36653_12_gram544_run32_eq : (box36653_12_gram544_run24.bind (run row36653Orientation.signs 8 0x205350626052653132603160325061505320)) = box36653_12_gram544_run32 := by decide +kernel

private def box36653_12_gram544_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram544_run32.bind (run row36653Orientation.signs 1 0x2053))).map Grid.toRows)
private def box36653_12_gram544_run40 : Option (Grid 11) := box36653_12_gram544_run40Rows.map Grid.ofRows
private theorem box36653_12_gram544_run40_eq : (box36653_12_gram544_run32.bind (run row36653Orientation.signs 1 0x2053)) = box36653_12_gram544_run40 := by decide +kernel

private theorem box36653_12_gram544_run : box36653_12_gram543_left.bind (run row36653Orientation.signs 41 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a35450836143543153a843856184a354645365825431823053a843853285a3845431536053a86582) = box36653_12_gram544_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a35450836143543153a843856184a354645365825431823053a843853285a3845431536053a86582 box36653_12_gram544_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a35450836143543153a843856184a3546453658254318230 box36653_12_gram544_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a354508361435431 box36653_12_gram544_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x20535062605265313260316032506150532032855083614360523160653082305320 box36653_12_gram544_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x205350626052653132603160325061505320 box36653_12_gram544_run32_eq (box36653_12_gram544_run40_eq)))))

def box36653_12_gram544 : Tree 11 := .close 41 0x2053506260526531326031603250615053203285508361436052316065308230532053a8438532856584a35450836143543153a843856184a354645365825431823053a843853285a3845431536053a86582
private theorem box36653_12_gram544_checked : box36653_12_gram544.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram543_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram544_run (by decide +kernel)

private def box36653_12_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram543_right.bind (run row36653Orientation.signs 8 0x604360524380654065205410408360434051504154a843855380))).map Grid.toRows)
private def box36653_12_gram545_run0 : Option (Grid 11) := box36653_12_gram545_run0Rows.map Grid.ofRows
private theorem box36653_12_gram545_run0_eq : (box36653_12_gram543_right.bind (run row36653Orientation.signs 8 0x604360524380654065205410408360434051504154a843855380)) = box36653_12_gram545_run0 := by decide +kernel

private def box36653_12_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram545_run0.bind (run row36653Orientation.signs 5 0x60436052438065406520))).map Grid.toRows)
private def box36653_12_gram545_run8 : Option (Grid 11) := box36653_12_gram545_run8Rows.map Grid.ofRows
private theorem box36653_12_gram545_run8_eq : (box36653_12_gram545_run0.bind (run row36653Orientation.signs 5 0x60436052438065406520)) = box36653_12_gram545_run8 := by decide +kernel

private theorem box36653_12_gram545_run : box36653_12_gram543_right.bind (run row36653Orientation.signs 13 0x604360524380654065205410408360434051504154a843855380) = box36653_12_gram545_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x604360524380654065205410408360434051504154a843855380 box36653_12_gram545_run0_eq (box36653_12_gram545_run8_eq)

def box36653_12_gram545 : Tree 11 := .close 13 0x604360524380654065205410408360434051504154a843855380
private theorem box36653_12_gram545_checked : box36653_12_gram545.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram543_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram545_run (by decide +kernel)

def box36653_12_gram543 : Tree 11 := .split 14 0x43805410a38440834380408343806120531060834083318081308210 5 8 (-25825980293136) box36653_12_gram544 box36653_12_gram545
private theorem box36653_12_gram543_checked : box36653_12_gram543.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram537_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram543_run box36653_12_gram543_left_eq box36653_12_gram543_right_eq box36653_12_gram544_checked box36653_12_gram545_checked

def box36653_12_gram537 : Tree 11 := .split 1 0x53a8 0 8 (174951694146125) box36653_12_gram538 box36653_12_gram543
private theorem box36653_12_gram537_checked : box36653_12_gram537.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram525_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram537_run box36653_12_gram537_left_eq box36653_12_gram537_right_eq box36653_12_gram538_checked box36653_12_gram543_checked

def box36653_12_gram525 : Tree 11 := .split 1 0x8130 5 8 (-50680265935301) box36653_12_gram526 box36653_12_gram537
private theorem box36653_12_gram525_checked : box36653_12_gram525.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram487_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram525_run box36653_12_gram525_left_eq box36653_12_gram525_right_eq box36653_12_gram526_checked box36653_12_gram537_checked

def box36653_12_gram487 : Tree 11 := .split 2 0x21505320 0 8 (150097408503960) box36653_12_gram488 box36653_12_gram525
theorem box36653_12_gram487_checked : box36653_12_gram487.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram486_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram487_run box36653_12_gram487_left_eq box36653_12_gram487_right_eq box36653_12_gram488_checked box36653_12_gram525_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
