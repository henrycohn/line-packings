module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_11_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram486_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
private def box36653_11_gram487_run0 : Option (Grid 11) := box36653_11_gram487_run0Rows.map Grid.ofRows
private theorem box36653_11_gram487_run0_eq : (box36653_11_gram486_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_11_gram487_run0 := by decide +kernel

private theorem box36653_11_gram487_run : box36653_11_gram486_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_11_gram487_run0 :=
  box36653_11_gram487_run0_eq

private def box36653_11_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram487_run0 0 0 0 8 (149470853236539) false).map Grid.toRows)
private def box36653_11_gram487_left : Option (Grid 11) := box36653_11_gram487_leftRows.map Grid.ofRows
private theorem box36653_11_gram487_left_eq : splitChild? row36653Orientation.signs box36653_11_gram487_run0 0 0 0 8 (149470853236539) false = box36653_11_gram487_left := by decide +kernel

private def box36653_11_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram487_run0 0 0 0 8 (149470853236539) true).map Grid.toRows)
private def box36653_11_gram487_right : Option (Grid 11) := box36653_11_gram487_rightRows.map Grid.ofRows
private theorem box36653_11_gram487_right_eq : splitChild? row36653Orientation.signs box36653_11_gram487_run0 0 0 0 8 (149470853236539) true = box36653_11_gram487_right := by decide +kernel

private theorem box36653_11_gram488_run : box36653_11_gram487_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram487_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram487_left

private def box36653_11_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram487_left 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram488_left : Option (Grid 11) := box36653_11_gram488_leftRows.map Grid.ofRows
private theorem box36653_11_gram488_left_eq : splitChild? row36653Orientation.signs box36653_11_gram487_left 0 0 5 8 (-49660330265027) false = box36653_11_gram488_left := by decide +kernel

private def box36653_11_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram487_left 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram488_right : Option (Grid 11) := box36653_11_gram488_rightRows.map Grid.ofRows
private theorem box36653_11_gram488_right_eq : splitChild? row36653Orientation.signs box36653_11_gram487_left 0 0 5 8 (-49660330265027) true = box36653_11_gram488_right := by decide +kernel

private theorem box36653_11_gram489_run : box36653_11_gram488_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram488_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram488_left

private def box36653_11_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram488_left 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram489_left : Option (Grid 11) := box36653_11_gram489_leftRows.map Grid.ofRows
private theorem box36653_11_gram489_left_eq : splitChild? row36653Orientation.signs box36653_11_gram488_left 0 0 0 5 (124518222493661) false = box36653_11_gram489_left := by decide +kernel

private def box36653_11_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram488_left 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram489_right : Option (Grid 11) := box36653_11_gram489_rightRows.map Grid.ofRows
private theorem box36653_11_gram489_right_eq : splitChild? row36653Orientation.signs box36653_11_gram488_left 0 0 0 5 (124518222493661) true = box36653_11_gram489_right := by decide +kernel

private def box36653_11_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram489_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram490_run0 : Option (Grid 11) := box36653_11_gram490_run0Rows.map Grid.ofRows
private theorem box36653_11_gram490_run0_eq : (box36653_11_gram489_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram490_run0 := by decide +kernel

private theorem box36653_11_gram490_run : box36653_11_gram489_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram490_run0 :=
  box36653_11_gram490_run0_eq

private def box36653_11_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram490_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram490_left : Option (Grid 11) := box36653_11_gram490_leftRows.map Grid.ofRows
private theorem box36653_11_gram490_left_eq : splitChild? row36653Orientation.signs box36653_11_gram490_run0 0 0 0 8 (124518222493661) false = box36653_11_gram490_left := by decide +kernel

private def box36653_11_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram490_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram490_right : Option (Grid 11) := box36653_11_gram490_rightRows.map Grid.ofRows
private theorem box36653_11_gram490_right_eq : splitChild? row36653Orientation.signs box36653_11_gram490_run0 0 0 0 8 (124518222493661) true = box36653_11_gram490_right := by decide +kernel

private def box36653_11_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram490_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_11_gram491_run0 : Option (Grid 11) := box36653_11_gram491_run0Rows.map Grid.ofRows
private theorem box36653_11_gram491_run0_eq : (box36653_11_gram490_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_11_gram491_run0 := by decide +kernel

private theorem box36653_11_gram491_run : box36653_11_gram490_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_11_gram491_run0 :=
  box36653_11_gram491_run0_eq

private def box36653_11_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram491_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram491_left : Option (Grid 11) := box36653_11_gram491_leftRows.map Grid.ofRows
private theorem box36653_11_gram491_left_eq : splitChild? row36653Orientation.signs box36653_11_gram491_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram491_left := by decide +kernel

private def box36653_11_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram491_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram491_right : Option (Grid 11) := box36653_11_gram491_rightRows.map Grid.ofRows
private theorem box36653_11_gram491_right_eq : splitChild? row36653Orientation.signs box36653_11_gram491_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram491_right := by decide +kernel

private def box36653_11_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram491_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_11_gram492_run0 : Option (Grid 11) := box36653_11_gram492_run0Rows.map Grid.ofRows
private theorem box36653_11_gram492_run0_eq : (box36653_11_gram491_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250)) = box36653_11_gram492_run0 := by decide +kernel

private theorem box36653_11_gram492_run : box36653_11_gram491_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250) = box36653_11_gram492_run0 :=
  box36653_11_gram492_run0_eq

def box36653_11_gram492 : Tree 11 := .close 7 0xa083a350a085a052a28553808250
private theorem box36653_11_gram492_checked : box36653_11_gram492.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram491_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram492_run (by decide +kernel)

private def box36653_11_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram491_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_11_gram493_run0 : Option (Grid 11) := box36653_11_gram493_run0Rows.map Grid.ofRows
private theorem box36653_11_gram493_run0_eq : (box36653_11_gram491_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_11_gram493_run0 := by decide +kernel

private theorem box36653_11_gram493_run : box36653_11_gram491_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_11_gram493_run0 :=
  box36653_11_gram493_run0_eq

def box36653_11_gram493 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_11_gram493_checked : box36653_11_gram493.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram491_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram493_run (by decide +kernel)

def box36653_11_gram491 : Tree 11 := .split 3 0x531031808150 5 8 (-74612961007905) box36653_11_gram492 box36653_11_gram493
private theorem box36653_11_gram491_checked : box36653_11_gram491.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram490_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram491_run box36653_11_gram491_left_eq box36653_11_gram491_right_eq box36653_11_gram492_checked box36653_11_gram493_checked

private def box36653_11_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram490_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_11_gram494_run0 : Option (Grid 11) := box36653_11_gram494_run0Rows.map Grid.ofRows
private theorem box36653_11_gram494_run0_eq : (box36653_11_gram490_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_11_gram494_run0 := by decide +kernel

private theorem box36653_11_gram494_run : box36653_11_gram490_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_11_gram494_run0 :=
  box36653_11_gram494_run0_eq

private def box36653_11_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram494_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram494_left : Option (Grid 11) := box36653_11_gram494_leftRows.map Grid.ofRows
private theorem box36653_11_gram494_left_eq : splitChild? row36653Orientation.signs box36653_11_gram494_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram494_left := by decide +kernel

private def box36653_11_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram494_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram494_right : Option (Grid 11) := box36653_11_gram494_rightRows.map Grid.ofRows
private theorem box36653_11_gram494_right_eq : splitChild? row36653Orientation.signs box36653_11_gram494_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram494_right := by decide +kernel

private def box36653_11_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram494_left.bind (run row36653Orientation.signs 7 0xa2855310821053a8a18531808150))).map Grid.toRows)
private def box36653_11_gram495_run0 : Option (Grid 11) := box36653_11_gram495_run0Rows.map Grid.ofRows
private theorem box36653_11_gram495_run0_eq : (box36653_11_gram494_left.bind (run row36653Orientation.signs 7 0xa2855310821053a8a18531808150)) = box36653_11_gram495_run0 := by decide +kernel

private theorem box36653_11_gram495_run : box36653_11_gram494_left.bind (run row36653Orientation.signs 7 0xa2855310821053a8a18531808150) = box36653_11_gram495_run0 :=
  box36653_11_gram495_run0_eq

private def box36653_11_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram495_run0 0 0 0 5 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram495_left : Option (Grid 11) := box36653_11_gram495_leftRows.map Grid.ofRows
private theorem box36653_11_gram495_left_eq : splitChild? row36653Orientation.signs box36653_11_gram495_run0 0 0 0 5 (112041907122222) false = box36653_11_gram495_left := by decide +kernel

private def box36653_11_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram495_run0 0 0 0 5 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram495_right : Option (Grid 11) := box36653_11_gram495_rightRows.map Grid.ofRows
private theorem box36653_11_gram495_right_eq : splitChild? row36653Orientation.signs box36653_11_gram495_run0 0 0 0 5 (112041907122222) true = box36653_11_gram495_right := by decide +kernel

private def box36653_11_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram495_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_11_gram496_run0 : Option (Grid 11) := box36653_11_gram496_run0Rows.map Grid.ofRows
private theorem box36653_11_gram496_run0_eq : (box36653_11_gram495_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_11_gram496_run0 := by decide +kernel

private theorem box36653_11_gram496_run : box36653_11_gram495_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_11_gram496_run0 :=
  box36653_11_gram496_run0_eq

def box36653_11_gram496 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_11_gram496_checked : box36653_11_gram496.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram495_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram496_run (by decide +kernel)

private def box36653_11_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram495_right.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a052a32153a8a285a185a32153803180825081502150))).map Grid.toRows)
private def box36653_11_gram497_run0 : Option (Grid 11) := box36653_11_gram497_run0Rows.map Grid.ofRows
private theorem box36653_11_gram497_run0_eq : (box36653_11_gram495_right.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a052a32153a8a285a185a32153803180825081502150)) = box36653_11_gram497_run0 := by decide +kernel

private def box36653_11_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram497_run0.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a052a32153a8))).map Grid.toRows)
private def box36653_11_gram497_run8 : Option (Grid 11) := box36653_11_gram497_run8Rows.map Grid.ofRows
private theorem box36653_11_gram497_run8_eq : (box36653_11_gram497_run0.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a052a32153a8)) = box36653_11_gram497_run8 := by decide +kernel

private theorem box36653_11_gram497_run : box36653_11_gram495_right.bind (run row36653Orientation.signs 16 0x80a5a085a08350838053a052a32153a8a285a185a32153803180825081502150) = box36653_11_gram497_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x80a5a085a08350838053a052a32153a8a285a185a32153803180825081502150 box36653_11_gram497_run0_eq (box36653_11_gram497_run8_eq)

def box36653_11_gram497 : Tree 11 := .close 16 0x80a5a085a08350838053a052a32153a8a285a185a32153803180825081502150
private theorem box36653_11_gram497_checked : box36653_11_gram497.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram495_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram497_run (by decide +kernel)

def box36653_11_gram495 : Tree 11 := .split 7 0xa2855310821053a8a18531808150 0 5 (112041907122222) box36653_11_gram496 box36653_11_gram497
private theorem box36653_11_gram495_checked : box36653_11_gram495.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram494_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram495_run box36653_11_gram495_left_eq box36653_11_gram495_right_eq box36653_11_gram496_checked box36653_11_gram497_checked

private def box36653_11_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram494_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_11_gram498_run0 : Option (Grid 11) := box36653_11_gram498_run0Rows.map Grid.ofRows
private theorem box36653_11_gram498_run0_eq : (box36653_11_gram494_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_11_gram498_run0 := by decide +kernel

private theorem box36653_11_gram498_run : box36653_11_gram494_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_11_gram498_run0 :=
  box36653_11_gram498_run0_eq

def box36653_11_gram498 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_11_gram498_checked : box36653_11_gram498.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram494_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram498_run (by decide +kernel)

def box36653_11_gram494 : Tree 11 := .split 2 0x53103180 5 8 (-74612961007905) box36653_11_gram495 box36653_11_gram498
private theorem box36653_11_gram494_checked : box36653_11_gram494.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram490_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram494_run box36653_11_gram494_left_eq box36653_11_gram494_right_eq box36653_11_gram495_checked box36653_11_gram498_checked

def box36653_11_gram490 : Tree 11 := .split 1 0x2150 0 8 (124518222493661) box36653_11_gram491 box36653_11_gram494
private theorem box36653_11_gram490_checked : box36653_11_gram490.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram489_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram490_run box36653_11_gram490_left_eq box36653_11_gram490_right_eq box36653_11_gram491_checked box36653_11_gram494_checked

private def box36653_11_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram489_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_11_gram499_run0 : Option (Grid 11) := box36653_11_gram499_run0Rows.map Grid.ofRows
private theorem box36653_11_gram499_run0_eq : (box36653_11_gram489_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_11_gram499_run0 := by decide +kernel

private theorem box36653_11_gram499_run : box36653_11_gram489_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_11_gram499_run0 :=
  box36653_11_gram499_run0_eq

private def box36653_11_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram499_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram499_left : Option (Grid 11) := box36653_11_gram499_leftRows.map Grid.ofRows
private theorem box36653_11_gram499_left_eq : splitChild? row36653Orientation.signs box36653_11_gram499_run0 0 0 0 8 (124518222493661) false = box36653_11_gram499_left := by decide +kernel

private def box36653_11_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram499_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram499_right : Option (Grid 11) := box36653_11_gram499_rightRows.map Grid.ofRows
private theorem box36653_11_gram499_right_eq : splitChild? row36653Orientation.signs box36653_11_gram499_run0 0 0 0 8 (124518222493661) true = box36653_11_gram499_right := by decide +kernel

private def box36653_11_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram499_left.bind (run row36653Orientation.signs 5 0xa0835310438031808150))).map Grid.toRows)
private def box36653_11_gram500_run0 : Option (Grid 11) := box36653_11_gram500_run0Rows.map Grid.ofRows
private theorem box36653_11_gram500_run0_eq : (box36653_11_gram499_left.bind (run row36653Orientation.signs 5 0xa0835310438031808150)) = box36653_11_gram500_run0 := by decide +kernel

private theorem box36653_11_gram500_run : box36653_11_gram499_left.bind (run row36653Orientation.signs 5 0xa0835310438031808150) = box36653_11_gram500_run0 :=
  box36653_11_gram500_run0_eq

private def box36653_11_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram500_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram500_left : Option (Grid 11) := box36653_11_gram500_leftRows.map Grid.ofRows
private theorem box36653_11_gram500_left_eq : splitChild? row36653Orientation.signs box36653_11_gram500_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram500_left := by decide +kernel

private def box36653_11_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram500_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram500_right : Option (Grid 11) := box36653_11_gram500_rightRows.map Grid.ofRows
private theorem box36653_11_gram500_right_eq : splitChild? row36653Orientation.signs box36653_11_gram500_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram500_right := by decide +kernel

private theorem box36653_11_gram501_run : box36653_11_gram500_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram500_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram500_left

private def box36653_11_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram500_left 0 0 0 5 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram501_left : Option (Grid 11) := box36653_11_gram501_leftRows.map Grid.ofRows
private theorem box36653_11_gram501_left_eq : splitChild? row36653Orientation.signs box36653_11_gram500_left 0 0 0 5 (136994537865100) false = box36653_11_gram501_left := by decide +kernel

private def box36653_11_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram500_left 0 0 0 5 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram501_right : Option (Grid 11) := box36653_11_gram501_rightRows.map Grid.ofRows
private theorem box36653_11_gram501_right_eq : splitChild? row36653Orientation.signs box36653_11_gram500_left 0 0 0 5 (136994537865100) true = box36653_11_gram501_right := by decide +kernel

private def box36653_11_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram501_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a285408182508150))).map Grid.toRows)
private def box36653_11_gram502_run0 : Option (Grid 11) := box36653_11_gram502_run0Rows.map Grid.ofRows
private theorem box36653_11_gram502_run0_eq : (box36653_11_gram501_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a285408182508150)) = box36653_11_gram502_run0 := by decide +kernel

private def box36653_11_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram502_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram502_run8 : Option (Grid 11) := box36653_11_gram502_run8Rows.map Grid.ofRows
private theorem box36653_11_gram502_run8_eq : (box36653_11_gram502_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram502_run8 := by decide +kernel

private theorem box36653_11_gram502_run : box36653_11_gram501_left.bind (run row36653Orientation.signs 9 0xa083a340a085a0524380a285408182508150) = box36653_11_gram502_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a085a0524380a285408182508150 box36653_11_gram502_run0_eq (box36653_11_gram502_run8_eq)

def box36653_11_gram502 : Tree 11 := .close 9 0xa083a340a085a0524380a285408182508150
private theorem box36653_11_gram502_checked : box36653_11_gram502.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram501_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram502_run (by decide +kernel)

private def box36653_11_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram501_right.bind (run row36653Orientation.signs 8 0xa083a340a085a384a0524380a28540518250))).map Grid.toRows)
private def box36653_11_gram503_run0 : Option (Grid 11) := box36653_11_gram503_run0Rows.map Grid.ofRows
private theorem box36653_11_gram503_run0_eq : (box36653_11_gram501_right.bind (run row36653Orientation.signs 8 0xa083a340a085a384a0524380a28540518250)) = box36653_11_gram503_run0 := by decide +kernel

private def box36653_11_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram503_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram503_run8 : Option (Grid 11) := box36653_11_gram503_run8Rows.map Grid.ofRows
private theorem box36653_11_gram503_run8_eq : (box36653_11_gram503_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram503_run8 := by decide +kernel

private theorem box36653_11_gram503_run : box36653_11_gram501_right.bind (run row36653Orientation.signs 9 0xa083a340a085a384a0524380a28540518250) = box36653_11_gram503_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a085a384a0524380a28540518250 box36653_11_gram503_run0_eq (box36653_11_gram503_run8_eq)

def box36653_11_gram503 : Tree 11 := .close 9 0xa083a340a085a384a0524380a28540518250
private theorem box36653_11_gram503_checked : box36653_11_gram503.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram501_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram503_run (by decide +kernel)

def box36653_11_gram501 : Tree 11 := .split 0 0x0 0 5 (136994537865100) box36653_11_gram502 box36653_11_gram503
private theorem box36653_11_gram501_checked : box36653_11_gram501.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram500_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram501_run box36653_11_gram501_left_eq box36653_11_gram501_right_eq box36653_11_gram502_checked box36653_11_gram503_checked

private def box36653_11_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram500_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_11_gram504_run0 : Option (Grid 11) := box36653_11_gram504_run0Rows.map Grid.ofRows
private theorem box36653_11_gram504_run0_eq : (box36653_11_gram500_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a083a350a085a052a28553808250)) = box36653_11_gram504_run0 := by decide +kernel

private def box36653_11_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram504_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_11_gram504_run8 : Option (Grid 11) := box36653_11_gram504_run8Rows.map Grid.ofRows
private theorem box36653_11_gram504_run8_eq : (box36653_11_gram504_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_11_gram504_run8 := by decide +kernel

private theorem box36653_11_gram504_run : box36653_11_gram500_right.bind (run row36653Orientation.signs 10 0x80a5a083a340a083a350a085a052a28553808250) = box36653_11_gram504_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a083a350a085a052a28553808250 box36653_11_gram504_run0_eq (box36653_11_gram504_run8_eq)

def box36653_11_gram504 : Tree 11 := .close 10 0x80a5a083a340a083a350a085a052a28553808250
private theorem box36653_11_gram504_checked : box36653_11_gram504.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram500_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram504_run (by decide +kernel)

def box36653_11_gram500 : Tree 11 := .split 5 0xa0835310438031808150 5 8 (-74612961007905) box36653_11_gram501 box36653_11_gram504
private theorem box36653_11_gram500_checked : box36653_11_gram500.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram499_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram500_run box36653_11_gram500_left_eq box36653_11_gram500_right_eq box36653_11_gram501_checked box36653_11_gram504_checked

private def box36653_11_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram499_right.bind (run row36653Orientation.signs 6 0xa38464834380321040833180))).map Grid.toRows)
private def box36653_11_gram505_run0 : Option (Grid 11) := box36653_11_gram505_run0Rows.map Grid.ofRows
private theorem box36653_11_gram505_run0_eq : (box36653_11_gram499_right.bind (run row36653Orientation.signs 6 0xa38464834380321040833180)) = box36653_11_gram505_run0 := by decide +kernel

private theorem box36653_11_gram505_run : box36653_11_gram499_right.bind (run row36653Orientation.signs 6 0xa38464834380321040833180) = box36653_11_gram505_run0 :=
  box36653_11_gram505_run0_eq

private def box36653_11_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram505_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram505_left : Option (Grid 11) := box36653_11_gram505_leftRows.map Grid.ofRows
private theorem box36653_11_gram505_left_eq : splitChild? row36653Orientation.signs box36653_11_gram505_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram505_left := by decide +kernel

private def box36653_11_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram505_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram505_right : Option (Grid 11) := box36653_11_gram505_rightRows.map Grid.ofRows
private theorem box36653_11_gram505_right_eq : splitChild? row36653Orientation.signs box36653_11_gram505_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram505_right := by decide +kernel

private theorem box36653_11_gram506_run : box36653_11_gram505_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram505_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram505_left

private def box36653_11_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram505_left 0 0 0 5 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram506_left : Option (Grid 11) := box36653_11_gram506_leftRows.map Grid.ofRows
private theorem box36653_11_gram506_left_eq : splitChild? row36653Orientation.signs box36653_11_gram505_left 0 0 0 5 (136994537865100) false = box36653_11_gram506_left := by decide +kernel

private def box36653_11_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram505_left 0 0 0 5 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram506_right : Option (Grid 11) := box36653_11_gram506_rightRows.map Grid.ofRows
private theorem box36653_11_gram506_right_eq : splitChild? row36653Orientation.signs box36653_11_gram505_left 0 0 0 5 (136994537865100) true = box36653_11_gram506_right := by decide +kernel

private def box36653_11_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram506_left.bind (run row36653Orientation.signs 8 0x8350853053a8a34253805320421032104286a285318082508150))).map Grid.toRows)
private def box36653_11_gram507_run0 : Option (Grid 11) := box36653_11_gram507_run0Rows.map Grid.ofRows
private theorem box36653_11_gram507_run0_eq : (box36653_11_gram506_left.bind (run row36653Orientation.signs 8 0x8350853053a8a34253805320421032104286a285318082508150)) = box36653_11_gram507_run0 := by decide +kernel

private def box36653_11_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram507_run0.bind (run row36653Orientation.signs 5 0x8350853053a8a3425380))).map Grid.toRows)
private def box36653_11_gram507_run8 : Option (Grid 11) := box36653_11_gram507_run8Rows.map Grid.ofRows
private theorem box36653_11_gram507_run8_eq : (box36653_11_gram507_run0.bind (run row36653Orientation.signs 5 0x8350853053a8a3425380)) = box36653_11_gram507_run8 := by decide +kernel

private theorem box36653_11_gram507_run : box36653_11_gram506_left.bind (run row36653Orientation.signs 13 0x8350853053a8a34253805320421032104286a285318082508150) = box36653_11_gram507_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x8350853053a8a34253805320421032104286a285318082508150 box36653_11_gram507_run0_eq (box36653_11_gram507_run8_eq)

def box36653_11_gram507 : Tree 11 := .close 13 0x8350853053a8a34253805320421032104286a285318082508150
private theorem box36653_11_gram507_checked : box36653_11_gram507.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram506_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram507_run (by decide +kernel)

private def box36653_11_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram506_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a342538043805320421032104286a2854051318082508150))).map Grid.toRows)
private def box36653_11_gram508_run0 : Option (Grid 11) := box36653_11_gram508_run0Rows.map Grid.ofRows
private theorem box36653_11_gram508_run0_eq : (box36653_11_gram506_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a342538043805320421032104286a2854051318082508150)) = box36653_11_gram508_run0 := by decide +kernel

private def box36653_11_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram508_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a342538043805320))).map Grid.toRows)
private def box36653_11_gram508_run8 : Option (Grid 11) := box36653_11_gram508_run8Rows.map Grid.ofRows
private theorem box36653_11_gram508_run8_eq : (box36653_11_gram508_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a354543153a8a342538043805320)) = box36653_11_gram508_run8 := by decide +kernel

private def box36653_11_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram508_run8.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_11_gram508_run16 : Option (Grid 11) := box36653_11_gram508_run16Rows.map Grid.ofRows
private theorem box36653_11_gram508_run16_eq : (box36653_11_gram508_run8.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_11_gram508_run16 := by decide +kernel

private theorem box36653_11_gram508_run : box36653_11_gram506_right.bind (run row36653Orientation.signs 18 0x8350853053a8a354543153a8a342538043805320421032104286a2854051318082508150) = box36653_11_gram508_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x8350853053a8a354543153a8a342538043805320421032104286a2854051318082508150 box36653_11_gram508_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a354543153a8a342538043805320 box36653_11_gram508_run8_eq (box36653_11_gram508_run16_eq))

def box36653_11_gram508 : Tree 11 := .close 18 0x8350853053a8a354543153a8a342538043805320421032104286a2854051318082508150
private theorem box36653_11_gram508_checked : box36653_11_gram508.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram506_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram508_run (by decide +kernel)

def box36653_11_gram506 : Tree 11 := .split 0 0x0 0 5 (136994537865100) box36653_11_gram507 box36653_11_gram508
private theorem box36653_11_gram506_checked : box36653_11_gram506.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram505_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram506_run box36653_11_gram506_left_eq box36653_11_gram506_right_eq box36653_11_gram507_checked box36653_11_gram508_checked

private def box36653_11_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram505_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram509_run0 : Option (Grid 11) := box36653_11_gram509_run0Rows.map Grid.ofRows
private theorem box36653_11_gram509_run0_eq : (box36653_11_gram505_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram509_run0 := by decide +kernel

private theorem box36653_11_gram509_run : box36653_11_gram505_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram509_run0 :=
  box36653_11_gram509_run0_eq

private def box36653_11_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram509_run0 0 0 0 5 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram509_left : Option (Grid 11) := box36653_11_gram509_leftRows.map Grid.ofRows
private theorem box36653_11_gram509_left_eq : splitChild? row36653Orientation.signs box36653_11_gram509_run0 0 0 0 5 (136994537865100) false = box36653_11_gram509_left := by decide +kernel

private def box36653_11_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram509_run0 0 0 0 5 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram509_right : Option (Grid 11) := box36653_11_gram509_rightRows.map Grid.ofRows
private theorem box36653_11_gram509_right_eq : splitChild? row36653Orientation.signs box36653_11_gram509_run0 0 0 0 5 (136994537865100) true = box36653_11_gram509_right := by decide +kernel

private def box36653_11_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram509_left.bind (run row36653Orientation.signs 7 0x8350853053a8a385508353805320))).map Grid.toRows)
private def box36653_11_gram510_run0 : Option (Grid 11) := box36653_11_gram510_run0Rows.map Grid.ofRows
private theorem box36653_11_gram510_run0_eq : (box36653_11_gram509_left.bind (run row36653Orientation.signs 7 0x8350853053a8a385508353805320)) = box36653_11_gram510_run0 := by decide +kernel

private theorem box36653_11_gram510_run : box36653_11_gram509_left.bind (run row36653Orientation.signs 7 0x8350853053a8a385508353805320) = box36653_11_gram510_run0 :=
  box36653_11_gram510_run0_eq

def box36653_11_gram510 : Tree 11 := .close 7 0x8350853053a8a385508353805320
private theorem box36653_11_gram510_checked : box36653_11_gram510.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram509_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram510_run (by decide +kernel)

private def box36653_11_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram509_right.bind (run row36653Orientation.signs 8 0x853053a8a340a083a052a2854051538082505320))).map Grid.toRows)
private def box36653_11_gram511_run0 : Option (Grid 11) := box36653_11_gram511_run0Rows.map Grid.ofRows
private theorem box36653_11_gram511_run0_eq : (box36653_11_gram509_right.bind (run row36653Orientation.signs 8 0x853053a8a340a083a052a2854051538082505320)) = box36653_11_gram511_run0 := by decide +kernel

private def box36653_11_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram511_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_11_gram511_run8 : Option (Grid 11) := box36653_11_gram511_run8Rows.map Grid.ofRows
private theorem box36653_11_gram511_run8_eq : (box36653_11_gram511_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_11_gram511_run8 := by decide +kernel

private theorem box36653_11_gram511_run : box36653_11_gram509_right.bind (run row36653Orientation.signs 10 0x853053a8a340a083a052a2854051538082505320) = box36653_11_gram511_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a340a083a052a2854051538082505320 box36653_11_gram511_run0_eq (box36653_11_gram511_run8_eq)

def box36653_11_gram511 : Tree 11 := .close 10 0x853053a8a340a083a052a2854051538082505320
private theorem box36653_11_gram511_checked : box36653_11_gram511.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram509_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram511_run (by decide +kernel)

def box36653_11_gram509 : Tree 11 := .split 1 0x53a8 0 5 (136994537865100) box36653_11_gram510 box36653_11_gram511
private theorem box36653_11_gram509_checked : box36653_11_gram509.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram505_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram509_run box36653_11_gram509_left_eq box36653_11_gram509_right_eq box36653_11_gram510_checked box36653_11_gram511_checked

def box36653_11_gram505 : Tree 11 := .split 6 0xa38464834380321040833180 5 8 (-74612961007905) box36653_11_gram506 box36653_11_gram509
private theorem box36653_11_gram505_checked : box36653_11_gram505.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram499_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram505_run box36653_11_gram505_left_eq box36653_11_gram505_right_eq box36653_11_gram506_checked box36653_11_gram509_checked

def box36653_11_gram499 : Tree 11 := .split 2 0x40512150 0 8 (124518222493661) box36653_11_gram500 box36653_11_gram505
private theorem box36653_11_gram499_checked : box36653_11_gram499.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram489_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram499_run box36653_11_gram499_left_eq box36653_11_gram499_right_eq box36653_11_gram500_checked box36653_11_gram505_checked

def box36653_11_gram489 : Tree 11 := .split 0 0x0 0 5 (124518222493661) box36653_11_gram490 box36653_11_gram499
private theorem box36653_11_gram489_checked : box36653_11_gram489.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram488_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram489_run box36653_11_gram489_left_eq box36653_11_gram489_right_eq box36653_11_gram490_checked box36653_11_gram499_checked

private theorem box36653_11_gram512_run : box36653_11_gram488_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram488_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram488_right

private def box36653_11_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram488_right 0 0 5 8 (-24707699522149) false).map Grid.toRows)
private def box36653_11_gram512_left : Option (Grid 11) := box36653_11_gram512_leftRows.map Grid.ofRows
private theorem box36653_11_gram512_left_eq : splitChild? row36653Orientation.signs box36653_11_gram488_right 0 0 5 8 (-24707699522149) false = box36653_11_gram512_left := by decide +kernel

private def box36653_11_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram488_right 0 0 5 8 (-24707699522149) true).map Grid.toRows)
private def box36653_11_gram512_right : Option (Grid 11) := box36653_11_gram512_rightRows.map Grid.ofRows
private theorem box36653_11_gram512_right_eq : splitChild? row36653Orientation.signs box36653_11_gram488_right 0 0 5 8 (-24707699522149) true = box36653_11_gram512_right := by decide +kernel

private def box36653_11_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram512_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram513_run0 : Option (Grid 11) := box36653_11_gram513_run0Rows.map Grid.ofRows
private theorem box36653_11_gram513_run0_eq : (box36653_11_gram512_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram513_run0 := by decide +kernel

private theorem box36653_11_gram513_run : box36653_11_gram512_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram513_run0 :=
  box36653_11_gram513_run0_eq

private def box36653_11_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram513_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram513_left : Option (Grid 11) := box36653_11_gram513_leftRows.map Grid.ofRows
private theorem box36653_11_gram513_left_eq : splitChild? row36653Orientation.signs box36653_11_gram513_run0 0 0 0 5 (124518222493661) false = box36653_11_gram513_left := by decide +kernel

private def box36653_11_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram513_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram513_right : Option (Grid 11) := box36653_11_gram513_rightRows.map Grid.ofRows
private theorem box36653_11_gram513_right_eq : splitChild? row36653Orientation.signs box36653_11_gram513_run0 0 0 0 5 (124518222493661) true = box36653_11_gram513_right := by decide +kernel

private theorem box36653_11_gram514_run : box36653_11_gram513_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram513_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram513_left

private def box36653_11_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram513_left 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram514_left : Option (Grid 11) := box36653_11_gram514_leftRows.map Grid.ofRows
private theorem box36653_11_gram514_left_eq : splitChild? row36653Orientation.signs box36653_11_gram513_left 0 0 0 8 (124518222493661) false = box36653_11_gram514_left := by decide +kernel

private def box36653_11_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram513_left 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram514_right : Option (Grid 11) := box36653_11_gram514_rightRows.map Grid.ofRows
private theorem box36653_11_gram514_right_eq : splitChild? row36653Orientation.signs box36653_11_gram513_left 0 0 0 8 (124518222493661) true = box36653_11_gram514_right := by decide +kernel

private def box36653_11_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram514_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_11_gram515_run0 : Option (Grid 11) := box36653_11_gram515_run0Rows.map Grid.ofRows
private theorem box36653_11_gram515_run0_eq : (box36653_11_gram514_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_11_gram515_run0 := by decide +kernel

private theorem box36653_11_gram515_run : box36653_11_gram514_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_11_gram515_run0 :=
  box36653_11_gram515_run0_eq

def box36653_11_gram515 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_11_gram515_checked : box36653_11_gram515.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram514_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram515_run (by decide +kernel)

private def box36653_11_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram514_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_11_gram516_run0 : Option (Grid 11) := box36653_11_gram516_run0Rows.map Grid.ofRows
private theorem box36653_11_gram516_run0_eq : (box36653_11_gram514_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_11_gram516_run0 := by decide +kernel

private theorem box36653_11_gram516_run : box36653_11_gram514_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_11_gram516_run0 :=
  box36653_11_gram516_run0_eq

def box36653_11_gram516 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_11_gram516_checked : box36653_11_gram516.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram514_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram516_run (by decide +kernel)

def box36653_11_gram514 : Tree 11 := .split 0 0x0 0 8 (124518222493661) box36653_11_gram515 box36653_11_gram516
private theorem box36653_11_gram514_checked : box36653_11_gram514.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram513_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram514_run box36653_11_gram514_left_eq box36653_11_gram514_right_eq box36653_11_gram515_checked box36653_11_gram516_checked

private def box36653_11_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram513_right.bind (run row36653Orientation.signs 3 0xa052a2854051))).map Grid.toRows)
private def box36653_11_gram517_run0 : Option (Grid 11) := box36653_11_gram517_run0Rows.map Grid.ofRows
private theorem box36653_11_gram517_run0_eq : (box36653_11_gram513_right.bind (run row36653Orientation.signs 3 0xa052a2854051)) = box36653_11_gram517_run0 := by decide +kernel

private theorem box36653_11_gram517_run : box36653_11_gram513_right.bind (run row36653Orientation.signs 3 0xa052a2854051) = box36653_11_gram517_run0 :=
  box36653_11_gram517_run0_eq

private def box36653_11_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram517_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram517_left : Option (Grid 11) := box36653_11_gram517_leftRows.map Grid.ofRows
private theorem box36653_11_gram517_left_eq : splitChild? row36653Orientation.signs box36653_11_gram517_run0 0 0 0 8 (124518222493661) false = box36653_11_gram517_left := by decide +kernel

private def box36653_11_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram517_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram517_right : Option (Grid 11) := box36653_11_gram517_rightRows.map Grid.ofRows
private theorem box36653_11_gram517_right_eq : splitChild? row36653Orientation.signs box36653_11_gram517_run0 0 0 0 8 (124518222493661) true = box36653_11_gram517_right := by decide +kernel

private def box36653_11_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram517_left.bind (run row36653Orientation.signs 8 0x853053a8a3544380a34053a8a385a0834051548053804380))).map Grid.toRows)
private def box36653_11_gram518_run0 : Option (Grid 11) := box36653_11_gram518_run0Rows.map Grid.ofRows
private theorem box36653_11_gram518_run0_eq : (box36653_11_gram517_left.bind (run row36653Orientation.signs 8 0x853053a8a3544380a34053a8a385a0834051548053804380)) = box36653_11_gram518_run0 := by decide +kernel

private def box36653_11_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram518_run0.bind (run row36653Orientation.signs 4 0x853053a8a3544380))).map Grid.toRows)
private def box36653_11_gram518_run8 : Option (Grid 11) := box36653_11_gram518_run8Rows.map Grid.ofRows
private theorem box36653_11_gram518_run8_eq : (box36653_11_gram518_run0.bind (run row36653Orientation.signs 4 0x853053a8a3544380)) = box36653_11_gram518_run8 := by decide +kernel

private theorem box36653_11_gram518_run : box36653_11_gram517_left.bind (run row36653Orientation.signs 12 0x853053a8a3544380a34053a8a385a0834051548053804380) = box36653_11_gram518_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x853053a8a3544380a34053a8a385a0834051548053804380 box36653_11_gram518_run0_eq (box36653_11_gram518_run8_eq)

def box36653_11_gram518 : Tree 11 := .close 12 0x853053a8a3544380a34053a8a385a0834051548053804380
private theorem box36653_11_gram518_checked : box36653_11_gram518.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram517_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram518_run (by decide +kernel)

private def box36653_11_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram517_right.bind (run row36653Orientation.signs 8 0x508380535380853053a8a385508353a8a3855380))).map Grid.toRows)
private def box36653_11_gram519_run0 : Option (Grid 11) := box36653_11_gram519_run0Rows.map Grid.ofRows
private theorem box36653_11_gram519_run0_eq : (box36653_11_gram517_right.bind (run row36653Orientation.signs 8 0x508380535380853053a8a385508353a8a3855380)) = box36653_11_gram519_run0 := by decide +kernel

private def box36653_11_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram519_run0.bind (run row36653Orientation.signs 2 0x50838053))).map Grid.toRows)
private def box36653_11_gram519_run8 : Option (Grid 11) := box36653_11_gram519_run8Rows.map Grid.ofRows
private theorem box36653_11_gram519_run8_eq : (box36653_11_gram519_run0.bind (run row36653Orientation.signs 2 0x50838053)) = box36653_11_gram519_run8 := by decide +kernel

private theorem box36653_11_gram519_run : box36653_11_gram517_right.bind (run row36653Orientation.signs 10 0x508380535380853053a8a385508353a8a3855380) = box36653_11_gram519_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x508380535380853053a8a385508353a8a3855380 box36653_11_gram519_run0_eq (box36653_11_gram519_run8_eq)

def box36653_11_gram519 : Tree 11 := .close 10 0x508380535380853053a8a385508353a8a3855380
private theorem box36653_11_gram519_checked : box36653_11_gram519.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram517_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram519_run (by decide +kernel)

def box36653_11_gram517 : Tree 11 := .split 3 0xa052a2854051 0 8 (124518222493661) box36653_11_gram518 box36653_11_gram519
private theorem box36653_11_gram517_checked : box36653_11_gram517.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram513_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram517_run box36653_11_gram517_left_eq box36653_11_gram517_right_eq box36653_11_gram518_checked box36653_11_gram519_checked

def box36653_11_gram513 : Tree 11 := .split 1 0x53a8 0 5 (124518222493661) box36653_11_gram514 box36653_11_gram517
private theorem box36653_11_gram513_checked : box36653_11_gram513.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram512_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram513_run box36653_11_gram513_left_eq box36653_11_gram513_right_eq box36653_11_gram514_checked box36653_11_gram517_checked

private def box36653_11_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram512_right.bind (run row36653Orientation.signs 8 0xa083405154a0a340a083405154a0a3404385a0835380a34053404380a052405154a853a8a285))).map Grid.toRows)
private def box36653_11_gram520_run0 : Option (Grid 11) := box36653_11_gram520_run0Rows.map Grid.ofRows
private theorem box36653_11_gram520_run0_eq : (box36653_11_gram512_right.bind (run row36653Orientation.signs 8 0xa083405154a0a340a083405154a0a3404385a0835380a34053404380a052405154a853a8a285)) = box36653_11_gram520_run0 := by decide +kernel

private def box36653_11_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram520_run0.bind (run row36653Orientation.signs 8 0xa083405154a0a340a083405154a0a3404385a0835380))).map Grid.toRows)
private def box36653_11_gram520_run8 : Option (Grid 11) := box36653_11_gram520_run8Rows.map Grid.ofRows
private theorem box36653_11_gram520_run8_eq : (box36653_11_gram520_run0.bind (run row36653Orientation.signs 8 0xa083405154a0a340a083405154a0a3404385a0835380)) = box36653_11_gram520_run8 := by decide +kernel

private def box36653_11_gram520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram520_run8.bind (run row36653Orientation.signs 3 0xa083405154a0))).map Grid.toRows)
private def box36653_11_gram520_run16 : Option (Grid 11) := box36653_11_gram520_run16Rows.map Grid.ofRows
private theorem box36653_11_gram520_run16_eq : (box36653_11_gram520_run8.bind (run row36653Orientation.signs 3 0xa083405154a0)) = box36653_11_gram520_run16 := by decide +kernel

private theorem box36653_11_gram520_run : box36653_11_gram512_right.bind (run row36653Orientation.signs 19 0xa083405154a0a340a083405154a0a3404385a0835380a34053404380a052405154a853a8a285) = box36653_11_gram520_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa083405154a0a340a083405154a0a3404385a0835380a34053404380a052405154a853a8a285 box36653_11_gram520_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa083405154a0a340a083405154a0a3404385a0835380 box36653_11_gram520_run8_eq (box36653_11_gram520_run16_eq))

private def box36653_11_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram520_run16 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram520_left : Option (Grid 11) := box36653_11_gram520_leftRows.map Grid.ofRows
private theorem box36653_11_gram520_left_eq : splitChild? row36653Orientation.signs box36653_11_gram520_run16 0 0 0 5 (124518222493661) false = box36653_11_gram520_left := by decide +kernel

private def box36653_11_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram520_run16 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram520_right : Option (Grid 11) := box36653_11_gram520_rightRows.map Grid.ofRows
private theorem box36653_11_gram520_right_eq : splitChild? row36653Orientation.signs box36653_11_gram520_run16 0 0 0 5 (124518222493661) true = box36653_11_gram520_right := by decide +kernel

private def box36653_11_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram520_left.bind (run row36653Orientation.signs 8 0x504254a14051a48054204263a052405154a0a250324042864385a0524251405164a054a053808250))).map Grid.toRows)
private def box36653_11_gram521_run0 : Option (Grid 11) := box36653_11_gram521_run0Rows.map Grid.ofRows
private theorem box36653_11_gram521_run0_eq : (box36653_11_gram520_left.bind (run row36653Orientation.signs 8 0x504254a14051a48054204263a052405154a0a250324042864385a0524251405164a054a053808250)) = box36653_11_gram521_run0 := by decide +kernel

private def box36653_11_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram521_run0.bind (run row36653Orientation.signs 8 0x504254a14051a48054204263a052405154a0a25032404286))).map Grid.toRows)
private def box36653_11_gram521_run8 : Option (Grid 11) := box36653_11_gram521_run8Rows.map Grid.ofRows
private theorem box36653_11_gram521_run8_eq : (box36653_11_gram521_run0.bind (run row36653Orientation.signs 8 0x504254a14051a48054204263a052405154a0a25032404286)) = box36653_11_gram521_run8 := by decide +kernel

private def box36653_11_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram521_run8.bind (run row36653Orientation.signs 4 0x504254a14051a480))).map Grid.toRows)
private def box36653_11_gram521_run16 : Option (Grid 11) := box36653_11_gram521_run16Rows.map Grid.ofRows
private theorem box36653_11_gram521_run16_eq : (box36653_11_gram521_run8.bind (run row36653Orientation.signs 4 0x504254a14051a480)) = box36653_11_gram521_run16 := by decide +kernel

private theorem box36653_11_gram521_run : box36653_11_gram520_left.bind (run row36653Orientation.signs 20 0x504254a14051a48054204263a052405154a0a250324042864385a0524251405164a054a053808250) = box36653_11_gram521_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x504254a14051a48054204263a052405154a0a250324042864385a0524251405164a054a053808250 box36653_11_gram521_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x504254a14051a48054204263a052405154a0a25032404286 box36653_11_gram521_run8_eq (box36653_11_gram521_run16_eq))

def box36653_11_gram521 : Tree 11 := .close 20 0x504254a14051a48054204263a052405154a0a250324042864385a0524251405164a054a053808250
private theorem box36653_11_gram521_checked : box36653_11_gram521.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram520_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram521_run (by decide +kernel)

private def box36653_11_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram520_right.bind (run row36653Orientation.signs 8 0x504254a142514051a15054204263a1526432405154a0a250a240324042864385a0524251405164a054a0538082502150))).map Grid.toRows)
private def box36653_11_gram522_run0 : Option (Grid 11) := box36653_11_gram522_run0Rows.map Grid.ofRows
private theorem box36653_11_gram522_run0_eq : (box36653_11_gram520_right.bind (run row36653Orientation.signs 8 0x504254a142514051a15054204263a1526432405154a0a250a240324042864385a0524251405164a054a0538082502150)) = box36653_11_gram522_run0 := by decide +kernel

private def box36653_11_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram522_run0.bind (run row36653Orientation.signs 8 0x504254a142514051a15054204263a1526432405154a0a250a240324042864385))).map Grid.toRows)
private def box36653_11_gram522_run8 : Option (Grid 11) := box36653_11_gram522_run8Rows.map Grid.ofRows
private theorem box36653_11_gram522_run8_eq : (box36653_11_gram522_run0.bind (run row36653Orientation.signs 8 0x504254a142514051a15054204263a1526432405154a0a250a240324042864385)) = box36653_11_gram522_run8 := by decide +kernel

private def box36653_11_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram522_run8.bind (run row36653Orientation.signs 8 0x504254a142514051a15054204263a152))).map Grid.toRows)
private def box36653_11_gram522_run16 : Option (Grid 11) := box36653_11_gram522_run16Rows.map Grid.ofRows
private theorem box36653_11_gram522_run16_eq : (box36653_11_gram522_run8.bind (run row36653Orientation.signs 8 0x504254a142514051a15054204263a152)) = box36653_11_gram522_run16 := by decide +kernel

private theorem box36653_11_gram522_run : box36653_11_gram520_right.bind (run row36653Orientation.signs 24 0x504254a142514051a15054204263a1526432405154a0a250a240324042864385a0524251405164a054a0538082502150) = box36653_11_gram522_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x504254a142514051a15054204263a1526432405154a0a250a240324042864385a0524251405164a054a0538082502150 box36653_11_gram522_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x504254a142514051a15054204263a1526432405154a0a250a240324042864385 box36653_11_gram522_run8_eq (box36653_11_gram522_run16_eq))

def box36653_11_gram522 : Tree 11 := .close 24 0x504254a142514051a15054204263a1526432405154a0a250a240324042864385a0524251405164a054a0538082502150
private theorem box36653_11_gram522_checked : box36653_11_gram522.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram520_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram522_run (by decide +kernel)

def box36653_11_gram520 : Tree 11 := .split 19 0xa083405154a0a340a083405154a0a3404385a0835380a34053404380a052405154a853a8a285 0 5 (124518222493661) box36653_11_gram521 box36653_11_gram522
private theorem box36653_11_gram520_checked : box36653_11_gram520.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram512_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram520_run box36653_11_gram520_left_eq box36653_11_gram520_right_eq box36653_11_gram521_checked box36653_11_gram522_checked

def box36653_11_gram512 : Tree 11 := .split 0 0x0 5 8 (-24707699522149) box36653_11_gram513 box36653_11_gram520
private theorem box36653_11_gram512_checked : box36653_11_gram512.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram488_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram512_run box36653_11_gram512_left_eq box36653_11_gram512_right_eq box36653_11_gram513_checked box36653_11_gram520_checked

def box36653_11_gram488 : Tree 11 := .split 0 0x0 5 8 (-49660330265027) box36653_11_gram489 box36653_11_gram512
private theorem box36653_11_gram488_checked : box36653_11_gram488.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram487_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram488_run box36653_11_gram488_left_eq box36653_11_gram488_right_eq box36653_11_gram489_checked box36653_11_gram512_checked

private def box36653_11_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram487_right.bind (run row36653Orientation.signs 1 0x8130))).map Grid.toRows)
private def box36653_11_gram523_run0 : Option (Grid 11) := box36653_11_gram523_run0Rows.map Grid.ofRows
private theorem box36653_11_gram523_run0_eq : (box36653_11_gram487_right.bind (run row36653Orientation.signs 1 0x8130)) = box36653_11_gram523_run0 := by decide +kernel

private theorem box36653_11_gram523_run : box36653_11_gram487_right.bind (run row36653Orientation.signs 1 0x8130) = box36653_11_gram523_run0 :=
  box36653_11_gram523_run0_eq

private def box36653_11_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram523_run0 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram523_left : Option (Grid 11) := box36653_11_gram523_leftRows.map Grid.ofRows
private theorem box36653_11_gram523_left_eq : splitChild? row36653Orientation.signs box36653_11_gram523_run0 0 0 5 8 (-49660330265027) false = box36653_11_gram523_left := by decide +kernel

private def box36653_11_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram523_run0 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram523_right : Option (Grid 11) := box36653_11_gram523_rightRows.map Grid.ofRows
private theorem box36653_11_gram523_right_eq : splitChild? row36653Orientation.signs box36653_11_gram523_run0 0 0 5 8 (-49660330265027) true = box36653_11_gram523_right := by decide +kernel

private theorem box36653_11_gram524_run : box36653_11_gram523_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram523_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram523_left

private def box36653_11_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram523_left 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram524_left : Option (Grid 11) := box36653_11_gram524_leftRows.map Grid.ofRows
private theorem box36653_11_gram524_left_eq : splitChild? row36653Orientation.signs box36653_11_gram523_left 0 0 0 8 (174423483979417) false = box36653_11_gram524_left := by decide +kernel

private def box36653_11_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram523_left 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram524_right : Option (Grid 11) := box36653_11_gram524_rightRows.map Grid.ofRows
private theorem box36653_11_gram524_right_eq : splitChild? row36653Orientation.signs box36653_11_gram523_left 0 0 0 8 (174423483979417) true = box36653_11_gram524_right := by decide +kernel

private def box36653_11_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram524_left.bind (run row36653Orientation.signs 8 0x53a8a3844380408343804083438040833180))).map Grid.toRows)
private def box36653_11_gram525_run0 : Option (Grid 11) := box36653_11_gram525_run0Rows.map Grid.ofRows
private theorem box36653_11_gram525_run0_eq : (box36653_11_gram524_left.bind (run row36653Orientation.signs 8 0x53a8a3844380408343804083438040833180)) = box36653_11_gram525_run0 := by decide +kernel

private def box36653_11_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram525_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram525_run8 : Option (Grid 11) := box36653_11_gram525_run8Rows.map Grid.ofRows
private theorem box36653_11_gram525_run8_eq : (box36653_11_gram525_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram525_run8 := by decide +kernel

private theorem box36653_11_gram525_run : box36653_11_gram524_left.bind (run row36653Orientation.signs 9 0x53a8a3844380408343804083438040833180) = box36653_11_gram525_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3844380408343804083438040833180 box36653_11_gram525_run0_eq (box36653_11_gram525_run8_eq)

private def box36653_11_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram525_run8 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram525_left : Option (Grid 11) := box36653_11_gram525_leftRows.map Grid.ofRows
private theorem box36653_11_gram525_left_eq : splitChild? row36653Orientation.signs box36653_11_gram525_run8 0 0 0 5 (124518222493661) false = box36653_11_gram525_left := by decide +kernel

private def box36653_11_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram525_run8 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram525_right : Option (Grid 11) := box36653_11_gram525_rightRows.map Grid.ofRows
private theorem box36653_11_gram525_right_eq : splitChild? row36653Orientation.signs box36653_11_gram525_run8 0 0 0 5 (124518222493661) true = box36653_11_gram525_right := by decide +kernel

private def box36653_11_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram525_left.bind (run row36653Orientation.signs 4 0x5310421021505410))).map Grid.toRows)
private def box36653_11_gram526_run0 : Option (Grid 11) := box36653_11_gram526_run0Rows.map Grid.ofRows
private theorem box36653_11_gram526_run0_eq : (box36653_11_gram525_left.bind (run row36653Orientation.signs 4 0x5310421021505410)) = box36653_11_gram526_run0 := by decide +kernel

private theorem box36653_11_gram526_run : box36653_11_gram525_left.bind (run row36653Orientation.signs 4 0x5310421021505410) = box36653_11_gram526_run0 :=
  box36653_11_gram526_run0_eq

private def box36653_11_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram526_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram526_left : Option (Grid 11) := box36653_11_gram526_leftRows.map Grid.ofRows
private theorem box36653_11_gram526_left_eq : splitChild? row36653Orientation.signs box36653_11_gram526_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram526_left := by decide +kernel

private def box36653_11_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram526_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram526_right : Option (Grid 11) := box36653_11_gram526_rightRows.map Grid.ofRows
private theorem box36653_11_gram526_right_eq : splitChild? row36653Orientation.signs box36653_11_gram526_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram526_right := by decide +kernel

private def box36653_11_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram526_left.bind (run row36653Orientation.signs 8 0x30a8a085a354a054a08350838053543153803150532053a832a8a354a34254313180815053a84286a28581525310821031808150))).map Grid.toRows)
private def box36653_11_gram527_run0 : Option (Grid 11) := box36653_11_gram527_run0Rows.map Grid.ofRows
private theorem box36653_11_gram527_run0_eq : (box36653_11_gram526_left.bind (run row36653Orientation.signs 8 0x30a8a085a354a054a08350838053543153803150532053a832a8a354a34254313180815053a84286a28581525310821031808150)) = box36653_11_gram527_run0 := by decide +kernel

private def box36653_11_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram527_run0.bind (run row36653Orientation.signs 8 0x30a8a085a354a054a08350838053543153803150532053a832a8a354a342543131808150))).map Grid.toRows)
private def box36653_11_gram527_run8 : Option (Grid 11) := box36653_11_gram527_run8Rows.map Grid.ofRows
private theorem box36653_11_gram527_run8_eq : (box36653_11_gram527_run0.bind (run row36653Orientation.signs 8 0x30a8a085a354a054a08350838053543153803150532053a832a8a354a342543131808150)) = box36653_11_gram527_run8 := by decide +kernel

private def box36653_11_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram527_run8.bind (run row36653Orientation.signs 8 0x30a8a085a354a054a08350838053543153803150))).map Grid.toRows)
private def box36653_11_gram527_run16 : Option (Grid 11) := box36653_11_gram527_run16Rows.map Grid.ofRows
private theorem box36653_11_gram527_run16_eq : (box36653_11_gram527_run8.bind (run row36653Orientation.signs 8 0x30a8a085a354a054a08350838053543153803150)) = box36653_11_gram527_run16 := by decide +kernel

private def box36653_11_gram527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram527_run16.bind (run row36653Orientation.signs 2 0x30a8a085))).map Grid.toRows)
private def box36653_11_gram527_run24 : Option (Grid 11) := box36653_11_gram527_run24Rows.map Grid.ofRows
private theorem box36653_11_gram527_run24_eq : (box36653_11_gram527_run16.bind (run row36653Orientation.signs 2 0x30a8a085)) = box36653_11_gram527_run24 := by decide +kernel

private theorem box36653_11_gram527_run : box36653_11_gram526_left.bind (run row36653Orientation.signs 26 0x30a8a085a354a054a08350838053543153803150532053a832a8a354a34254313180815053a84286a28581525310821031808150) = box36653_11_gram527_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x30a8a085a354a054a08350838053543153803150532053a832a8a354a34254313180815053a84286a28581525310821031808150 box36653_11_gram527_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x30a8a085a354a054a08350838053543153803150532053a832a8a354a342543131808150 box36653_11_gram527_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x30a8a085a354a054a08350838053543153803150 box36653_11_gram527_run16_eq (box36653_11_gram527_run24_eq)))

def box36653_11_gram527 : Tree 11 := .close 26 0x30a8a085a354a054a08350838053543153803150532053a832a8a354a34254313180815053a84286a28581525310821031808150
private theorem box36653_11_gram527_checked : box36653_11_gram527.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram526_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram527_run (by decide +kernel)

private def box36653_11_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram526_right.bind (run row36653Orientation.signs 6 0x8350853053a8a38550835380))).map Grid.toRows)
private def box36653_11_gram528_run0 : Option (Grid 11) := box36653_11_gram528_run0Rows.map Grid.ofRows
private theorem box36653_11_gram528_run0_eq : (box36653_11_gram526_right.bind (run row36653Orientation.signs 6 0x8350853053a8a38550835380)) = box36653_11_gram528_run0 := by decide +kernel

private theorem box36653_11_gram528_run : box36653_11_gram526_right.bind (run row36653Orientation.signs 6 0x8350853053a8a38550835380) = box36653_11_gram528_run0 :=
  box36653_11_gram528_run0_eq

def box36653_11_gram528 : Tree 11 := .close 6 0x8350853053a8a38550835380
private theorem box36653_11_gram528_checked : box36653_11_gram528.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram526_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram528_run (by decide +kernel)

def box36653_11_gram526 : Tree 11 := .split 4 0x5310421021505410 5 8 (-74612961007905) box36653_11_gram527 box36653_11_gram528
private theorem box36653_11_gram526_checked : box36653_11_gram526.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram525_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram526_run box36653_11_gram526_left_eq box36653_11_gram526_right_eq box36653_11_gram527_checked box36653_11_gram528_checked

private def box36653_11_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram525_right.bind (run row36653Orientation.signs 8 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354654353a8a354541053a8a354408343805340541053a8a3844083438040512150))).map Grid.toRows)
private def box36653_11_gram529_run0 : Option (Grid 11) := box36653_11_gram529_run0Rows.map Grid.ofRows
private theorem box36653_11_gram529_run0_eq : (box36653_11_gram525_right.bind (run row36653Orientation.signs 8 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354654353a8a354541053a8a354408343805340541053a8a3844083438040512150)) = box36653_11_gram529_run0 := by decide +kernel

private def box36653_11_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram529_run0.bind (run row36653Orientation.signs 8 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354654353a8a354541053a8a35440834380))).map Grid.toRows)
private def box36653_11_gram529_run8 : Option (Grid 11) := box36653_11_gram529_run8Rows.map Grid.ofRows
private theorem box36653_11_gram529_run8_eq : (box36653_11_gram529_run0.bind (run row36653Orientation.signs 8 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354654353a8a354541053a8a35440834380)) = box36653_11_gram529_run8 := by decide +kernel

private def box36653_11_gram529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram529_run8.bind (run row36653Orientation.signs 8 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354))).map Grid.toRows)
private def box36653_11_gram529_run16 : Option (Grid 11) := box36653_11_gram529_run16Rows.map Grid.ofRows
private theorem box36653_11_gram529_run16_eq : (box36653_11_gram529_run8.bind (run row36653Orientation.signs 8 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354)) = box36653_11_gram529_run16 := by decide +kernel

private def box36653_11_gram529_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram529_run16.bind (run row36653Orientation.signs 8 0x53a8a35465436052536065436052536053a8a35465436052536053a8))).map Grid.toRows)
private def box36653_11_gram529_run24 : Option (Grid 11) := box36653_11_gram529_run24Rows.map Grid.ofRows
private theorem box36653_11_gram529_run24_eq : (box36653_11_gram529_run16.bind (run row36653Orientation.signs 8 0x53a8a35465436052536065436052536053a8a35465436052536053a8)) = box36653_11_gram529_run24 := by decide +kernel

private def box36653_11_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram529_run24.bind (run row36653Orientation.signs 6 0x53a8a3546543605253606543))).map Grid.toRows)
private def box36653_11_gram529_run32 : Option (Grid 11) := box36653_11_gram529_run32Rows.map Grid.ofRows
private theorem box36653_11_gram529_run32_eq : (box36653_11_gram529_run24.bind (run row36653Orientation.signs 6 0x53a8a3546543605253606543)) = box36653_11_gram529_run32 := by decide +kernel

private theorem box36653_11_gram529_run : box36653_11_gram525_right.bind (run row36653Orientation.signs 38 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354654353a8a354541053a8a354408343805340541053a8a3844083438040512150) = box36653_11_gram529_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354654353a8a354541053a8a354408343805340541053a8a3844083438040512150 box36653_11_gram529_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354654353a8a354541053a8a35440834380 box36653_11_gram529_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354 box36653_11_gram529_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x53a8a35465436052536065436052536053a8a35465436052536053a8 box36653_11_gram529_run24_eq (box36653_11_gram529_run32_eq))))

private def box36653_11_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram529_run32 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram529_left : Option (Grid 11) := box36653_11_gram529_leftRows.map Grid.ofRows
private theorem box36653_11_gram529_left_eq : splitChild? row36653Orientation.signs box36653_11_gram529_run32 0 0 5 8 (-74612961007905) false = box36653_11_gram529_left := by decide +kernel

private def box36653_11_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram529_run32 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram529_right : Option (Grid 11) := box36653_11_gram529_rightRows.map Grid.ofRows
private theorem box36653_11_gram529_right_eq : splitChild? row36653Orientation.signs box36653_11_gram529_run32 0 0 5 8 (-74612961007905) true = box36653_11_gram529_right := by decide +kernel

private def box36653_11_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram529_left.bind (run row36653Orientation.signs 8 0x50323250532053a8a35432515431315053a8a35454313180536032608150))).map Grid.toRows)
private def box36653_11_gram530_run0 : Option (Grid 11) := box36653_11_gram530_run0Rows.map Grid.ofRows
private theorem box36653_11_gram530_run0_eq : (box36653_11_gram529_left.bind (run row36653Orientation.signs 8 0x50323250532053a8a35432515431315053a8a35454313180536032608150)) = box36653_11_gram530_run0 := by decide +kernel

private def box36653_11_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram530_run0.bind (run row36653Orientation.signs 7 0x50323250532053a8a35432515431))).map Grid.toRows)
private def box36653_11_gram530_run8 : Option (Grid 11) := box36653_11_gram530_run8Rows.map Grid.ofRows
private theorem box36653_11_gram530_run8_eq : (box36653_11_gram530_run0.bind (run row36653Orientation.signs 7 0x50323250532053a8a35432515431)) = box36653_11_gram530_run8 := by decide +kernel

private theorem box36653_11_gram530_run : box36653_11_gram529_left.bind (run row36653Orientation.signs 15 0x50323250532053a8a35432515431315053a8a35454313180536032608150) = box36653_11_gram530_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x50323250532053a8a35432515431315053a8a35454313180536032608150 box36653_11_gram530_run0_eq (box36653_11_gram530_run8_eq)

def box36653_11_gram530 : Tree 11 := .close 15 0x50323250532053a8a35432515431315053a8a35454313180536032608150
private theorem box36653_11_gram530_checked : box36653_11_gram530.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram529_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram530_run (by decide +kernel)

private def box36653_11_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram529_right.bind (run row36653Orientation.signs 8 0x8530532053a8508332513150853053a8a3545380))).map Grid.toRows)
private def box36653_11_gram531_run0 : Option (Grid 11) := box36653_11_gram531_run0Rows.map Grid.ofRows
private theorem box36653_11_gram531_run0_eq : (box36653_11_gram529_right.bind (run row36653Orientation.signs 8 0x8530532053a8508332513150853053a8a3545380)) = box36653_11_gram531_run0 := by decide +kernel

private def box36653_11_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram531_run0.bind (run row36653Orientation.signs 2 0x85305320))).map Grid.toRows)
private def box36653_11_gram531_run8 : Option (Grid 11) := box36653_11_gram531_run8Rows.map Grid.ofRows
private theorem box36653_11_gram531_run8_eq : (box36653_11_gram531_run0.bind (run row36653Orientation.signs 2 0x85305320)) = box36653_11_gram531_run8 := by decide +kernel

private theorem box36653_11_gram531_run : box36653_11_gram529_right.bind (run row36653Orientation.signs 10 0x8530532053a8508332513150853053a8a3545380) = box36653_11_gram531_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8530532053a8508332513150853053a8a3545380 box36653_11_gram531_run0_eq (box36653_11_gram531_run8_eq)

def box36653_11_gram531 : Tree 11 := .close 10 0x8530532053a8508332513150853053a8a3545380
private theorem box36653_11_gram531_checked : box36653_11_gram531.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram529_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram531_run (by decide +kernel)

def box36653_11_gram529 : Tree 11 := .split 38 0x53a8a35465436052536065436052536053a8a35465436052536053a8a3546543605253606543605253a8a354654353a8a354541053a8a354408343805340541053a8a3844083438040512150 5 8 (-74612961007905) box36653_11_gram530 box36653_11_gram531
private theorem box36653_11_gram529_checked : box36653_11_gram529.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram525_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram529_run box36653_11_gram529_left_eq box36653_11_gram529_right_eq box36653_11_gram530_checked box36653_11_gram531_checked

def box36653_11_gram525 : Tree 11 := .split 9 0x53a8a3844380408343804083438040833180 0 5 (124518222493661) box36653_11_gram526 box36653_11_gram529
private theorem box36653_11_gram525_checked : box36653_11_gram525.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram524_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram525_run box36653_11_gram525_left_eq box36653_11_gram525_right_eq box36653_11_gram526_checked box36653_11_gram529_checked

private def box36653_11_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram524_right.bind (run row36653Orientation.signs 8 0x53a8a384408343804083438040834380531060834083658031808130))).map Grid.toRows)
private def box36653_11_gram532_run0 : Option (Grid 11) := box36653_11_gram532_run0Rows.map Grid.ofRows
private theorem box36653_11_gram532_run0_eq : (box36653_11_gram524_right.bind (run row36653Orientation.signs 8 0x53a8a384408343804083438040834380531060834083658031808130)) = box36653_11_gram532_run0 := by decide +kernel

private def box36653_11_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram532_run0.bind (run row36653Orientation.signs 6 0x53a8a3844083438040834380))).map Grid.toRows)
private def box36653_11_gram532_run8 : Option (Grid 11) := box36653_11_gram532_run8Rows.map Grid.ofRows
private theorem box36653_11_gram532_run8_eq : (box36653_11_gram532_run0.bind (run row36653Orientation.signs 6 0x53a8a3844083438040834380)) = box36653_11_gram532_run8 := by decide +kernel

private theorem box36653_11_gram532_run : box36653_11_gram524_right.bind (run row36653Orientation.signs 14 0x53a8a384408343804083438040834380531060834083658031808130) = box36653_11_gram532_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53a8a384408343804083438040834380531060834083658031808130 box36653_11_gram532_run0_eq (box36653_11_gram532_run8_eq)

private def box36653_11_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram532_run8 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram532_left : Option (Grid 11) := box36653_11_gram532_leftRows.map Grid.ofRows
private theorem box36653_11_gram532_left_eq : splitChild? row36653Orientation.signs box36653_11_gram532_run8 0 0 0 5 (124518222493661) false = box36653_11_gram532_left := by decide +kernel

private def box36653_11_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram532_run8 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram532_right : Option (Grid 11) := box36653_11_gram532_rightRows.map Grid.ofRows
private theorem box36653_11_gram532_right_eq : splitChild? row36653Orientation.signs box36653_11_gram532_run8 0 0 0 5 (124518222493661) true = box36653_11_gram532_right := by decide +kernel

private def box36653_11_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram532_left.bind (run row36653Orientation.signs 8 0x5032325053a832a8a285a354543131203285821053602150))).map Grid.toRows)
private def box36653_11_gram533_run0 : Option (Grid 11) := box36653_11_gram533_run0Rows.map Grid.ofRows
private theorem box36653_11_gram533_run0_eq : (box36653_11_gram532_left.bind (run row36653Orientation.signs 8 0x5032325053a832a8a285a354543131203285821053602150)) = box36653_11_gram533_run0 := by decide +kernel

private def box36653_11_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram533_run0.bind (run row36653Orientation.signs 4 0x5032325053a832a8))).map Grid.toRows)
private def box36653_11_gram533_run8 : Option (Grid 11) := box36653_11_gram533_run8Rows.map Grid.ofRows
private theorem box36653_11_gram533_run8_eq : (box36653_11_gram533_run0.bind (run row36653Orientation.signs 4 0x5032325053a832a8)) = box36653_11_gram533_run8 := by decide +kernel

private theorem box36653_11_gram533_run : box36653_11_gram532_left.bind (run row36653Orientation.signs 12 0x5032325053a832a8a285a354543131203285821053602150) = box36653_11_gram533_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x5032325053a832a8a285a354543131203285821053602150 box36653_11_gram533_run0_eq (box36653_11_gram533_run8_eq)

def box36653_11_gram533 : Tree 11 := .close 12 0x5032325053a832a8a285a354543131203285821053602150
private theorem box36653_11_gram533_checked : box36653_11_gram533.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram532_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram533_run (by decide +kernel)

private def box36653_11_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram532_right.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a3546453815260524380536081606530652061205410821053a8a35460524051658053608150215065205410))).map Grid.toRows)
private def box36653_11_gram534_run0 : Option (Grid 11) := box36653_11_gram534_run0Rows.map Grid.ofRows
private theorem box36653_11_gram534_run0_eq : (box36653_11_gram532_right.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a3546453815260524380536081606530652061205410821053a8a35460524051658053608150215065205410)) = box36653_11_gram534_run0 := by decide +kernel

private def box36653_11_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram534_run0.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a3546453815260524380536081606530652061205410821053a8a354))).map Grid.toRows)
private def box36653_11_gram534_run8 : Option (Grid 11) := box36653_11_gram534_run8Rows.map Grid.ofRows
private theorem box36653_11_gram534_run8_eq : (box36653_11_gram534_run0.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a3546453815260524380536081606530652061205410821053a8a354)) = box36653_11_gram534_run8 := by decide +kernel

private def box36653_11_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram534_run8.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a35464538152605243805360))).map Grid.toRows)
private def box36653_11_gram534_run16 : Option (Grid 11) := box36653_11_gram534_run16Rows.map Grid.ofRows
private theorem box36653_11_gram534_run16_eq : (box36653_11_gram534_run8.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a35464538152605243805360)) = box36653_11_gram534_run16 := by decide +kernel

private def box36653_11_gram534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram534_run16.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a465845463645361436052543153604360316065306520))).map Grid.toRows)
private def box36653_11_gram534_run24 : Option (Grid 11) := box36653_11_gram534_run24Rows.map Grid.ofRows
private theorem box36653_11_gram534_run24_eq : (box36653_11_gram534_run16.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a465845463645361436052543153604360316065306520)) = box36653_11_gram534_run24 := by decide +kernel

private def box36653_11_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram534_run24.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a4658454636453))).map Grid.toRows)
private def box36653_11_gram534_run32 : Option (Grid 11) := box36653_11_gram534_run32Rows.map Grid.ofRows
private theorem box36653_11_gram534_run32_eq : (box36653_11_gram534_run24.bind (run row36653Orientation.signs 8 0x435153413160635065205486438553a4658454636453)) = box36653_11_gram534_run32 := by decide +kernel

private def box36653_11_gram534_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram534_run32.bind (run row36653Orientation.signs 3 0x435153413160))).map Grid.toRows)
private def box36653_11_gram534_run40 : Option (Grid 11) := box36653_11_gram534_run40Rows.map Grid.ofRows
private theorem box36653_11_gram534_run40_eq : (box36653_11_gram534_run32.bind (run row36653Orientation.signs 3 0x435153413160)) = box36653_11_gram534_run40 := by decide +kernel

private theorem box36653_11_gram534_run : box36653_11_gram532_right.bind (run row36653Orientation.signs 43 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a3546453815260524380536081606530652061205410821053a8a35460524051658053608150215065205410) = box36653_11_gram534_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a3546453815260524380536081606530652061205410821053a8a35460524051658053608150215065205410 box36653_11_gram534_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a3546453815260524380536081606530652061205410821053a8a354 box36653_11_gram534_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a35464538152605243805360 box36653_11_gram534_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x435153413160635065205486438553a465845463645361436052543153604360316065306520 box36653_11_gram534_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x435153413160635065205486438553a4658454636453 box36653_11_gram534_run32_eq (box36653_11_gram534_run40_eq)))))

def box36653_11_gram534 : Tree 11 := .close 43 0x435153413160635065205486438553a46584546364536143605254315360436031606530652053a86184a3546453815260524380536081606530652061205410821053a8a35460524051658053608150215065205410
private theorem box36653_11_gram534_checked : box36653_11_gram534.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram532_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram534_run (by decide +kernel)

def box36653_11_gram532 : Tree 11 := .split 14 0x53a8a384408343804083438040834380531060834083658031808130 0 5 (124518222493661) box36653_11_gram533 box36653_11_gram534
private theorem box36653_11_gram532_checked : box36653_11_gram532.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram524_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram532_run box36653_11_gram532_left_eq box36653_11_gram532_right_eq box36653_11_gram533_checked box36653_11_gram534_checked

def box36653_11_gram524 : Tree 11 := .split 0 0x0 0 8 (174423483979417) box36653_11_gram525 box36653_11_gram532
private theorem box36653_11_gram524_checked : box36653_11_gram524.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram523_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram524_run box36653_11_gram524_left_eq box36653_11_gram524_right_eq box36653_11_gram525_checked box36653_11_gram532_checked

private def box36653_11_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram523_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram535_run0 : Option (Grid 11) := box36653_11_gram535_run0Rows.map Grid.ofRows
private theorem box36653_11_gram535_run0_eq : (box36653_11_gram523_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram535_run0 := by decide +kernel

private theorem box36653_11_gram535_run : box36653_11_gram523_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram535_run0 :=
  box36653_11_gram535_run0_eq

private def box36653_11_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram535_run0 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram535_left : Option (Grid 11) := box36653_11_gram535_leftRows.map Grid.ofRows
private theorem box36653_11_gram535_left_eq : splitChild? row36653Orientation.signs box36653_11_gram535_run0 0 0 0 8 (174423483979417) false = box36653_11_gram535_left := by decide +kernel

private def box36653_11_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram535_run0 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram535_right : Option (Grid 11) := box36653_11_gram535_rightRows.map Grid.ofRows
private theorem box36653_11_gram535_right_eq : splitChild? row36653Orientation.signs box36653_11_gram535_run0 0 0 0 8 (174423483979417) true = box36653_11_gram535_right := by decide +kernel

private def box36653_11_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram535_left.bind (run row36653Orientation.signs 6 0xa38443805310408343803180))).map Grid.toRows)
private def box36653_11_gram536_run0 : Option (Grid 11) := box36653_11_gram536_run0Rows.map Grid.ofRows
private theorem box36653_11_gram536_run0_eq : (box36653_11_gram535_left.bind (run row36653Orientation.signs 6 0xa38443805310408343803180)) = box36653_11_gram536_run0 := by decide +kernel

private theorem box36653_11_gram536_run : box36653_11_gram535_left.bind (run row36653Orientation.signs 6 0xa38443805310408343803180) = box36653_11_gram536_run0 :=
  box36653_11_gram536_run0_eq

private def box36653_11_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram536_run0 0 0 5 8 (-24707699522149) false).map Grid.toRows)
private def box36653_11_gram536_left : Option (Grid 11) := box36653_11_gram536_leftRows.map Grid.ofRows
private theorem box36653_11_gram536_left_eq : splitChild? row36653Orientation.signs box36653_11_gram536_run0 0 0 5 8 (-24707699522149) false = box36653_11_gram536_left := by decide +kernel

private def box36653_11_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram536_run0 0 0 5 8 (-24707699522149) true).map Grid.toRows)
private def box36653_11_gram536_right : Option (Grid 11) := box36653_11_gram536_rightRows.map Grid.ofRows
private theorem box36653_11_gram536_right_eq : splitChild? row36653Orientation.signs box36653_11_gram536_run0 0 0 5 8 (-24707699522149) true = box36653_11_gram536_right := by decide +kernel

private def box36653_11_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram536_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram537_run0 : Option (Grid 11) := box36653_11_gram537_run0Rows.map Grid.ofRows
private theorem box36653_11_gram537_run0_eq : (box36653_11_gram536_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram537_run0 := by decide +kernel

private theorem box36653_11_gram537_run : box36653_11_gram536_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram537_run0 :=
  box36653_11_gram537_run0_eq

private def box36653_11_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram537_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram537_left : Option (Grid 11) := box36653_11_gram537_leftRows.map Grid.ofRows
private theorem box36653_11_gram537_left_eq : splitChild? row36653Orientation.signs box36653_11_gram537_run0 0 0 0 5 (124518222493661) false = box36653_11_gram537_left := by decide +kernel

private def box36653_11_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram537_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram537_right : Option (Grid 11) := box36653_11_gram537_rightRows.map Grid.ofRows
private theorem box36653_11_gram537_right_eq : splitChild? row36653Orientation.signs box36653_11_gram537_run0 0 0 0 5 (124518222493661) true = box36653_11_gram537_right := by decide +kernel

private def box36653_11_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram537_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_11_gram538_run0 : Option (Grid 11) := box36653_11_gram538_run0Rows.map Grid.ofRows
private theorem box36653_11_gram538_run0_eq : (box36653_11_gram537_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_11_gram538_run0 := by decide +kernel

private theorem box36653_11_gram538_run : box36653_11_gram537_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_11_gram538_run0 :=
  box36653_11_gram538_run0_eq

def box36653_11_gram538 : Tree 11 := .close 2 0x80535380
private theorem box36653_11_gram538_checked : box36653_11_gram538.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram537_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram538_run (by decide +kernel)

private def box36653_11_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram537_right.bind (run row36653Orientation.signs 8 0x308553a450838053543153803150853053a84385a35454313180438581525380825021505410))).map Grid.toRows)
private def box36653_11_gram539_run0 : Option (Grid 11) := box36653_11_gram539_run0Rows.map Grid.ofRows
private theorem box36653_11_gram539_run0_eq : (box36653_11_gram537_right.bind (run row36653Orientation.signs 8 0x308553a450838053543153803150853053a84385a35454313180438581525380825021505410)) = box36653_11_gram539_run0 := by decide +kernel

private def box36653_11_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram539_run0.bind (run row36653Orientation.signs 8 0x308553a450838053543153803150853053a84385a354))).map Grid.toRows)
private def box36653_11_gram539_run8 : Option (Grid 11) := box36653_11_gram539_run8Rows.map Grid.ofRows
private theorem box36653_11_gram539_run8_eq : (box36653_11_gram539_run0.bind (run row36653Orientation.signs 8 0x308553a450838053543153803150853053a84385a354)) = box36653_11_gram539_run8 := by decide +kernel

private def box36653_11_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram539_run8.bind (run row36653Orientation.signs 3 0x308553a45083))).map Grid.toRows)
private def box36653_11_gram539_run16 : Option (Grid 11) := box36653_11_gram539_run16Rows.map Grid.ofRows
private theorem box36653_11_gram539_run16_eq : (box36653_11_gram539_run8.bind (run row36653Orientation.signs 3 0x308553a45083)) = box36653_11_gram539_run16 := by decide +kernel

private theorem box36653_11_gram539_run : box36653_11_gram537_right.bind (run row36653Orientation.signs 19 0x308553a450838053543153803150853053a84385a35454313180438581525380825021505410) = box36653_11_gram539_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x308553a450838053543153803150853053a84385a35454313180438581525380825021505410 box36653_11_gram539_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x308553a450838053543153803150853053a84385a354 box36653_11_gram539_run8_eq (box36653_11_gram539_run16_eq))

def box36653_11_gram539 : Tree 11 := .close 19 0x308553a450838053543153803150853053a84385a35454313180438581525380825021505410
private theorem box36653_11_gram539_checked : box36653_11_gram539.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram537_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram539_run (by decide +kernel)

def box36653_11_gram537 : Tree 11 := .split 1 0x53a8 0 5 (124518222493661) box36653_11_gram538 box36653_11_gram539
private theorem box36653_11_gram537_checked : box36653_11_gram537.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram536_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram537_run box36653_11_gram537_left_eq box36653_11_gram537_right_eq box36653_11_gram538_checked box36653_11_gram539_checked

private def box36653_11_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram536_right.bind (run row36653Orientation.signs 8 0xa054a0434051504154a043805410a043a0524051504154a8a3854385a2855380))).map Grid.toRows)
private def box36653_11_gram540_run0 : Option (Grid 11) := box36653_11_gram540_run0Rows.map Grid.ofRows
private theorem box36653_11_gram540_run0_eq : (box36653_11_gram536_right.bind (run row36653Orientation.signs 8 0xa054a0434051504154a043805410a043a0524051504154a8a3854385a2855380)) = box36653_11_gram540_run0 := by decide +kernel

private def box36653_11_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram540_run0.bind (run row36653Orientation.signs 8 0xa054a0434051504154a043805410a043))).map Grid.toRows)
private def box36653_11_gram540_run8 : Option (Grid 11) := box36653_11_gram540_run8Rows.map Grid.ofRows
private theorem box36653_11_gram540_run8_eq : (box36653_11_gram540_run0.bind (run row36653Orientation.signs 8 0xa054a0434051504154a043805410a043)) = box36653_11_gram540_run8 := by decide +kernel

private theorem box36653_11_gram540_run : box36653_11_gram536_right.bind (run row36653Orientation.signs 16 0xa054a0434051504154a043805410a043a0524051504154a8a3854385a2855380) = box36653_11_gram540_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa054a0434051504154a043805410a043a0524051504154a8a3854385a2855380 box36653_11_gram540_run0_eq (box36653_11_gram540_run8_eq)

def box36653_11_gram540 : Tree 11 := .close 16 0xa054a0434051504154a043805410a043a0524051504154a8a3854385a2855380
private theorem box36653_11_gram540_checked : box36653_11_gram540.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram536_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram540_run (by decide +kernel)

def box36653_11_gram536 : Tree 11 := .split 6 0xa38443805310408343803180 5 8 (-24707699522149) box36653_11_gram537 box36653_11_gram540
private theorem box36653_11_gram536_checked : box36653_11_gram536.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram535_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram536_run box36653_11_gram536_left_eq box36653_11_gram536_right_eq box36653_11_gram537_checked box36653_11_gram540_checked

private def box36653_11_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram535_right.bind (run row36653Orientation.signs 8 0x40834385541040834385541040834380408343805360326061205310608340836582318081308210))).map Grid.toRows)
private def box36653_11_gram541_run0 : Option (Grid 11) := box36653_11_gram541_run0Rows.map Grid.ofRows
private theorem box36653_11_gram541_run0_eq : (box36653_11_gram535_right.bind (run row36653Orientation.signs 8 0x40834385541040834385541040834380408343805360326061205310608340836582318081308210)) = box36653_11_gram541_run0 := by decide +kernel

private def box36653_11_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram541_run0.bind (run row36653Orientation.signs 8 0x408343855410408343855410408343804083438053603260))).map Grid.toRows)
private def box36653_11_gram541_run8 : Option (Grid 11) := box36653_11_gram541_run8Rows.map Grid.ofRows
private theorem box36653_11_gram541_run8_eq : (box36653_11_gram541_run0.bind (run row36653Orientation.signs 8 0x408343855410408343855410408343804083438053603260)) = box36653_11_gram541_run8 := by decide +kernel

private def box36653_11_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram541_run8.bind (run row36653Orientation.signs 4 0x4083438554104083))).map Grid.toRows)
private def box36653_11_gram541_run16 : Option (Grid 11) := box36653_11_gram541_run16Rows.map Grid.ofRows
private theorem box36653_11_gram541_run16_eq : (box36653_11_gram541_run8.bind (run row36653Orientation.signs 4 0x4083438554104083)) = box36653_11_gram541_run16 := by decide +kernel

private theorem box36653_11_gram541_run : box36653_11_gram535_right.bind (run row36653Orientation.signs 20 0x40834385541040834385541040834380408343805360326061205310608340836582318081308210) = box36653_11_gram541_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x40834385541040834385541040834380408343805360326061205310608340836582318081308210 box36653_11_gram541_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x408343855410408343855410408343804083438053603260 box36653_11_gram541_run8_eq (box36653_11_gram541_run16_eq))

private def box36653_11_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram541_run16 0 0 5 8 (-24707699522149) false).map Grid.toRows)
private def box36653_11_gram541_left : Option (Grid 11) := box36653_11_gram541_leftRows.map Grid.ofRows
private theorem box36653_11_gram541_left_eq : splitChild? row36653Orientation.signs box36653_11_gram541_run16 0 0 5 8 (-24707699522149) false = box36653_11_gram541_left := by decide +kernel

private def box36653_11_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram541_run16 0 0 5 8 (-24707699522149) true).map Grid.toRows)
private def box36653_11_gram541_right : Option (Grid 11) := box36653_11_gram541_rightRows.map Grid.ofRows
private theorem box36653_11_gram541_right_eq : splitChild? row36653Orientation.signs box36653_11_gram541_run16 0 0 5 8 (-24707699522149) true = box36653_11_gram541_right := by decide +kernel

private def box36653_11_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram541_left.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a354508364536143543153608230421053a8438532856184a354645365435431536053a84385a38465825410))).map Grid.toRows)
private def box36653_11_gram542_run0 : Option (Grid 11) := box36653_11_gram542_run0Rows.map Grid.ofRows
private theorem box36653_11_gram542_run0_eq : (box36653_11_gram541_left.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a354508364536143543153608230421053a8438532856184a354645365435431536053a84385a38465825410)) = box36653_11_gram542_run0 := by decide +kernel

private def box36653_11_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram542_run0.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a354508364536143543153608230421053a8438532856184a3546453))).map Grid.toRows)
private def box36653_11_gram542_run8 : Option (Grid 11) := box36653_11_gram542_run8Rows.map Grid.ofRows
private theorem box36653_11_gram542_run8_eq : (box36653_11_gram542_run0.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a354508364536143543153608230421053a8438532856184a3546453)) = box36653_11_gram542_run8 := by decide +kernel

private def box36653_11_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram542_run8.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a35450836453614354315360))).map Grid.toRows)
private def box36653_11_gram542_run16 : Option (Grid 11) := box36653_11_gram542_run16Rows.map Grid.ofRows
private theorem box36653_11_gram542_run16_eq : (box36653_11_gram542_run8.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a35450836453614354315360)) = box36653_11_gram542_run16 := by decide +kernel

private def box36653_11_gram542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram542_run16.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a764854385))).map Grid.toRows)
private def box36653_11_gram542_run24 : Option (Grid 11) := box36653_11_gram542_run24Rows.map Grid.ofRows
private theorem box36653_11_gram542_run24_eq : (box36653_11_gram542_run16.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a764854385)) = box36653_11_gram542_run24 := by decide +kernel

private def box36653_11_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram542_run24.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431))).map Grid.toRows)
private def box36653_11_gram542_run32 : Option (Grid 11) := box36653_11_gram542_run32Rows.map Grid.ofRows
private theorem box36653_11_gram542_run32_eq : (box36653_11_gram542_run24.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431)) = box36653_11_gram542_run32 := by decide +kernel

private def box36653_11_gram542_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram542_run32.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a498645083))).map Grid.toRows)
private def box36653_11_gram542_run40 : Option (Grid 11) := box36653_11_gram542_run40Rows.map Grid.ofRows
private theorem box36653_11_gram542_run40_eq : (box36653_11_gram542_run32.bind (run row36653Orientation.signs 8 0x854254313160635061506520429643859285428595a453a498645083)) = box36653_11_gram542_run40 := by decide +kernel

private def box36653_11_gram542_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram542_run40.bind (run row36653Orientation.signs 6 0x854254313160635061506520))).map Grid.toRows)
private def box36653_11_gram542_run48 : Option (Grid 11) := box36653_11_gram542_run48Rows.map Grid.ofRows
private theorem box36653_11_gram542_run48_eq : (box36653_11_gram542_run40.bind (run row36653Orientation.signs 6 0x854254313160635061506520)) = box36653_11_gram542_run48 := by decide +kernel

private theorem box36653_11_gram542_run : box36653_11_gram541_left.bind (run row36653Orientation.signs 54 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a354508364536143543153608230421053a8438532856184a354645365435431536053a84385a38465825410) = box36653_11_gram542_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a354508364536143543153608230421053a8438532856184a354645365435431536053a84385a38465825410 box36653_11_gram542_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a354508364536143543153608230421053a8438532856184a3546453 box36653_11_gram542_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a35450836453614354315360 box36653_11_gram542_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a764854385 box36653_11_gram542_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431 box36653_11_gram542_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x854254313160635061506520429643859285428595a453a498645083 box36653_11_gram542_run40_eq (box36653_11_gram542_run48_eq))))))

def box36653_11_gram542 : Tree 11 := .close 54 0x854254313160635061506520429643859285428595a453a49864508395635463645365436143658260525431316065308230532053a893a76485438532856584a354508364536143543153608230421053a8438532856184a354645365435431536053a84385a38465825410
private theorem box36653_11_gram542_checked : box36653_11_gram542.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram541_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram542_run (by decide +kernel)

private def box36653_11_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram541_right.bind (run row36653Orientation.signs 8 0x65406520541040a8a0436043a0524051504154a8a3854385a28553805410))).map Grid.toRows)
private def box36653_11_gram543_run0 : Option (Grid 11) := box36653_11_gram543_run0Rows.map Grid.ofRows
private theorem box36653_11_gram543_run0_eq : (box36653_11_gram541_right.bind (run row36653Orientation.signs 8 0x65406520541040a8a0436043a0524051504154a8a3854385a28553805410)) = box36653_11_gram543_run0 := by decide +kernel

private def box36653_11_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram543_run0.bind (run row36653Orientation.signs 7 0x65406520541040a8a0436043a052))).map Grid.toRows)
private def box36653_11_gram543_run8 : Option (Grid 11) := box36653_11_gram543_run8Rows.map Grid.ofRows
private theorem box36653_11_gram543_run8_eq : (box36653_11_gram543_run0.bind (run row36653Orientation.signs 7 0x65406520541040a8a0436043a052)) = box36653_11_gram543_run8 := by decide +kernel

private theorem box36653_11_gram543_run : box36653_11_gram541_right.bind (run row36653Orientation.signs 15 0x65406520541040a8a0436043a0524051504154a8a3854385a28553805410) = box36653_11_gram543_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x65406520541040a8a0436043a0524051504154a8a3854385a28553805410 box36653_11_gram543_run0_eq (box36653_11_gram543_run8_eq)

def box36653_11_gram543 : Tree 11 := .close 15 0x65406520541040a8a0436043a0524051504154a8a3854385a28553805410
private theorem box36653_11_gram543_checked : box36653_11_gram543.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram541_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram543_run (by decide +kernel)

def box36653_11_gram541 : Tree 11 := .split 20 0x40834385541040834385541040834380408343805360326061205310608340836582318081308210 5 8 (-24707699522149) box36653_11_gram542 box36653_11_gram543
private theorem box36653_11_gram541_checked : box36653_11_gram541.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram535_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram541_run box36653_11_gram541_left_eq box36653_11_gram541_right_eq box36653_11_gram542_checked box36653_11_gram543_checked

def box36653_11_gram535 : Tree 11 := .split 1 0x53a8 0 8 (174423483979417) box36653_11_gram536 box36653_11_gram541
private theorem box36653_11_gram535_checked : box36653_11_gram535.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram523_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram535_run box36653_11_gram535_left_eq box36653_11_gram535_right_eq box36653_11_gram536_checked box36653_11_gram541_checked

def box36653_11_gram523 : Tree 11 := .split 1 0x8130 5 8 (-49660330265027) box36653_11_gram524 box36653_11_gram535
private theorem box36653_11_gram523_checked : box36653_11_gram523.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram487_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram523_run box36653_11_gram523_left_eq box36653_11_gram523_right_eq box36653_11_gram524_checked box36653_11_gram535_checked

def box36653_11_gram487 : Tree 11 := .split 2 0x21505320 0 8 (149470853236539) box36653_11_gram488 box36653_11_gram523
theorem box36653_11_gram487_checked : box36653_11_gram487.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram486_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram487_run box36653_11_gram487_left_eq box36653_11_gram487_right_eq box36653_11_gram488_checked box36653_11_gram523_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
