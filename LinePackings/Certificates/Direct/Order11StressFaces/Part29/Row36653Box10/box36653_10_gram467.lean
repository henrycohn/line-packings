module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_10_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram466_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
private def box36653_10_gram467_run0 : Option (Grid 11) := box36653_10_gram467_run0Rows.map Grid.ofRows
private theorem box36653_10_gram467_run0_eq : (box36653_10_gram466_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_10_gram467_run0 := by decide +kernel

private theorem box36653_10_gram467_run : box36653_10_gram466_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_10_gram467_run0 :=
  box36653_10_gram467_run0_eq

private def box36653_10_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram467_run0 0 0 0 8 (148844954453673) false).map Grid.toRows)
private def box36653_10_gram467_left : Option (Grid 11) := box36653_10_gram467_leftRows.map Grid.ofRows
private theorem box36653_10_gram467_left_eq : splitChild? row36653Orientation.signs box36653_10_gram467_run0 0 0 0 8 (148844954453673) false = box36653_10_gram467_left := by decide +kernel

private def box36653_10_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram467_run0 0 0 0 8 (148844954453673) true).map Grid.toRows)
private def box36653_10_gram467_right : Option (Grid 11) := box36653_10_gram467_rightRows.map Grid.ofRows
private theorem box36653_10_gram467_right_eq : splitChild? row36653Orientation.signs box36653_10_gram467_run0 0 0 0 8 (148844954453673) true = box36653_10_gram467_right := by decide +kernel

private def box36653_10_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram467_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_10_gram468_run0 : Option (Grid 11) := box36653_10_gram468_run0Rows.map Grid.ofRows
private theorem box36653_10_gram468_run0_eq : (box36653_10_gram467_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_10_gram468_run0 := by decide +kernel

private theorem box36653_10_gram468_run : box36653_10_gram467_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_10_gram468_run0 :=
  box36653_10_gram468_run0_eq

private def box36653_10_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram468_run0 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram468_left : Option (Grid 11) := box36653_10_gram468_leftRows.map Grid.ofRows
private theorem box36653_10_gram468_left_eq : splitChild? row36653Orientation.signs box36653_10_gram468_run0 0 0 5 8 (-48642364048421) false = box36653_10_gram468_left := by decide +kernel

private def box36653_10_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram468_run0 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram468_right : Option (Grid 11) := box36653_10_gram468_rightRows.map Grid.ofRows
private theorem box36653_10_gram468_right_eq : splitChild? row36653Orientation.signs box36653_10_gram468_run0 0 0 5 8 (-48642364048421) true = box36653_10_gram468_right := by decide +kernel

private theorem box36653_10_gram469_run : box36653_10_gram468_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram468_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram468_left

private def box36653_10_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram468_left 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram469_left : Option (Grid 11) := box36653_10_gram469_leftRows.map Grid.ofRows
private theorem box36653_10_gram469_left_eq : splitChild? row36653Orientation.signs box36653_10_gram468_left 0 0 0 5 (123794306852360) false = box36653_10_gram469_left := by decide +kernel

private def box36653_10_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram468_left 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram469_right : Option (Grid 11) := box36653_10_gram469_rightRows.map Grid.ofRows
private theorem box36653_10_gram469_right_eq : splitChild? row36653Orientation.signs box36653_10_gram468_left 0 0 0 5 (123794306852360) true = box36653_10_gram469_right := by decide +kernel

private theorem box36653_10_gram470_run : box36653_10_gram469_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram469_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram469_left

private def box36653_10_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram469_left 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram470_left : Option (Grid 11) := box36653_10_gram470_leftRows.map Grid.ofRows
private theorem box36653_10_gram470_left_eq : splitChild? row36653Orientation.signs box36653_10_gram469_left 0 0 0 8 (123794306852360) false = box36653_10_gram470_left := by decide +kernel

private def box36653_10_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram469_left 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram470_right : Option (Grid 11) := box36653_10_gram470_rightRows.map Grid.ofRows
private theorem box36653_10_gram470_right_eq : splitChild? row36653Orientation.signs box36653_10_gram469_left 0 0 0 8 (123794306852360) true = box36653_10_gram470_right := by decide +kernel

private def box36653_10_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram470_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_10_gram471_run0 : Option (Grid 11) := box36653_10_gram471_run0Rows.map Grid.ofRows
private theorem box36653_10_gram471_run0_eq : (box36653_10_gram470_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_10_gram471_run0 := by decide +kernel

private theorem box36653_10_gram471_run : box36653_10_gram470_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_10_gram471_run0 :=
  box36653_10_gram471_run0_eq

private def box36653_10_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram471_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram471_left : Option (Grid 11) := box36653_10_gram471_leftRows.map Grid.ofRows
private theorem box36653_10_gram471_left_eq : splitChild? row36653Orientation.signs box36653_10_gram471_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram471_left := by decide +kernel

private def box36653_10_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram471_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram471_right : Option (Grid 11) := box36653_10_gram471_rightRows.map Grid.ofRows
private theorem box36653_10_gram471_right_eq : splitChild? row36653Orientation.signs box36653_10_gram471_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram471_right := by decide +kernel

private def box36653_10_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram471_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_10_gram472_run0 : Option (Grid 11) := box36653_10_gram472_run0Rows.map Grid.ofRows
private theorem box36653_10_gram472_run0_eq : (box36653_10_gram471_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250)) = box36653_10_gram472_run0 := by decide +kernel

private theorem box36653_10_gram472_run : box36653_10_gram471_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250) = box36653_10_gram472_run0 :=
  box36653_10_gram472_run0_eq

def box36653_10_gram472 : Tree 11 := .close 7 0xa083a350a085a052a28553808250
private theorem box36653_10_gram472_checked : box36653_10_gram472.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram471_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram472_run (by decide +kernel)

private def box36653_10_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram471_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_10_gram473_run0 : Option (Grid 11) := box36653_10_gram473_run0Rows.map Grid.ofRows
private theorem box36653_10_gram473_run0_eq : (box36653_10_gram471_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_10_gram473_run0 := by decide +kernel

private theorem box36653_10_gram473_run : box36653_10_gram471_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_10_gram473_run0 :=
  box36653_10_gram473_run0_eq

def box36653_10_gram473 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_10_gram473_checked : box36653_10_gram473.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram471_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram473_run (by decide +kernel)

def box36653_10_gram471 : Tree 11 := .split 3 0x531031808150 5 8 (-73693011649734) box36653_10_gram472 box36653_10_gram473
private theorem box36653_10_gram471_checked : box36653_10_gram471.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram470_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram471_run box36653_10_gram471_left_eq box36653_10_gram471_right_eq box36653_10_gram472_checked box36653_10_gram473_checked

private def box36653_10_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram470_right.bind (run row36653Orientation.signs 3 0x531040833180))).map Grid.toRows)
private def box36653_10_gram474_run0 : Option (Grid 11) := box36653_10_gram474_run0Rows.map Grid.ofRows
private theorem box36653_10_gram474_run0_eq : (box36653_10_gram470_right.bind (run row36653Orientation.signs 3 0x531040833180)) = box36653_10_gram474_run0 := by decide +kernel

private theorem box36653_10_gram474_run : box36653_10_gram470_right.bind (run row36653Orientation.signs 3 0x531040833180) = box36653_10_gram474_run0 :=
  box36653_10_gram474_run0_eq

private def box36653_10_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram474_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram474_left : Option (Grid 11) := box36653_10_gram474_leftRows.map Grid.ofRows
private theorem box36653_10_gram474_left_eq : splitChild? row36653Orientation.signs box36653_10_gram474_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram474_left := by decide +kernel

private def box36653_10_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram474_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram474_right : Option (Grid 11) := box36653_10_gram474_rightRows.map Grid.ofRows
private theorem box36653_10_gram474_right_eq : splitChild? row36653Orientation.signs box36653_10_gram474_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram474_right := by decide +kernel

private def box36653_10_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram474_left.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538053a8a185a321318081502150a2855083821053a8a185a384438040518150215050835380531053a831808150))).map Grid.toRows)
private def box36653_10_gram475_run0 : Option (Grid 11) := box36653_10_gram475_run0Rows.map Grid.ofRows
private theorem box36653_10_gram475_run0_eq : (box36653_10_gram474_left.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538053a8a185a321318081502150a2855083821053a8a185a384438040518150215050835380531053a831808150)) = box36653_10_gram475_run0 := by decide +kernel

private def box36653_10_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram475_run0.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538053a8a185a321318081502150a2855083821053a8a185a38443804051))).map Grid.toRows)
private def box36653_10_gram475_run8 : Option (Grid 11) := box36653_10_gram475_run8Rows.map Grid.ofRows
private theorem box36653_10_gram475_run8_eq : (box36653_10_gram475_run0.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538053a8a185a321318081502150a2855083821053a8a185a38443804051)) = box36653_10_gram475_run8 := by decide +kernel

private def box36653_10_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram475_run8.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538053a8a185a321318081502150))).map Grid.toRows)
private def box36653_10_gram475_run16 : Option (Grid 11) := box36653_10_gram475_run16Rows.map Grid.ofRows
private theorem box36653_10_gram475_run16_eq : (box36653_10_gram475_run8.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538053a8a185a321318081502150)) = box36653_10_gram475_run16 := by decide +kernel

private def box36653_10_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram475_run16.bind (run row36653Orientation.signs 4 0x8350853053a85083))).map Grid.toRows)
private def box36653_10_gram475_run24 : Option (Grid 11) := box36653_10_gram475_run24Rows.map Grid.ofRows
private theorem box36653_10_gram475_run24_eq : (box36653_10_gram475_run16.bind (run row36653Orientation.signs 4 0x8350853053a85083)) = box36653_10_gram475_run24 := by decide +kernel

private theorem box36653_10_gram475_run : box36653_10_gram474_left.bind (run row36653Orientation.signs 28 0x8350853053a85083a321538053a8a185a321318081502150a2855083821053a8a185a384438040518150215050835380531053a831808150) = box36653_10_gram475_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x8350853053a85083a321538053a8a185a321318081502150a2855083821053a8a185a384438040518150215050835380531053a831808150 box36653_10_gram475_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x8350853053a85083a321538053a8a185a321318081502150a2855083821053a8a185a38443804051 box36653_10_gram475_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x8350853053a85083a321538053a8a185a321318081502150 box36653_10_gram475_run16_eq (box36653_10_gram475_run24_eq)))

def box36653_10_gram475 : Tree 11 := .close 28 0x8350853053a85083a321538053a8a185a321318081502150a2855083821053a8a185a384438040518150215050835380531053a831808150
private theorem box36653_10_gram475_checked : box36653_10_gram475.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram474_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram475_run (by decide +kernel)

private def box36653_10_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram474_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_10_gram476_run0 : Option (Grid 11) := box36653_10_gram476_run0Rows.map Grid.ofRows
private theorem box36653_10_gram476_run0_eq : (box36653_10_gram474_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_10_gram476_run0 := by decide +kernel

private theorem box36653_10_gram476_run : box36653_10_gram474_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_10_gram476_run0 :=
  box36653_10_gram476_run0_eq

def box36653_10_gram476 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_10_gram476_checked : box36653_10_gram476.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram474_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram476_run (by decide +kernel)

def box36653_10_gram474 : Tree 11 := .split 3 0x531040833180 5 8 (-73693011649734) box36653_10_gram475 box36653_10_gram476
private theorem box36653_10_gram474_checked : box36653_10_gram474.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram470_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram474_run box36653_10_gram474_left_eq box36653_10_gram474_right_eq box36653_10_gram475_checked box36653_10_gram476_checked

def box36653_10_gram470 : Tree 11 := .split 0 0x0 0 8 (123794306852360) box36653_10_gram471 box36653_10_gram474
private theorem box36653_10_gram470_checked : box36653_10_gram470.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram469_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram470_run box36653_10_gram470_left_eq box36653_10_gram470_right_eq box36653_10_gram471_checked box36653_10_gram474_checked

private def box36653_10_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram469_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_10_gram477_run0 : Option (Grid 11) := box36653_10_gram477_run0Rows.map Grid.ofRows
private theorem box36653_10_gram477_run0_eq : (box36653_10_gram469_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_10_gram477_run0 := by decide +kernel

private theorem box36653_10_gram477_run : box36653_10_gram469_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_10_gram477_run0 :=
  box36653_10_gram477_run0_eq

private def box36653_10_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram477_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram477_left : Option (Grid 11) := box36653_10_gram477_leftRows.map Grid.ofRows
private theorem box36653_10_gram477_left_eq : splitChild? row36653Orientation.signs box36653_10_gram477_run0 0 0 0 8 (123794306852360) false = box36653_10_gram477_left := by decide +kernel

private def box36653_10_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram477_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram477_right : Option (Grid 11) := box36653_10_gram477_rightRows.map Grid.ofRows
private theorem box36653_10_gram477_right_eq : splitChild? row36653Orientation.signs box36653_10_gram477_run0 0 0 0 8 (123794306852360) true = box36653_10_gram477_right := by decide +kernel

private def box36653_10_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram477_left.bind (run row36653Orientation.signs 4 0xa083531031808150))).map Grid.toRows)
private def box36653_10_gram478_run0 : Option (Grid 11) := box36653_10_gram478_run0Rows.map Grid.ofRows
private theorem box36653_10_gram478_run0_eq : (box36653_10_gram477_left.bind (run row36653Orientation.signs 4 0xa083531031808150)) = box36653_10_gram478_run0 := by decide +kernel

private theorem box36653_10_gram478_run : box36653_10_gram477_left.bind (run row36653Orientation.signs 4 0xa083531031808150) = box36653_10_gram478_run0 :=
  box36653_10_gram478_run0_eq

private def box36653_10_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram478_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram478_left : Option (Grid 11) := box36653_10_gram478_leftRows.map Grid.ofRows
private theorem box36653_10_gram478_left_eq : splitChild? row36653Orientation.signs box36653_10_gram478_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram478_left := by decide +kernel

private def box36653_10_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram478_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram478_right : Option (Grid 11) := box36653_10_gram478_rightRows.map Grid.ofRows
private theorem box36653_10_gram478_right_eq : splitChild? row36653Orientation.signs box36653_10_gram478_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram478_right := by decide +kernel

private def box36653_10_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram478_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_10_gram479_run0 : Option (Grid 11) := box36653_10_gram479_run0Rows.map Grid.ofRows
private theorem box36653_10_gram479_run0_eq : (box36653_10_gram478_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_10_gram479_run0 := by decide +kernel

private theorem box36653_10_gram479_run : box36653_10_gram478_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_10_gram479_run0 :=
  box36653_10_gram479_run0_eq

private def box36653_10_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram479_run0 0 0 0 5 (136319630653016) false).map Grid.toRows)
private def box36653_10_gram479_left : Option (Grid 11) := box36653_10_gram479_leftRows.map Grid.ofRows
private theorem box36653_10_gram479_left_eq : splitChild? row36653Orientation.signs box36653_10_gram479_run0 0 0 0 5 (136319630653016) false = box36653_10_gram479_left := by decide +kernel

private def box36653_10_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram479_run0 0 0 0 5 (136319630653016) true).map Grid.toRows)
private def box36653_10_gram479_right : Option (Grid 11) := box36653_10_gram479_rightRows.map Grid.ofRows
private theorem box36653_10_gram479_right_eq : splitChild? row36653Orientation.signs box36653_10_gram479_run0 0 0 0 5 (136319630653016) true = box36653_10_gram479_right := by decide +kernel

private def box36653_10_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram479_left.bind (run row36653Orientation.signs 5 0xa083a350a085a0525380))).map Grid.toRows)
private def box36653_10_gram480_run0 : Option (Grid 11) := box36653_10_gram480_run0Rows.map Grid.ofRows
private theorem box36653_10_gram480_run0_eq : (box36653_10_gram479_left.bind (run row36653Orientation.signs 5 0xa083a350a085a0525380)) = box36653_10_gram480_run0 := by decide +kernel

private theorem box36653_10_gram480_run : box36653_10_gram479_left.bind (run row36653Orientation.signs 5 0xa083a350a085a0525380) = box36653_10_gram480_run0 :=
  box36653_10_gram480_run0_eq

def box36653_10_gram480 : Tree 11 := .close 5 0xa083a350a085a0525380
private theorem box36653_10_gram480_checked : box36653_10_gram480.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram479_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram480_run (by decide +kernel)

private def box36653_10_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram479_right.bind (run row36653Orientation.signs 8 0xa083a340a085a384a0524380a28540518250))).map Grid.toRows)
private def box36653_10_gram481_run0 : Option (Grid 11) := box36653_10_gram481_run0Rows.map Grid.ofRows
private theorem box36653_10_gram481_run0_eq : (box36653_10_gram479_right.bind (run row36653Orientation.signs 8 0xa083a340a085a384a0524380a28540518250)) = box36653_10_gram481_run0 := by decide +kernel

private def box36653_10_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram481_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram481_run8 : Option (Grid 11) := box36653_10_gram481_run8Rows.map Grid.ofRows
private theorem box36653_10_gram481_run8_eq : (box36653_10_gram481_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram481_run8 := by decide +kernel

private theorem box36653_10_gram481_run : box36653_10_gram479_right.bind (run row36653Orientation.signs 9 0xa083a340a085a384a0524380a28540518250) = box36653_10_gram481_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a085a384a0524380a28540518250 box36653_10_gram481_run0_eq (box36653_10_gram481_run8_eq)

def box36653_10_gram481 : Tree 11 := .close 9 0xa083a340a085a384a0524380a28540518250
private theorem box36653_10_gram481_checked : box36653_10_gram481.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram479_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram481_run (by decide +kernel)

def box36653_10_gram479 : Tree 11 := .split 2 0xa2858250 0 5 (136319630653016) box36653_10_gram480 box36653_10_gram481
private theorem box36653_10_gram479_checked : box36653_10_gram479.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram478_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram479_run box36653_10_gram479_left_eq box36653_10_gram479_right_eq box36653_10_gram480_checked box36653_10_gram481_checked

private def box36653_10_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram478_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a083a350a085a0524380a28553808250))).map Grid.toRows)
private def box36653_10_gram482_run0 : Option (Grid 11) := box36653_10_gram482_run0Rows.map Grid.ofRows
private theorem box36653_10_gram482_run0_eq : (box36653_10_gram478_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a083a350a085a0524380a28553808250)) = box36653_10_gram482_run0 := by decide +kernel

private def box36653_10_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram482_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340))).map Grid.toRows)
private def box36653_10_gram482_run8 : Option (Grid 11) := box36653_10_gram482_run8Rows.map Grid.ofRows
private theorem box36653_10_gram482_run8_eq : (box36653_10_gram482_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340)) = box36653_10_gram482_run8 := by decide +kernel

private theorem box36653_10_gram482_run : box36653_10_gram478_right.bind (run row36653Orientation.signs 11 0x80a5a083a340a083a350a085a0524380a28553808250) = box36653_10_gram482_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a340a083a350a085a0524380a28553808250 box36653_10_gram482_run0_eq (box36653_10_gram482_run8_eq)

def box36653_10_gram482 : Tree 11 := .close 11 0x80a5a083a340a083a350a085a0524380a28553808250
private theorem box36653_10_gram482_checked : box36653_10_gram482.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram478_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram482_run (by decide +kernel)

def box36653_10_gram478 : Tree 11 := .split 4 0xa083531031808150 5 8 (-73693011649734) box36653_10_gram479 box36653_10_gram482
private theorem box36653_10_gram478_checked : box36653_10_gram478.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram477_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram478_run box36653_10_gram478_left_eq box36653_10_gram478_right_eq box36653_10_gram479_checked box36653_10_gram482_checked

private def box36653_10_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram477_right.bind (run row36653Orientation.signs 8 0x5320a384648343803260321040833180))).map Grid.toRows)
private def box36653_10_gram483_run0 : Option (Grid 11) := box36653_10_gram483_run0Rows.map Grid.ofRows
private theorem box36653_10_gram483_run0_eq : (box36653_10_gram477_right.bind (run row36653Orientation.signs 8 0x5320a384648343803260321040833180)) = box36653_10_gram483_run0 := by decide +kernel

private theorem box36653_10_gram483_run : box36653_10_gram477_right.bind (run row36653Orientation.signs 8 0x5320a384648343803260321040833180) = box36653_10_gram483_run0 :=
  box36653_10_gram483_run0_eq

private def box36653_10_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram483_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram483_left : Option (Grid 11) := box36653_10_gram483_leftRows.map Grid.ofRows
private theorem box36653_10_gram483_left_eq : splitChild? row36653Orientation.signs box36653_10_gram483_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram483_left := by decide +kernel

private def box36653_10_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram483_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram483_right : Option (Grid 11) := box36653_10_gram483_rightRows.map Grid.ofRows
private theorem box36653_10_gram483_right_eq : splitChild? row36653Orientation.signs box36653_10_gram483_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram483_right := by decide +kernel

private def box36653_10_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram483_left.bind (run row36653Orientation.signs 3 0x321031808150))).map Grid.toRows)
private def box36653_10_gram484_run0 : Option (Grid 11) := box36653_10_gram484_run0Rows.map Grid.ofRows
private theorem box36653_10_gram484_run0_eq : (box36653_10_gram483_left.bind (run row36653Orientation.signs 3 0x321031808150)) = box36653_10_gram484_run0 := by decide +kernel

private theorem box36653_10_gram484_run : box36653_10_gram483_left.bind (run row36653Orientation.signs 3 0x321031808150) = box36653_10_gram484_run0 :=
  box36653_10_gram484_run0_eq

private def box36653_10_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram484_run0 0 0 0 5 (136319630653016) false).map Grid.toRows)
private def box36653_10_gram484_left : Option (Grid 11) := box36653_10_gram484_leftRows.map Grid.ofRows
private theorem box36653_10_gram484_left_eq : splitChild? row36653Orientation.signs box36653_10_gram484_run0 0 0 0 5 (136319630653016) false = box36653_10_gram484_left := by decide +kernel

private def box36653_10_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram484_run0 0 0 0 5 (136319630653016) true).map Grid.toRows)
private def box36653_10_gram484_right : Option (Grid 11) := box36653_10_gram484_rightRows.map Grid.ofRows
private theorem box36653_10_gram484_right_eq : splitChild? row36653Orientation.signs box36653_10_gram484_run0 0 0 0 5 (136319630653016) true = box36653_10_gram484_right := by decide +kernel

private def box36653_10_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram484_left.bind (run row36653Orientation.signs 8 0x853053a8a342538042104286a28582505320))).map Grid.toRows)
private def box36653_10_gram485_run0 : Option (Grid 11) := box36653_10_gram485_run0Rows.map Grid.ofRows
private theorem box36653_10_gram485_run0_eq : (box36653_10_gram484_left.bind (run row36653Orientation.signs 8 0x853053a8a342538042104286a28582505320)) = box36653_10_gram485_run0 := by decide +kernel

private def box36653_10_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram485_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_10_gram485_run8 : Option (Grid 11) := box36653_10_gram485_run8Rows.map Grid.ofRows
private theorem box36653_10_gram485_run8_eq : (box36653_10_gram485_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_10_gram485_run8 := by decide +kernel

private theorem box36653_10_gram485_run : box36653_10_gram484_left.bind (run row36653Orientation.signs 9 0x853053a8a342538042104286a28582505320) = box36653_10_gram485_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a342538042104286a28582505320 box36653_10_gram485_run0_eq (box36653_10_gram485_run8_eq)

def box36653_10_gram485 : Tree 11 := .close 9 0x853053a8a342538042104286a28582505320
private theorem box36653_10_gram485_checked : box36653_10_gram485.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram484_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram485_run (by decide +kernel)

private def box36653_10_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram484_right.bind (run row36653Orientation.signs 8 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a3426431538043805320612031208210421032104286a285a185618440513180825081502150))).map Grid.toRows)
private def box36653_10_gram486_run0 : Option (Grid 11) := box36653_10_gram486_run0Rows.map Grid.ofRows
private theorem box36653_10_gram486_run0_eq : (box36653_10_gram484_right.bind (run row36653Orientation.signs 8 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a3426431538043805320612031208210421032104286a285a185618440513180825081502150)) = box36653_10_gram486_run0 := by decide +kernel

private def box36653_10_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram486_run0.bind (run row36653Orientation.signs 8 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a3426431538043805320612031208210421032104286))).map Grid.toRows)
private def box36653_10_gram486_run8 : Option (Grid 11) := box36653_10_gram486_run8Rows.map Grid.ofRows
private theorem box36653_10_gram486_run8_eq : (box36653_10_gram486_run0.bind (run row36653Orientation.signs 8 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a3426431538043805320612031208210421032104286)) = box36653_10_gram486_run8 := by decide +kernel

private def box36653_10_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram486_run8.bind (run row36653Orientation.signs 8 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a34264315380))).map Grid.toRows)
private def box36653_10_gram486_run16 : Option (Grid 11) := box36653_10_gram486_run16Rows.map Grid.ofRows
private theorem box36653_10_gram486_run16_eq : (box36653_10_gram486_run8.bind (run row36653Orientation.signs 8 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a34264315380)) = box36653_10_gram486_run16 := by decide +kernel

private def box36653_10_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram486_run16.bind (run row36653Orientation.signs 8 0x408680a540a5a085a054a0836453605265315431a3213150a120))).map Grid.toRows)
private def box36653_10_gram486_run24 : Option (Grid 11) := box36653_10_gram486_run24Rows.map Grid.ofRows
private theorem box36653_10_gram486_run24_eq : (box36653_10_gram486_run16.bind (run row36653Orientation.signs 8 0x408680a540a5a085a054a0836453605265315431a3213150a120)) = box36653_10_gram486_run24 := by decide +kernel

private def box36653_10_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram486_run24.bind (run row36653Orientation.signs 5 0x408680a540a5a085a054))).map Grid.toRows)
private def box36653_10_gram486_run32 : Option (Grid 11) := box36653_10_gram486_run32Rows.map Grid.ofRows
private theorem box36653_10_gram486_run32_eq : (box36653_10_gram486_run24.bind (run row36653Orientation.signs 5 0x408680a540a5a085a054)) = box36653_10_gram486_run32 := by decide +kernel

private theorem box36653_10_gram486_run : box36653_10_gram484_right.bind (run row36653Orientation.signs 37 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a3426431538043805320612031208210421032104286a285a185618440513180825081502150) = box36653_10_gram486_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a3426431538043805320612031208210421032104286a285a185618440513180825081502150 box36653_10_gram486_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a3426431538043805320612031208210421032104286 box36653_10_gram486_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a34264315380 box36653_10_gram486_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x408680a540a5a085a054a0836453605265315431a3213150a120 box36653_10_gram486_run24_eq (box36653_10_gram486_run32_eq))))

def box36653_10_gram486 : Tree 11 := .close 37 0x408680a540a5a085a054a0836453605265315431a3213150a12053a8a2856184a083a052a3426431538043805320612031208210421032104286a285a185618440513180825081502150
private theorem box36653_10_gram486_checked : box36653_10_gram486.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram484_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram486_run (by decide +kernel)

def box36653_10_gram484 : Tree 11 := .split 3 0x321031808150 0 5 (136319630653016) box36653_10_gram485 box36653_10_gram486
private theorem box36653_10_gram484_checked : box36653_10_gram484.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram483_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram484_run box36653_10_gram484_left_eq box36653_10_gram484_right_eq box36653_10_gram485_checked box36653_10_gram486_checked

private def box36653_10_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram483_right.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a340853053a85083a052a340a285a0834051538082505083a05253a8a28553808250))).map Grid.toRows)
private def box36653_10_gram487_run0 : Option (Grid 11) := box36653_10_gram487_run0Rows.map Grid.ofRows
private theorem box36653_10_gram487_run0_eq : (box36653_10_gram483_right.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a340853053a85083a052a340a285a0834051538082505083a05253a8a28553808250)) = box36653_10_gram487_run0 := by decide +kernel

private def box36653_10_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram487_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a340853053a85083a052a340a285a0834051))).map Grid.toRows)
private def box36653_10_gram487_run8 : Option (Grid 11) := box36653_10_gram487_run8Rows.map Grid.ofRows
private theorem box36653_10_gram487_run8_eq : (box36653_10_gram487_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a340853053a85083a052a340a285a0834051)) = box36653_10_gram487_run8 := by decide +kernel

private def box36653_10_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram487_run8.bind (run row36653Orientation.signs 5 0x80a5a085a0835083a340))).map Grid.toRows)
private def box36653_10_gram487_run16 : Option (Grid 11) := box36653_10_gram487_run16Rows.map Grid.ofRows
private theorem box36653_10_gram487_run16_eq : (box36653_10_gram487_run8.bind (run row36653Orientation.signs 5 0x80a5a085a0835083a340)) = box36653_10_gram487_run16 := by decide +kernel

private theorem box36653_10_gram487_run : box36653_10_gram483_right.bind (run row36653Orientation.signs 21 0x80a5a085a0835083a340853053a85083a052a340a285a0834051538082505083a05253a8a28553808250) = box36653_10_gram487_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x80a5a085a0835083a340853053a85083a052a340a285a0834051538082505083a05253a8a28553808250 box36653_10_gram487_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x80a5a085a0835083a340853053a85083a052a340a285a0834051 box36653_10_gram487_run8_eq (box36653_10_gram487_run16_eq))

def box36653_10_gram487 : Tree 11 := .close 21 0x80a5a085a0835083a340853053a85083a052a340a285a0834051538082505083a05253a8a28553808250
private theorem box36653_10_gram487_checked : box36653_10_gram487.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram483_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram487_run (by decide +kernel)

def box36653_10_gram483 : Tree 11 := .split 8 0x5320a384648343803260321040833180 5 8 (-73693011649734) box36653_10_gram484 box36653_10_gram487
private theorem box36653_10_gram483_checked : box36653_10_gram483.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram477_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram483_run box36653_10_gram483_left_eq box36653_10_gram483_right_eq box36653_10_gram484_checked box36653_10_gram487_checked

def box36653_10_gram477 : Tree 11 := .split 2 0x40512150 0 8 (123794306852360) box36653_10_gram478 box36653_10_gram483
private theorem box36653_10_gram477_checked : box36653_10_gram477.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram469_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram477_run box36653_10_gram477_left_eq box36653_10_gram477_right_eq box36653_10_gram478_checked box36653_10_gram483_checked

def box36653_10_gram469 : Tree 11 := .split 0 0x0 0 5 (123794306852360) box36653_10_gram470 box36653_10_gram477
private theorem box36653_10_gram469_checked : box36653_10_gram469.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram468_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram469_run box36653_10_gram469_left_eq box36653_10_gram469_right_eq box36653_10_gram470_checked box36653_10_gram477_checked

private theorem box36653_10_gram488_run : box36653_10_gram468_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram468_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram468_right

private def box36653_10_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram468_right 0 0 5 8 (-23591716447108) false).map Grid.toRows)
private def box36653_10_gram488_left : Option (Grid 11) := box36653_10_gram488_leftRows.map Grid.ofRows
private theorem box36653_10_gram488_left_eq : splitChild? row36653Orientation.signs box36653_10_gram468_right 0 0 5 8 (-23591716447108) false = box36653_10_gram488_left := by decide +kernel

private def box36653_10_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram468_right 0 0 5 8 (-23591716447108) true).map Grid.toRows)
private def box36653_10_gram488_right : Option (Grid 11) := box36653_10_gram488_rightRows.map Grid.ofRows
private theorem box36653_10_gram488_right_eq : splitChild? row36653Orientation.signs box36653_10_gram468_right 0 0 5 8 (-23591716447108) true = box36653_10_gram488_right := by decide +kernel

private theorem box36653_10_gram489_run : box36653_10_gram488_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram488_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram488_left

private def box36653_10_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram488_left 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram489_left : Option (Grid 11) := box36653_10_gram489_leftRows.map Grid.ofRows
private theorem box36653_10_gram489_left_eq : splitChild? row36653Orientation.signs box36653_10_gram488_left 0 0 0 5 (123794306852360) false = box36653_10_gram489_left := by decide +kernel

private def box36653_10_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram488_left 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram489_right : Option (Grid 11) := box36653_10_gram489_rightRows.map Grid.ofRows
private theorem box36653_10_gram489_right_eq : splitChild? row36653Orientation.signs box36653_10_gram488_left 0 0 0 5 (123794306852360) true = box36653_10_gram489_right := by decide +kernel

private theorem box36653_10_gram490_run : box36653_10_gram489_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram489_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram489_left

private def box36653_10_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram489_left 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram490_left : Option (Grid 11) := box36653_10_gram490_leftRows.map Grid.ofRows
private theorem box36653_10_gram490_left_eq : splitChild? row36653Orientation.signs box36653_10_gram489_left 0 0 0 8 (123794306852360) false = box36653_10_gram490_left := by decide +kernel

private def box36653_10_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram489_left 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram490_right : Option (Grid 11) := box36653_10_gram490_rightRows.map Grid.ofRows
private theorem box36653_10_gram490_right_eq : splitChild? row36653Orientation.signs box36653_10_gram489_left 0 0 0 8 (123794306852360) true = box36653_10_gram490_right := by decide +kernel

private def box36653_10_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram490_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_10_gram491_run0 : Option (Grid 11) := box36653_10_gram491_run0Rows.map Grid.ofRows
private theorem box36653_10_gram491_run0_eq : (box36653_10_gram490_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_10_gram491_run0 := by decide +kernel

private theorem box36653_10_gram491_run : box36653_10_gram490_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_10_gram491_run0 :=
  box36653_10_gram491_run0_eq

def box36653_10_gram491 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_10_gram491_checked : box36653_10_gram491.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram490_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram491_run (by decide +kernel)

private def box36653_10_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram490_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_10_gram492_run0 : Option (Grid 11) := box36653_10_gram492_run0Rows.map Grid.ofRows
private theorem box36653_10_gram492_run0_eq : (box36653_10_gram490_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_10_gram492_run0 := by decide +kernel

private theorem box36653_10_gram492_run : box36653_10_gram490_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_10_gram492_run0 :=
  box36653_10_gram492_run0_eq

def box36653_10_gram492 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_10_gram492_checked : box36653_10_gram492.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram490_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram492_run (by decide +kernel)

def box36653_10_gram490 : Tree 11 := .split 0 0x0 0 8 (123794306852360) box36653_10_gram491 box36653_10_gram492
private theorem box36653_10_gram490_checked : box36653_10_gram490.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram489_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram490_run box36653_10_gram490_left_eq box36653_10_gram490_right_eq box36653_10_gram491_checked box36653_10_gram492_checked

private def box36653_10_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram489_right.bind (run row36653Orientation.signs 4 0xa052a28540518250))).map Grid.toRows)
private def box36653_10_gram493_run0 : Option (Grid 11) := box36653_10_gram493_run0Rows.map Grid.ofRows
private theorem box36653_10_gram493_run0_eq : (box36653_10_gram489_right.bind (run row36653Orientation.signs 4 0xa052a28540518250)) = box36653_10_gram493_run0 := by decide +kernel

private theorem box36653_10_gram493_run : box36653_10_gram489_right.bind (run row36653Orientation.signs 4 0xa052a28540518250) = box36653_10_gram493_run0 :=
  box36653_10_gram493_run0_eq

private def box36653_10_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram493_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram493_left : Option (Grid 11) := box36653_10_gram493_leftRows.map Grid.ofRows
private theorem box36653_10_gram493_left_eq : splitChild? row36653Orientation.signs box36653_10_gram493_run0 0 0 0 8 (123794306852360) false = box36653_10_gram493_left := by decide +kernel

private def box36653_10_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram493_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram493_right : Option (Grid 11) := box36653_10_gram493_rightRows.map Grid.ofRows
private theorem box36653_10_gram493_right_eq : splitChild? row36653Orientation.signs box36653_10_gram493_run0 0 0 0 8 (123794306852360) true = box36653_10_gram493_right := by decide +kernel

private def box36653_10_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram493_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a340a285a0834051548043808250))).map Grid.toRows)
private def box36653_10_gram494_run0 : Option (Grid 11) := box36653_10_gram494_run0Rows.map Grid.ofRows
private theorem box36653_10_gram494_run0_eq : (box36653_10_gram493_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a340a285a0834051548043808250)) = box36653_10_gram494_run0 := by decide +kernel

private def box36653_10_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram494_run0.bind (run row36653Orientation.signs 3 0x80a5a085a083))).map Grid.toRows)
private def box36653_10_gram494_run8 : Option (Grid 11) := box36653_10_gram494_run8Rows.map Grid.ofRows
private theorem box36653_10_gram494_run8_eq : (box36653_10_gram494_run0.bind (run row36653Orientation.signs 3 0x80a5a085a083)) = box36653_10_gram494_run8 := by decide +kernel

private theorem box36653_10_gram494_run : box36653_10_gram493_left.bind (run row36653Orientation.signs 11 0x80a5a085a083a052a340a285a0834051548043808250) = box36653_10_gram494_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a085a083a052a340a285a0834051548043808250 box36653_10_gram494_run0_eq (box36653_10_gram494_run8_eq)

def box36653_10_gram494 : Tree 11 := .close 11 0x80a5a085a083a052a340a285a0834051548043808250
private theorem box36653_10_gram494_checked : box36653_10_gram494.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram493_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram494_run (by decide +kernel)

private def box36653_10_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram493_right.bind (run row36653Orientation.signs 7 0x853053a8a385508353a8a3855380))).map Grid.toRows)
private def box36653_10_gram495_run0 : Option (Grid 11) := box36653_10_gram495_run0Rows.map Grid.ofRows
private theorem box36653_10_gram495_run0_eq : (box36653_10_gram493_right.bind (run row36653Orientation.signs 7 0x853053a8a385508353a8a3855380)) = box36653_10_gram495_run0 := by decide +kernel

private theorem box36653_10_gram495_run : box36653_10_gram493_right.bind (run row36653Orientation.signs 7 0x853053a8a385508353a8a3855380) = box36653_10_gram495_run0 :=
  box36653_10_gram495_run0_eq

def box36653_10_gram495 : Tree 11 := .close 7 0x853053a8a385508353a8a3855380
private theorem box36653_10_gram495_checked : box36653_10_gram495.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram493_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram495_run (by decide +kernel)

def box36653_10_gram493 : Tree 11 := .split 4 0xa052a28540518250 0 8 (123794306852360) box36653_10_gram494 box36653_10_gram495
private theorem box36653_10_gram493_checked : box36653_10_gram493.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram489_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram493_run box36653_10_gram493_left_eq box36653_10_gram493_right_eq box36653_10_gram494_checked box36653_10_gram495_checked

def box36653_10_gram489 : Tree 11 := .split 0 0x0 0 5 (123794306852360) box36653_10_gram490 box36653_10_gram493
private theorem box36653_10_gram489_checked : box36653_10_gram489.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram488_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram489_run box36653_10_gram489_left_eq box36653_10_gram489_right_eq box36653_10_gram490_checked box36653_10_gram493_checked

private def box36653_10_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram488_right.bind (run row36653Orientation.signs 8 0x405154a0a083a3404380a052405154a853a8a285a085))).map Grid.toRows)
private def box36653_10_gram496_run0 : Option (Grid 11) := box36653_10_gram496_run0Rows.map Grid.ofRows
private theorem box36653_10_gram496_run0_eq : (box36653_10_gram488_right.bind (run row36653Orientation.signs 8 0x405154a0a083a3404380a052405154a853a8a285a085)) = box36653_10_gram496_run0 := by decide +kernel

private def box36653_10_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram496_run0.bind (run row36653Orientation.signs 3 0x405154a0a083))).map Grid.toRows)
private def box36653_10_gram496_run8 : Option (Grid 11) := box36653_10_gram496_run8Rows.map Grid.ofRows
private theorem box36653_10_gram496_run8_eq : (box36653_10_gram496_run0.bind (run row36653Orientation.signs 3 0x405154a0a083)) = box36653_10_gram496_run8 := by decide +kernel

private theorem box36653_10_gram496_run : box36653_10_gram488_right.bind (run row36653Orientation.signs 11 0x405154a0a083a3404380a052405154a853a8a285a085) = box36653_10_gram496_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x405154a0a083a3404380a052405154a853a8a285a085 box36653_10_gram496_run0_eq (box36653_10_gram496_run8_eq)

private def box36653_10_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram496_run8 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram496_left : Option (Grid 11) := box36653_10_gram496_leftRows.map Grid.ofRows
private theorem box36653_10_gram496_left_eq : splitChild? row36653Orientation.signs box36653_10_gram496_run8 0 0 0 5 (123794306852360) false = box36653_10_gram496_left := by decide +kernel

private def box36653_10_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram496_run8 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram496_right : Option (Grid 11) := box36653_10_gram496_rightRows.map Grid.ofRows
private theorem box36653_10_gram496_right_eq : splitChild? row36653Orientation.signs box36653_10_gram496_run8 0 0 0 5 (123794306852360) true = box36653_10_gram496_right := by decide +kernel

private def box36653_10_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram496_left.bind (run row36653Orientation.signs 8 0x43203264426364324251405154a03240428643854251405164a054a0538082502150))).map Grid.toRows)
private def box36653_10_gram497_run0 : Option (Grid 11) := box36653_10_gram497_run0Rows.map Grid.ofRows
private theorem box36653_10_gram497_run0_eq : (box36653_10_gram496_left.bind (run row36653Orientation.signs 8 0x43203264426364324251405154a03240428643854251405164a054a0538082502150)) = box36653_10_gram497_run0 := by decide +kernel

private def box36653_10_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram497_run0.bind (run row36653Orientation.signs 8 0x43203264426364324251405154a032404286))).map Grid.toRows)
private def box36653_10_gram497_run8 : Option (Grid 11) := box36653_10_gram497_run8Rows.map Grid.ofRows
private theorem box36653_10_gram497_run8_eq : (box36653_10_gram497_run0.bind (run row36653Orientation.signs 8 0x43203264426364324251405154a032404286)) = box36653_10_gram497_run8 := by decide +kernel

private def box36653_10_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram497_run8.bind (run row36653Orientation.signs 1 0x4320))).map Grid.toRows)
private def box36653_10_gram497_run16 : Option (Grid 11) := box36653_10_gram497_run16Rows.map Grid.ofRows
private theorem box36653_10_gram497_run16_eq : (box36653_10_gram497_run8.bind (run row36653Orientation.signs 1 0x4320)) = box36653_10_gram497_run16 := by decide +kernel

private theorem box36653_10_gram497_run : box36653_10_gram496_left.bind (run row36653Orientation.signs 17 0x43203264426364324251405154a03240428643854251405164a054a0538082502150) = box36653_10_gram497_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x43203264426364324251405154a03240428643854251405164a054a0538082502150 box36653_10_gram497_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x43203264426364324251405154a032404286 box36653_10_gram497_run8_eq (box36653_10_gram497_run16_eq))

def box36653_10_gram497 : Tree 11 := .close 17 0x43203264426364324251405154a03240428643854251405164a054a0538082502150
private theorem box36653_10_gram497_checked : box36653_10_gram497.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram496_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram497_run (by decide +kernel)

private def box36653_10_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram496_right.bind (run row36653Orientation.signs 8 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a1503240612042864385a185a083a0524251405164a054a05380825081502150a340))).map Grid.toRows)
private def box36653_10_gram498_run0 : Option (Grid 11) := box36653_10_gram498_run0Rows.map Grid.ofRows
private theorem box36653_10_gram498_run0_eq : (box36653_10_gram496_right.bind (run row36653Orientation.signs 8 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a1503240612042864385a185a083a0524251405164a054a05380825081502150a340)) = box36653_10_gram498_run0 := by decide +kernel

private def box36653_10_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram498_run0.bind (run row36653Orientation.signs 8 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a1503240612042864385a185a083a0524251))).map Grid.toRows)
private def box36653_10_gram498_run8 : Option (Grid 11) := box36653_10_gram498_run8Rows.map Grid.ofRows
private theorem box36653_10_gram498_run8_eq : (box36653_10_gram498_run0.bind (run row36653Orientation.signs 8 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a1503240612042864385a185a083a0524251)) = box36653_10_gram498_run8 := by decide +kernel

private def box36653_10_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram498_run8.bind (run row36653Orientation.signs 8 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a150))).map Grid.toRows)
private def box36653_10_gram498_run16 : Option (Grid 11) := box36653_10_gram498_run16Rows.map Grid.ofRows
private theorem box36653_10_gram498_run16_eq : (box36653_10_gram498_run8.bind (run row36653Orientation.signs 8 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a150)) = box36653_10_gram498_run16 := by decide +kernel

private def box36653_10_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram498_run16.bind (run row36653Orientation.signs 8 0x643242516321432132403140542021a461844263))).map Grid.toRows)
private def box36653_10_gram498_run24 : Option (Grid 11) := box36653_10_gram498_run24Rows.map Grid.ofRows
private theorem box36653_10_gram498_run24_eq : (box36653_10_gram498_run16.bind (run row36653Orientation.signs 8 0x643242516321432132403140542021a461844263)) = box36653_10_gram498_run24 := by decide +kernel

private def box36653_10_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram498_run24.bind (run row36653Orientation.signs 2 0x64324251))).map Grid.toRows)
private def box36653_10_gram498_run32 : Option (Grid 11) := box36653_10_gram498_run32Rows.map Grid.ofRows
private theorem box36653_10_gram498_run32_eq : (box36653_10_gram498_run24.bind (run row36653Orientation.signs 2 0x64324251)) = box36653_10_gram498_run32 := by decide +kernel

private theorem box36653_10_gram498_run : box36653_10_gram496_right.bind (run row36653Orientation.signs 34 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a1503240612042864385a185a083a0524251405164a054a05380825081502150a340) = box36653_10_gram498_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a1503240612042864385a185a083a0524251405164a054a05380825081502150a340 box36653_10_gram498_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a1503240612042864385a185a083a0524251 box36653_10_gram498_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a150 box36653_10_gram498_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x643242516321432132403140542021a461844263 box36653_10_gram498_run24_eq (box36653_10_gram498_run32_eq))))

def box36653_10_gram498 : Tree 11 := .close 34 0x643242516321432132403140542021a4618442636432613254a1405154a043804250a1503240612042864385a185a083a0524251405164a054a05380825081502150a340
private theorem box36653_10_gram498_checked : box36653_10_gram498.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram496_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram498_run (by decide +kernel)

def box36653_10_gram496 : Tree 11 := .split 11 0x405154a0a083a3404380a052405154a853a8a285a085 0 5 (123794306852360) box36653_10_gram497 box36653_10_gram498
private theorem box36653_10_gram496_checked : box36653_10_gram496.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram488_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram496_run box36653_10_gram496_left_eq box36653_10_gram496_right_eq box36653_10_gram497_checked box36653_10_gram498_checked

def box36653_10_gram488 : Tree 11 := .split 0 0x0 5 8 (-23591716447108) box36653_10_gram489 box36653_10_gram496
private theorem box36653_10_gram488_checked : box36653_10_gram488.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram468_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram488_run box36653_10_gram488_left_eq box36653_10_gram488_right_eq box36653_10_gram489_checked box36653_10_gram496_checked

def box36653_10_gram468 : Tree 11 := .split 1 0x3180 5 8 (-48642364048421) box36653_10_gram469 box36653_10_gram488
private theorem box36653_10_gram468_checked : box36653_10_gram468.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram467_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram468_run box36653_10_gram468_left_eq box36653_10_gram468_right_eq box36653_10_gram469_checked box36653_10_gram488_checked

private def box36653_10_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram467_right.bind (run row36653Orientation.signs 1 0x8130))).map Grid.toRows)
private def box36653_10_gram499_run0 : Option (Grid 11) := box36653_10_gram499_run0Rows.map Grid.ofRows
private theorem box36653_10_gram499_run0_eq : (box36653_10_gram467_right.bind (run row36653Orientation.signs 1 0x8130)) = box36653_10_gram499_run0 := by decide +kernel

private theorem box36653_10_gram499_run : box36653_10_gram467_right.bind (run row36653Orientation.signs 1 0x8130) = box36653_10_gram499_run0 :=
  box36653_10_gram499_run0_eq

private def box36653_10_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram499_run0 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram499_left : Option (Grid 11) := box36653_10_gram499_leftRows.map Grid.ofRows
private theorem box36653_10_gram499_left_eq : splitChild? row36653Orientation.signs box36653_10_gram499_run0 0 0 5 8 (-48642364048421) false = box36653_10_gram499_left := by decide +kernel

private def box36653_10_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram499_run0 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram499_right : Option (Grid 11) := box36653_10_gram499_rightRows.map Grid.ofRows
private theorem box36653_10_gram499_right_eq : splitChild? row36653Orientation.signs box36653_10_gram499_run0 0 0 5 8 (-48642364048421) true = box36653_10_gram499_right := by decide +kernel

private theorem box36653_10_gram500_run : box36653_10_gram499_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram499_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram499_left

private def box36653_10_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram499_left 0 0 0 8 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram500_left : Option (Grid 11) := box36653_10_gram500_leftRows.map Grid.ofRows
private theorem box36653_10_gram500_left_eq : splitChild? row36653Orientation.signs box36653_10_gram499_left 0 0 0 8 (173895602054986) false = box36653_10_gram500_left := by decide +kernel

private def box36653_10_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram499_left 0 0 0 8 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram500_right : Option (Grid 11) := box36653_10_gram500_rightRows.map Grid.ofRows
private theorem box36653_10_gram500_right_eq : splitChild? row36653Orientation.signs box36653_10_gram499_left 0 0 0 8 (173895602054986) true = box36653_10_gram500_right := by decide +kernel

private def box36653_10_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram500_left.bind (run row36653Orientation.signs 6 0x53a8a3844380408343803180))).map Grid.toRows)
private def box36653_10_gram501_run0 : Option (Grid 11) := box36653_10_gram501_run0Rows.map Grid.ofRows
private theorem box36653_10_gram501_run0_eq : (box36653_10_gram500_left.bind (run row36653Orientation.signs 6 0x53a8a3844380408343803180)) = box36653_10_gram501_run0 := by decide +kernel

private theorem box36653_10_gram501_run : box36653_10_gram500_left.bind (run row36653Orientation.signs 6 0x53a8a3844380408343803180) = box36653_10_gram501_run0 :=
  box36653_10_gram501_run0_eq

private def box36653_10_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram501_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram501_left : Option (Grid 11) := box36653_10_gram501_leftRows.map Grid.ofRows
private theorem box36653_10_gram501_left_eq : splitChild? row36653Orientation.signs box36653_10_gram501_run0 0 0 0 5 (123794306852360) false = box36653_10_gram501_left := by decide +kernel

private def box36653_10_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram501_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram501_right : Option (Grid 11) := box36653_10_gram501_rightRows.map Grid.ofRows
private theorem box36653_10_gram501_right_eq : splitChild? row36653Orientation.signs box36653_10_gram501_run0 0 0 0 5 (123794306852360) true = box36653_10_gram501_right := by decide +kernel

private def box36653_10_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram501_left.bind (run row36653Orientation.signs 5 0x53108152821021505410))).map Grid.toRows)
private def box36653_10_gram502_run0 : Option (Grid 11) := box36653_10_gram502_run0Rows.map Grid.ofRows
private theorem box36653_10_gram502_run0_eq : (box36653_10_gram501_left.bind (run row36653Orientation.signs 5 0x53108152821021505410)) = box36653_10_gram502_run0 := by decide +kernel

private theorem box36653_10_gram502_run : box36653_10_gram501_left.bind (run row36653Orientation.signs 5 0x53108152821021505410) = box36653_10_gram502_run0 :=
  box36653_10_gram502_run0_eq

private def box36653_10_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram502_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram502_left : Option (Grid 11) := box36653_10_gram502_leftRows.map Grid.ofRows
private theorem box36653_10_gram502_left_eq : splitChild? row36653Orientation.signs box36653_10_gram502_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram502_left := by decide +kernel

private def box36653_10_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram502_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram502_right : Option (Grid 11) := box36653_10_gram502_rightRows.map Grid.ofRows
private theorem box36653_10_gram502_right_eq : splitChild? row36653Orientation.signs box36653_10_gram502_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram502_right := by decide +kernel

private def box36653_10_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram502_left.bind (run row36653Orientation.signs 8 0x205350323251538032603150532053a832a8a354543131808150a28581525310821053a831808150))).map Grid.toRows)
private def box36653_10_gram503_run0 : Option (Grid 11) := box36653_10_gram503_run0Rows.map Grid.ofRows
private theorem box36653_10_gram503_run0_eq : (box36653_10_gram502_left.bind (run row36653Orientation.signs 8 0x205350323251538032603150532053a832a8a354543131808150a28581525310821053a831808150)) = box36653_10_gram503_run0 := by decide +kernel

private def box36653_10_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram503_run0.bind (run row36653Orientation.signs 8 0x205350323251538032603150532053a832a8a35454313180))).map Grid.toRows)
private def box36653_10_gram503_run8 : Option (Grid 11) := box36653_10_gram503_run8Rows.map Grid.ofRows
private theorem box36653_10_gram503_run8_eq : (box36653_10_gram503_run0.bind (run row36653Orientation.signs 8 0x205350323251538032603150532053a832a8a35454313180)) = box36653_10_gram503_run8 := by decide +kernel

private def box36653_10_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram503_run8.bind (run row36653Orientation.signs 4 0x2053503232515380))).map Grid.toRows)
private def box36653_10_gram503_run16 : Option (Grid 11) := box36653_10_gram503_run16Rows.map Grid.ofRows
private theorem box36653_10_gram503_run16_eq : (box36653_10_gram503_run8.bind (run row36653Orientation.signs 4 0x2053503232515380)) = box36653_10_gram503_run16 := by decide +kernel

private theorem box36653_10_gram503_run : box36653_10_gram502_left.bind (run row36653Orientation.signs 20 0x205350323251538032603150532053a832a8a354543131808150a28581525310821053a831808150) = box36653_10_gram503_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x205350323251538032603150532053a832a8a354543131808150a28581525310821053a831808150 box36653_10_gram503_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x205350323251538032603150532053a832a8a35454313180 box36653_10_gram503_run8_eq (box36653_10_gram503_run16_eq))

def box36653_10_gram503 : Tree 11 := .close 20 0x205350323251538032603150532053a832a8a354543131808150a28581525310821053a831808150
private theorem box36653_10_gram503_checked : box36653_10_gram503.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram502_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram503_run (by decide +kernel)

private def box36653_10_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram502_right.bind (run row36653Orientation.signs 5 0x8350853053a8a3855380))).map Grid.toRows)
private def box36653_10_gram504_run0 : Option (Grid 11) := box36653_10_gram504_run0Rows.map Grid.ofRows
private theorem box36653_10_gram504_run0_eq : (box36653_10_gram502_right.bind (run row36653Orientation.signs 5 0x8350853053a8a3855380)) = box36653_10_gram504_run0 := by decide +kernel

private theorem box36653_10_gram504_run : box36653_10_gram502_right.bind (run row36653Orientation.signs 5 0x8350853053a8a3855380) = box36653_10_gram504_run0 :=
  box36653_10_gram504_run0_eq

def box36653_10_gram504 : Tree 11 := .close 5 0x8350853053a8a3855380
private theorem box36653_10_gram504_checked : box36653_10_gram504.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram502_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram504_run (by decide +kernel)

def box36653_10_gram502 : Tree 11 := .split 5 0x53108152821021505410 5 8 (-73693011649734) box36653_10_gram503 box36653_10_gram504
private theorem box36653_10_gram502_checked : box36653_10_gram502.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram501_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram502_run box36653_10_gram502_left_eq box36653_10_gram502_right_eq box36653_10_gram503_checked box36653_10_gram504_checked

private def box36653_10_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram501_right.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a35465436052536065436052541053a8a3544083654353a8a35443805340541053a8a384408343804051))).map Grid.toRows)
private def box36653_10_gram505_run0 : Option (Grid 11) := box36653_10_gram505_run0Rows.map Grid.ofRows
private theorem box36653_10_gram505_run0_eq : (box36653_10_gram501_right.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a35465436052536065436052541053a8a3544083654353a8a35443805340541053a8a384408343804051)) = box36653_10_gram505_run0 := by decide +kernel

private def box36653_10_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram505_run0.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a35465436052536065436052541053a8a3544083654353a8a354))).map Grid.toRows)
private def box36653_10_gram505_run8 : Option (Grid 11) := box36653_10_gram505_run8Rows.map Grid.ofRows
private theorem box36653_10_gram505_run8_eq : (box36653_10_gram505_run0.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a35465436052536065436052541053a8a3544083654353a8a354)) = box36653_10_gram505_run8 := by decide +kernel

private def box36653_10_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram505_run8.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a3546543605253606543))).map Grid.toRows)
private def box36653_10_gram505_run16 : Option (Grid 11) := box36653_10_gram505_run16Rows.map Grid.ofRows
private theorem box36653_10_gram505_run16_eq : (box36653_10_gram505_run8.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a3546543605253606543)) = box36653_10_gram505_run16 := by decide +kernel

private def box36653_10_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram505_run16.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a3546543))).map Grid.toRows)
private def box36653_10_gram505_run24 : Option (Grid 11) := box36653_10_gram505_run24Rows.map Grid.ofRows
private theorem box36653_10_gram505_run24_eq : (box36653_10_gram505_run16.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a3546543)) = box36653_10_gram505_run24 := by decide +kernel

private def box36653_10_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram505_run24.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a354))).map Grid.toRows)
private def box36653_10_gram505_run32 : Option (Grid 11) := box36653_10_gram505_run32Rows.map Grid.ofRows
private theorem box36653_10_gram505_run32_eq : (box36653_10_gram505_run24.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a354)) = box36653_10_gram505_run32 := by decide +kernel

private def box36653_10_gram505_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram505_run32.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8))).map Grid.toRows)
private def box36653_10_gram505_run40 : Option (Grid 11) := box36653_10_gram505_run40Rows.map Grid.ofRows
private theorem box36653_10_gram505_run40_eq : (box36653_10_gram505_run32.bind (run row36653Orientation.signs 8 0x504140865463406360525360436065306430652040636052653053a8)) = box36653_10_gram505_run40 := by decide +kernel

private def box36653_10_gram505_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram505_run40.bind (run row36653Orientation.signs 6 0x504140865463406360525360))).map Grid.toRows)
private def box36653_10_gram505_run48 : Option (Grid 11) := box36653_10_gram505_run48Rows.map Grid.ofRows
private theorem box36653_10_gram505_run48_eq : (box36653_10_gram505_run40.bind (run row36653Orientation.signs 6 0x504140865463406360525360)) = box36653_10_gram505_run48 := by decide +kernel

private theorem box36653_10_gram505_run : box36653_10_gram501_right.bind (run row36653Orientation.signs 54 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a35465436052536065436052541053a8a3544083654353a8a35443805340541053a8a384408343804051) = box36653_10_gram505_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a35465436052536065436052541053a8a3544083654353a8a35443805340541053a8a384408343804051 box36653_10_gram505_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a35465436052536065436052541053a8a3544083654353a8a354 box36653_10_gram505_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a3546543605253606543 box36653_10_gram505_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a3546543 box36653_10_gram505_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a354 box36653_10_gram505_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x504140865463406360525360436065306430652040636052653053a8 box36653_10_gram505_run40_eq (box36653_10_gram505_run48_eq))))))

def box36653_10_gram505 : Tree 11 := .close 54 0x504140865463406360525360436065306430652040636052653053a8a3546543605254315360652053a8a3546543605254315360652053a8a35465436052536053a8a35465436052536065436052541053a8a3544083654353a8a35443805340541053a8a384408343804051
private theorem box36653_10_gram505_checked : box36653_10_gram505.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram501_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram505_run (by decide +kernel)

def box36653_10_gram501 : Tree 11 := .split 6 0x53a8a3844380408343803180 0 5 (123794306852360) box36653_10_gram502 box36653_10_gram505
private theorem box36653_10_gram501_checked : box36653_10_gram501.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram500_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram501_run box36653_10_gram501_left_eq box36653_10_gram501_right_eq box36653_10_gram502_checked box36653_10_gram505_checked

private def box36653_10_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram500_right.bind (run row36653Orientation.signs 8 0x4083438053a8a38440834380408343805310a285608340836582318081308210))).map Grid.toRows)
private def box36653_10_gram506_run0 : Option (Grid 11) := box36653_10_gram506_run0Rows.map Grid.ofRows
private theorem box36653_10_gram506_run0_eq : (box36653_10_gram500_right.bind (run row36653Orientation.signs 8 0x4083438053a8a38440834380408343805310a285608340836582318081308210)) = box36653_10_gram506_run0 := by decide +kernel

private def box36653_10_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram506_run0.bind (run row36653Orientation.signs 8 0x4083438053a8a3844083438040834380))).map Grid.toRows)
private def box36653_10_gram506_run8 : Option (Grid 11) := box36653_10_gram506_run8Rows.map Grid.ofRows
private theorem box36653_10_gram506_run8_eq : (box36653_10_gram506_run0.bind (run row36653Orientation.signs 8 0x4083438053a8a3844083438040834380)) = box36653_10_gram506_run8 := by decide +kernel

private theorem box36653_10_gram506_run : box36653_10_gram500_right.bind (run row36653Orientation.signs 16 0x4083438053a8a38440834380408343805310a285608340836582318081308210) = box36653_10_gram506_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4083438053a8a38440834380408343805310a285608340836582318081308210 box36653_10_gram506_run0_eq (box36653_10_gram506_run8_eq)

private def box36653_10_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram506_run8 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram506_left : Option (Grid 11) := box36653_10_gram506_leftRows.map Grid.ofRows
private theorem box36653_10_gram506_left_eq : splitChild? row36653Orientation.signs box36653_10_gram506_run8 0 0 0 5 (123794306852360) false = box36653_10_gram506_left := by decide +kernel

private def box36653_10_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram506_run8 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram506_right : Option (Grid 11) := box36653_10_gram506_rightRows.map Grid.ofRows
private theorem box36653_10_gram506_right_eq : splitChild? row36653Orientation.signs box36653_10_gram506_run8 0 0 0 5 (123794306852360) true = box36653_10_gram506_right := by decide +kernel

private def box36653_10_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram506_left.bind (run row36653Orientation.signs 8 0x532053a8325131508530532053a832a8a354536021505410))).map Grid.toRows)
private def box36653_10_gram507_run0 : Option (Grid 11) := box36653_10_gram507_run0Rows.map Grid.ofRows
private theorem box36653_10_gram507_run0_eq : (box36653_10_gram506_left.bind (run row36653Orientation.signs 8 0x532053a8325131508530532053a832a8a354536021505410)) = box36653_10_gram507_run0 := by decide +kernel

private def box36653_10_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram507_run0.bind (run row36653Orientation.signs 4 0x532053a832513150))).map Grid.toRows)
private def box36653_10_gram507_run8 : Option (Grid 11) := box36653_10_gram507_run8Rows.map Grid.ofRows
private theorem box36653_10_gram507_run8_eq : (box36653_10_gram507_run0.bind (run row36653Orientation.signs 4 0x532053a832513150)) = box36653_10_gram507_run8 := by decide +kernel

private theorem box36653_10_gram507_run : box36653_10_gram506_left.bind (run row36653Orientation.signs 12 0x532053a8325131508530532053a832a8a354536021505410) = box36653_10_gram507_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x532053a8325131508530532053a832a8a354536021505410 box36653_10_gram507_run0_eq (box36653_10_gram507_run8_eq)

def box36653_10_gram507 : Tree 11 := .close 12 0x532053a8325131508530532053a832a8a354536021505410
private theorem box36653_10_gram507_checked : box36653_10_gram507.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram506_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram507_run (by decide +kernel)

private def box36653_10_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram506_right.bind (run row36653Orientation.signs 8 0x615365436143634154315360436031606520612053a8a35461436152605243803150653064306520532053a832a8a3546052405165805360215065205410))).map Grid.toRows)
private def box36653_10_gram508_run0 : Option (Grid 11) := box36653_10_gram508_run0Rows.map Grid.ofRows
private theorem box36653_10_gram508_run0_eq : (box36653_10_gram506_right.bind (run row36653Orientation.signs 8 0x615365436143634154315360436031606520612053a8a35461436152605243803150653064306520532053a832a8a3546052405165805360215065205410)) = box36653_10_gram508_run0 := by decide +kernel

private def box36653_10_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram508_run0.bind (run row36653Orientation.signs 8 0x615365436143634154315360436031606520612053a8a35461436152605243803150653064306520532053a832a8))).map Grid.toRows)
private def box36653_10_gram508_run8 : Option (Grid 11) := box36653_10_gram508_run8Rows.map Grid.ofRows
private theorem box36653_10_gram508_run8_eq : (box36653_10_gram508_run0.bind (run row36653Orientation.signs 8 0x615365436143634154315360436031606520612053a8a35461436152605243803150653064306520532053a832a8)) = box36653_10_gram508_run8 := by decide +kernel

private def box36653_10_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram508_run8.bind (run row36653Orientation.signs 8 0x615365436143634154315360436031606520612053a8a354614361526052))).map Grid.toRows)
private def box36653_10_gram508_run16 : Option (Grid 11) := box36653_10_gram508_run16Rows.map Grid.ofRows
private theorem box36653_10_gram508_run16_eq : (box36653_10_gram508_run8.bind (run row36653Orientation.signs 8 0x615365436143634154315360436031606520612053a8a354614361526052)) = box36653_10_gram508_run16 := by decide +kernel

private def box36653_10_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram508_run16.bind (run row36653Orientation.signs 7 0x6153654361436341543153604360))).map Grid.toRows)
private def box36653_10_gram508_run24 : Option (Grid 11) := box36653_10_gram508_run24Rows.map Grid.ofRows
private theorem box36653_10_gram508_run24_eq : (box36653_10_gram508_run16.bind (run row36653Orientation.signs 7 0x6153654361436341543153604360)) = box36653_10_gram508_run24 := by decide +kernel

private theorem box36653_10_gram508_run : box36653_10_gram506_right.bind (run row36653Orientation.signs 31 0x615365436143634154315360436031606520612053a8a35461436152605243803150653064306520532053a832a8a3546052405165805360215065205410) = box36653_10_gram508_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x615365436143634154315360436031606520612053a8a35461436152605243803150653064306520532053a832a8a3546052405165805360215065205410 box36653_10_gram508_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x615365436143634154315360436031606520612053a8a35461436152605243803150653064306520532053a832a8 box36653_10_gram508_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x615365436143634154315360436031606520612053a8a354614361526052 box36653_10_gram508_run16_eq (box36653_10_gram508_run24_eq)))

def box36653_10_gram508 : Tree 11 := .close 31 0x615365436143634154315360436031606520612053a8a35461436152605243803150653064306520532053a832a8a3546052405165805360215065205410
private theorem box36653_10_gram508_checked : box36653_10_gram508.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram506_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram508_run (by decide +kernel)

def box36653_10_gram506 : Tree 11 := .split 16 0x4083438053a8a38440834380408343805310a285608340836582318081308210 0 5 (123794306852360) box36653_10_gram507 box36653_10_gram508
private theorem box36653_10_gram506_checked : box36653_10_gram506.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram500_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram506_run box36653_10_gram506_left_eq box36653_10_gram506_right_eq box36653_10_gram507_checked box36653_10_gram508_checked

def box36653_10_gram500 : Tree 11 := .split 0 0x0 0 8 (173895602054986) box36653_10_gram501 box36653_10_gram506
private theorem box36653_10_gram500_checked : box36653_10_gram500.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram499_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram500_run box36653_10_gram500_left_eq box36653_10_gram500_right_eq box36653_10_gram501_checked box36653_10_gram506_checked

private def box36653_10_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram499_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram509_run0 : Option (Grid 11) := box36653_10_gram509_run0Rows.map Grid.ofRows
private theorem box36653_10_gram509_run0_eq : (box36653_10_gram499_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram509_run0 := by decide +kernel

private theorem box36653_10_gram509_run : box36653_10_gram499_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram509_run0 :=
  box36653_10_gram509_run0_eq

private def box36653_10_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram509_run0 0 0 0 8 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram509_left : Option (Grid 11) := box36653_10_gram509_leftRows.map Grid.ofRows
private theorem box36653_10_gram509_left_eq : splitChild? row36653Orientation.signs box36653_10_gram509_run0 0 0 0 8 (173895602054986) false = box36653_10_gram509_left := by decide +kernel

private def box36653_10_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram509_run0 0 0 0 8 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram509_right : Option (Grid 11) := box36653_10_gram509_rightRows.map Grid.ofRows
private theorem box36653_10_gram509_right_eq : splitChild? row36653Orientation.signs box36653_10_gram509_run0 0 0 0 8 (173895602054986) true = box36653_10_gram509_right := by decide +kernel

private def box36653_10_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram509_left.bind (run row36653Orientation.signs 6 0xa38440834380531040833180))).map Grid.toRows)
private def box36653_10_gram510_run0 : Option (Grid 11) := box36653_10_gram510_run0Rows.map Grid.ofRows
private theorem box36653_10_gram510_run0_eq : (box36653_10_gram509_left.bind (run row36653Orientation.signs 6 0xa38440834380531040833180)) = box36653_10_gram510_run0 := by decide +kernel

private theorem box36653_10_gram510_run : box36653_10_gram509_left.bind (run row36653Orientation.signs 6 0xa38440834380531040833180) = box36653_10_gram510_run0 :=
  box36653_10_gram510_run0_eq

private def box36653_10_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram510_run0 0 0 5 8 (-23591716447108) false).map Grid.toRows)
private def box36653_10_gram510_left : Option (Grid 11) := box36653_10_gram510_leftRows.map Grid.ofRows
private theorem box36653_10_gram510_left_eq : splitChild? row36653Orientation.signs box36653_10_gram510_run0 0 0 5 8 (-23591716447108) false = box36653_10_gram510_left := by decide +kernel

private def box36653_10_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram510_run0 0 0 5 8 (-23591716447108) true).map Grid.toRows)
private def box36653_10_gram510_right : Option (Grid 11) := box36653_10_gram510_rightRows.map Grid.ofRows
private theorem box36653_10_gram510_right_eq : splitChild? row36653Orientation.signs box36653_10_gram510_run0 0 0 5 8 (-23591716447108) true = box36653_10_gram510_right := by decide +kernel

private def box36653_10_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram510_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram511_run0 : Option (Grid 11) := box36653_10_gram511_run0Rows.map Grid.ofRows
private theorem box36653_10_gram511_run0_eq : (box36653_10_gram510_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram511_run0 := by decide +kernel

private theorem box36653_10_gram511_run : box36653_10_gram510_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram511_run0 :=
  box36653_10_gram511_run0_eq

private def box36653_10_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram511_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram511_left : Option (Grid 11) := box36653_10_gram511_leftRows.map Grid.ofRows
private theorem box36653_10_gram511_left_eq : splitChild? row36653Orientation.signs box36653_10_gram511_run0 0 0 0 5 (123794306852360) false = box36653_10_gram511_left := by decide +kernel

private def box36653_10_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram511_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram511_right : Option (Grid 11) := box36653_10_gram511_rightRows.map Grid.ofRows
private theorem box36653_10_gram511_right_eq : splitChild? row36653Orientation.signs box36653_10_gram511_run0 0 0 0 5 (123794306852360) true = box36653_10_gram511_right := by decide +kernel

private def box36653_10_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram511_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_10_gram512_run0 : Option (Grid 11) := box36653_10_gram512_run0Rows.map Grid.ofRows
private theorem box36653_10_gram512_run0_eq : (box36653_10_gram511_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_10_gram512_run0 := by decide +kernel

private theorem box36653_10_gram512_run : box36653_10_gram511_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_10_gram512_run0 :=
  box36653_10_gram512_run0_eq

def box36653_10_gram512 : Tree 11 := .close 2 0x80535380
private theorem box36653_10_gram512_checked : box36653_10_gram512.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram511_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram512_run (by decide +kernel)

private def box36653_10_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram511_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354508353a8a385438553805410))).map Grid.toRows)
private def box36653_10_gram513_run0 : Option (Grid 11) := box36653_10_gram513_run0Rows.map Grid.ofRows
private theorem box36653_10_gram513_run0_eq : (box36653_10_gram511_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354508353a8a385438553805410)) = box36653_10_gram513_run0 := by decide +kernel

private def box36653_10_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram513_run0.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_10_gram513_run8 : Option (Grid 11) := box36653_10_gram513_run8Rows.map Grid.ofRows
private theorem box36653_10_gram513_run8_eq : (box36653_10_gram513_run0.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_10_gram513_run8 := by decide +kernel

private theorem box36653_10_gram513_run : box36653_10_gram511_right.bind (run row36653Orientation.signs 10 0x8350853053a8a354508353a8a385438553805410) = box36653_10_gram513_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a354508353a8a385438553805410 box36653_10_gram513_run0_eq (box36653_10_gram513_run8_eq)

def box36653_10_gram513 : Tree 11 := .close 10 0x8350853053a8a354508353a8a385438553805410
private theorem box36653_10_gram513_checked : box36653_10_gram513.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram511_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram513_run (by decide +kernel)

def box36653_10_gram511 : Tree 11 := .split 1 0x53a8 0 5 (123794306852360) box36653_10_gram512 box36653_10_gram513
private theorem box36653_10_gram511_checked : box36653_10_gram511.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram510_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram511_run box36653_10_gram511_left_eq box36653_10_gram511_right_eq box36653_10_gram512_checked box36653_10_gram513_checked

private def box36653_10_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram510_right.bind (run row36653Orientation.signs 8 0x504154a0a043a0524051504154a8a3854385a2855380))).map Grid.toRows)
private def box36653_10_gram514_run0 : Option (Grid 11) := box36653_10_gram514_run0Rows.map Grid.ofRows
private theorem box36653_10_gram514_run0_eq : (box36653_10_gram510_right.bind (run row36653Orientation.signs 8 0x504154a0a043a0524051504154a8a3854385a2855380)) = box36653_10_gram514_run0 := by decide +kernel

private def box36653_10_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram514_run0.bind (run row36653Orientation.signs 3 0x504154a0a043))).map Grid.toRows)
private def box36653_10_gram514_run8 : Option (Grid 11) := box36653_10_gram514_run8Rows.map Grid.ofRows
private theorem box36653_10_gram514_run8_eq : (box36653_10_gram514_run0.bind (run row36653Orientation.signs 3 0x504154a0a043)) = box36653_10_gram514_run8 := by decide +kernel

private theorem box36653_10_gram514_run : box36653_10_gram510_right.bind (run row36653Orientation.signs 11 0x504154a0a043a0524051504154a8a3854385a2855380) = box36653_10_gram514_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x504154a0a043a0524051504154a8a3854385a2855380 box36653_10_gram514_run0_eq (box36653_10_gram514_run8_eq)

def box36653_10_gram514 : Tree 11 := .close 11 0x504154a0a043a0524051504154a8a3854385a2855380
private theorem box36653_10_gram514_checked : box36653_10_gram514.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram510_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram514_run (by decide +kernel)

def box36653_10_gram510 : Tree 11 := .split 6 0xa38440834380531040833180 5 8 (-23591716447108) box36653_10_gram511 box36653_10_gram514
private theorem box36653_10_gram510_checked : box36653_10_gram510.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram509_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram510_run box36653_10_gram510_left_eq box36653_10_gram510_right_eq box36653_10_gram511_checked box36653_10_gram514_checked

private def box36653_10_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram509_right.bind (run row36653Orientation.signs 8 0x438554104083438053605310608340836582318081308210))).map Grid.toRows)
private def box36653_10_gram515_run0 : Option (Grid 11) := box36653_10_gram515_run0Rows.map Grid.ofRows
private theorem box36653_10_gram515_run0_eq : (box36653_10_gram509_right.bind (run row36653Orientation.signs 8 0x438554104083438053605310608340836582318081308210)) = box36653_10_gram515_run0 := by decide +kernel

private def box36653_10_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram515_run0.bind (run row36653Orientation.signs 4 0x4385541040834380))).map Grid.toRows)
private def box36653_10_gram515_run8 : Option (Grid 11) := box36653_10_gram515_run8Rows.map Grid.ofRows
private theorem box36653_10_gram515_run8_eq : (box36653_10_gram515_run0.bind (run row36653Orientation.signs 4 0x4385541040834380)) = box36653_10_gram515_run8 := by decide +kernel

private theorem box36653_10_gram515_run : box36653_10_gram509_right.bind (run row36653Orientation.signs 12 0x438554104083438053605310608340836582318081308210) = box36653_10_gram515_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x438554104083438053605310608340836582318081308210 box36653_10_gram515_run0_eq (box36653_10_gram515_run8_eq)

private def box36653_10_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram515_run8 0 0 5 8 (-23591716447108) false).map Grid.toRows)
private def box36653_10_gram515_left : Option (Grid 11) := box36653_10_gram515_leftRows.map Grid.ofRows
private theorem box36653_10_gram515_left_eq : splitChild? row36653Orientation.signs box36653_10_gram515_run8 0 0 5 8 (-23591716447108) false = box36653_10_gram515_left := by decide +kernel

private def box36653_10_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram515_run8 0 0 5 8 (-23591716447108) true).map Grid.toRows)
private def box36653_10_gram515_right : Option (Grid 11) := box36653_10_gram515_rightRows.map Grid.ofRows
private theorem box36653_10_gram515_right_eq : splitChild? row36653Orientation.signs box36653_10_gram515_run8 0 0 5 8 (-23591716447108) true = box36653_10_gram515_right := by decide +kernel

private def box36653_10_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram515_left.bind (run row36653Orientation.signs 8 0x3164635431545463645361535431316065205320438532855083614361526052543153606530823053a84385328565846184a35464536543543153a84385a384))).map Grid.toRows)
private def box36653_10_gram516_run0 : Option (Grid 11) := box36653_10_gram516_run0Rows.map Grid.ofRows
private theorem box36653_10_gram516_run0_eq : (box36653_10_gram515_left.bind (run row36653Orientation.signs 8 0x3164635431545463645361535431316065205320438532855083614361526052543153606530823053a84385328565846184a35464536543543153a84385a384)) = box36653_10_gram516_run0 := by decide +kernel

private def box36653_10_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram516_run0.bind (run row36653Orientation.signs 8 0x3164635431545463645361535431316065205320438532855083614361526052543153606530823053a8438532856584))).map Grid.toRows)
private def box36653_10_gram516_run8 : Option (Grid 11) := box36653_10_gram516_run8Rows.map Grid.ofRows
private theorem box36653_10_gram516_run8_eq : (box36653_10_gram516_run0.bind (run row36653Orientation.signs 8 0x3164635431545463645361535431316065205320438532855083614361526052543153606530823053a8438532856584)) = box36653_10_gram516_run8 := by decide +kernel

private def box36653_10_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram516_run8.bind (run row36653Orientation.signs 8 0x3164635431545463645361535431316065205320438532855083614361526052))).map Grid.toRows)
private def box36653_10_gram516_run16 : Option (Grid 11) := box36653_10_gram516_run16Rows.map Grid.ofRows
private theorem box36653_10_gram516_run16_eq : (box36653_10_gram516_run8.bind (run row36653Orientation.signs 8 0x3164635431545463645361535431316065205320438532855083614361526052)) = box36653_10_gram516_run16 := by decide +kernel

private def box36653_10_gram516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram516_run16.bind (run row36653Orientation.signs 8 0x31646354315454636453615354313160))).map Grid.toRows)
private def box36653_10_gram516_run24 : Option (Grid 11) := box36653_10_gram516_run24Rows.map Grid.ofRows
private theorem box36653_10_gram516_run24_eq : (box36653_10_gram516_run16.bind (run row36653Orientation.signs 8 0x31646354315454636453615354313160)) = box36653_10_gram516_run24 := by decide +kernel

private theorem box36653_10_gram516_run : box36653_10_gram515_left.bind (run row36653Orientation.signs 32 0x3164635431545463645361535431316065205320438532855083614361526052543153606530823053a84385328565846184a35464536543543153a84385a384) = box36653_10_gram516_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x3164635431545463645361535431316065205320438532855083614361526052543153606530823053a84385328565846184a35464536543543153a84385a384 box36653_10_gram516_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x3164635431545463645361535431316065205320438532855083614361526052543153606530823053a8438532856584 box36653_10_gram516_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x3164635431545463645361535431316065205320438532855083614361526052 box36653_10_gram516_run16_eq (box36653_10_gram516_run24_eq)))

def box36653_10_gram516 : Tree 11 := .close 32 0x3164635431545463645361535431316065205320438532855083614361526052543153606530823053a84385328565846184a35464536543543153a84385a384
private theorem box36653_10_gram516_checked : box36653_10_gram516.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram515_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram516_run (by decide +kernel)

private def box36653_10_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram515_right.bind (run row36653Orientation.signs 8 0x40a54083a043a0524051504154a8a3854385a2855380))).map Grid.toRows)
private def box36653_10_gram517_run0 : Option (Grid 11) := box36653_10_gram517_run0Rows.map Grid.ofRows
private theorem box36653_10_gram517_run0_eq : (box36653_10_gram515_right.bind (run row36653Orientation.signs 8 0x40a54083a043a0524051504154a8a3854385a2855380)) = box36653_10_gram517_run0 := by decide +kernel

private def box36653_10_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram517_run0.bind (run row36653Orientation.signs 3 0x40a54083a043))).map Grid.toRows)
private def box36653_10_gram517_run8 : Option (Grid 11) := box36653_10_gram517_run8Rows.map Grid.ofRows
private theorem box36653_10_gram517_run8_eq : (box36653_10_gram517_run0.bind (run row36653Orientation.signs 3 0x40a54083a043)) = box36653_10_gram517_run8 := by decide +kernel

private theorem box36653_10_gram517_run : box36653_10_gram515_right.bind (run row36653Orientation.signs 11 0x40a54083a043a0524051504154a8a3854385a2855380) = box36653_10_gram517_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40a54083a043a0524051504154a8a3854385a2855380 box36653_10_gram517_run0_eq (box36653_10_gram517_run8_eq)

def box36653_10_gram517 : Tree 11 := .close 11 0x40a54083a043a0524051504154a8a3854385a2855380
private theorem box36653_10_gram517_checked : box36653_10_gram517.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram515_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram517_run (by decide +kernel)

def box36653_10_gram515 : Tree 11 := .split 12 0x438554104083438053605310608340836582318081308210 5 8 (-23591716447108) box36653_10_gram516 box36653_10_gram517
private theorem box36653_10_gram515_checked : box36653_10_gram515.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram509_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram515_run box36653_10_gram515_left_eq box36653_10_gram515_right_eq box36653_10_gram516_checked box36653_10_gram517_checked

def box36653_10_gram509 : Tree 11 := .split 1 0x53a8 0 8 (173895602054986) box36653_10_gram510 box36653_10_gram515
private theorem box36653_10_gram509_checked : box36653_10_gram509.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram499_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram509_run box36653_10_gram509_left_eq box36653_10_gram509_right_eq box36653_10_gram510_checked box36653_10_gram515_checked

def box36653_10_gram499 : Tree 11 := .split 1 0x8130 5 8 (-48642364048421) box36653_10_gram500 box36653_10_gram509
private theorem box36653_10_gram499_checked : box36653_10_gram499.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram467_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram499_run box36653_10_gram499_left_eq box36653_10_gram499_right_eq box36653_10_gram500_checked box36653_10_gram509_checked

def box36653_10_gram467 : Tree 11 := .split 2 0x21505320 0 8 (148844954453673) box36653_10_gram468 box36653_10_gram499
theorem box36653_10_gram467_checked : box36653_10_gram467.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram466_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram467_run box36653_10_gram467_left_eq box36653_10_gram467_right_eq box36653_10_gram468_checked box36653_10_gram499_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
