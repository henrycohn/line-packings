module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram598_run : box36653_15_gram597_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram597_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram597_left

private def box36653_15_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram597_left 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram598_left : Option (Grid 11) := box36653_15_gram598_leftRows.map Grid.ofRows
private theorem box36653_15_gram598_left_eq : splitChild? row36653Orientation.signs box36653_15_gram597_left 0 0 5 8 (-53751889668118) false = box36653_15_gram598_left := by decide +kernel

private def box36653_15_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram597_left 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram598_right : Option (Grid 11) := box36653_15_gram598_rightRows.map Grid.ofRows
private theorem box36653_15_gram598_right_eq : splitChild? row36653Orientation.signs box36653_15_gram597_left 0 0 5 8 (-53751889668118) true = box36653_15_gram598_right := by decide +kernel

private def box36653_15_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram598_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram599_run0 : Option (Grid 11) := box36653_15_gram599_run0Rows.map Grid.ofRows
private theorem box36653_15_gram599_run0_eq : (box36653_15_gram598_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram599_run0 := by decide +kernel

private theorem box36653_15_gram599_run : box36653_15_gram598_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram599_run0 :=
  box36653_15_gram599_run0_eq

private def box36653_15_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram599_run0 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram599_left : Option (Grid 11) := box36653_15_gram599_leftRows.map Grid.ofRows
private theorem box36653_15_gram599_left_eq : splitChild? row36653Orientation.signs box36653_15_gram599_run0 0 0 0 5 (127423732327198) false = box36653_15_gram599_left := by decide +kernel

private def box36653_15_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram599_run0 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram599_right : Option (Grid 11) := box36653_15_gram599_rightRows.map Grid.ofRows
private theorem box36653_15_gram599_right_eq : splitChild? row36653Orientation.signs box36653_15_gram599_run0 0 0 0 5 (127423732327198) true = box36653_15_gram599_right := by decide +kernel

private def box36653_15_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram599_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram600_run0 : Option (Grid 11) := box36653_15_gram600_run0Rows.map Grid.ofRows
private theorem box36653_15_gram600_run0_eq : (box36653_15_gram599_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram600_run0 := by decide +kernel

private theorem box36653_15_gram600_run : box36653_15_gram599_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram600_run0 :=
  box36653_15_gram600_run0_eq

private def box36653_15_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram600_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram600_left : Option (Grid 11) := box36653_15_gram600_leftRows.map Grid.ofRows
private theorem box36653_15_gram600_left_eq : splitChild? row36653Orientation.signs box36653_15_gram600_run0 0 0 0 8 (127423732327198) false = box36653_15_gram600_left := by decide +kernel

private def box36653_15_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram600_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram600_right : Option (Grid 11) := box36653_15_gram600_rightRows.map Grid.ofRows
private theorem box36653_15_gram600_right_eq : splitChild? row36653Orientation.signs box36653_15_gram600_run0 0 0 0 8 (127423732327198) true = box36653_15_gram600_right := by decide +kernel

private def box36653_15_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram600_left.bind (run row36653Orientation.signs 4 0x5310821031808150))).map Grid.toRows)
private def box36653_15_gram601_run0 : Option (Grid 11) := box36653_15_gram601_run0Rows.map Grid.ofRows
private theorem box36653_15_gram601_run0_eq : (box36653_15_gram600_left.bind (run row36653Orientation.signs 4 0x5310821031808150)) = box36653_15_gram601_run0 := by decide +kernel

private theorem box36653_15_gram601_run : box36653_15_gram600_left.bind (run row36653Orientation.signs 4 0x5310821031808150) = box36653_15_gram601_run0 :=
  box36653_15_gram601_run0_eq

private def box36653_15_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram601_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram601_left : Option (Grid 11) := box36653_15_gram601_leftRows.map Grid.ofRows
private theorem box36653_15_gram601_left_eq : splitChild? row36653Orientation.signs box36653_15_gram601_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram601_left := by decide +kernel

private def box36653_15_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram601_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram601_right : Option (Grid 11) := box36653_15_gram601_rightRows.map Grid.ofRows
private theorem box36653_15_gram601_right_eq : splitChild? row36653Orientation.signs box36653_15_gram601_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram601_right := by decide +kernel

private def box36653_15_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram601_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_15_gram602_run0 : Option (Grid 11) := box36653_15_gram602_run0Rows.map Grid.ofRows
private theorem box36653_15_gram602_run0_eq : (box36653_15_gram601_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_15_gram602_run0 := by decide +kernel

private def box36653_15_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram602_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_15_gram602_run8 : Option (Grid 11) := box36653_15_gram602_run8Rows.map Grid.ofRows
private theorem box36653_15_gram602_run8_eq : (box36653_15_gram602_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_15_gram602_run8 := by decide +kernel

private theorem box36653_15_gram602_run : box36653_15_gram601_left.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_15_gram602_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_15_gram602_run0_eq (box36653_15_gram602_run8_eq)

def box36653_15_gram602 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_15_gram602_checked : box36653_15_gram602.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram601_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram602_run (by decide +kernel)

private def box36653_15_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram601_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram603_run0 : Option (Grid 11) := box36653_15_gram603_run0Rows.map Grid.ofRows
private theorem box36653_15_gram603_run0_eq : (box36653_15_gram601_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram603_run0 := by decide +kernel

private theorem box36653_15_gram603_run : box36653_15_gram601_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram603_run0 :=
  box36653_15_gram603_run0_eq

def box36653_15_gram603 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram603_checked : box36653_15_gram603.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram601_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram603_run (by decide +kernel)

def box36653_15_gram601 : Tree 11 := .split 4 0x5310821031808150 5 8 (-78309170554478) box36653_15_gram602 box36653_15_gram603
private theorem box36653_15_gram601_checked : box36653_15_gram601.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram600_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram601_run box36653_15_gram601_left_eq box36653_15_gram601_right_eq box36653_15_gram602_checked box36653_15_gram603_checked

private def box36653_15_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram600_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_15_gram604_run0 : Option (Grid 11) := box36653_15_gram604_run0Rows.map Grid.ofRows
private theorem box36653_15_gram604_run0_eq : (box36653_15_gram600_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_15_gram604_run0 := by decide +kernel

private theorem box36653_15_gram604_run : box36653_15_gram600_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_15_gram604_run0 :=
  box36653_15_gram604_run0_eq

private def box36653_15_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram604_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram604_left : Option (Grid 11) := box36653_15_gram604_leftRows.map Grid.ofRows
private theorem box36653_15_gram604_left_eq : splitChild? row36653Orientation.signs box36653_15_gram604_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram604_left := by decide +kernel

private def box36653_15_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram604_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram604_right : Option (Grid 11) := box36653_15_gram604_rightRows.map Grid.ofRows
private theorem box36653_15_gram604_right_eq : splitChild? row36653Orientation.signs box36653_15_gram604_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram604_right := by decide +kernel

private def box36653_15_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram604_left.bind (run row36653Orientation.signs 4 0x5310821031808150))).map Grid.toRows)
private def box36653_15_gram605_run0 : Option (Grid 11) := box36653_15_gram605_run0Rows.map Grid.ofRows
private theorem box36653_15_gram605_run0_eq : (box36653_15_gram604_left.bind (run row36653Orientation.signs 4 0x5310821031808150)) = box36653_15_gram605_run0 := by decide +kernel

private theorem box36653_15_gram605_run : box36653_15_gram604_left.bind (run row36653Orientation.signs 4 0x5310821031808150) = box36653_15_gram605_run0 :=
  box36653_15_gram605_run0_eq

private def box36653_15_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram605_run0 0 0 0 5 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram605_left : Option (Grid 11) := box36653_15_gram605_leftRows.map Grid.ofRows
private theorem box36653_15_gram605_left_eq : splitChild? row36653Orientation.signs box36653_15_gram605_run0 0 0 0 5 (115145091884018) false = box36653_15_gram605_left := by decide +kernel

private def box36653_15_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram605_run0 0 0 0 5 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram605_right : Option (Grid 11) := box36653_15_gram605_rightRows.map Grid.ofRows
private theorem box36653_15_gram605_right_eq : splitChild? row36653Orientation.signs box36653_15_gram605_run0 0 0 0 5 (115145091884018) true = box36653_15_gram605_right := by decide +kernel

private def box36653_15_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram605_left.bind (run row36653Orientation.signs 8 0x853053a8a321a285a1855380318081502150))).map Grid.toRows)
private def box36653_15_gram606_run0 : Option (Grid 11) := box36653_15_gram606_run0Rows.map Grid.ofRows
private theorem box36653_15_gram606_run0_eq : (box36653_15_gram605_left.bind (run row36653Orientation.signs 8 0x853053a8a321a285a1855380318081502150)) = box36653_15_gram606_run0 := by decide +kernel

private def box36653_15_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram606_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_15_gram606_run8 : Option (Grid 11) := box36653_15_gram606_run8Rows.map Grid.ofRows
private theorem box36653_15_gram606_run8_eq : (box36653_15_gram606_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_15_gram606_run8 := by decide +kernel

private theorem box36653_15_gram606_run : box36653_15_gram605_left.bind (run row36653Orientation.signs 9 0x853053a8a321a285a1855380318081502150) = box36653_15_gram606_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a321a285a1855380318081502150 box36653_15_gram606_run0_eq (box36653_15_gram606_run8_eq)

def box36653_15_gram606 : Tree 11 := .close 9 0x853053a8a321a285a1855380318081502150
private theorem box36653_15_gram606_checked : box36653_15_gram606.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram605_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram606_run (by decide +kernel)

private def box36653_15_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram605_right.bind (run row36653Orientation.signs 8 0xa085a054a0838053a0525431a321315053a8a3214380a285a1855380318081502150))).map Grid.toRows)
private def box36653_15_gram607_run0 : Option (Grid 11) := box36653_15_gram607_run0Rows.map Grid.ofRows
private theorem box36653_15_gram607_run0_eq : (box36653_15_gram605_right.bind (run row36653Orientation.signs 8 0xa085a054a0838053a0525431a321315053a8a3214380a285a1855380318081502150)) = box36653_15_gram607_run0 := by decide +kernel

private def box36653_15_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram607_run0.bind (run row36653Orientation.signs 8 0xa085a054a0838053a0525431a321315053a8))).map Grid.toRows)
private def box36653_15_gram607_run8 : Option (Grid 11) := box36653_15_gram607_run8Rows.map Grid.ofRows
private theorem box36653_15_gram607_run8_eq : (box36653_15_gram607_run0.bind (run row36653Orientation.signs 8 0xa085a054a0838053a0525431a321315053a8)) = box36653_15_gram607_run8 := by decide +kernel

private def box36653_15_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram607_run8.bind (run row36653Orientation.signs 1 0xa085))).map Grid.toRows)
private def box36653_15_gram607_run16 : Option (Grid 11) := box36653_15_gram607_run16Rows.map Grid.ofRows
private theorem box36653_15_gram607_run16_eq : (box36653_15_gram607_run8.bind (run row36653Orientation.signs 1 0xa085)) = box36653_15_gram607_run16 := by decide +kernel

private theorem box36653_15_gram607_run : box36653_15_gram605_right.bind (run row36653Orientation.signs 17 0xa085a054a0838053a0525431a321315053a8a3214380a285a1855380318081502150) = box36653_15_gram607_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa085a054a0838053a0525431a321315053a8a3214380a285a1855380318081502150 box36653_15_gram607_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa085a054a0838053a0525431a321315053a8 box36653_15_gram607_run8_eq (box36653_15_gram607_run16_eq))

def box36653_15_gram607 : Tree 11 := .close 17 0xa085a054a0838053a0525431a321315053a8a3214380a285a1855380318081502150
private theorem box36653_15_gram607_checked : box36653_15_gram607.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram605_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram607_run (by decide +kernel)

def box36653_15_gram605 : Tree 11 := .split 4 0x5310821031808150 0 5 (115145091884018) box36653_15_gram606 box36653_15_gram607
private theorem box36653_15_gram605_checked : box36653_15_gram605.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram604_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram605_run box36653_15_gram605_left_eq box36653_15_gram605_right_eq box36653_15_gram606_checked box36653_15_gram607_checked

private def box36653_15_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram604_right.bind (run row36653Orientation.signs 6 0x50838053853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram608_run0 : Option (Grid 11) := box36653_15_gram608_run0Rows.map Grid.ofRows
private theorem box36653_15_gram608_run0_eq : (box36653_15_gram604_right.bind (run row36653Orientation.signs 6 0x50838053853053a8a3855380)) = box36653_15_gram608_run0 := by decide +kernel

private theorem box36653_15_gram608_run : box36653_15_gram604_right.bind (run row36653Orientation.signs 6 0x50838053853053a8a3855380) = box36653_15_gram608_run0 :=
  box36653_15_gram608_run0_eq

def box36653_15_gram608 : Tree 11 := .close 6 0x50838053853053a8a3855380
private theorem box36653_15_gram608_checked : box36653_15_gram608.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram604_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram608_run (by decide +kernel)

def box36653_15_gram604 : Tree 11 := .split 2 0x53103180 5 8 (-78309170554478) box36653_15_gram605 box36653_15_gram608
private theorem box36653_15_gram604_checked : box36653_15_gram604.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram600_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram604_run box36653_15_gram604_left_eq box36653_15_gram604_right_eq box36653_15_gram605_checked box36653_15_gram608_checked

def box36653_15_gram600 : Tree 11 := .split 1 0x2150 0 8 (127423732327198) box36653_15_gram601 box36653_15_gram604
private theorem box36653_15_gram600_checked : box36653_15_gram600.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram599_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram600_run box36653_15_gram600_left_eq box36653_15_gram600_right_eq box36653_15_gram601_checked box36653_15_gram604_checked

private def box36653_15_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram599_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_15_gram609_run0 : Option (Grid 11) := box36653_15_gram609_run0Rows.map Grid.ofRows
private theorem box36653_15_gram609_run0_eq : (box36653_15_gram599_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_15_gram609_run0 := by decide +kernel

private theorem box36653_15_gram609_run : box36653_15_gram599_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_15_gram609_run0 :=
  box36653_15_gram609_run0_eq

private def box36653_15_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram609_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram609_left : Option (Grid 11) := box36653_15_gram609_leftRows.map Grid.ofRows
private theorem box36653_15_gram609_left_eq : splitChild? row36653Orientation.signs box36653_15_gram609_run0 0 0 0 8 (127423732327198) false = box36653_15_gram609_left := by decide +kernel

private def box36653_15_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram609_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram609_right : Option (Grid 11) := box36653_15_gram609_rightRows.map Grid.ofRows
private theorem box36653_15_gram609_right_eq : splitChild? row36653Orientation.signs box36653_15_gram609_run0 0 0 0 8 (127423732327198) true = box36653_15_gram609_right := by decide +kernel

private theorem box36653_15_gram610_run : box36653_15_gram609_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram609_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram609_left

private def box36653_15_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram609_left 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram610_left : Option (Grid 11) := box36653_15_gram610_leftRows.map Grid.ofRows
private theorem box36653_15_gram610_left_eq : splitChild? row36653Orientation.signs box36653_15_gram609_left 0 0 5 8 (-78309170554478) false = box36653_15_gram610_left := by decide +kernel

private def box36653_15_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram609_left 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram610_right : Option (Grid 11) := box36653_15_gram610_rightRows.map Grid.ofRows
private theorem box36653_15_gram610_right_eq : splitChild? row36653Orientation.signs box36653_15_gram609_left 0 0 5 8 (-78309170554478) true = box36653_15_gram610_right := by decide +kernel

private def box36653_15_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram610_left.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_15_gram611_run0 : Option (Grid 11) := box36653_15_gram611_run0Rows.map Grid.ofRows
private theorem box36653_15_gram611_run0_eq : (box36653_15_gram610_left.bind (run row36653Orientation.signs 1 0x4251)) = box36653_15_gram611_run0 := by decide +kernel

private theorem box36653_15_gram611_run : box36653_15_gram610_left.bind (run row36653Orientation.signs 1 0x4251) = box36653_15_gram611_run0 :=
  box36653_15_gram611_run0_eq

private def box36653_15_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram611_run0 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram611_left : Option (Grid 11) := box36653_15_gram611_leftRows.map Grid.ofRows
private theorem box36653_15_gram611_left_eq : splitChild? row36653Orientation.signs box36653_15_gram611_run0 0 0 0 5 (139702372770378) false = box36653_15_gram611_left := by decide +kernel

private def box36653_15_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram611_run0 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram611_right : Option (Grid 11) := box36653_15_gram611_rightRows.map Grid.ofRows
private theorem box36653_15_gram611_right_eq : splitChild? row36653Orientation.signs box36653_15_gram611_run0 0 0 0 5 (139702372770378) true = box36653_15_gram611_right := by decide +kernel

private def box36653_15_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram611_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_15_gram612_run0 : Option (Grid 11) := box36653_15_gram612_run0Rows.map Grid.ofRows
private theorem box36653_15_gram612_run0_eq : (box36653_15_gram611_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_15_gram612_run0 := by decide +kernel

private def box36653_15_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram612_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_15_gram612_run8 : Option (Grid 11) := box36653_15_gram612_run8Rows.map Grid.ofRows
private theorem box36653_15_gram612_run8_eq : (box36653_15_gram612_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_15_gram612_run8 := by decide +kernel

private theorem box36653_15_gram612_run : box36653_15_gram611_left.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_15_gram612_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_15_gram612_run0_eq (box36653_15_gram612_run8_eq)

def box36653_15_gram612 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_15_gram612_checked : box36653_15_gram612.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram611_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram612_run (by decide +kernel)

private def box36653_15_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram611_right.bind (run row36653Orientation.signs 8 0x61846483a05243806120a2854051825081502150))).map Grid.toRows)
private def box36653_15_gram613_run0 : Option (Grid 11) := box36653_15_gram613_run0Rows.map Grid.ofRows
private theorem box36653_15_gram613_run0_eq : (box36653_15_gram611_right.bind (run row36653Orientation.signs 8 0x61846483a05243806120a2854051825081502150)) = box36653_15_gram613_run0 := by decide +kernel

private def box36653_15_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram613_run0.bind (run row36653Orientation.signs 2 0x61846483))).map Grid.toRows)
private def box36653_15_gram613_run8 : Option (Grid 11) := box36653_15_gram613_run8Rows.map Grid.ofRows
private theorem box36653_15_gram613_run8_eq : (box36653_15_gram613_run0.bind (run row36653Orientation.signs 2 0x61846483)) = box36653_15_gram613_run8 := by decide +kernel

private theorem box36653_15_gram613_run : box36653_15_gram611_right.bind (run row36653Orientation.signs 10 0x61846483a05243806120a2854051825081502150) = box36653_15_gram613_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x61846483a05243806120a2854051825081502150 box36653_15_gram613_run0_eq (box36653_15_gram613_run8_eq)

private def box36653_15_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram613_run8 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram613_left : Option (Grid 11) := box36653_15_gram613_leftRows.map Grid.ofRows
private theorem box36653_15_gram613_left_eq : splitChild? row36653Orientation.signs box36653_15_gram613_run8 0 0 0 8 (115145091884018) false = box36653_15_gram613_left := by decide +kernel

private def box36653_15_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram613_run8 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram613_right : Option (Grid 11) := box36653_15_gram613_rightRows.map Grid.ofRows
private theorem box36653_15_gram613_right_eq : splitChild? row36653Orientation.signs box36653_15_gram613_run8 0 0 0 8 (115145091884018) true = box36653_15_gram613_right := by decide +kernel

private def box36653_15_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram613_left.bind (run row36653Orientation.signs 5 0xa083a340a085a3844380))).map Grid.toRows)
private def box36653_15_gram614_run0 : Option (Grid 11) := box36653_15_gram614_run0Rows.map Grid.ofRows
private theorem box36653_15_gram614_run0_eq : (box36653_15_gram613_left.bind (run row36653Orientation.signs 5 0xa083a340a085a3844380)) = box36653_15_gram614_run0 := by decide +kernel

private theorem box36653_15_gram614_run : box36653_15_gram613_left.bind (run row36653Orientation.signs 5 0xa083a340a085a3844380) = box36653_15_gram614_run0 :=
  box36653_15_gram614_run0_eq

def box36653_15_gram614 : Tree 11 := .close 5 0xa083a340a085a3844380
private theorem box36653_15_gram614_checked : box36653_15_gram614.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram613_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram614_run (by decide +kernel)

private def box36653_15_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram613_right.bind (run row36653Orientation.signs 8 0xa085a083a052a34243804286a28540816431423143803180825081508210))).map Grid.toRows)
private def box36653_15_gram615_run0 : Option (Grid 11) := box36653_15_gram615_run0Rows.map Grid.ofRows
private theorem box36653_15_gram615_run0_eq : (box36653_15_gram613_right.bind (run row36653Orientation.signs 8 0xa085a083a052a34243804286a28540816431423143803180825081508210)) = box36653_15_gram615_run0 := by decide +kernel

private def box36653_15_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram615_run0.bind (run row36653Orientation.signs 7 0xa085a083a052a34243804286a285))).map Grid.toRows)
private def box36653_15_gram615_run8 : Option (Grid 11) := box36653_15_gram615_run8Rows.map Grid.ofRows
private theorem box36653_15_gram615_run8_eq : (box36653_15_gram615_run0.bind (run row36653Orientation.signs 7 0xa085a083a052a34243804286a285)) = box36653_15_gram615_run8 := by decide +kernel

private theorem box36653_15_gram615_run : box36653_15_gram613_right.bind (run row36653Orientation.signs 15 0xa085a083a052a34243804286a28540816431423143803180825081508210) = box36653_15_gram615_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa085a083a052a34243804286a28540816431423143803180825081508210 box36653_15_gram615_run0_eq (box36653_15_gram615_run8_eq)

def box36653_15_gram615 : Tree 11 := .close 15 0xa085a083a052a34243804286a28540816431423143803180825081508210
private theorem box36653_15_gram615_checked : box36653_15_gram615.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram613_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram615_run (by decide +kernel)

def box36653_15_gram613 : Tree 11 := .split 10 0x61846483a05243806120a2854051825081502150 0 8 (115145091884018) box36653_15_gram614 box36653_15_gram615
private theorem box36653_15_gram613_checked : box36653_15_gram613.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram611_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram613_run box36653_15_gram613_left_eq box36653_15_gram613_right_eq box36653_15_gram614_checked box36653_15_gram615_checked

def box36653_15_gram611 : Tree 11 := .split 1 0x4251 0 5 (139702372770378) box36653_15_gram612 box36653_15_gram613
private theorem box36653_15_gram611_checked : box36653_15_gram611.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram610_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram611_run box36653_15_gram611_left_eq box36653_15_gram611_right_eq box36653_15_gram612_checked box36653_15_gram613_checked

private def box36653_15_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram610_right.bind (run row36653Orientation.signs 5 0x5310a285318082508150))).map Grid.toRows)
private def box36653_15_gram616_run0 : Option (Grid 11) := box36653_15_gram616_run0Rows.map Grid.ofRows
private theorem box36653_15_gram616_run0_eq : (box36653_15_gram610_right.bind (run row36653Orientation.signs 5 0x5310a285318082508150)) = box36653_15_gram616_run0 := by decide +kernel

private theorem box36653_15_gram616_run : box36653_15_gram610_right.bind (run row36653Orientation.signs 5 0x5310a285318082508150) = box36653_15_gram616_run0 :=
  box36653_15_gram616_run0_eq

private def box36653_15_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram616_run0 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram616_left : Option (Grid 11) := box36653_15_gram616_leftRows.map Grid.ofRows
private theorem box36653_15_gram616_left_eq : splitChild? row36653Orientation.signs box36653_15_gram616_run0 0 0 0 5 (139702372770378) false = box36653_15_gram616_left := by decide +kernel

private def box36653_15_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram616_run0 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram616_right : Option (Grid 11) := box36653_15_gram616_rightRows.map Grid.ofRows
private theorem box36653_15_gram616_right_eq : splitChild? row36653Orientation.signs box36653_15_gram616_run0 0 0 0 5 (139702372770378) true = box36653_15_gram616_right := by decide +kernel

private def box36653_15_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram616_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a085a0525380))).map Grid.toRows)
private def box36653_15_gram617_run0 : Option (Grid 11) := box36653_15_gram617_run0Rows.map Grid.ofRows
private theorem box36653_15_gram617_run0_eq : (box36653_15_gram616_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a085a0525380)) = box36653_15_gram617_run0 := by decide +kernel

private theorem box36653_15_gram617_run : box36653_15_gram616_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a085a0525380) = box36653_15_gram617_run0 :=
  box36653_15_gram617_run0_eq

def box36653_15_gram617 : Tree 11 := .close 6 0x80a5a083a350a085a0525380
private theorem box36653_15_gram617_checked : box36653_15_gram617.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram616_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram617_run (by decide +kernel)

private def box36653_15_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram616_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a384a0524380a285408182508150))).map Grid.toRows)
private def box36653_15_gram618_run0 : Option (Grid 11) := box36653_15_gram618_run0Rows.map Grid.ofRows
private theorem box36653_15_gram618_run0_eq : (box36653_15_gram616_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a384a0524380a285408182508150)) = box36653_15_gram618_run0 := by decide +kernel

private def box36653_15_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram618_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340))).map Grid.toRows)
private def box36653_15_gram618_run8 : Option (Grid 11) := box36653_15_gram618_run8Rows.map Grid.ofRows
private theorem box36653_15_gram618_run8_eq : (box36653_15_gram618_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340)) = box36653_15_gram618_run8 := by decide +kernel

private theorem box36653_15_gram618_run : box36653_15_gram616_right.bind (run row36653Orientation.signs 11 0x80a5a083a340a085a384a0524380a285408182508150) = box36653_15_gram618_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a340a085a384a0524380a285408182508150 box36653_15_gram618_run0_eq (box36653_15_gram618_run8_eq)

def box36653_15_gram618 : Tree 11 := .close 11 0x80a5a083a340a085a384a0524380a285408182508150
private theorem box36653_15_gram618_checked : box36653_15_gram618.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram616_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram618_run (by decide +kernel)

def box36653_15_gram616 : Tree 11 := .split 5 0x5310a285318082508150 0 5 (139702372770378) box36653_15_gram617 box36653_15_gram618
private theorem box36653_15_gram616_checked : box36653_15_gram616.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram610_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram616_run box36653_15_gram616_left_eq box36653_15_gram616_right_eq box36653_15_gram617_checked box36653_15_gram618_checked

def box36653_15_gram610 : Tree 11 := .split 0 0x0 5 8 (-78309170554478) box36653_15_gram611 box36653_15_gram616
private theorem box36653_15_gram610_checked : box36653_15_gram610.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram609_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram610_run box36653_15_gram610_left_eq box36653_15_gram610_right_eq box36653_15_gram611_checked box36653_15_gram616_checked

private def box36653_15_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram609_right.bind (run row36653Orientation.signs 4 0xa384648343804083))).map Grid.toRows)
private def box36653_15_gram619_run0 : Option (Grid 11) := box36653_15_gram619_run0Rows.map Grid.ofRows
private theorem box36653_15_gram619_run0_eq : (box36653_15_gram609_right.bind (run row36653Orientation.signs 4 0xa384648343804083)) = box36653_15_gram619_run0 := by decide +kernel

private theorem box36653_15_gram619_run : box36653_15_gram609_right.bind (run row36653Orientation.signs 4 0xa384648343804083) = box36653_15_gram619_run0 :=
  box36653_15_gram619_run0_eq

private def box36653_15_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram619_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram619_left : Option (Grid 11) := box36653_15_gram619_leftRows.map Grid.ofRows
private theorem box36653_15_gram619_left_eq : splitChild? row36653Orientation.signs box36653_15_gram619_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram619_left := by decide +kernel

private def box36653_15_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram619_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram619_right : Option (Grid 11) := box36653_15_gram619_rightRows.map Grid.ofRows
private theorem box36653_15_gram619_right_eq : splitChild? row36653Orientation.signs box36653_15_gram619_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram619_right := by decide +kernel

private theorem box36653_15_gram620_run : box36653_15_gram619_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram619_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram619_left

private def box36653_15_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram619_left 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram620_left : Option (Grid 11) := box36653_15_gram620_leftRows.map Grid.ofRows
private theorem box36653_15_gram620_left_eq : splitChild? row36653Orientation.signs box36653_15_gram619_left 0 0 0 5 (139702372770378) false = box36653_15_gram620_left := by decide +kernel

private def box36653_15_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram619_left 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram620_right : Option (Grid 11) := box36653_15_gram620_rightRows.map Grid.ofRows
private theorem box36653_15_gram620_right_eq : splitChild? row36653Orientation.signs box36653_15_gram619_left 0 0 0 5 (139702372770378) true = box36653_15_gram620_right := by decide +kernel

private def box36653_15_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram620_left.bind (run row36653Orientation.signs 8 0x53a8a321a285532082103210a185318081502150))).map Grid.toRows)
private def box36653_15_gram621_run0 : Option (Grid 11) := box36653_15_gram621_run0Rows.map Grid.ofRows
private theorem box36653_15_gram621_run0_eq : (box36653_15_gram620_left.bind (run row36653Orientation.signs 8 0x53a8a321a285532082103210a185318081502150)) = box36653_15_gram621_run0 := by decide +kernel

private def box36653_15_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram621_run0.bind (run row36653Orientation.signs 2 0x53a8a321))).map Grid.toRows)
private def box36653_15_gram621_run8 : Option (Grid 11) := box36653_15_gram621_run8Rows.map Grid.ofRows
private theorem box36653_15_gram621_run8_eq : (box36653_15_gram621_run0.bind (run row36653Orientation.signs 2 0x53a8a321)) = box36653_15_gram621_run8 := by decide +kernel

private theorem box36653_15_gram621_run : box36653_15_gram620_left.bind (run row36653Orientation.signs 10 0x53a8a321a285532082103210a185318081502150) = box36653_15_gram621_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a321a285532082103210a185318081502150 box36653_15_gram621_run0_eq (box36653_15_gram621_run8_eq)

private def box36653_15_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram621_run8 0 0 0 8 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram621_left : Option (Grid 11) := box36653_15_gram621_leftRows.map Grid.ofRows
private theorem box36653_15_gram621_left_eq : splitChild? row36653Orientation.signs box36653_15_gram621_run8 0 0 0 8 (139702372770378) false = box36653_15_gram621_left := by decide +kernel

private def box36653_15_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram621_run8 0 0 0 8 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram621_right : Option (Grid 11) := box36653_15_gram621_rightRows.map Grid.ofRows
private theorem box36653_15_gram621_right_eq : splitChild? row36653Orientation.signs box36653_15_gram621_run8 0 0 0 8 (139702372770378) true = box36653_15_gram621_right := by decide +kernel

private def box36653_15_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram621_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431a32153803180))).map Grid.toRows)
private def box36653_15_gram622_run0 : Option (Grid 11) := box36653_15_gram622_run0Rows.map Grid.ofRows
private theorem box36653_15_gram622_run0_eq : (box36653_15_gram621_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431a32153803180)) = box36653_15_gram622_run0 := by decide +kernel

private theorem box36653_15_gram622_run : box36653_15_gram621_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431a32153803180) = box36653_15_gram622_run0 :=
  box36653_15_gram622_run0_eq

def box36653_15_gram622 : Tree 11 := .close 7 0x83a5a385a3545431a32153803180
private theorem box36653_15_gram622_checked : box36653_15_gram622.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram621_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram622_run (by decide +kernel)

private def box36653_15_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram621_right.bind (run row36653Orientation.signs 5 0x53a8a354543153803180))).map Grid.toRows)
private def box36653_15_gram623_run0 : Option (Grid 11) := box36653_15_gram623_run0Rows.map Grid.ofRows
private theorem box36653_15_gram623_run0_eq : (box36653_15_gram621_right.bind (run row36653Orientation.signs 5 0x53a8a354543153803180)) = box36653_15_gram623_run0 := by decide +kernel

private theorem box36653_15_gram623_run : box36653_15_gram621_right.bind (run row36653Orientation.signs 5 0x53a8a354543153803180) = box36653_15_gram623_run0 :=
  box36653_15_gram623_run0_eq

def box36653_15_gram623 : Tree 11 := .close 5 0x53a8a354543153803180
private theorem box36653_15_gram623_checked : box36653_15_gram623.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram621_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram623_run (by decide +kernel)

def box36653_15_gram621 : Tree 11 := .split 10 0x53a8a321a285532082103210a185318081502150 0 8 (139702372770378) box36653_15_gram622 box36653_15_gram623
private theorem box36653_15_gram621_checked : box36653_15_gram621.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram620_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram621_run box36653_15_gram621_left_eq box36653_15_gram621_right_eq box36653_15_gram622_checked box36653_15_gram623_checked

private def box36653_15_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram620_right.bind (run row36653Orientation.signs 8 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8a384618464314380652053206120312032106184605240516580318081502150))).map Grid.toRows)
private def box36653_15_gram624_run0 : Option (Grid 11) := box36653_15_gram624_run0Rows.map Grid.ofRows
private theorem box36653_15_gram624_run0_eq : (box36653_15_gram620_right.bind (run row36653Orientation.signs 8 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8a384618464314380652053206120312032106184605240516580318081502150)) = box36653_15_gram624_run0 := by decide +kernel

private def box36653_15_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram624_run0.bind (run row36653Orientation.signs 8 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8a3846184643143806520532061203120))).map Grid.toRows)
private def box36653_15_gram624_run8 : Option (Grid 11) := box36653_15_gram624_run8Rows.map Grid.ofRows
private theorem box36653_15_gram624_run8_eq : (box36653_15_gram624_run0.bind (run row36653Orientation.signs 8 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8a3846184643143806520532061203120)) = box36653_15_gram624_run8 := by decide +kernel

private def box36653_15_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram624_run8.bind (run row36653Orientation.signs 8 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8))).map Grid.toRows)
private def box36653_15_gram624_run16 : Option (Grid 11) := box36653_15_gram624_run16Rows.map Grid.ofRows
private theorem box36653_15_gram624_run16_eq : (box36653_15_gram624_run8.bind (run row36653Orientation.signs 8 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8)) = box36653_15_gram624_run16 := by decide +kernel

private def box36653_15_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram624_run16.bind (run row36653Orientation.signs 8 0x614061204086605264316520612065106184406360526431))).map Grid.toRows)
private def box36653_15_gram624_run24 : Option (Grid 11) := box36653_15_gram624_run24Rows.map Grid.ofRows
private theorem box36653_15_gram624_run24_eq : (box36653_15_gram624_run16.bind (run row36653Orientation.signs 8 0x614061204086605264316520612065106184406360526431)) = box36653_15_gram624_run24 := by decide +kernel

private def box36653_15_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram624_run24.bind (run row36653Orientation.signs 4 0x6140612040866052))).map Grid.toRows)
private def box36653_15_gram624_run32 : Option (Grid 11) := box36653_15_gram624_run32Rows.map Grid.ofRows
private theorem box36653_15_gram624_run32_eq : (box36653_15_gram624_run24.bind (run row36653Orientation.signs 4 0x6140612040866052)) = box36653_15_gram624_run32 := by decide +kernel

private theorem box36653_15_gram624_run : box36653_15_gram620_right.bind (run row36653Orientation.signs 36 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8a384618464314380652053206120312032106184605240516580318081502150) = box36653_15_gram624_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8a384618464314380652053206120312032106184605240516580318081502150 box36653_15_gram624_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8a3846184643143806520532061203120 box36653_15_gram624_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8 box36653_15_gram624_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x614061204086605264316520612065106184406360526431 box36653_15_gram624_run24_eq (box36653_15_gram624_run32_eq))))

def box36653_15_gram624 : Tree 11 := .close 36 0x614061204086605264316520612065106184406360526431652061206510618460526531643153a8a384618464314380652053206120312032106184605240516580318081502150
private theorem box36653_15_gram624_checked : box36653_15_gram624.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram620_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram624_run (by decide +kernel)

def box36653_15_gram620 : Tree 11 := .split 0 0x0 0 5 (139702372770378) box36653_15_gram621 box36653_15_gram624
private theorem box36653_15_gram620_checked : box36653_15_gram620.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram619_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram620_run box36653_15_gram620_left_eq box36653_15_gram620_right_eq box36653_15_gram621_checked box36653_15_gram624_checked

private theorem box36653_15_gram625_run : box36653_15_gram619_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram619_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram619_right

private def box36653_15_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram619_right 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram625_left : Option (Grid 11) := box36653_15_gram625_leftRows.map Grid.ofRows
private theorem box36653_15_gram625_left_eq : splitChild? row36653Orientation.signs box36653_15_gram619_right 0 0 0 5 (139702372770378) false = box36653_15_gram625_left := by decide +kernel

private def box36653_15_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram619_right 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram625_right : Option (Grid 11) := box36653_15_gram625_rightRows.map Grid.ofRows
private theorem box36653_15_gram625_right_eq : splitChild? row36653Orientation.signs box36653_15_gram619_right 0 0 0 5 (139702372770378) true = box36653_15_gram625_right := by decide +kernel

private def box36653_15_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram625_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a052a2858210825081502150))).map Grid.toRows)
private def box36653_15_gram626_run0 : Option (Grid 11) := box36653_15_gram626_run0Rows.map Grid.ofRows
private theorem box36653_15_gram626_run0_eq : (box36653_15_gram625_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a052a2858210825081502150)) = box36653_15_gram626_run0 := by decide +kernel

private def box36653_15_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram626_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340))).map Grid.toRows)
private def box36653_15_gram626_run8 : Option (Grid 11) := box36653_15_gram626_run8Rows.map Grid.ofRows
private theorem box36653_15_gram626_run8_eq : (box36653_15_gram626_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340)) = box36653_15_gram626_run8 := by decide +kernel

private theorem box36653_15_gram626_run : box36653_15_gram625_left.bind (run row36653Orientation.signs 11 0x80a5a083a340a085a083a052a2858210825081502150) = box36653_15_gram626_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a340a085a083a052a2858210825081502150 box36653_15_gram626_run0_eq (box36653_15_gram626_run8_eq)

def box36653_15_gram626 : Tree 11 := .close 11 0x80a5a083a340a085a083a052a2858210825081502150
private theorem box36653_15_gram626_checked : box36653_15_gram626.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram625_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram626_run (by decide +kernel)

private def box36653_15_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram625_right.bind (run row36653Orientation.signs 8 0x53a8a340a083a384a052438053203210a285405131808250))).map Grid.toRows)
private def box36653_15_gram627_run0 : Option (Grid 11) := box36653_15_gram627_run0Rows.map Grid.ofRows
private theorem box36653_15_gram627_run0_eq : (box36653_15_gram625_right.bind (run row36653Orientation.signs 8 0x53a8a340a083a384a052438053203210a285405131808250)) = box36653_15_gram627_run0 := by decide +kernel

private def box36653_15_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram627_run0.bind (run row36653Orientation.signs 4 0x53a8a340a083a384))).map Grid.toRows)
private def box36653_15_gram627_run8 : Option (Grid 11) := box36653_15_gram627_run8Rows.map Grid.ofRows
private theorem box36653_15_gram627_run8_eq : (box36653_15_gram627_run0.bind (run row36653Orientation.signs 4 0x53a8a340a083a384)) = box36653_15_gram627_run8 := by decide +kernel

private theorem box36653_15_gram627_run : box36653_15_gram625_right.bind (run row36653Orientation.signs 12 0x53a8a340a083a384a052438053203210a285405131808250) = box36653_15_gram627_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a340a083a384a052438053203210a285405131808250 box36653_15_gram627_run0_eq (box36653_15_gram627_run8_eq)

private def box36653_15_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram627_run8 0 0 0 8 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram627_left : Option (Grid 11) := box36653_15_gram627_leftRows.map Grid.ofRows
private theorem box36653_15_gram627_left_eq : splitChild? row36653Orientation.signs box36653_15_gram627_run8 0 0 0 8 (139702372770378) false = box36653_15_gram627_left := by decide +kernel

private def box36653_15_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram627_run8 0 0 0 8 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram627_right : Option (Grid 11) := box36653_15_gram627_rightRows.map Grid.ofRows
private theorem box36653_15_gram627_right_eq : splitChild? row36653Orientation.signs box36653_15_gram627_run8 0 0 0 8 (139702372770378) true = box36653_15_gram627_right := by decide +kernel

private def box36653_15_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram627_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431538031808150))).map Grid.toRows)
private def box36653_15_gram628_run0 : Option (Grid 11) := box36653_15_gram628_run0Rows.map Grid.ofRows
private theorem box36653_15_gram628_run0_eq : (box36653_15_gram627_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431538031808150)) = box36653_15_gram628_run0 := by decide +kernel

private theorem box36653_15_gram628_run : box36653_15_gram627_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431538031808150) = box36653_15_gram628_run0 :=
  box36653_15_gram628_run0_eq

def box36653_15_gram628 : Tree 11 := .close 7 0x83a5a385a3545431538031808150
private theorem box36653_15_gram628_checked : box36653_15_gram628.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram627_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram628_run (by decide +kernel)

private def box36653_15_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram627_right.bind (run row36653Orientation.signs 7 0x853053a8a3545431538043803180))).map Grid.toRows)
private def box36653_15_gram629_run0 : Option (Grid 11) := box36653_15_gram629_run0Rows.map Grid.ofRows
private theorem box36653_15_gram629_run0_eq : (box36653_15_gram627_right.bind (run row36653Orientation.signs 7 0x853053a8a3545431538043803180)) = box36653_15_gram629_run0 := by decide +kernel

private theorem box36653_15_gram629_run : box36653_15_gram627_right.bind (run row36653Orientation.signs 7 0x853053a8a3545431538043803180) = box36653_15_gram629_run0 :=
  box36653_15_gram629_run0_eq

def box36653_15_gram629 : Tree 11 := .close 7 0x853053a8a3545431538043803180
private theorem box36653_15_gram629_checked : box36653_15_gram629.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram627_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram629_run (by decide +kernel)

def box36653_15_gram627 : Tree 11 := .split 12 0x53a8a340a083a384a052438053203210a285405131808250 0 8 (139702372770378) box36653_15_gram628 box36653_15_gram629
private theorem box36653_15_gram627_checked : box36653_15_gram627.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram625_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram627_run box36653_15_gram627_left_eq box36653_15_gram627_right_eq box36653_15_gram628_checked box36653_15_gram629_checked

def box36653_15_gram625 : Tree 11 := .split 0 0x0 0 5 (139702372770378) box36653_15_gram626 box36653_15_gram627
private theorem box36653_15_gram625_checked : box36653_15_gram625.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram619_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram625_run box36653_15_gram625_left_eq box36653_15_gram625_right_eq box36653_15_gram626_checked box36653_15_gram627_checked

def box36653_15_gram619 : Tree 11 := .split 4 0xa384648343804083 5 8 (-78309170554478) box36653_15_gram620 box36653_15_gram625
private theorem box36653_15_gram619_checked : box36653_15_gram619.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram609_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram619_run box36653_15_gram619_left_eq box36653_15_gram619_right_eq box36653_15_gram620_checked box36653_15_gram625_checked

def box36653_15_gram609 : Tree 11 := .split 2 0x40512150 0 8 (127423732327198) box36653_15_gram610 box36653_15_gram619
private theorem box36653_15_gram609_checked : box36653_15_gram609.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram599_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram609_run box36653_15_gram609_left_eq box36653_15_gram609_right_eq box36653_15_gram610_checked box36653_15_gram619_checked

def box36653_15_gram599 : Tree 11 := .split 1 0x53a8 0 5 (127423732327198) box36653_15_gram600 box36653_15_gram609
private theorem box36653_15_gram599_checked : box36653_15_gram599.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram598_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram599_run box36653_15_gram599_left_eq box36653_15_gram599_right_eq box36653_15_gram600_checked box36653_15_gram609_checked

private def box36653_15_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram598_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram630_run0 : Option (Grid 11) := box36653_15_gram630_run0Rows.map Grid.ofRows
private theorem box36653_15_gram630_run0_eq : (box36653_15_gram598_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram630_run0 := by decide +kernel

private theorem box36653_15_gram630_run : box36653_15_gram598_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram630_run0 :=
  box36653_15_gram630_run0_eq

private def box36653_15_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram630_run0 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram630_left : Option (Grid 11) := box36653_15_gram630_leftRows.map Grid.ofRows
private theorem box36653_15_gram630_left_eq : splitChild? row36653Orientation.signs box36653_15_gram630_run0 0 0 0 5 (127423732327198) false = box36653_15_gram630_left := by decide +kernel

private def box36653_15_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram630_run0 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram630_right : Option (Grid 11) := box36653_15_gram630_rightRows.map Grid.ofRows
private theorem box36653_15_gram630_right_eq : splitChild? row36653Orientation.signs box36653_15_gram630_run0 0 0 0 5 (127423732327198) true = box36653_15_gram630_right := by decide +kernel

private def box36653_15_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram630_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram631_run0 : Option (Grid 11) := box36653_15_gram631_run0Rows.map Grid.ofRows
private theorem box36653_15_gram631_run0_eq : (box36653_15_gram630_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram631_run0 := by decide +kernel

private theorem box36653_15_gram631_run : box36653_15_gram630_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram631_run0 :=
  box36653_15_gram631_run0_eq

private def box36653_15_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram631_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram631_left : Option (Grid 11) := box36653_15_gram631_leftRows.map Grid.ofRows
private theorem box36653_15_gram631_left_eq : splitChild? row36653Orientation.signs box36653_15_gram631_run0 0 0 0 8 (127423732327198) false = box36653_15_gram631_left := by decide +kernel

private def box36653_15_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram631_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram631_right : Option (Grid 11) := box36653_15_gram631_rightRows.map Grid.ofRows
private theorem box36653_15_gram631_right_eq : splitChild? row36653Orientation.signs box36653_15_gram631_run0 0 0 0 8 (127423732327198) true = box36653_15_gram631_right := by decide +kernel

private def box36653_15_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram631_left.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a04380a340a083a0524051548043803210a385a285405154805380318082508150))).map Grid.toRows)
private def box36653_15_gram632_run0 : Option (Grid 11) := box36653_15_gram632_run0Rows.map Grid.ofRows
private theorem box36653_15_gram632_run0_eq : (box36653_15_gram631_left.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a04380a340a083a0524051548043803210a385a285405154805380318082508150)) = box36653_15_gram632_run0 := by decide +kernel

private def box36653_15_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram632_run0.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a04380a340a083a0524051548043803210))).map Grid.toRows)
private def box36653_15_gram632_run8 : Option (Grid 11) := box36653_15_gram632_run8Rows.map Grid.ofRows
private theorem box36653_15_gram632_run8_eq : (box36653_15_gram632_run0.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a04380a340a083a0524051548043803210)) = box36653_15_gram632_run8 := by decide +kernel

private def box36653_15_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram632_run8.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a0))).map Grid.toRows)
private def box36653_15_gram632_run16 : Option (Grid 11) := box36653_15_gram632_run16Rows.map Grid.ofRows
private theorem box36653_15_gram632_run16_eq : (box36653_15_gram632_run8.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a0)) = box36653_15_gram632_run16 := by decide +kernel

private def box36653_15_gram632_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram632_run16.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a380))).map Grid.toRows)
private def box36653_15_gram632_run24 : Option (Grid 11) := box36653_15_gram632_run24Rows.map Grid.ofRows
private theorem box36653_15_gram632_run24_eq : (box36653_15_gram632_run16.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a380)) = box36653_15_gram632_run24 := by decide +kernel

private def box36653_15_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram632_run24.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154))).map Grid.toRows)
private def box36653_15_gram632_run32 : Option (Grid 11) := box36653_15_gram632_run32Rows.map Grid.ofRows
private theorem box36653_15_gram632_run32_eq : (box36653_15_gram632_run24.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154)) = box36653_15_gram632_run32 := by decide +kernel

private def box36653_15_gram632_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram632_run32.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1))).map Grid.toRows)
private def box36653_15_gram632_run40 : Option (Grid 11) := box36653_15_gram632_run40Rows.map Grid.ofRows
private theorem box36653_15_gram632_run40_eq : (box36653_15_gram632_run32.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251405143803240542021a54263643254a1)) = box36653_15_gram632_run40 := by decide +kernel

private def box36653_15_gram632_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram632_run40.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251))).map Grid.toRows)
private def box36653_15_gram632_run48 : Option (Grid 11) := box36653_15_gram632_run48Rows.map Grid.ofRows
private theorem box36653_15_gram632_run48_eq : (box36653_15_gram632_run40.bind (run row36653Orientation.signs 8 0x70637643704360434362634264324251)) = box36653_15_gram632_run48 := by decide +kernel

private theorem box36653_15_gram632_run : box36653_15_gram631_left.bind (run row36653Orientation.signs 56 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a04380a340a083a0524051548043803210a385a285405154805380318082508150) = box36653_15_gram632_run48 :=
  run_from_eq row36653Orientation.signs 8 48 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a04380a340a083a0524051548043803210a385a285405154805380318082508150 box36653_15_gram632_run0_eq (run_from_eq row36653Orientation.signs 8 40 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a04380a340a083a0524051548043803210 box36653_15_gram632_run8_eq (run_from_eq row36653Orientation.signs 8 32 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a0 box36653_15_gram632_run16_eq (run_from_eq row36653Orientation.signs 8 24 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a380 box36653_15_gram632_run24_eq (run_from_eq row36653Orientation.signs 8 16 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154 box36653_15_gram632_run32_eq (run_from_eq row36653Orientation.signs 8 8 0x70637643704360434362634264324251405143803240542021a54263643254a1 box36653_15_gram632_run40_eq (box36653_15_gram632_run48_eq))))))

def box36653_15_gram632 : Tree 11 := .close 56 0x70637643704360434362634264324251405143803240542021a54263643254a1405154a04380a250a150a2403240a154a0834263a05264324251405154a0a3804380a24042866483a0834251405154a04380a340a083a0524051548043803210a385a285405154805380318082508150
private theorem box36653_15_gram632_checked : box36653_15_gram632.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram631_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram632_run (by decide +kernel)

private def box36653_15_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram631_right.bind (run row36653Orientation.signs 1 0x4083))).map Grid.toRows)
private def box36653_15_gram633_run0 : Option (Grid 11) := box36653_15_gram633_run0Rows.map Grid.ofRows
private theorem box36653_15_gram633_run0_eq : (box36653_15_gram631_right.bind (run row36653Orientation.signs 1 0x4083)) = box36653_15_gram633_run0 := by decide +kernel

private theorem box36653_15_gram633_run : box36653_15_gram631_right.bind (run row36653Orientation.signs 1 0x4083) = box36653_15_gram633_run0 :=
  box36653_15_gram633_run0_eq

private def box36653_15_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram633_run0 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram633_left : Option (Grid 11) := box36653_15_gram633_leftRows.map Grid.ofRows
private theorem box36653_15_gram633_left_eq : splitChild? row36653Orientation.signs box36653_15_gram633_run0 0 0 5 8 (-29194608781758) false = box36653_15_gram633_left := by decide +kernel

private def box36653_15_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram633_run0 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram633_right : Option (Grid 11) := box36653_15_gram633_rightRows.map Grid.ofRows
private theorem box36653_15_gram633_right_eq : splitChild? row36653Orientation.signs box36653_15_gram633_run0 0 0 5 8 (-29194608781758) true = box36653_15_gram633_right := by decide +kernel

private def box36653_15_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram633_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram634_run0 : Option (Grid 11) := box36653_15_gram634_run0Rows.map Grid.ofRows
private theorem box36653_15_gram634_run0_eq : (box36653_15_gram633_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram634_run0 := by decide +kernel

private theorem box36653_15_gram634_run : box36653_15_gram633_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram634_run0 :=
  box36653_15_gram634_run0_eq

def box36653_15_gram634 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram634_checked : box36653_15_gram634.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram633_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram634_run (by decide +kernel)

private def box36653_15_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram633_right.bind (run row36653Orientation.signs 8 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a0524251405154a0a340a21042866483a083a0524380a385a285a18540515480538082508150))).map Grid.toRows)
private def box36653_15_gram635_run0 : Option (Grid 11) := box36653_15_gram635_run0Rows.map Grid.ofRows
private theorem box36653_15_gram635_run0_eq : (box36653_15_gram633_right.bind (run row36653Orientation.signs 8 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a0524251405154a0a340a21042866483a083a0524380a385a285a18540515480538082508150)) = box36653_15_gram635_run0 := by decide +kernel

private def box36653_15_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram635_run0.bind (run row36653Orientation.signs 8 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a0524251405154a0a340a21042866483a083a0524380))).map Grid.toRows)
private def box36653_15_gram635_run8 : Option (Grid 11) := box36653_15_gram635_run8Rows.map Grid.ofRows
private theorem box36653_15_gram635_run8_eq : (box36653_15_gram635_run0.bind (run row36653Orientation.signs 8 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a0524251405154a0a340a21042866483a083a0524380)) = box36653_15_gram635_run8 := by decide +kernel

private def box36653_15_gram635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram635_run8.bind (run row36653Orientation.signs 8 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a05242514051))).map Grid.toRows)
private def box36653_15_gram635_run16 : Option (Grid 11) := box36653_15_gram635_run16Rows.map Grid.ofRows
private theorem box36653_15_gram635_run16_eq : (box36653_15_gram635_run8.bind (run row36653Orientation.signs 8 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a05242514051)) = box36653_15_gram635_run16 := by decide +kernel

private def box36653_15_gram635_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram635_run16.bind (run row36653Orientation.signs 8 0x43624251324021405420426354a14251405154a0))).map Grid.toRows)
private def box36653_15_gram635_run24 : Option (Grid 11) := box36653_15_gram635_run24Rows.map Grid.ofRows
private theorem box36653_15_gram635_run24_eq : (box36653_15_gram635_run16.bind (run row36653Orientation.signs 8 0x43624251324021405420426354a14251405154a0)) = box36653_15_gram635_run24 := by decide +kernel

private def box36653_15_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram635_run24.bind (run row36653Orientation.signs 2 0x43624251))).map Grid.toRows)
private def box36653_15_gram635_run32 : Option (Grid 11) := box36653_15_gram635_run32Rows.map Grid.ofRows
private theorem box36653_15_gram635_run32_eq : (box36653_15_gram635_run24.bind (run row36653Orientation.signs 2 0x43624251)) = box36653_15_gram635_run32 := by decide +kernel

private theorem box36653_15_gram635_run : box36653_15_gram633_right.bind (run row36653Orientation.signs 34 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a0524251405154a0a340a21042866483a083a0524380a385a285a18540515480538082508150) = box36653_15_gram635_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a0524251405154a0a340a21042866483a083a0524380a385a285a18540515480538082508150 box36653_15_gram635_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a0524251405154a0a340a21042866483a083a0524380 box36653_15_gram635_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a05242514051 box36653_15_gram635_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x43624251324021405420426354a14251405154a0 box36653_15_gram635_run24_eq (box36653_15_gram635_run32_eq))))

def box36653_15_gram635 : Tree 11 := .close 34 0x43624251324021405420426354a14251405154a0a4804380a1503240a083a0524251405154a0a340a21042866483a083a0524380a385a285a18540515480538082508150
private theorem box36653_15_gram635_checked : box36653_15_gram635.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram633_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram635_run (by decide +kernel)

def box36653_15_gram633 : Tree 11 := .split 1 0x4083 5 8 (-29194608781758) box36653_15_gram634 box36653_15_gram635
private theorem box36653_15_gram633_checked : box36653_15_gram633.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram631_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram633_run box36653_15_gram633_left_eq box36653_15_gram633_right_eq box36653_15_gram634_checked box36653_15_gram635_checked

def box36653_15_gram631 : Tree 11 := .split 1 0x2150 0 8 (127423732327198) box36653_15_gram632 box36653_15_gram633
private theorem box36653_15_gram631_checked : box36653_15_gram631.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram630_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram631_run box36653_15_gram631_left_eq box36653_15_gram631_right_eq box36653_15_gram632_checked box36653_15_gram633_checked

private def box36653_15_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram630_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_15_gram636_run0 : Option (Grid 11) := box36653_15_gram636_run0Rows.map Grid.ofRows
private theorem box36653_15_gram636_run0_eq : (box36653_15_gram630_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_15_gram636_run0 := by decide +kernel

private theorem box36653_15_gram636_run : box36653_15_gram630_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_15_gram636_run0 :=
  box36653_15_gram636_run0_eq

private def box36653_15_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram636_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram636_left : Option (Grid 11) := box36653_15_gram636_leftRows.map Grid.ofRows
private theorem box36653_15_gram636_left_eq : splitChild? row36653Orientation.signs box36653_15_gram636_run0 0 0 0 8 (127423732327198) false = box36653_15_gram636_left := by decide +kernel

private def box36653_15_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram636_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram636_right : Option (Grid 11) := box36653_15_gram636_rightRows.map Grid.ofRows
private theorem box36653_15_gram636_right_eq : splitChild? row36653Orientation.signs box36653_15_gram636_run0 0 0 0 8 (127423732327198) true = box36653_15_gram636_right := by decide +kernel

private def box36653_15_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram636_left.bind (run row36653Orientation.signs 8 0xa083a3406483a0834380a052a385a2854051548053808250))).map Grid.toRows)
private def box36653_15_gram637_run0 : Option (Grid 11) := box36653_15_gram637_run0Rows.map Grid.ofRows
private theorem box36653_15_gram637_run0_eq : (box36653_15_gram636_left.bind (run row36653Orientation.signs 8 0xa083a3406483a0834380a052a385a2854051548053808250)) = box36653_15_gram637_run0 := by decide +kernel

private def box36653_15_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram637_run0.bind (run row36653Orientation.signs 4 0xa083a3406483a083))).map Grid.toRows)
private def box36653_15_gram637_run8 : Option (Grid 11) := box36653_15_gram637_run8Rows.map Grid.ofRows
private theorem box36653_15_gram637_run8_eq : (box36653_15_gram637_run0.bind (run row36653Orientation.signs 4 0xa083a3406483a083)) = box36653_15_gram637_run8 := by decide +kernel

private theorem box36653_15_gram637_run : box36653_15_gram636_left.bind (run row36653Orientation.signs 12 0xa083a3406483a0834380a052a385a2854051548053808250) = box36653_15_gram637_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa083a3406483a0834380a052a385a2854051548053808250 box36653_15_gram637_run0_eq (box36653_15_gram637_run8_eq)

private def box36653_15_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram637_run8 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram637_left : Option (Grid 11) := box36653_15_gram637_leftRows.map Grid.ofRows
private theorem box36653_15_gram637_left_eq : splitChild? row36653Orientation.signs box36653_15_gram637_run8 0 0 5 8 (-29194608781758) false = box36653_15_gram637_left := by decide +kernel

private def box36653_15_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram637_run8 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram637_right : Option (Grid 11) := box36653_15_gram637_rightRows.map Grid.ofRows
private theorem box36653_15_gram637_right_eq : splitChild? row36653Orientation.signs box36653_15_gram637_run8 0 0 5 8 (-29194608781758) true = box36653_15_gram637_right := by decide +kernel

private def box36653_15_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram637_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a340a052405154a053a8a285a083a05240518250a34043855083a05253a8a2858250))).map Grid.toRows)
private def box36653_15_gram638_run0 : Option (Grid 11) := box36653_15_gram638_run0Rows.map Grid.ofRows
private theorem box36653_15_gram638_run0_eq : (box36653_15_gram637_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a340a052405154a053a8a285a083a05240518250a34043855083a05253a8a2858250)) = box36653_15_gram638_run0 := by decide +kernel

private def box36653_15_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram638_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a340a052405154a053a8a285a083a0524051))).map Grid.toRows)
private def box36653_15_gram638_run8 : Option (Grid 11) := box36653_15_gram638_run8Rows.map Grid.ofRows
private theorem box36653_15_gram638_run8_eq : (box36653_15_gram638_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a340a052405154a053a8a285a083a0524051)) = box36653_15_gram638_run8 := by decide +kernel

private def box36653_15_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram638_run8.bind (run row36653Orientation.signs 5 0x80a5a085a0835083a340))).map Grid.toRows)
private def box36653_15_gram638_run16 : Option (Grid 11) := box36653_15_gram638_run16Rows.map Grid.ofRows
private theorem box36653_15_gram638_run16_eq : (box36653_15_gram638_run8.bind (run row36653Orientation.signs 5 0x80a5a085a0835083a340)) = box36653_15_gram638_run16 := by decide +kernel

private theorem box36653_15_gram638_run : box36653_15_gram637_left.bind (run row36653Orientation.signs 21 0x80a5a085a0835083a340a052405154a053a8a285a083a05240518250a34043855083a05253a8a2858250) = box36653_15_gram638_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x80a5a085a0835083a340a052405154a053a8a285a083a05240518250a34043855083a05253a8a2858250 box36653_15_gram638_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x80a5a085a0835083a340a052405154a053a8a285a083a0524051 box36653_15_gram638_run8_eq (box36653_15_gram638_run16_eq))

def box36653_15_gram638 : Tree 11 := .close 21 0x80a5a085a0835083a340a052405154a053a8a285a083a05240518250a34043855083a05253a8a2858250
private theorem box36653_15_gram638_checked : box36653_15_gram638.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram637_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram638_run (by decide +kernel)

private def box36653_15_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram637_right.bind (run row36653Orientation.signs 8 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a052643254a164a043804250a340324042864385a285a185425140515480538082508150))).map Grid.toRows)
private def box36653_15_gram639_run0 : Option (Grid 11) := box36653_15_gram639_run0Rows.map Grid.ofRows
private theorem box36653_15_gram639_run0_eq : (box36653_15_gram637_right.bind (run row36653Orientation.signs 8 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a052643254a164a043804250a340324042864385a285a185425140515480538082508150)) = box36653_15_gram639_run0 := by decide +kernel

private def box36653_15_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram639_run0.bind (run row36653Orientation.signs 8 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a052643254a164a043804250a340324042864385))).map Grid.toRows)
private def box36653_15_gram639_run8 : Option (Grid 11) := box36653_15_gram639_run8Rows.map Grid.ofRows
private theorem box36653_15_gram639_run8_eq : (box36653_15_gram639_run0.bind (run row36653Orientation.signs 8 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a052643254a164a043804250a340324042864385)) = box36653_15_gram639_run8 := by decide +kernel

private def box36653_15_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram639_run8.bind (run row36653Orientation.signs 8 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a0526432))).map Grid.toRows)
private def box36653_15_gram639_run16 : Option (Grid 11) := box36653_15_gram639_run16Rows.map Grid.ofRows
private theorem box36653_15_gram639_run16_eq : (box36653_15_gram639_run8.bind (run row36653Orientation.signs 8 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a0526432)) = box36653_15_gram639_run16 := by decide +kernel

private def box36653_15_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram639_run16.bind (run row36653Orientation.signs 8 0x2184826482634263436263426432425143808240324054204263))).map Grid.toRows)
private def box36653_15_gram639_run24 : Option (Grid 11) := box36653_15_gram639_run24Rows.map Grid.ofRows
private theorem box36653_15_gram639_run24_eq : (box36653_15_gram639_run16.bind (run row36653Orientation.signs 8 0x2184826482634263436263426432425143808240324054204263)) = box36653_15_gram639_run24 := by decide +kernel

private def box36653_15_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram639_run24.bind (run row36653Orientation.signs 5 0x21848264826342634362))).map Grid.toRows)
private def box36653_15_gram639_run32 : Option (Grid 11) := box36653_15_gram639_run32Rows.map Grid.ofRows
private theorem box36653_15_gram639_run32_eq : (box36653_15_gram639_run24.bind (run row36653Orientation.signs 5 0x21848264826342634362)) = box36653_15_gram639_run32 := by decide +kernel

private theorem box36653_15_gram639_run : box36653_15_gram637_right.bind (run row36653Orientation.signs 37 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a052643254a164a043804250a340324042864385a285a185425140515480538082508150) = box36653_15_gram639_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a052643254a164a043804250a340324042864385a285a185425140515480538082508150 box36653_15_gram639_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a052643254a164a043804250a340324042864385 box36653_15_gram639_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a0526432 box36653_15_gram639_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x2184826482634263436263426432425143808240324054204263 box36653_15_gram639_run24_eq (box36653_15_gram639_run32_eq))))

def box36653_15_gram639 : Tree 11 := .close 37 0x21848264826342634362634264324251438082403240542042636432405154a03240a0834263a052643254a164a043804250a340324042864385a285a185425140515480538082508150
private theorem box36653_15_gram639_checked : box36653_15_gram639.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram637_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram639_run (by decide +kernel)

def box36653_15_gram637 : Tree 11 := .split 12 0xa083a3406483a0834380a052a385a2854051548053808250 5 8 (-29194608781758) box36653_15_gram638 box36653_15_gram639
private theorem box36653_15_gram637_checked : box36653_15_gram637.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram636_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram637_run box36653_15_gram637_left_eq box36653_15_gram637_right_eq box36653_15_gram638_checked box36653_15_gram639_checked

private def box36653_15_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram636_right.bind (run row36653Orientation.signs 5 0x43805310608340833180))).map Grid.toRows)
private def box36653_15_gram640_run0 : Option (Grid 11) := box36653_15_gram640_run0Rows.map Grid.ofRows
private theorem box36653_15_gram640_run0_eq : (box36653_15_gram636_right.bind (run row36653Orientation.signs 5 0x43805310608340833180)) = box36653_15_gram640_run0 := by decide +kernel

private theorem box36653_15_gram640_run : box36653_15_gram636_right.bind (run row36653Orientation.signs 5 0x43805310608340833180) = box36653_15_gram640_run0 :=
  box36653_15_gram640_run0_eq

private def box36653_15_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram640_run0 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram640_left : Option (Grid 11) := box36653_15_gram640_leftRows.map Grid.ofRows
private theorem box36653_15_gram640_left_eq : splitChild? row36653Orientation.signs box36653_15_gram640_run0 0 0 5 8 (-29194608781758) false = box36653_15_gram640_left := by decide +kernel

private def box36653_15_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram640_run0 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram640_right : Option (Grid 11) := box36653_15_gram640_rightRows.map Grid.ofRows
private theorem box36653_15_gram640_right_eq : splitChild? row36653Orientation.signs box36653_15_gram640_run0 0 0 5 8 (-29194608781758) true = box36653_15_gram640_right := by decide +kernel

private def box36653_15_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram640_left.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a1408153808250815053a8a385a285a185508353808250815053a8a385508353a8a3855380))).map Grid.toRows)
private def box36653_15_gram641_run0 : Option (Grid 11) := box36653_15_gram641_run0Rows.map Grid.ofRows
private theorem box36653_15_gram641_run0_eq : (box36653_15_gram640_left.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a1408153808250815053a8a385a285a185508353808250815053a8a385508353a8a3855380)) = box36653_15_gram641_run0 := by decide +kernel

private def box36653_15_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram641_run0.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a1408153808250815053a8a385a285a18550835380))).map Grid.toRows)
private def box36653_15_gram641_run8 : Option (Grid 11) := box36653_15_gram641_run8Rows.map Grid.ofRows
private theorem box36653_15_gram641_run8_eq : (box36653_15_gram641_run0.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a1408153808250815053a8a385a285a18550835380)) = box36653_15_gram641_run8 := by decide +kernel

private def box36653_15_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram641_run8.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a140815380))).map Grid.toRows)
private def box36653_15_gram641_run16 : Option (Grid 11) := box36653_15_gram641_run16Rows.map Grid.ofRows
private theorem box36653_15_gram641_run16_eq : (box36653_15_gram641_run8.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a140815380)) = box36653_15_gram641_run16 := by decide +kernel

private def box36653_15_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram641_run16.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385))).map Grid.toRows)
private def box36653_15_gram641_run24 : Option (Grid 11) := box36653_15_gram641_run24Rows.map Grid.ofRows
private theorem box36653_15_gram641_run24_eq : (box36653_15_gram641_run16.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385)) = box36653_15_gram641_run24 := by decide +kernel

private def box36653_15_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram641_run24.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083))).map Grid.toRows)
private def box36653_15_gram641_run32 : Option (Grid 11) := box36653_15_gram641_run32Rows.map Grid.ofRows
private theorem box36653_15_gram641_run32_eq : (box36653_15_gram641_run24.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083)) = box36653_15_gram641_run32 := by decide +kernel

private def box36653_15_gram641_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram641_run32.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a14081))).map Grid.toRows)
private def box36653_15_gram641_run40 : Option (Grid 11) := box36653_15_gram641_run40Rows.map Grid.ofRows
private theorem box36653_15_gram641_run40_eq : (box36653_15_gram641_run32.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a14081)) = box36653_15_gram641_run40 := by decide +kernel

private def box36653_15_gram641_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram641_run40.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150))).map Grid.toRows)
private def box36653_15_gram641_run48 : Option (Grid 11) := box36653_15_gram641_run48Rows.map Grid.ofRows
private theorem box36653_15_gram641_run48_eq : (box36653_15_gram641_run40.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150)) = box36653_15_gram641_run48 := by decide +kernel

private def box36653_15_gram641_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram641_run48.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385))).map Grid.toRows)
private def box36653_15_gram641_run56 : Option (Grid 11) := box36653_15_gram641_run56Rows.map Grid.ofRows
private theorem box36653_15_gram641_run56_eq : (box36653_15_gram641_run48.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385)) = box36653_15_gram641_run56 := by decide +kernel

private def box36653_15_gram641_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram641_run56.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a84286508364536582))).map Grid.toRows)
private def box36653_15_gram641_run64 : Option (Grid 11) := box36653_15_gram641_run64Rows.map Grid.ofRows
private theorem box36653_15_gram641_run64_eq : (box36653_15_gram641_run56.bind (run row36653Orientation.signs 8 0x50838053805282415380825081502150853053a84286508364536582)) = box36653_15_gram641_run64 := by decide +kernel

private def box36653_15_gram641_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram641_run64.bind (run row36653Orientation.signs 6 0x508380538052824153808250))).map Grid.toRows)
private def box36653_15_gram641_run72 : Option (Grid 11) := box36653_15_gram641_run72Rows.map Grid.ofRows
private theorem box36653_15_gram641_run72_eq : (box36653_15_gram641_run64.bind (run row36653Orientation.signs 6 0x508380538052824153808250)) = box36653_15_gram641_run72 := by decide +kernel

private theorem box36653_15_gram641_run : box36653_15_gram640_left.bind (run row36653Orientation.signs 78 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a1408153808250815053a8a385a285a185508353808250815053a8a385508353a8a3855380) = box36653_15_gram641_run72 :=
  run_from_eq row36653Orientation.signs 8 70 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a1408153808250815053a8a385a285a185508353808250815053a8a385508353a8a3855380 box36653_15_gram641_run0_eq (run_from_eq row36653Orientation.signs 8 62 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a1408153808250815053a8a385a285a18550835380 box36653_15_gram641_run8_eq (run_from_eq row36653Orientation.signs 8 54 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a140815380 box36653_15_gram641_run16_eq (run_from_eq row36653Orientation.signs 8 46 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385 box36653_15_gram641_run24_eq (run_from_eq row36653Orientation.signs 8 38 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083 box36653_15_gram641_run32_eq (run_from_eq row36653Orientation.signs 8 30 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a14081 box36653_15_gram641_run40_eq (run_from_eq row36653Orientation.signs 8 22 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150 box36653_15_gram641_run48_eq (run_from_eq row36653Orientation.signs 8 14 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385 box36653_15_gram641_run56_eq (run_from_eq row36653Orientation.signs 8 6 0x50838053805282415380825081502150853053a84286508364536582 box36653_15_gram641_run64_eq (box36653_15_gram641_run72_eq)))))))))

def box36653_15_gram641 : Tree 11 := .close 78 0x50838053805282415380825081502150853053a8428650836453658242a1538082502150a340421053a84385a285a1855083a0524081538082508150a34053a84385a2855083a05254a1408182508150a34053a84385a285a0835083a052408182508150a34053a8a3854385a285a185a0835083a05254a1408153808250815053a8a385a285a185508353808250815053a8a385508353a8a3855380
private theorem box36653_15_gram641_checked : box36653_15_gram641.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram640_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram641_run (by decide +kernel)

private def box36653_15_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram640_right.bind (run row36653Orientation.signs 8 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a34032406120541042104286618464836043a0524051438054a8a2854051548082508150))).map Grid.toRows)
private def box36653_15_gram642_run0 : Option (Grid 11) := box36653_15_gram642_run0Rows.map Grid.ofRows
private theorem box36653_15_gram642_run0_eq : (box36653_15_gram640_right.bind (run row36653Orientation.signs 8 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a34032406120541042104286618464836043a0524051438054a8a2854051548082508150)) = box36653_15_gram642_run0 := by decide +kernel

private def box36653_15_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram642_run0.bind (run row36653Orientation.signs 8 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a34032406120541042104286618464836043a052))).map Grid.toRows)
private def box36653_15_gram642_run8 : Option (Grid 11) := box36653_15_gram642_run8Rows.map Grid.ofRows
private theorem box36653_15_gram642_run8_eq : (box36653_15_gram642_run0.bind (run row36653Orientation.signs 8 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a34032406120541042104286618464836043a052)) = box36653_15_gram642_run8 := by decide +kernel

private def box36653_15_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram642_run8.bind (run row36653Orientation.signs 8 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a3403240))).map Grid.toRows)
private def box36653_15_gram642_run16 : Option (Grid 11) := box36653_15_gram642_run16Rows.map Grid.ofRows
private theorem box36653_15_gram642_run16_eq : (box36653_15_gram642_run8.bind (run row36653Orientation.signs 8 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a3403240)) = box36653_15_gram642_run16 := by decide +kernel

private def box36653_15_gram642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram642_run16.bind (run row36653Orientation.signs 8 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584))).map Grid.toRows)
private def box36653_15_gram642_run24 : Option (Grid 11) := box36653_15_gram642_run24Rows.map Grid.ofRows
private theorem box36653_15_gram642_run24_eq : (box36653_15_gram642_run16.bind (run row36653Orientation.signs 8 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584)) = box36653_15_gram642_run24 := by decide +kernel

private def box36653_15_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram642_run24.bind (run row36653Orientation.signs 8 0x60434362605242514051546021603240652061206510541042636043))).map Grid.toRows)
private def box36653_15_gram642_run32 : Option (Grid 11) := box36653_15_gram642_run32Rows.map Grid.ofRows
private theorem box36653_15_gram642_run32_eq : (box36653_15_gram642_run24.bind (run row36653Orientation.signs 8 0x60434362605242514051546021603240652061206510541042636043)) = box36653_15_gram642_run32 := by decide +kernel

private def box36653_15_gram642_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram642_run32.bind (run row36653Orientation.signs 6 0x604343626052425140515460))).map Grid.toRows)
private def box36653_15_gram642_run40 : Option (Grid 11) := box36653_15_gram642_run40Rows.map Grid.ofRows
private theorem box36653_15_gram642_run40_eq : (box36653_15_gram642_run32.bind (run row36653Orientation.signs 6 0x604343626052425140515460)) = box36653_15_gram642_run40 := by decide +kernel

private theorem box36653_15_gram642_run : box36653_15_gram640_right.bind (run row36653Orientation.signs 46 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a34032406120541042104286618464836043a0524051438054a8a2854051548082508150) = box36653_15_gram642_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a34032406120541042104286618464836043a0524051438054a8a2854051548082508150 box36653_15_gram642_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a34032406120541042104286618464836043a052 box36653_15_gram642_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a3403240 box36653_15_gram642_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584 box36653_15_gram642_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x60434362605242514051546021603240652061206510541042636043 box36653_15_gram642_run32_eq (box36653_15_gram642_run40_eq)))))

def box36653_15_gram642 : Tree 11 := .close 46 0x6043436260524251405154602160324065206120651054104263604360524051643154a03240612042866584a08361436043643264314380a34032406120541042104286618464836043a0524051438054a8a2854051548082508150
private theorem box36653_15_gram642_checked : box36653_15_gram642.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram640_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram642_run (by decide +kernel)

def box36653_15_gram640 : Tree 11 := .split 5 0x43805310608340833180 5 8 (-29194608781758) box36653_15_gram641 box36653_15_gram642
private theorem box36653_15_gram640_checked : box36653_15_gram640.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram636_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram640_run box36653_15_gram640_left_eq box36653_15_gram640_right_eq box36653_15_gram641_checked box36653_15_gram642_checked

def box36653_15_gram636 : Tree 11 := .split 2 0x40512150 0 8 (127423732327198) box36653_15_gram637 box36653_15_gram640
private theorem box36653_15_gram636_checked : box36653_15_gram636.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram630_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram636_run box36653_15_gram636_left_eq box36653_15_gram636_right_eq box36653_15_gram637_checked box36653_15_gram640_checked

def box36653_15_gram630 : Tree 11 := .split 1 0x53a8 0 5 (127423732327198) box36653_15_gram631 box36653_15_gram636
private theorem box36653_15_gram630_checked : box36653_15_gram630.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram598_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram630_run box36653_15_gram630_left_eq box36653_15_gram630_right_eq box36653_15_gram631_checked box36653_15_gram636_checked

def box36653_15_gram598 : Tree 11 := .split 0 0x0 5 8 (-53751889668118) box36653_15_gram599 box36653_15_gram630
theorem box36653_15_gram598_checked : box36653_15_gram598.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram597_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram598_run box36653_15_gram598_left_eq box36653_15_gram598_right_eq box36653_15_gram599_checked box36653_15_gram630_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
