module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

/-! # Gram checks for row 27034 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_5_gram331_run : box27034_5_gram330_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram330_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram330_left

private def box27034_5_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram330_left 0 0 4 6 (-112494026408898) false).map Grid.toRows)
private def box27034_5_gram331_left : Option (Grid 12) := box27034_5_gram331_leftRows.map Grid.ofRows
private theorem box27034_5_gram331_left_eq : splitChild? row27034Orientation.signs box27034_5_gram330_left 0 0 4 6 (-112494026408898) false = box27034_5_gram331_left := by decide +kernel

private def box27034_5_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram330_left 0 0 4 6 (-112494026408898) true).map Grid.toRows)
private def box27034_5_gram331_right : Option (Grid 12) := box27034_5_gram331_rightRows.map Grid.ofRows
private theorem box27034_5_gram331_right_eq : splitChild? row27034Orientation.signs box27034_5_gram330_left 0 0 4 6 (-112494026408898) true = box27034_5_gram331_right := by decide +kernel

private def box27034_5_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram331_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_5_gram332_run0 : Option (Grid 12) := box27034_5_gram332_run0Rows.map Grid.ofRows
private theorem box27034_5_gram332_run0_eq : (box27034_5_gram331_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_5_gram332_run0 := by decide +kernel

private theorem box27034_5_gram332_run : box27034_5_gram331_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_5_gram332_run0 :=
  box27034_5_gram332_run0_eq

private def box27034_5_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram332_run0 0 0 0 11 (158603368043979) false).map Grid.toRows)
private def box27034_5_gram332_left : Option (Grid 12) := box27034_5_gram332_leftRows.map Grid.ofRows
private theorem box27034_5_gram332_left_eq : splitChild? row27034Orientation.signs box27034_5_gram332_run0 0 0 0 11 (158603368043979) false = box27034_5_gram332_left := by decide +kernel

private def box27034_5_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram332_run0 0 0 0 11 (158603368043979) true).map Grid.toRows)
private def box27034_5_gram332_right : Option (Grid 12) := box27034_5_gram332_rightRows.map Grid.ofRows
private theorem box27034_5_gram332_right_eq : splitChild? row27034Orientation.signs box27034_5_gram332_run0 0 0 0 11 (158603368043979) true = box27034_5_gram332_right := by decide +kernel

private theorem box27034_5_gram333_run : box27034_5_gram332_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram332_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram332_left

private def box27034_5_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram332_left 0 0 0 6 (65738790323292) false).map Grid.toRows)
private def box27034_5_gram333_left : Option (Grid 12) := box27034_5_gram333_leftRows.map Grid.ofRows
private theorem box27034_5_gram333_left_eq : splitChild? row27034Orientation.signs box27034_5_gram332_left 0 0 0 6 (65738790323292) false = box27034_5_gram333_left := by decide +kernel

private def box27034_5_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram332_left 0 0 0 6 (65738790323292) true).map Grid.toRows)
private def box27034_5_gram333_right : Option (Grid 12) := box27034_5_gram333_rightRows.map Grid.ofRows
private theorem box27034_5_gram333_right_eq : splitChild? row27034Orientation.signs box27034_5_gram332_left 0 0 0 6 (65738790323292) true = box27034_5_gram333_right := by decide +kernel

private theorem box27034_5_gram334_run : box27034_5_gram333_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram333_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram333_left

private def box27034_5_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram333_left 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram334_left : Option (Grid 12) := box27034_5_gram334_leftRows.map Grid.ofRows
private theorem box27034_5_gram334_left_eq : splitChild? row27034Orientation.signs box27034_5_gram333_left 0 0 4 6 (-159249262494504) false = box27034_5_gram334_left := by decide +kernel

private def box27034_5_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram333_left 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram334_right : Option (Grid 12) := box27034_5_gram334_rightRows.map Grid.ofRows
private theorem box27034_5_gram334_right_eq : splitChild? row27034Orientation.signs box27034_5_gram333_left 0 0 4 6 (-159249262494504) true = box27034_5_gram334_right := by decide +kernel

private def box27034_5_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram334_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_5_gram335_run0 : Option (Grid 12) := box27034_5_gram335_run0Rows.map Grid.ofRows
private theorem box27034_5_gram335_run0_eq : (box27034_5_gram334_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_5_gram335_run0 := by decide +kernel

private theorem box27034_5_gram335_run : box27034_5_gram334_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_5_gram335_run0 :=
  box27034_5_gram335_run0_eq

private def box27034_5_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram335_run0 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram335_left : Option (Grid 12) := box27034_5_gram335_leftRows.map Grid.ofRows
private theorem box27034_5_gram335_left_eq : splitChild? row27034Orientation.signs box27034_5_gram335_run0 0 0 0 11 (134902802775913) false = box27034_5_gram335_left := by decide +kernel

private def box27034_5_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram335_run0 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram335_right : Option (Grid 12) := box27034_5_gram335_rightRows.map Grid.ofRows
private theorem box27034_5_gram335_right_eq : splitChild? row27034Orientation.signs box27034_5_gram335_run0 0 0 0 11 (134902802775913) true = box27034_5_gram335_right := by decide +kernel

private def box27034_5_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram335_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_5_gram336_run0 : Option (Grid 12) := box27034_5_gram336_run0Rows.map Grid.ofRows
private theorem box27034_5_gram336_run0_eq : (box27034_5_gram335_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_5_gram336_run0 := by decide +kernel

private theorem box27034_5_gram336_run : box27034_5_gram335_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_5_gram336_run0 :=
  box27034_5_gram336_run0_eq

private def box27034_5_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram336_run0 0 0 0 6 (42361172280489) false).map Grid.toRows)
private def box27034_5_gram336_left : Option (Grid 12) := box27034_5_gram336_leftRows.map Grid.ofRows
private theorem box27034_5_gram336_left_eq : splitChild? row27034Orientation.signs box27034_5_gram336_run0 0 0 0 6 (42361172280489) false = box27034_5_gram336_left := by decide +kernel

private def box27034_5_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram336_run0 0 0 0 6 (42361172280489) true).map Grid.toRows)
private def box27034_5_gram336_right : Option (Grid 12) := box27034_5_gram336_rightRows.map Grid.ofRows
private theorem box27034_5_gram336_right_eq : splitChild? row27034Orientation.signs box27034_5_gram336_run0 0 0 0 6 (42361172280489) true = box27034_5_gram336_right := by decide +kernel

private def box27034_5_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram336_left.bind (run row27034Orientation.signs 8 0x65b050b69043906265b092b69364b260))).map Grid.toRows)
private def box27034_5_gram337_run0 : Option (Grid 12) := box27034_5_gram337_run0Rows.map Grid.ofRows
private theorem box27034_5_gram337_run0_eq : (box27034_5_gram336_left.bind (run row27034Orientation.signs 8 0x65b050b69043906265b092b69364b260)) = box27034_5_gram337_run0 := by decide +kernel

private theorem box27034_5_gram337_run : box27034_5_gram336_left.bind (run row27034Orientation.signs 8 0x65b050b69043906265b092b69364b260) = box27034_5_gram337_run0 :=
  box27034_5_gram337_run0_eq

private def box27034_5_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram337_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram337_left : Option (Grid 12) := box27034_5_gram337_leftRows.map Grid.ofRows
private theorem box27034_5_gram337_left_eq : splitChild? row27034Orientation.signs box27034_5_gram337_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram337_left := by decide +kernel

private def box27034_5_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram337_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram337_right : Option (Grid 12) := box27034_5_gram337_rightRows.map Grid.ofRows
private theorem box27034_5_gram337_right_eq : splitChild? row27034Orientation.signs box27034_5_gram337_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram337_right := by decide +kernel

private def box27034_5_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram337_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_5_gram338_run0 : Option (Grid 12) := box27034_5_gram338_run0Rows.map Grid.ofRows
private theorem box27034_5_gram338_run0_eq : (box27034_5_gram337_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_5_gram338_run0 := by decide +kernel

private theorem box27034_5_gram338_run : box27034_5_gram337_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_5_gram338_run0 :=
  box27034_5_gram338_run0_eq

def box27034_5_gram338 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_5_gram338_checked : box27034_5_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram337_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram338_run (by decide +kernel)

private def box27034_5_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram337_right.bind (run row27034Orientation.signs 4 0x6054504154b0b460))).map Grid.toRows)
private def box27034_5_gram339_run0 : Option (Grid 12) := box27034_5_gram339_run0Rows.map Grid.ofRows
private theorem box27034_5_gram339_run0_eq : (box27034_5_gram337_right.bind (run row27034Orientation.signs 4 0x6054504154b0b460)) = box27034_5_gram339_run0 := by decide +kernel

private theorem box27034_5_gram339_run : box27034_5_gram337_right.bind (run row27034Orientation.signs 4 0x6054504154b0b460) = box27034_5_gram339_run0 :=
  box27034_5_gram339_run0_eq

def box27034_5_gram339 : Tree 12 := .close 4 0x6054504154b0b460
private theorem box27034_5_gram339_checked : box27034_5_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram337_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram339_run (by decide +kernel)

def box27034_5_gram337 : Tree 12 := .split 8 0x65b050b69043906265b092b69364b260 4 6 (-182626880537307) box27034_5_gram338 box27034_5_gram339
private theorem box27034_5_gram337_checked : box27034_5_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram336_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram337_run box27034_5_gram337_left_eq box27034_5_gram337_right_eq box27034_5_gram338_checked box27034_5_gram339_checked

private def box27034_5_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram336_right.bind (run row27034Orientation.signs 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260))).map Grid.toRows)
private def box27034_5_gram340_run0 : Option (Grid 12) := box27034_5_gram340_run0Rows.map Grid.ofRows
private theorem box27034_5_gram340_run0_eq : (box27034_5_gram336_right.bind (run row27034Orientation.signs 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260)) = box27034_5_gram340_run0 := by decide +kernel

private theorem box27034_5_gram340_run : box27034_5_gram336_right.bind (run row27034Orientation.signs 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260) = box27034_5_gram340_run0 :=
  box27034_5_gram340_run0_eq

private def box27034_5_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram340_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram340_left : Option (Grid 12) := box27034_5_gram340_leftRows.map Grid.ofRows
private theorem box27034_5_gram340_left_eq : splitChild? row27034Orientation.signs box27034_5_gram340_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram340_left := by decide +kernel

private def box27034_5_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram340_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram340_right : Option (Grid 12) := box27034_5_gram340_rightRows.map Grid.ofRows
private theorem box27034_5_gram340_right_eq : splitChild? row27034Orientation.signs box27034_5_gram340_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram340_right := by decide +kernel

private def box27034_5_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram340_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210))).map Grid.toRows)
private def box27034_5_gram341_run0 : Option (Grid 12) := box27034_5_gram341_run0Rows.map Grid.ofRows
private theorem box27034_5_gram341_run0_eq : (box27034_5_gram340_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210)) = box27034_5_gram341_run0 := by decide +kernel

private theorem box27034_5_gram341_run : box27034_5_gram340_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210) = box27034_5_gram341_run0 :=
  box27034_5_gram341_run0_eq

def box27034_5_gram341 : Tree 12 := .close 13 0x403232414231426032606340214042b6b4966394423121b03210
private theorem box27034_5_gram341_checked : box27034_5_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram340_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram341_run (by decide +kernel)

private def box27034_5_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram340_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_5_gram342_run0 : Option (Grid 12) := box27034_5_gram342_run0Rows.map Grid.ofRows
private theorem box27034_5_gram342_run0_eq : (box27034_5_gram340_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_5_gram342_run0 := by decide +kernel

private theorem box27034_5_gram342_run : box27034_5_gram340_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_5_gram342_run0 :=
  box27034_5_gram342_run0_eq

def box27034_5_gram342 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_5_gram342_checked : box27034_5_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram340_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram342_run (by decide +kernel)

def box27034_5_gram340 : Tree 12 := .split 16 0xb16561b021b0b16561b0b16561b0b16561b0b16565b061b042b650b665b0b260 4 6 (-182626880537307) box27034_5_gram341 box27034_5_gram342
private theorem box27034_5_gram340_checked : box27034_5_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram336_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram340_run box27034_5_gram340_left_eq box27034_5_gram340_right_eq box27034_5_gram341_checked box27034_5_gram342_checked

def box27034_5_gram336 : Tree 12 := .split 1 0xb310 0 6 (42361172280489) box27034_5_gram337 box27034_5_gram340
private theorem box27034_5_gram336_checked : box27034_5_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram335_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram336_run box27034_5_gram336_left_eq box27034_5_gram336_right_eq box27034_5_gram337_checked box27034_5_gram340_checked

private def box27034_5_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram335_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_5_gram343_run0 : Option (Grid 12) := box27034_5_gram343_run0Rows.map Grid.ofRows
private theorem box27034_5_gram343_run0_eq : (box27034_5_gram335_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_5_gram343_run0 := by decide +kernel

private theorem box27034_5_gram343_run : box27034_5_gram335_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_5_gram343_run0 :=
  box27034_5_gram343_run0_eq

private def box27034_5_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram343_run0 0 0 0 6 (42361172280489) false).map Grid.toRows)
private def box27034_5_gram343_left : Option (Grid 12) := box27034_5_gram343_leftRows.map Grid.ofRows
private theorem box27034_5_gram343_left_eq : splitChild? row27034Orientation.signs box27034_5_gram343_run0 0 0 0 6 (42361172280489) false = box27034_5_gram343_left := by decide +kernel

private def box27034_5_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram343_run0 0 0 0 6 (42361172280489) true).map Grid.toRows)
private def box27034_5_gram343_right : Option (Grid 12) := box27034_5_gram343_rightRows.map Grid.ofRows
private theorem box27034_5_gram343_right_eq : splitChild? row27034Orientation.signs box27034_5_gram343_run0 0 0 0 6 (42361172280489) true = box27034_5_gram343_right := by decide +kernel

private def box27034_5_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram343_left.bind (run row27034Orientation.signs 5 0x9043906292b69364b260))).map Grid.toRows)
private def box27034_5_gram344_run0 : Option (Grid 12) := box27034_5_gram344_run0Rows.map Grid.ofRows
private theorem box27034_5_gram344_run0_eq : (box27034_5_gram343_left.bind (run row27034Orientation.signs 5 0x9043906292b69364b260)) = box27034_5_gram344_run0 := by decide +kernel

private theorem box27034_5_gram344_run : box27034_5_gram343_left.bind (run row27034Orientation.signs 5 0x9043906292b69364b260) = box27034_5_gram344_run0 :=
  box27034_5_gram344_run0_eq

private def box27034_5_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram344_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram344_left : Option (Grid 12) := box27034_5_gram344_leftRows.map Grid.ofRows
private theorem box27034_5_gram344_left_eq : splitChild? row27034Orientation.signs box27034_5_gram344_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram344_left := by decide +kernel

private def box27034_5_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram344_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram344_right : Option (Grid 12) := box27034_5_gram344_rightRows.map Grid.ofRows
private theorem box27034_5_gram344_right_eq : splitChild? row27034Orientation.signs box27034_5_gram344_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram344_right := by decide +kernel

private def box27034_5_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram344_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_5_gram345_run0 : Option (Grid 12) := box27034_5_gram345_run0Rows.map Grid.ofRows
private theorem box27034_5_gram345_run0_eq : (box27034_5_gram344_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_5_gram345_run0 := by decide +kernel

private theorem box27034_5_gram345_run : box27034_5_gram344_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_5_gram345_run0 :=
  box27034_5_gram345_run0_eq

def box27034_5_gram345 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_5_gram345_checked : box27034_5_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram344_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram345_run (by decide +kernel)

private def box27034_5_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram344_right.bind (run row27034Orientation.signs 2 0xb364b460))).map Grid.toRows)
private def box27034_5_gram346_run0 : Option (Grid 12) := box27034_5_gram346_run0Rows.map Grid.ofRows
private theorem box27034_5_gram346_run0_eq : (box27034_5_gram344_right.bind (run row27034Orientation.signs 2 0xb364b460)) = box27034_5_gram346_run0 := by decide +kernel

private theorem box27034_5_gram346_run : box27034_5_gram344_right.bind (run row27034Orientation.signs 2 0xb364b460) = box27034_5_gram346_run0 :=
  box27034_5_gram346_run0_eq

def box27034_5_gram346 : Tree 12 := .close 2 0xb364b460
private theorem box27034_5_gram346_checked : box27034_5_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram344_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram346_run (by decide +kernel)

def box27034_5_gram344 : Tree 12 := .split 5 0x9043906292b69364b260 4 6 (-182626880537307) box27034_5_gram345 box27034_5_gram346
private theorem box27034_5_gram344_checked : box27034_5_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram343_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram344_run box27034_5_gram344_left_eq box27034_5_gram344_right_eq box27034_5_gram345_checked box27034_5_gram346_checked

private def box27034_5_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram343_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_5_gram347_run0 : Option (Grid 12) := box27034_5_gram347_run0Rows.map Grid.ofRows
private theorem box27034_5_gram347_run0_eq : (box27034_5_gram343_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_5_gram347_run0 := by decide +kernel

private theorem box27034_5_gram347_run : box27034_5_gram343_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_5_gram347_run0 :=
  box27034_5_gram347_run0_eq

private def box27034_5_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram347_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram347_left : Option (Grid 12) := box27034_5_gram347_leftRows.map Grid.ofRows
private theorem box27034_5_gram347_left_eq : splitChild? row27034Orientation.signs box27034_5_gram347_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram347_left := by decide +kernel

private def box27034_5_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram347_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram347_right : Option (Grid 12) := box27034_5_gram347_rightRows.map Grid.ofRows
private theorem box27034_5_gram347_right_eq : splitChild? row27034Orientation.signs box27034_5_gram347_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram347_right := by decide +kernel

private def box27034_5_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram347_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064))).map Grid.toRows)
private def box27034_5_gram348_run0 : Option (Grid 12) := box27034_5_gram348_run0Rows.map Grid.ofRows
private theorem box27034_5_gram348_run0_eq : (box27034_5_gram347_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064)) = box27034_5_gram348_run0 := by decide +kernel

private theorem box27034_5_gram348_run : box27034_5_gram347_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064) = box27034_5_gram348_run0 :=
  box27034_5_gram348_run0_eq

def box27034_5_gram348 : Tree 12 := .close 6 0x903193606340914063949064
private theorem box27034_5_gram348_checked : box27034_5_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram347_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram348_run (by decide +kernel)

private def box27034_5_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram347_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_5_gram349_run0 : Option (Grid 12) := box27034_5_gram349_run0Rows.map Grid.ofRows
private theorem box27034_5_gram349_run0_eq : (box27034_5_gram347_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_5_gram349_run0 := by decide +kernel

private theorem box27034_5_gram349_run : box27034_5_gram347_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_5_gram349_run0 :=
  box27034_5_gram349_run0_eq

def box27034_5_gram349 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_5_gram349_checked : box27034_5_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram347_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram349_run (by decide +kernel)

def box27034_5_gram347 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-182626880537307) box27034_5_gram348 box27034_5_gram349
private theorem box27034_5_gram347_checked : box27034_5_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram343_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram347_run box27034_5_gram347_left_eq box27034_5_gram347_right_eq box27034_5_gram348_checked box27034_5_gram349_checked

def box27034_5_gram343 : Tree 12 := .split 1 0xb310 0 6 (42361172280489) box27034_5_gram344 box27034_5_gram347
private theorem box27034_5_gram343_checked : box27034_5_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram335_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram343_run box27034_5_gram343_left_eq box27034_5_gram343_right_eq box27034_5_gram344_checked box27034_5_gram347_checked

def box27034_5_gram335 : Tree 12 := .split 2 0xb4966394 0 11 (134902802775913) box27034_5_gram336 box27034_5_gram343
private theorem box27034_5_gram335_checked : box27034_5_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram334_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram335_run box27034_5_gram335_left_eq box27034_5_gram335_right_eq box27034_5_gram336_checked box27034_5_gram343_checked

private theorem box27034_5_gram350_run : box27034_5_gram334_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram334_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram334_right

private def box27034_5_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram334_right 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram350_left : Option (Grid 12) := box27034_5_gram350_leftRows.map Grid.ofRows
private theorem box27034_5_gram350_left_eq : splitChild? row27034Orientation.signs box27034_5_gram334_right 0 0 0 11 (134902802775913) false = box27034_5_gram350_left := by decide +kernel

private def box27034_5_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram334_right 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram350_right : Option (Grid 12) := box27034_5_gram350_rightRows.map Grid.ofRows
private theorem box27034_5_gram350_right_eq : splitChild? row27034Orientation.signs box27034_5_gram334_right 0 0 0 11 (134902802775913) true = box27034_5_gram350_right := by decide +kernel

private def box27034_5_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram350_left.bind (run row27034Orientation.signs 6 0x50b665b0321021b0b430b130))).map Grid.toRows)
private def box27034_5_gram351_run0 : Option (Grid 12) := box27034_5_gram351_run0Rows.map Grid.ofRows
private theorem box27034_5_gram351_run0_eq : (box27034_5_gram350_left.bind (run row27034Orientation.signs 6 0x50b665b0321021b0b430b130)) = box27034_5_gram351_run0 := by decide +kernel

private theorem box27034_5_gram351_run : box27034_5_gram350_left.bind (run row27034Orientation.signs 6 0x50b665b0321021b0b430b130) = box27034_5_gram351_run0 :=
  box27034_5_gram351_run0_eq

private def box27034_5_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram351_run0 0 0 0 6 (42361172280489) false).map Grid.toRows)
private def box27034_5_gram351_left : Option (Grid 12) := box27034_5_gram351_leftRows.map Grid.ofRows
private theorem box27034_5_gram351_left_eq : splitChild? row27034Orientation.signs box27034_5_gram351_run0 0 0 0 6 (42361172280489) false = box27034_5_gram351_left := by decide +kernel

private def box27034_5_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram351_run0 0 0 0 6 (42361172280489) true).map Grid.toRows)
private def box27034_5_gram351_right : Option (Grid 12) := box27034_5_gram351_rightRows.map Grid.ofRows
private theorem box27034_5_gram351_right_eq : splitChild? row27034Orientation.signs box27034_5_gram351_run0 0 0 0 6 (42361172280489) true = box27034_5_gram351_right := by decide +kernel

private def box27034_5_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram351_left.bind (run row27034Orientation.signs 15 0x41b0b460b1606140b410b165614365b061b06310b165614361b063406320))).map Grid.toRows)
private def box27034_5_gram352_run0 : Option (Grid 12) := box27034_5_gram352_run0Rows.map Grid.ofRows
private theorem box27034_5_gram352_run0_eq : (box27034_5_gram351_left.bind (run row27034Orientation.signs 15 0x41b0b460b1606140b410b165614365b061b06310b165614361b063406320)) = box27034_5_gram352_run0 := by decide +kernel

private theorem box27034_5_gram352_run : box27034_5_gram351_left.bind (run row27034Orientation.signs 15 0x41b0b460b1606140b410b165614365b061b06310b165614361b063406320) = box27034_5_gram352_run0 :=
  box27034_5_gram352_run0_eq

def box27034_5_gram352 : Tree 12 := .close 15 0x41b0b460b1606140b410b165614365b061b06310b165614361b063406320
private theorem box27034_5_gram352_checked : box27034_5_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram351_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram352_run (by decide +kernel)

private def box27034_5_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram351_right.bind (run row27034Orientation.signs 13 0x406565b450b4504165b054b0b4605460b42042b650b665b0b260))).map Grid.toRows)
private def box27034_5_gram353_run0 : Option (Grid 12) := box27034_5_gram353_run0Rows.map Grid.ofRows
private theorem box27034_5_gram353_run0_eq : (box27034_5_gram351_right.bind (run row27034Orientation.signs 13 0x406565b450b4504165b054b0b4605460b42042b650b665b0b260)) = box27034_5_gram353_run0 := by decide +kernel

private theorem box27034_5_gram353_run : box27034_5_gram351_right.bind (run row27034Orientation.signs 13 0x406565b450b4504165b054b0b4605460b42042b650b665b0b260) = box27034_5_gram353_run0 :=
  box27034_5_gram353_run0_eq

def box27034_5_gram353 : Tree 12 := .close 13 0x406565b450b4504165b054b0b4605460b42042b650b665b0b260
private theorem box27034_5_gram353_checked : box27034_5_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram351_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram353_run (by decide +kernel)

def box27034_5_gram351 : Tree 12 := .split 6 0x50b665b0321021b0b430b130 0 6 (42361172280489) box27034_5_gram352 box27034_5_gram353
private theorem box27034_5_gram351_checked : box27034_5_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram350_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram351_run box27034_5_gram351_left_eq box27034_5_gram351_right_eq box27034_5_gram352_checked box27034_5_gram353_checked

private def box27034_5_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram350_right.bind (run row27034Orientation.signs 12 0x324032103241423121b0b140321042b621b0b460b260b430))).map Grid.toRows)
private def box27034_5_gram354_run0 : Option (Grid 12) := box27034_5_gram354_run0Rows.map Grid.ofRows
private theorem box27034_5_gram354_run0_eq : (box27034_5_gram350_right.bind (run row27034Orientation.signs 12 0x324032103241423121b0b140321042b621b0b460b260b430)) = box27034_5_gram354_run0 := by decide +kernel

private theorem box27034_5_gram354_run : box27034_5_gram350_right.bind (run row27034Orientation.signs 12 0x324032103241423121b0b140321042b621b0b460b260b430) = box27034_5_gram354_run0 :=
  box27034_5_gram354_run0_eq

def box27034_5_gram354 : Tree 12 := .close 12 0x324032103241423121b0b140321042b621b0b460b260b430
private theorem box27034_5_gram354_checked : box27034_5_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram350_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram354_run (by decide +kernel)

def box27034_5_gram350 : Tree 12 := .split 0 0x0 0 11 (134902802775913) box27034_5_gram351 box27034_5_gram354
private theorem box27034_5_gram350_checked : box27034_5_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram334_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram350_run box27034_5_gram350_left_eq box27034_5_gram350_right_eq box27034_5_gram351_checked box27034_5_gram354_checked

def box27034_5_gram334 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box27034_5_gram335 box27034_5_gram350
private theorem box27034_5_gram334_checked : box27034_5_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram333_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram334_run box27034_5_gram334_left_eq box27034_5_gram334_right_eq box27034_5_gram335_checked box27034_5_gram350_checked

private theorem box27034_5_gram355_run : box27034_5_gram333_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram333_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram333_right

private def box27034_5_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram333_right 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram355_left : Option (Grid 12) := box27034_5_gram355_leftRows.map Grid.ofRows
private theorem box27034_5_gram355_left_eq : splitChild? row27034Orientation.signs box27034_5_gram333_right 0 0 4 6 (-159249262494504) false = box27034_5_gram355_left := by decide +kernel

private def box27034_5_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram333_right 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram355_right : Option (Grid 12) := box27034_5_gram355_rightRows.map Grid.ofRows
private theorem box27034_5_gram355_right_eq : splitChild? row27034Orientation.signs box27034_5_gram333_right 0 0 4 6 (-159249262494504) true = box27034_5_gram355_right := by decide +kernel

private def box27034_5_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram355_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_5_gram356_run0 : Option (Grid 12) := box27034_5_gram356_run0Rows.map Grid.ofRows
private theorem box27034_5_gram356_run0_eq : (box27034_5_gram355_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_5_gram356_run0 := by decide +kernel

private theorem box27034_5_gram356_run : box27034_5_gram355_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_5_gram356_run0 :=
  box27034_5_gram356_run0_eq

private def box27034_5_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram356_run0 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram356_left : Option (Grid 12) := box27034_5_gram356_leftRows.map Grid.ofRows
private theorem box27034_5_gram356_left_eq : splitChild? row27034Orientation.signs box27034_5_gram356_run0 0 0 0 11 (134902802775913) false = box27034_5_gram356_left := by decide +kernel

private def box27034_5_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram356_run0 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram356_right : Option (Grid 12) := box27034_5_gram356_rightRows.map Grid.ofRows
private theorem box27034_5_gram356_right_eq : splitChild? row27034Orientation.signs box27034_5_gram356_run0 0 0 0 11 (134902802775913) true = box27034_5_gram356_right := by decide +kernel

private def box27034_5_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram356_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_5_gram357_run0 : Option (Grid 12) := box27034_5_gram357_run0Rows.map Grid.ofRows
private theorem box27034_5_gram357_run0_eq : (box27034_5_gram356_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_5_gram357_run0 := by decide +kernel

private theorem box27034_5_gram357_run : box27034_5_gram356_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_5_gram357_run0 :=
  box27034_5_gram357_run0_eq

private def box27034_5_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram357_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram357_left : Option (Grid 12) := box27034_5_gram357_leftRows.map Grid.ofRows
private theorem box27034_5_gram357_left_eq : splitChild? row27034Orientation.signs box27034_5_gram357_run0 0 0 0 6 (89116408366095) false = box27034_5_gram357_left := by decide +kernel

private def box27034_5_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram357_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram357_right : Option (Grid 12) := box27034_5_gram357_rightRows.map Grid.ofRows
private theorem box27034_5_gram357_right_eq : splitChild? row27034Orientation.signs box27034_5_gram357_run0 0 0 0 6 (89116408366095) true = box27034_5_gram357_right := by decide +kernel

private theorem box27034_5_gram358_run : box27034_5_gram357_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram357_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram357_left

private def box27034_5_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram357_left 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram358_left : Option (Grid 12) := box27034_5_gram358_leftRows.map Grid.ofRows
private theorem box27034_5_gram358_left_eq : splitChild? row27034Orientation.signs box27034_5_gram357_left 0 0 4 6 (-182626880537307) false = box27034_5_gram358_left := by decide +kernel

private def box27034_5_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram357_left 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram358_right : Option (Grid 12) := box27034_5_gram358_rightRows.map Grid.ofRows
private theorem box27034_5_gram358_right_eq : splitChild? row27034Orientation.signs box27034_5_gram357_left 0 0 4 6 (-182626880537307) true = box27034_5_gram358_right := by decide +kernel

private def box27034_5_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram358_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_5_gram359_run0 : Option (Grid 12) := box27034_5_gram359_run0Rows.map Grid.ofRows
private theorem box27034_5_gram359_run0_eq : (box27034_5_gram358_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_5_gram359_run0 := by decide +kernel

private theorem box27034_5_gram359_run : box27034_5_gram358_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_5_gram359_run0 :=
  box27034_5_gram359_run0_eq

def box27034_5_gram359 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_5_gram359_checked : box27034_5_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram358_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram359_run (by decide +kernel)

private def box27034_5_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram358_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_5_gram360_run0 : Option (Grid 12) := box27034_5_gram360_run0Rows.map Grid.ofRows
private theorem box27034_5_gram360_run0_eq : (box27034_5_gram358_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_5_gram360_run0 := by decide +kernel

private theorem box27034_5_gram360_run : box27034_5_gram358_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_5_gram360_run0 :=
  box27034_5_gram360_run0_eq

def box27034_5_gram360 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_5_gram360_checked : box27034_5_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram358_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram360_run (by decide +kernel)

def box27034_5_gram358 : Tree 12 := .split 0 0x0 4 6 (-182626880537307) box27034_5_gram359 box27034_5_gram360
private theorem box27034_5_gram358_checked : box27034_5_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram357_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram358_run box27034_5_gram358_left_eq box27034_5_gram358_right_eq box27034_5_gram359_checked box27034_5_gram360_checked

private def box27034_5_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram357_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260))).map Grid.toRows)
private def box27034_5_gram361_run0 : Option (Grid 12) := box27034_5_gram361_run0Rows.map Grid.ofRows
private theorem box27034_5_gram361_run0_eq : (box27034_5_gram357_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260)) = box27034_5_gram361_run0 := by decide +kernel

private theorem box27034_5_gram361_run : box27034_5_gram357_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260) = box27034_5_gram361_run0 :=
  box27034_5_gram361_run0_eq

private def box27034_5_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram361_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram361_left : Option (Grid 12) := box27034_5_gram361_leftRows.map Grid.ofRows
private theorem box27034_5_gram361_left_eq : splitChild? row27034Orientation.signs box27034_5_gram361_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram361_left := by decide +kernel

private def box27034_5_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram361_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram361_right : Option (Grid 12) := box27034_5_gram361_rightRows.map Grid.ofRows
private theorem box27034_5_gram361_right_eq : splitChild? row27034Orientation.signs box27034_5_gram361_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram361_right := by decide +kernel

private def box27034_5_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram361_left.bind (run row27034Orientation.signs 23 0x109490649063916290626042923161b0614021404296936492b3b963914361436340b140b4966394936442606340))).map Grid.toRows)
private def box27034_5_gram362_run0 : Option (Grid 12) := box27034_5_gram362_run0Rows.map Grid.ofRows
private theorem box27034_5_gram362_run0_eq : (box27034_5_gram361_left.bind (run row27034Orientation.signs 23 0x109490649063916290626042923161b0614021404296936492b3b963914361436340b140b4966394936442606340)) = box27034_5_gram362_run0 := by decide +kernel

private theorem box27034_5_gram362_run : box27034_5_gram361_left.bind (run row27034Orientation.signs 23 0x109490649063916290626042923161b0614021404296936492b3b963914361436340b140b4966394936442606340) = box27034_5_gram362_run0 :=
  box27034_5_gram362_run0_eq

def box27034_5_gram362 : Tree 12 := .close 23 0x109490649063916290626042923161b0614021404296936492b3b963914361436340b140b4966394936442606340
private theorem box27034_5_gram362_checked : box27034_5_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram361_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram362_run (by decide +kernel)

private def box27034_5_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram361_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340))).map Grid.toRows)
private def box27034_5_gram363_run0 : Option (Grid 12) := box27034_5_gram363_run0Rows.map Grid.ofRows
private theorem box27034_5_gram363_run0_eq : (box27034_5_gram361_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340)) = box27034_5_gram363_run0 := by decide +kernel

private theorem box27034_5_gram363_run : box27034_5_gram361_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340) = box27034_5_gram363_run0 :=
  box27034_5_gram363_run0_eq

def box27034_5_gram363 : Tree 12 := .close 4 0xb460b064b4636340
private theorem box27034_5_gram363_checked : box27034_5_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram361_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram363_run (by decide +kernel)

def box27034_5_gram361 : Tree 12 := .split 6 0xb3104231b120321021b0b260 4 6 (-182626880537307) box27034_5_gram362 box27034_5_gram363
private theorem box27034_5_gram361_checked : box27034_5_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram357_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram361_run box27034_5_gram361_left_eq box27034_5_gram361_right_eq box27034_5_gram362_checked box27034_5_gram363_checked

def box27034_5_gram357 : Tree 12 := .split 2 0xb140b310 0 6 (89116408366095) box27034_5_gram358 box27034_5_gram361
private theorem box27034_5_gram357_checked : box27034_5_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram356_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram357_run box27034_5_gram357_left_eq box27034_5_gram357_right_eq box27034_5_gram358_checked box27034_5_gram361_checked

private theorem box27034_5_gram364_run : box27034_5_gram356_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram356_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram356_right

private def box27034_5_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram356_right 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram364_left : Option (Grid 12) := box27034_5_gram364_leftRows.map Grid.ofRows
private theorem box27034_5_gram364_left_eq : splitChild? row27034Orientation.signs box27034_5_gram356_right 0 0 0 6 (89116408366095) false = box27034_5_gram364_left := by decide +kernel

private def box27034_5_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram356_right 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram364_right : Option (Grid 12) := box27034_5_gram364_rightRows.map Grid.ofRows
private theorem box27034_5_gram364_right_eq : splitChild? row27034Orientation.signs box27034_5_gram356_right 0 0 0 6 (89116408366095) true = box27034_5_gram364_right := by decide +kernel

private def box27034_5_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram364_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_5_gram365_run0 : Option (Grid 12) := box27034_5_gram365_run0Rows.map Grid.ofRows
private theorem box27034_5_gram365_run0_eq : (box27034_5_gram364_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_5_gram365_run0 := by decide +kernel

private theorem box27034_5_gram365_run : box27034_5_gram364_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_5_gram365_run0 :=
  box27034_5_gram365_run0_eq

private def box27034_5_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram365_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram365_left : Option (Grid 12) := box27034_5_gram365_leftRows.map Grid.ofRows
private theorem box27034_5_gram365_left_eq : splitChild? row27034Orientation.signs box27034_5_gram365_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram365_left := by decide +kernel

private def box27034_5_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram365_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram365_right : Option (Grid 12) := box27034_5_gram365_rightRows.map Grid.ofRows
private theorem box27034_5_gram365_right_eq : splitChild? row27034Orientation.signs box27034_5_gram365_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram365_right := by decide +kernel

private def box27034_5_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram365_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_5_gram366_run0 : Option (Grid 12) := box27034_5_gram366_run0Rows.map Grid.ofRows
private theorem box27034_5_gram366_run0_eq : (box27034_5_gram365_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_5_gram366_run0 := by decide +kernel

private theorem box27034_5_gram366_run : box27034_5_gram365_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_5_gram366_run0 :=
  box27034_5_gram366_run0_eq

def box27034_5_gram366 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_5_gram366_checked : box27034_5_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram365_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram366_run (by decide +kernel)

private def box27034_5_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram365_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_5_gram367_run0 : Option (Grid 12) := box27034_5_gram367_run0Rows.map Grid.ofRows
private theorem box27034_5_gram367_run0_eq : (box27034_5_gram365_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_5_gram367_run0 := by decide +kernel

private theorem box27034_5_gram367_run : box27034_5_gram365_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_5_gram367_run0 :=
  box27034_5_gram367_run0_eq

def box27034_5_gram367 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_5_gram367_checked : box27034_5_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram365_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram367_run (by decide +kernel)

def box27034_5_gram365 : Tree 12 := .split 1 0xb310 4 6 (-182626880537307) box27034_5_gram366 box27034_5_gram367
private theorem box27034_5_gram365_checked : box27034_5_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram364_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram365_run box27034_5_gram365_left_eq box27034_5_gram365_right_eq box27034_5_gram366_checked box27034_5_gram367_checked

private def box27034_5_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram364_right.bind (run row27034Orientation.signs 20 0x423121b03210b16561b021b0b16561b0b16565b365b0b410b310b12050b6936465b0b26063406140))).map Grid.toRows)
private def box27034_5_gram368_run0 : Option (Grid 12) := box27034_5_gram368_run0Rows.map Grid.ofRows
private theorem box27034_5_gram368_run0_eq : (box27034_5_gram364_right.bind (run row27034Orientation.signs 20 0x423121b03210b16561b021b0b16561b0b16565b365b0b410b310b12050b6936465b0b26063406140)) = box27034_5_gram368_run0 := by decide +kernel

private theorem box27034_5_gram368_run : box27034_5_gram364_right.bind (run row27034Orientation.signs 20 0x423121b03210b16561b021b0b16561b0b16565b365b0b410b310b12050b6936465b0b26063406140) = box27034_5_gram368_run0 :=
  box27034_5_gram368_run0_eq

private def box27034_5_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram368_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram368_left : Option (Grid 12) := box27034_5_gram368_leftRows.map Grid.ofRows
private theorem box27034_5_gram368_left_eq : splitChild? row27034Orientation.signs box27034_5_gram368_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram368_left := by decide +kernel

private def box27034_5_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram368_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram368_right : Option (Grid 12) := box27034_5_gram368_rightRows.map Grid.ofRows
private theorem box27034_5_gram368_right_eq : splitChild? row27034Orientation.signs box27034_5_gram368_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram368_right := by decide +kernel

private def box27034_5_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram368_left.bind (run row27034Orientation.signs 11 0x429692b4b96492b3b963b462634042b6b49663944260))).map Grid.toRows)
private def box27034_5_gram369_run0 : Option (Grid 12) := box27034_5_gram369_run0Rows.map Grid.ofRows
private theorem box27034_5_gram369_run0_eq : (box27034_5_gram368_left.bind (run row27034Orientation.signs 11 0x429692b4b96492b3b963b462634042b6b49663944260)) = box27034_5_gram369_run0 := by decide +kernel

private theorem box27034_5_gram369_run : box27034_5_gram368_left.bind (run row27034Orientation.signs 11 0x429692b4b96492b3b963b462634042b6b49663944260) = box27034_5_gram369_run0 :=
  box27034_5_gram369_run0_eq

def box27034_5_gram369 : Tree 12 := .close 11 0x429692b4b96492b3b963b462634042b6b49663944260
private theorem box27034_5_gram369_checked : box27034_5_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram368_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram369_run (by decide +kernel)

private def box27034_5_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram368_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_5_gram370_run0 : Option (Grid 12) := box27034_5_gram370_run0Rows.map Grid.ofRows
private theorem box27034_5_gram370_run0_eq : (box27034_5_gram368_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_5_gram370_run0 := by decide +kernel

private theorem box27034_5_gram370_run : box27034_5_gram368_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_5_gram370_run0 :=
  box27034_5_gram370_run0_eq

def box27034_5_gram370 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_5_gram370_checked : box27034_5_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram368_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram370_run (by decide +kernel)

def box27034_5_gram368 : Tree 12 := .split 20 0x423121b03210b16561b021b0b16561b0b16565b365b0b410b310b12050b6936465b0b26063406140 4 6 (-182626880537307) box27034_5_gram369 box27034_5_gram370
private theorem box27034_5_gram368_checked : box27034_5_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram364_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram368_run box27034_5_gram368_left_eq box27034_5_gram368_right_eq box27034_5_gram369_checked box27034_5_gram370_checked

def box27034_5_gram364 : Tree 12 := .split 0 0x0 0 6 (89116408366095) box27034_5_gram365 box27034_5_gram368
private theorem box27034_5_gram364_checked : box27034_5_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram356_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram364_run box27034_5_gram364_left_eq box27034_5_gram364_right_eq box27034_5_gram365_checked box27034_5_gram368_checked

def box27034_5_gram356 : Tree 12 := .split 3 0xb49642966394 0 11 (134902802775913) box27034_5_gram357 box27034_5_gram364
private theorem box27034_5_gram356_checked : box27034_5_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram355_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram356_run box27034_5_gram356_left_eq box27034_5_gram356_right_eq box27034_5_gram357_checked box27034_5_gram364_checked

private theorem box27034_5_gram371_run : box27034_5_gram355_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram355_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram355_right

private def box27034_5_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram355_right 0 0 0 11 (134902802775913) false).map Grid.toRows)
private def box27034_5_gram371_left : Option (Grid 12) := box27034_5_gram371_leftRows.map Grid.ofRows
private theorem box27034_5_gram371_left_eq : splitChild? row27034Orientation.signs box27034_5_gram355_right 0 0 0 11 (134902802775913) false = box27034_5_gram371_left := by decide +kernel

private def box27034_5_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram355_right 0 0 0 11 (134902802775913) true).map Grid.toRows)
private def box27034_5_gram371_right : Option (Grid 12) := box27034_5_gram371_rightRows.map Grid.ofRows
private theorem box27034_5_gram371_right_eq : splitChild? row27034Orientation.signs box27034_5_gram355_right 0 0 0 11 (134902802775913) true = box27034_5_gram371_right := by decide +kernel

private def box27034_5_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram371_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130))).map Grid.toRows)
private def box27034_5_gram372_run0 : Option (Grid 12) := box27034_5_gram372_run0Rows.map Grid.ofRows
private theorem box27034_5_gram372_run0_eq : (box27034_5_gram371_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130)) = box27034_5_gram372_run0 := by decide +kernel

private theorem box27034_5_gram372_run : box27034_5_gram371_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130) = box27034_5_gram372_run0 :=
  box27034_5_gram372_run0_eq

private def box27034_5_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram372_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram372_left : Option (Grid 12) := box27034_5_gram372_leftRows.map Grid.ofRows
private theorem box27034_5_gram372_left_eq : splitChild? row27034Orientation.signs box27034_5_gram372_run0 0 0 0 6 (89116408366095) false = box27034_5_gram372_left := by decide +kernel

private def box27034_5_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram372_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram372_right : Option (Grid 12) := box27034_5_gram372_rightRows.map Grid.ofRows
private theorem box27034_5_gram372_right_eq : splitChild? row27034Orientation.signs box27034_5_gram372_run0 0 0 0 6 (89116408366095) true = box27034_5_gram372_right := by decide +kernel

private def box27034_5_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram372_left.bind (run row27034Orientation.signs 8 0x642042b66420426042b6423121b0b260))).map Grid.toRows)
private def box27034_5_gram373_run0 : Option (Grid 12) := box27034_5_gram373_run0Rows.map Grid.ofRows
private theorem box27034_5_gram373_run0_eq : (box27034_5_gram372_left.bind (run row27034Orientation.signs 8 0x642042b66420426042b6423121b0b260)) = box27034_5_gram373_run0 := by decide +kernel

private theorem box27034_5_gram373_run : box27034_5_gram372_left.bind (run row27034Orientation.signs 8 0x642042b66420426042b6423121b0b260) = box27034_5_gram373_run0 :=
  box27034_5_gram373_run0_eq

def box27034_5_gram373 : Tree 12 := .close 8 0x642042b66420426042b6423121b0b260
private theorem box27034_5_gram373_checked : box27034_5_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram372_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram373_run (by decide +kernel)

private def box27034_5_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram372_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_5_gram374_run0 : Option (Grid 12) := box27034_5_gram374_run0Rows.map Grid.ofRows
private theorem box27034_5_gram374_run0_eq : (box27034_5_gram372_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_5_gram374_run0 := by decide +kernel

private theorem box27034_5_gram374_run : box27034_5_gram372_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_5_gram374_run0 :=
  box27034_5_gram374_run0_eq

private def box27034_5_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram374_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram374_left : Option (Grid 12) := box27034_5_gram374_leftRows.map Grid.ofRows
private theorem box27034_5_gram374_left_eq : splitChild? row27034Orientation.signs box27034_5_gram374_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram374_left := by decide +kernel

private def box27034_5_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram374_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram374_right : Option (Grid 12) := box27034_5_gram374_rightRows.map Grid.ofRows
private theorem box27034_5_gram374_right_eq : splitChild? row27034Orientation.signs box27034_5_gram374_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram374_right := by decide +kernel

private def box27034_5_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram374_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_5_gram375_run0 : Option (Grid 12) := box27034_5_gram375_run0Rows.map Grid.ofRows
private theorem box27034_5_gram375_run0_eq : (box27034_5_gram374_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_5_gram375_run0 := by decide +kernel

private theorem box27034_5_gram375_run : box27034_5_gram374_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_5_gram375_run0 :=
  box27034_5_gram375_run0_eq

def box27034_5_gram375 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_5_gram375_checked : box27034_5_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram374_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram375_run (by decide +kernel)

private def box27034_5_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram374_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_5_gram376_run0 : Option (Grid 12) := box27034_5_gram376_run0Rows.map Grid.ofRows
private theorem box27034_5_gram376_run0_eq : (box27034_5_gram374_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_5_gram376_run0 := by decide +kernel

private theorem box27034_5_gram376_run : box27034_5_gram374_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_5_gram376_run0 :=
  box27034_5_gram376_run0_eq

def box27034_5_gram376 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_5_gram376_checked : box27034_5_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram374_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram376_run (by decide +kernel)

def box27034_5_gram374 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-135871644451701) box27034_5_gram375 box27034_5_gram376
private theorem box27034_5_gram374_checked : box27034_5_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram372_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram374_run box27034_5_gram374_left_eq box27034_5_gram374_right_eq box27034_5_gram375_checked box27034_5_gram376_checked

def box27034_5_gram372 : Tree 12 := .split 6 0x4210321021b0b260b430b130 0 6 (89116408366095) box27034_5_gram373 box27034_5_gram374
private theorem box27034_5_gram372_checked : box27034_5_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram371_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram372_run box27034_5_gram372_left_eq box27034_5_gram372_right_eq box27034_5_gram373_checked box27034_5_gram374_checked

private def box27034_5_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram371_right.bind (run row27034Orientation.signs 14 0x40626042423121b04210321042b6b14321b0b460b260b430b130b310))).map Grid.toRows)
private def box27034_5_gram377_run0 : Option (Grid 12) := box27034_5_gram377_run0Rows.map Grid.ofRows
private theorem box27034_5_gram377_run0_eq : (box27034_5_gram371_right.bind (run row27034Orientation.signs 14 0x40626042423121b04210321042b6b14321b0b460b260b430b130b310)) = box27034_5_gram377_run0 := by decide +kernel

private theorem box27034_5_gram377_run : box27034_5_gram371_right.bind (run row27034Orientation.signs 14 0x40626042423121b04210321042b6b14321b0b460b260b430b130b310) = box27034_5_gram377_run0 :=
  box27034_5_gram377_run0_eq

def box27034_5_gram377 : Tree 12 := .close 14 0x40626042423121b04210321042b6b14321b0b460b260b430b130b310
private theorem box27034_5_gram377_checked : box27034_5_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram371_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram377_run (by decide +kernel)

def box27034_5_gram371 : Tree 12 := .split 0 0x0 0 11 (134902802775913) box27034_5_gram372 box27034_5_gram377
private theorem box27034_5_gram371_checked : box27034_5_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram355_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram371_run box27034_5_gram371_left_eq box27034_5_gram371_right_eq box27034_5_gram372_checked box27034_5_gram377_checked

def box27034_5_gram355 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box27034_5_gram356 box27034_5_gram371
private theorem box27034_5_gram355_checked : box27034_5_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram333_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram355_run box27034_5_gram355_left_eq box27034_5_gram355_right_eq box27034_5_gram356_checked box27034_5_gram371_checked

def box27034_5_gram333 : Tree 12 := .split 0 0x0 0 6 (65738790323292) box27034_5_gram334 box27034_5_gram355
private theorem box27034_5_gram333_checked : box27034_5_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram332_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram333_run box27034_5_gram333_left_eq box27034_5_gram333_right_eq box27034_5_gram334_checked box27034_5_gram355_checked

private def box27034_5_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram332_right.bind (run row27034Orientation.signs 5 0x50b3b143b430b120b310))).map Grid.toRows)
private def box27034_5_gram378_run0 : Option (Grid 12) := box27034_5_gram378_run0Rows.map Grid.ofRows
private theorem box27034_5_gram378_run0_eq : (box27034_5_gram332_right.bind (run row27034Orientation.signs 5 0x50b3b143b430b120b310)) = box27034_5_gram378_run0 := by decide +kernel

private theorem box27034_5_gram378_run : box27034_5_gram332_right.bind (run row27034Orientation.signs 5 0x50b3b143b430b120b310) = box27034_5_gram378_run0 :=
  box27034_5_gram378_run0_eq

private def box27034_5_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram378_run0 0 0 0 6 (65738790323292) false).map Grid.toRows)
private def box27034_5_gram378_left : Option (Grid 12) := box27034_5_gram378_leftRows.map Grid.ofRows
private theorem box27034_5_gram378_left_eq : splitChild? row27034Orientation.signs box27034_5_gram378_run0 0 0 0 6 (65738790323292) false = box27034_5_gram378_left := by decide +kernel

private def box27034_5_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram378_run0 0 0 0 6 (65738790323292) true).map Grid.toRows)
private def box27034_5_gram378_right : Option (Grid 12) := box27034_5_gram378_rightRows.map Grid.ofRows
private theorem box27034_5_gram378_right_eq : splitChild? row27034Orientation.signs box27034_5_gram378_run0 0 0 0 6 (65738790323292) true = box27034_5_gram378_right := by decide +kernel

private def box27034_5_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram378_left.bind (run row27034Orientation.signs 5 0x906292b663b0b2606140))).map Grid.toRows)
private def box27034_5_gram379_run0 : Option (Grid 12) := box27034_5_gram379_run0Rows.map Grid.ofRows
private theorem box27034_5_gram379_run0_eq : (box27034_5_gram378_left.bind (run row27034Orientation.signs 5 0x906292b663b0b2606140)) = box27034_5_gram379_run0 := by decide +kernel

private theorem box27034_5_gram379_run : box27034_5_gram378_left.bind (run row27034Orientation.signs 5 0x906292b663b0b2606140) = box27034_5_gram379_run0 :=
  box27034_5_gram379_run0_eq

private def box27034_5_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram379_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram379_left : Option (Grid 12) := box27034_5_gram379_leftRows.map Grid.ofRows
private theorem box27034_5_gram379_left_eq : splitChild? row27034Orientation.signs box27034_5_gram379_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram379_left := by decide +kernel

private def box27034_5_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram379_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram379_right : Option (Grid 12) := box27034_5_gram379_rightRows.map Grid.ofRows
private theorem box27034_5_gram379_right_eq : splitChild? row27034Orientation.signs box27034_5_gram379_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram379_right := by decide +kernel

private def box27034_5_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram379_left.bind (run row27034Orientation.signs 2 0x63946140))).map Grid.toRows)
private def box27034_5_gram380_run0 : Option (Grid 12) := box27034_5_gram380_run0Rows.map Grid.ofRows
private theorem box27034_5_gram380_run0_eq : (box27034_5_gram379_left.bind (run row27034Orientation.signs 2 0x63946140)) = box27034_5_gram380_run0 := by decide +kernel

private theorem box27034_5_gram380_run : box27034_5_gram379_left.bind (run row27034Orientation.signs 2 0x63946140) = box27034_5_gram380_run0 :=
  box27034_5_gram380_run0_eq

private def box27034_5_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram380_run0 0 0 0 11 (182303933312044) false).map Grid.toRows)
private def box27034_5_gram380_left : Option (Grid 12) := box27034_5_gram380_leftRows.map Grid.ofRows
private theorem box27034_5_gram380_left_eq : splitChild? row27034Orientation.signs box27034_5_gram380_run0 0 0 0 11 (182303933312044) false = box27034_5_gram380_left := by decide +kernel

private def box27034_5_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram380_run0 0 0 0 11 (182303933312044) true).map Grid.toRows)
private def box27034_5_gram380_right : Option (Grid 12) := box27034_5_gram380_rightRows.map Grid.ofRows
private theorem box27034_5_gram380_right_eq : splitChild? row27034Orientation.signs box27034_5_gram380_run0 0 0 0 11 (182303933312044) true = box27034_5_gram380_right := by decide +kernel

private def box27034_5_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram380_left.bind (run row27034Orientation.signs 7 0x4231321021b042b680b3b430b130))).map Grid.toRows)
private def box27034_5_gram381_run0 : Option (Grid 12) := box27034_5_gram381_run0Rows.map Grid.ofRows
private theorem box27034_5_gram381_run0_eq : (box27034_5_gram380_left.bind (run row27034Orientation.signs 7 0x4231321021b042b680b3b430b130)) = box27034_5_gram381_run0 := by decide +kernel

private theorem box27034_5_gram381_run : box27034_5_gram380_left.bind (run row27034Orientation.signs 7 0x4231321021b042b680b3b430b130) = box27034_5_gram381_run0 :=
  box27034_5_gram381_run0_eq

private def box27034_5_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram381_run0 0 0 0 6 (42361172280489) false).map Grid.toRows)
private def box27034_5_gram381_left : Option (Grid 12) := box27034_5_gram381_leftRows.map Grid.ofRows
private theorem box27034_5_gram381_left_eq : splitChild? row27034Orientation.signs box27034_5_gram381_run0 0 0 0 6 (42361172280489) false = box27034_5_gram381_left := by decide +kernel

private def box27034_5_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram381_run0 0 0 0 6 (42361172280489) true).map Grid.toRows)
private def box27034_5_gram381_right : Option (Grid 12) := box27034_5_gram381_rightRows.map Grid.ofRows
private theorem box27034_5_gram381_right_eq : splitChild? row27034Orientation.signs box27034_5_gram381_run0 0 0 0 6 (42361172280489) true = box27034_5_gram381_right := by decide +kernel

private def box27034_5_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram381_left.bind (run row27034Orientation.signs 32 0x987298424231982184608640214098b684b692b682b642b6b964b943914321b04280b46086408430b420b31082b680b6b1659364b06286b065b063b06180b2606340))).map Grid.toRows)
private def box27034_5_gram382_run0 : Option (Grid 12) := box27034_5_gram382_run0Rows.map Grid.ofRows
private theorem box27034_5_gram382_run0_eq : (box27034_5_gram381_left.bind (run row27034Orientation.signs 32 0x987298424231982184608640214098b684b692b682b642b6b964b943914321b04280b46086408430b420b31082b680b6b1659364b06286b065b063b06180b2606340)) = box27034_5_gram382_run0 := by decide +kernel

private def box27034_5_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram382_run0.bind (run row27034Orientation.signs 1 0x9872))).map Grid.toRows)
private def box27034_5_gram382_run32 : Option (Grid 12) := box27034_5_gram382_run32Rows.map Grid.ofRows
private theorem box27034_5_gram382_run32_eq : (box27034_5_gram382_run0.bind (run row27034Orientation.signs 1 0x9872)) = box27034_5_gram382_run32 := by decide +kernel

private theorem box27034_5_gram382_run : box27034_5_gram381_left.bind (run row27034Orientation.signs 33 0x987298424231982184608640214098b684b692b682b642b6b964b943914321b04280b46086408430b420b31082b680b6b1659364b06286b065b063b06180b2606340) = box27034_5_gram382_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x987298424231982184608640214098b684b692b682b642b6b964b943914321b04280b46086408430b420b31082b680b6b1659364b06286b065b063b06180b2606340 box27034_5_gram382_run0_eq (box27034_5_gram382_run32_eq)

def box27034_5_gram382 : Tree 12 := .close 33 0x987298424231982184608640214098b684b692b682b642b6b964b943914321b04280b46086408430b420b31082b680b6b1659364b06286b065b063b06180b2606340
private theorem box27034_5_gram382_checked : box27034_5_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram381_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram382_run (by decide +kernel)

private def box27034_5_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram381_right.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_5_gram383_run0 : Option (Grid 12) := box27034_5_gram383_run0Rows.map Grid.ofRows
private theorem box27034_5_gram383_run0_eq : (box27034_5_gram381_right.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_5_gram383_run0 := by decide +kernel

private theorem box27034_5_gram383_run : box27034_5_gram381_right.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_5_gram383_run0 :=
  box27034_5_gram383_run0_eq

private def box27034_5_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram383_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram383_left : Option (Grid 12) := box27034_5_gram383_leftRows.map Grid.ofRows
private theorem box27034_5_gram383_left_eq : splitChild? row27034Orientation.signs box27034_5_gram383_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram383_left := by decide +kernel

private def box27034_5_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram383_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram383_right : Option (Grid 12) := box27034_5_gram383_rightRows.map Grid.ofRows
private theorem box27034_5_gram383_right_eq : splitChild? row27034Orientation.signs box27034_5_gram383_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram383_right := by decide +kernel

private def box27034_5_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram383_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064))).map Grid.toRows)
private def box27034_5_gram384_run0 : Option (Grid 12) := box27034_5_gram384_run0Rows.map Grid.ofRows
private theorem box27034_5_gram384_run0_eq : (box27034_5_gram383_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064)) = box27034_5_gram384_run0 := by decide +kernel

private theorem box27034_5_gram384_run : box27034_5_gram383_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064) = box27034_5_gram384_run0 :=
  box27034_5_gram384_run0_eq

def box27034_5_gram384 : Tree 12 := .close 6 0x903193606340914063949064
private theorem box27034_5_gram384_checked : box27034_5_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram383_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram384_run (by decide +kernel)

private def box27034_5_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram383_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_5_gram385_run0 : Option (Grid 12) := box27034_5_gram385_run0Rows.map Grid.ofRows
private theorem box27034_5_gram385_run0_eq : (box27034_5_gram383_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_5_gram385_run0 := by decide +kernel

private theorem box27034_5_gram385_run : box27034_5_gram383_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_5_gram385_run0 :=
  box27034_5_gram385_run0_eq

def box27034_5_gram385 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_5_gram385_checked : box27034_5_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram383_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram385_run (by decide +kernel)

def box27034_5_gram383 : Tree 12 := .split 3 0x904393646340 4 6 (-182626880537307) box27034_5_gram384 box27034_5_gram385
private theorem box27034_5_gram383_checked : box27034_5_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram381_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram383_run box27034_5_gram383_left_eq box27034_5_gram383_right_eq box27034_5_gram384_checked box27034_5_gram385_checked

def box27034_5_gram381 : Tree 12 := .split 7 0x4231321021b042b680b3b430b130 0 6 (42361172280489) box27034_5_gram382 box27034_5_gram383
private theorem box27034_5_gram381_checked : box27034_5_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram380_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram381_run box27034_5_gram381_left_eq box27034_5_gram381_right_eq box27034_5_gram382_checked box27034_5_gram383_checked

private def box27034_5_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram380_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_5_gram386_run0 : Option (Grid 12) := box27034_5_gram386_run0Rows.map Grid.ofRows
private theorem box27034_5_gram386_run0_eq : (box27034_5_gram380_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_5_gram386_run0 := by decide +kernel

private theorem box27034_5_gram386_run : box27034_5_gram380_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_5_gram386_run0 :=
  box27034_5_gram386_run0_eq

def box27034_5_gram386 : Tree 12 := .close 1 0xb130
private theorem box27034_5_gram386_checked : box27034_5_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram380_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram386_run (by decide +kernel)

def box27034_5_gram380 : Tree 12 := .split 2 0x63946140 0 11 (182303933312044) box27034_5_gram381 box27034_5_gram386
private theorem box27034_5_gram380_checked : box27034_5_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram379_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram380_run box27034_5_gram380_left_eq box27034_5_gram380_right_eq box27034_5_gram381_checked box27034_5_gram386_checked

private def box27034_5_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram379_right.bind (run row27034Orientation.signs 6 0xb06161406143631061436340))).map Grid.toRows)
private def box27034_5_gram387_run0 : Option (Grid 12) := box27034_5_gram387_run0Rows.map Grid.ofRows
private theorem box27034_5_gram387_run0_eq : (box27034_5_gram379_right.bind (run row27034Orientation.signs 6 0xb06161406143631061436340)) = box27034_5_gram387_run0 := by decide +kernel

private theorem box27034_5_gram387_run : box27034_5_gram379_right.bind (run row27034Orientation.signs 6 0xb06161406143631061436340) = box27034_5_gram387_run0 :=
  box27034_5_gram387_run0_eq

def box27034_5_gram387 : Tree 12 := .close 6 0xb06161406143631061436340
private theorem box27034_5_gram387_checked : box27034_5_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram379_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram387_run (by decide +kernel)

def box27034_5_gram379 : Tree 12 := .split 5 0x906292b663b0b2606140 4 6 (-159249262494504) box27034_5_gram380 box27034_5_gram387
private theorem box27034_5_gram379_checked : box27034_5_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram378_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram379_run box27034_5_gram379_left_eq box27034_5_gram379_right_eq box27034_5_gram380_checked box27034_5_gram387_checked

private theorem box27034_5_gram388_run : box27034_5_gram378_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram378_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram378_right

private def box27034_5_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram378_right 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram388_left : Option (Grid 12) := box27034_5_gram388_leftRows.map Grid.ofRows
private theorem box27034_5_gram388_left_eq : splitChild? row27034Orientation.signs box27034_5_gram378_right 0 0 4 6 (-159249262494504) false = box27034_5_gram388_left := by decide +kernel

private def box27034_5_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram378_right 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram388_right : Option (Grid 12) := box27034_5_gram388_rightRows.map Grid.ofRows
private theorem box27034_5_gram388_right_eq : splitChild? row27034Orientation.signs box27034_5_gram378_right 0 0 4 6 (-159249262494504) true = box27034_5_gram388_right := by decide +kernel

private theorem box27034_5_gram389_run : box27034_5_gram388_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram388_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram388_left

private def box27034_5_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram388_left 0 0 0 11 (182303933312044) false).map Grid.toRows)
private def box27034_5_gram389_left : Option (Grid 12) := box27034_5_gram389_leftRows.map Grid.ofRows
private theorem box27034_5_gram389_left_eq : splitChild? row27034Orientation.signs box27034_5_gram388_left 0 0 0 11 (182303933312044) false = box27034_5_gram389_left := by decide +kernel

private def box27034_5_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram388_left 0 0 0 11 (182303933312044) true).map Grid.toRows)
private def box27034_5_gram389_right : Option (Grid 12) := box27034_5_gram389_rightRows.map Grid.ofRows
private theorem box27034_5_gram389_right_eq : splitChild? row27034Orientation.signs box27034_5_gram388_left 0 0 0 11 (182303933312044) true = box27034_5_gram389_right := by decide +kernel

private def box27034_5_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram389_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_5_gram390_run0 : Option (Grid 12) := box27034_5_gram390_run0Rows.map Grid.ofRows
private theorem box27034_5_gram390_run0_eq : (box27034_5_gram389_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_5_gram390_run0 := by decide +kernel

private theorem box27034_5_gram390_run : box27034_5_gram389_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_5_gram390_run0 :=
  box27034_5_gram390_run0_eq

private def box27034_5_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram390_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram390_left : Option (Grid 12) := box27034_5_gram390_leftRows.map Grid.ofRows
private theorem box27034_5_gram390_left_eq : splitChild? row27034Orientation.signs box27034_5_gram390_run0 0 0 0 6 (89116408366095) false = box27034_5_gram390_left := by decide +kernel

private def box27034_5_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram390_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram390_right : Option (Grid 12) := box27034_5_gram390_rightRows.map Grid.ofRows
private theorem box27034_5_gram390_right_eq : splitChild? row27034Orientation.signs box27034_5_gram390_run0 0 0 0 6 (89116408366095) true = box27034_5_gram390_right := by decide +kernel

private def box27034_5_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram390_left.bind (run row27034Orientation.signs 17 0x4260642060424231214042303210324142312140423121b0b120321042b621b0b260))).map Grid.toRows)
private def box27034_5_gram391_run0 : Option (Grid 12) := box27034_5_gram391_run0Rows.map Grid.ofRows
private theorem box27034_5_gram391_run0_eq : (box27034_5_gram390_left.bind (run row27034Orientation.signs 17 0x4260642060424231214042303210324142312140423121b0b120321042b621b0b260)) = box27034_5_gram391_run0 := by decide +kernel

private theorem box27034_5_gram391_run : box27034_5_gram390_left.bind (run row27034Orientation.signs 17 0x4260642060424231214042303210324142312140423121b0b120321042b621b0b260) = box27034_5_gram391_run0 :=
  box27034_5_gram391_run0_eq

def box27034_5_gram391 : Tree 12 := .close 17 0x4260642060424231214042303210324142312140423121b0b120321042b621b0b260
private theorem box27034_5_gram391_checked : box27034_5_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram390_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram391_run (by decide +kernel)

private def box27034_5_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram390_right.bind (run row27034Orientation.signs 27 0x429692b492b3b96342606340642093b46394b964b46242606420426042312140b4103210423121b0b120321042b621b0b260b1606120))).map Grid.toRows)
private def box27034_5_gram392_run0 : Option (Grid 12) := box27034_5_gram392_run0Rows.map Grid.ofRows
private theorem box27034_5_gram392_run0_eq : (box27034_5_gram390_right.bind (run row27034Orientation.signs 27 0x429692b492b3b96342606340642093b46394b964b46242606420426042312140b4103210423121b0b120321042b621b0b260b1606120)) = box27034_5_gram392_run0 := by decide +kernel

private theorem box27034_5_gram392_run : box27034_5_gram390_right.bind (run row27034Orientation.signs 27 0x429692b492b3b96342606340642093b46394b964b46242606420426042312140b4103210423121b0b120321042b621b0b260b1606120) = box27034_5_gram392_run0 :=
  box27034_5_gram392_run0_eq

def box27034_5_gram392 : Tree 12 := .close 27 0x429692b492b3b96342606340642093b46394b964b46242606420426042312140b4103210423121b0b120321042b621b0b260b1606120
private theorem box27034_5_gram392_checked : box27034_5_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram390_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram392_run (by decide +kernel)

def box27034_5_gram390 : Tree 12 := .split 2 0xb430b130 0 6 (89116408366095) box27034_5_gram391 box27034_5_gram392
private theorem box27034_5_gram390_checked : box27034_5_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram389_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram390_run box27034_5_gram390_left_eq box27034_5_gram390_right_eq box27034_5_gram391_checked box27034_5_gram392_checked

private def box27034_5_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram389_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_5_gram393_run0 : Option (Grid 12) := box27034_5_gram393_run0Rows.map Grid.ofRows
private theorem box27034_5_gram393_run0_eq : (box27034_5_gram389_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_5_gram393_run0 := by decide +kernel

private theorem box27034_5_gram393_run : box27034_5_gram389_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_5_gram393_run0 :=
  box27034_5_gram393_run0_eq

def box27034_5_gram393 : Tree 12 := .close 1 0xb130
private theorem box27034_5_gram393_checked : box27034_5_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram389_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram393_run (by decide +kernel)

def box27034_5_gram389 : Tree 12 := .split 0 0x0 0 11 (182303933312044) box27034_5_gram390 box27034_5_gram393
private theorem box27034_5_gram389_checked : box27034_5_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram388_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram389_run box27034_5_gram389_left_eq box27034_5_gram389_right_eq box27034_5_gram390_checked box27034_5_gram393_checked

private theorem box27034_5_gram394_run : box27034_5_gram388_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram388_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram388_right

private def box27034_5_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram388_right 0 0 0 11 (182303933312044) false).map Grid.toRows)
private def box27034_5_gram394_left : Option (Grid 12) := box27034_5_gram394_leftRows.map Grid.ofRows
private theorem box27034_5_gram394_left_eq : splitChild? row27034Orientation.signs box27034_5_gram388_right 0 0 0 11 (182303933312044) false = box27034_5_gram394_left := by decide +kernel

private def box27034_5_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram388_right 0 0 0 11 (182303933312044) true).map Grid.toRows)
private def box27034_5_gram394_right : Option (Grid 12) := box27034_5_gram394_rightRows.map Grid.ofRows
private theorem box27034_5_gram394_right_eq : splitChild? row27034Orientation.signs box27034_5_gram388_right 0 0 0 11 (182303933312044) true = box27034_5_gram394_right := by decide +kernel

private def box27034_5_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram394_left.bind (run row27034Orientation.signs 14 0x6054504154606540541050b665b36540541063b454b365b0b460b310))).map Grid.toRows)
private def box27034_5_gram395_run0 : Option (Grid 12) := box27034_5_gram395_run0Rows.map Grid.ofRows
private theorem box27034_5_gram395_run0_eq : (box27034_5_gram394_left.bind (run row27034Orientation.signs 14 0x6054504154606540541050b665b36540541063b454b365b0b460b310)) = box27034_5_gram395_run0 := by decide +kernel

private theorem box27034_5_gram395_run : box27034_5_gram394_left.bind (run row27034Orientation.signs 14 0x6054504154606540541050b665b36540541063b454b365b0b460b310) = box27034_5_gram395_run0 :=
  box27034_5_gram395_run0_eq

def box27034_5_gram395 : Tree 12 := .close 14 0x6054504154606540541050b665b36540541063b454b365b0b460b310
private theorem box27034_5_gram395_checked : box27034_5_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram394_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram395_run (by decide +kernel)

private def box27034_5_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram394_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_5_gram396_run0 : Option (Grid 12) := box27034_5_gram396_run0Rows.map Grid.ofRows
private theorem box27034_5_gram396_run0_eq : (box27034_5_gram394_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_5_gram396_run0 := by decide +kernel

private theorem box27034_5_gram396_run : box27034_5_gram394_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_5_gram396_run0 :=
  box27034_5_gram396_run0_eq

def box27034_5_gram396 : Tree 12 := .close 1 0xb130
private theorem box27034_5_gram396_checked : box27034_5_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram394_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram396_run (by decide +kernel)

def box27034_5_gram394 : Tree 12 := .split 0 0x0 0 11 (182303933312044) box27034_5_gram395 box27034_5_gram396
private theorem box27034_5_gram394_checked : box27034_5_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram388_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram394_run box27034_5_gram394_left_eq box27034_5_gram394_right_eq box27034_5_gram395_checked box27034_5_gram396_checked

def box27034_5_gram388 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box27034_5_gram389 box27034_5_gram394
private theorem box27034_5_gram388_checked : box27034_5_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram378_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram388_run box27034_5_gram388_left_eq box27034_5_gram388_right_eq box27034_5_gram389_checked box27034_5_gram394_checked

def box27034_5_gram378 : Tree 12 := .split 5 0x50b3b143b430b120b310 0 6 (65738790323292) box27034_5_gram379 box27034_5_gram388
private theorem box27034_5_gram378_checked : box27034_5_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram332_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram378_run box27034_5_gram378_left_eq box27034_5_gram378_right_eq box27034_5_gram379_checked box27034_5_gram388_checked

def box27034_5_gram332 : Tree 12 := .split 1 0x6394 0 11 (158603368043979) box27034_5_gram333 box27034_5_gram378
private theorem box27034_5_gram332_checked : box27034_5_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram331_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram332_run box27034_5_gram332_left_eq box27034_5_gram332_right_eq box27034_5_gram333_checked box27034_5_gram378_checked

private theorem box27034_5_gram397_run : box27034_5_gram331_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram331_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram331_right

private def box27034_5_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram331_right 0 0 0 11 (158603368043979) false).map Grid.toRows)
private def box27034_5_gram397_left : Option (Grid 12) := box27034_5_gram397_leftRows.map Grid.ofRows
private theorem box27034_5_gram397_left_eq : splitChild? row27034Orientation.signs box27034_5_gram331_right 0 0 0 11 (158603368043979) false = box27034_5_gram397_left := by decide +kernel

private def box27034_5_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram331_right 0 0 0 11 (158603368043979) true).map Grid.toRows)
private def box27034_5_gram397_right : Option (Grid 12) := box27034_5_gram397_rightRows.map Grid.ofRows
private theorem box27034_5_gram397_right_eq : splitChild? row27034Orientation.signs box27034_5_gram331_right 0 0 0 11 (158603368043979) true = box27034_5_gram397_right := by decide +kernel

private def box27034_5_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram397_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_5_gram398_run0 : Option (Grid 12) := box27034_5_gram398_run0Rows.map Grid.ofRows
private theorem box27034_5_gram398_run0_eq : (box27034_5_gram397_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_5_gram398_run0 := by decide +kernel

private theorem box27034_5_gram398_run : box27034_5_gram397_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_5_gram398_run0 :=
  box27034_5_gram398_run0_eq

private def box27034_5_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram398_run0 0 0 0 6 (65738790323292) false).map Grid.toRows)
private def box27034_5_gram398_left : Option (Grid 12) := box27034_5_gram398_leftRows.map Grid.ofRows
private theorem box27034_5_gram398_left_eq : splitChild? row27034Orientation.signs box27034_5_gram398_run0 0 0 0 6 (65738790323292) false = box27034_5_gram398_left := by decide +kernel

private def box27034_5_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram398_run0 0 0 0 6 (65738790323292) true).map Grid.toRows)
private def box27034_5_gram398_right : Option (Grid 12) := box27034_5_gram398_rightRows.map Grid.ofRows
private theorem box27034_5_gram398_right_eq : splitChild? row27034Orientation.signs box27034_5_gram398_run0 0 0 0 6 (65738790323292) true = box27034_5_gram398_right := by decide +kernel

private def box27034_5_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram398_left.bind (run row27034Orientation.signs 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320))).map Grid.toRows)
private def box27034_5_gram399_run0 : Option (Grid 12) := box27034_5_gram399_run0Rows.map Grid.ofRows
private theorem box27034_5_gram399_run0_eq : (box27034_5_gram398_left.bind (run row27034Orientation.signs 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320)) = box27034_5_gram399_run0 := by decide +kernel

private theorem box27034_5_gram399_run : box27034_5_gram398_left.bind (run row27034Orientation.signs 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320) = box27034_5_gram399_run0 :=
  box27034_5_gram399_run0_eq

def box27034_5_gram399 : Tree 12 := .close 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320
private theorem box27034_5_gram399_checked : box27034_5_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram398_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram399_run (by decide +kernel)

private def box27034_5_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram398_right.bind (run row27034Orientation.signs 14 0xb463634163106143631061436320321061b021b0b140b460b2606340))).map Grid.toRows)
private def box27034_5_gram400_run0 : Option (Grid 12) := box27034_5_gram400_run0Rows.map Grid.ofRows
private theorem box27034_5_gram400_run0_eq : (box27034_5_gram398_right.bind (run row27034Orientation.signs 14 0xb463634163106143631061436320321061b021b0b140b460b2606340)) = box27034_5_gram400_run0 := by decide +kernel

private theorem box27034_5_gram400_run : box27034_5_gram398_right.bind (run row27034Orientation.signs 14 0xb463634163106143631061436320321061b021b0b140b460b2606340) = box27034_5_gram400_run0 :=
  box27034_5_gram400_run0_eq

def box27034_5_gram400 : Tree 12 := .close 14 0xb463634163106143631061436320321061b021b0b140b460b2606340
private theorem box27034_5_gram400_checked : box27034_5_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram398_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram400_run (by decide +kernel)

def box27034_5_gram398 : Tree 12 := .split 2 0xb430b310 0 6 (65738790323292) box27034_5_gram399 box27034_5_gram400
private theorem box27034_5_gram398_checked : box27034_5_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram397_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram398_run box27034_5_gram398_left_eq box27034_5_gram398_right_eq box27034_5_gram399_checked box27034_5_gram400_checked

private def box27034_5_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram397_right.bind (run row27034Orientation.signs 9 0x6143b31063b463b061b0b430b130b120b310))).map Grid.toRows)
private def box27034_5_gram401_run0 : Option (Grid 12) := box27034_5_gram401_run0Rows.map Grid.ofRows
private theorem box27034_5_gram401_run0_eq : (box27034_5_gram397_right.bind (run row27034Orientation.signs 9 0x6143b31063b463b061b0b430b130b120b310)) = box27034_5_gram401_run0 := by decide +kernel

private theorem box27034_5_gram401_run : box27034_5_gram397_right.bind (run row27034Orientation.signs 9 0x6143b31063b463b061b0b430b130b120b310) = box27034_5_gram401_run0 :=
  box27034_5_gram401_run0_eq

private def box27034_5_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram401_run0 0 0 0 6 (65738790323292) false).map Grid.toRows)
private def box27034_5_gram401_left : Option (Grid 12) := box27034_5_gram401_leftRows.map Grid.ofRows
private theorem box27034_5_gram401_left_eq : splitChild? row27034Orientation.signs box27034_5_gram401_run0 0 0 0 6 (65738790323292) false = box27034_5_gram401_left := by decide +kernel

private def box27034_5_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram401_run0 0 0 0 6 (65738790323292) true).map Grid.toRows)
private def box27034_5_gram401_right : Option (Grid 12) := box27034_5_gram401_rightRows.map Grid.ofRows
private theorem box27034_5_gram401_right_eq : splitChild? row27034Orientation.signs box27034_5_gram401_run0 0 0 0 6 (65738790323292) true = box27034_5_gram401_right := by decide +kernel

private def box27034_5_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram401_left.bind (run row27034Orientation.signs 5 0xb36464b3b46363406310))).map Grid.toRows)
private def box27034_5_gram402_run0 : Option (Grid 12) := box27034_5_gram402_run0Rows.map Grid.ofRows
private theorem box27034_5_gram402_run0_eq : (box27034_5_gram401_left.bind (run row27034Orientation.signs 5 0xb36464b3b46363406310)) = box27034_5_gram402_run0 := by decide +kernel

private theorem box27034_5_gram402_run : box27034_5_gram401_left.bind (run row27034Orientation.signs 5 0xb36464b3b46363406310) = box27034_5_gram402_run0 :=
  box27034_5_gram402_run0_eq

def box27034_5_gram402 : Tree 12 := .close 5 0xb36464b3b46363406310
private theorem box27034_5_gram402_checked : box27034_5_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram401_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram402_run (by decide +kernel)

private def box27034_5_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram401_right.bind (run row27034Orientation.signs 10 0xb4636340631063b4b46361436310614361b06340))).map Grid.toRows)
private def box27034_5_gram403_run0 : Option (Grid 12) := box27034_5_gram403_run0Rows.map Grid.ofRows
private theorem box27034_5_gram403_run0_eq : (box27034_5_gram401_right.bind (run row27034Orientation.signs 10 0xb4636340631063b4b46361436310614361b06340)) = box27034_5_gram403_run0 := by decide +kernel

private theorem box27034_5_gram403_run : box27034_5_gram401_right.bind (run row27034Orientation.signs 10 0xb4636340631063b4b46361436310614361b06340) = box27034_5_gram403_run0 :=
  box27034_5_gram403_run0_eq

def box27034_5_gram403 : Tree 12 := .close 10 0xb4636340631063b4b46361436310614361b06340
private theorem box27034_5_gram403_checked : box27034_5_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram401_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram403_run (by decide +kernel)

def box27034_5_gram401 : Tree 12 := .split 9 0x6143b31063b463b061b0b430b130b120b310 0 6 (65738790323292) box27034_5_gram402 box27034_5_gram403
private theorem box27034_5_gram401_checked : box27034_5_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram397_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram401_run box27034_5_gram401_left_eq box27034_5_gram401_right_eq box27034_5_gram402_checked box27034_5_gram403_checked

def box27034_5_gram397 : Tree 12 := .split 0 0x0 0 11 (158603368043979) box27034_5_gram398 box27034_5_gram401
private theorem box27034_5_gram397_checked : box27034_5_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram331_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram397_run box27034_5_gram397_left_eq box27034_5_gram397_right_eq box27034_5_gram398_checked box27034_5_gram401_checked

def box27034_5_gram331 : Tree 12 := .split 0 0x0 4 6 (-112494026408898) box27034_5_gram332 box27034_5_gram397
theorem box27034_5_gram331_checked : box27034_5_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram330_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram331_run box27034_5_gram331_left_eq box27034_5_gram331_right_eq box27034_5_gram332_checked box27034_5_gram397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
