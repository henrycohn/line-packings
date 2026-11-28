module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

/-! # Gram checks for row 27034 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_4_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram326_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_4_gram327_run0 : Option (Grid 12) := box27034_4_gram327_run0Rows.map Grid.ofRows
private theorem box27034_4_gram327_run0_eq : (box27034_4_gram326_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_4_gram327_run0 := by decide +kernel

private theorem box27034_4_gram327_run : box27034_4_gram326_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_4_gram327_run0 :=
  box27034_4_gram327_run0_eq

private def box27034_4_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram327_run0 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box27034_4_gram327_left : Option (Grid 12) := box27034_4_gram327_leftRows.map Grid.ofRows
private theorem box27034_4_gram327_left_eq : splitChild? row27034Orientation.signs box27034_4_gram327_run0 0 0 4 6 (-111770001300544) false = box27034_4_gram327_left := by decide +kernel

private def box27034_4_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram327_run0 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box27034_4_gram327_right : Option (Grid 12) := box27034_4_gram327_rightRows.map Grid.ofRows
private theorem box27034_4_gram327_right_eq : splitChild? row27034Orientation.signs box27034_4_gram327_run0 0 0 4 6 (-111770001300544) true = box27034_4_gram327_right := by decide +kernel

private def box27034_4_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram327_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_4_gram328_run0 : Option (Grid 12) := box27034_4_gram328_run0Rows.map Grid.ofRows
private theorem box27034_4_gram328_run0_eq : (box27034_4_gram327_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_4_gram328_run0 := by decide +kernel

private theorem box27034_4_gram328_run : box27034_4_gram327_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_4_gram328_run0 :=
  box27034_4_gram328_run0_eq

private def box27034_4_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram328_run0 0 0 0 11 (158135183724393) false).map Grid.toRows)
private def box27034_4_gram328_left : Option (Grid 12) := box27034_4_gram328_leftRows.map Grid.ofRows
private theorem box27034_4_gram328_left_eq : splitChild? row27034Orientation.signs box27034_4_gram328_run0 0 0 0 11 (158135183724393) false = box27034_4_gram328_left := by decide +kernel

private def box27034_4_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram328_run0 0 0 0 11 (158135183724393) true).map Grid.toRows)
private def box27034_4_gram328_right : Option (Grid 12) := box27034_4_gram328_rightRows.map Grid.ofRows
private theorem box27034_4_gram328_right_eq : splitChild? row27034Orientation.signs box27034_4_gram328_run0 0 0 0 11 (158135183724393) true = box27034_4_gram328_right := by decide +kernel

private theorem box27034_4_gram329_run : box27034_4_gram328_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram328_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram328_left

private def box27034_4_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram328_left 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram329_left : Option (Grid 12) := box27034_4_gram329_leftRows.map Grid.ofRows
private theorem box27034_4_gram329_left_eq : splitChild? row27034Orientation.signs box27034_4_gram328_left 0 0 0 6 (64837470614226) false = box27034_4_gram329_left := by decide +kernel

private def box27034_4_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram328_left 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram329_right : Option (Grid 12) := box27034_4_gram329_rightRows.map Grid.ofRows
private theorem box27034_4_gram329_right_eq : splitChild? row27034Orientation.signs box27034_4_gram328_left 0 0 0 6 (64837470614226) true = box27034_4_gram329_right := by decide +kernel

private theorem box27034_4_gram330_run : box27034_4_gram329_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram329_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram329_left

private def box27034_4_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram329_left 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram330_left : Option (Grid 12) := box27034_4_gram330_leftRows.map Grid.ofRows
private theorem box27034_4_gram330_left_eq : splitChild? row27034Orientation.signs box27034_4_gram329_left 0 0 4 6 (-158702531986861) false = box27034_4_gram330_left := by decide +kernel

private def box27034_4_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram329_left 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram330_right : Option (Grid 12) := box27034_4_gram330_rightRows.map Grid.ofRows
private theorem box27034_4_gram330_right_eq : splitChild? row27034Orientation.signs box27034_4_gram329_left 0 0 4 6 (-158702531986861) true = box27034_4_gram330_right := by decide +kernel

private def box27034_4_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram330_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_4_gram331_run0 : Option (Grid 12) := box27034_4_gram331_run0Rows.map Grid.ofRows
private theorem box27034_4_gram331_run0_eq : (box27034_4_gram330_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_4_gram331_run0 := by decide +kernel

private theorem box27034_4_gram331_run : box27034_4_gram330_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_4_gram331_run0 :=
  box27034_4_gram331_run0_eq

private def box27034_4_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram331_run0 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram331_left : Option (Grid 12) := box27034_4_gram331_leftRows.map Grid.ofRows
private theorem box27034_4_gram331_left_eq : splitChild? row27034Orientation.signs box27034_4_gram331_run0 0 0 0 11 (134385244250001) false = box27034_4_gram331_left := by decide +kernel

private def box27034_4_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram331_run0 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram331_right : Option (Grid 12) := box27034_4_gram331_rightRows.map Grid.ofRows
private theorem box27034_4_gram331_right_eq : splitChild? row27034Orientation.signs box27034_4_gram331_run0 0 0 0 11 (134385244250001) true = box27034_4_gram331_right := by decide +kernel

private def box27034_4_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram331_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_4_gram332_run0 : Option (Grid 12) := box27034_4_gram332_run0Rows.map Grid.ofRows
private theorem box27034_4_gram332_run0_eq : (box27034_4_gram331_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_4_gram332_run0 := by decide +kernel

private theorem box27034_4_gram332_run : box27034_4_gram331_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_4_gram332_run0 :=
  box27034_4_gram332_run0_eq

private def box27034_4_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram332_run0 0 0 0 6 (41371205271068) false).map Grid.toRows)
private def box27034_4_gram332_left : Option (Grid 12) := box27034_4_gram332_leftRows.map Grid.ofRows
private theorem box27034_4_gram332_left_eq : splitChild? row27034Orientation.signs box27034_4_gram332_run0 0 0 0 6 (41371205271068) false = box27034_4_gram332_left := by decide +kernel

private def box27034_4_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram332_run0 0 0 0 6 (41371205271068) true).map Grid.toRows)
private def box27034_4_gram332_right : Option (Grid 12) := box27034_4_gram332_rightRows.map Grid.ofRows
private theorem box27034_4_gram332_right_eq : splitChild? row27034Orientation.signs box27034_4_gram332_run0 0 0 0 6 (41371205271068) true = box27034_4_gram332_right := by decide +kernel

private def box27034_4_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram332_left.bind (run row27034Orientation.signs 10 0x65b050b69043906265b092b650b6936465b0b260))).map Grid.toRows)
private def box27034_4_gram333_run0 : Option (Grid 12) := box27034_4_gram333_run0Rows.map Grid.ofRows
private theorem box27034_4_gram333_run0_eq : (box27034_4_gram332_left.bind (run row27034Orientation.signs 10 0x65b050b69043906265b092b650b6936465b0b260)) = box27034_4_gram333_run0 := by decide +kernel

private theorem box27034_4_gram333_run : box27034_4_gram332_left.bind (run row27034Orientation.signs 10 0x65b050b69043906265b092b650b6936465b0b260) = box27034_4_gram333_run0 :=
  box27034_4_gram333_run0_eq

private def box27034_4_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram333_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram333_left : Option (Grid 12) := box27034_4_gram333_leftRows.map Grid.ofRows
private theorem box27034_4_gram333_left_eq : splitChild? row27034Orientation.signs box27034_4_gram333_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram333_left := by decide +kernel

private def box27034_4_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram333_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram333_right : Option (Grid 12) := box27034_4_gram333_rightRows.map Grid.ofRows
private theorem box27034_4_gram333_right_eq : splitChild? row27034Orientation.signs box27034_4_gram333_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram333_right := by decide +kernel

private def box27034_4_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram333_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_4_gram334_run0 : Option (Grid 12) := box27034_4_gram334_run0Rows.map Grid.ofRows
private theorem box27034_4_gram334_run0_eq : (box27034_4_gram333_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_4_gram334_run0 := by decide +kernel

private theorem box27034_4_gram334_run : box27034_4_gram333_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_4_gram334_run0 :=
  box27034_4_gram334_run0_eq

def box27034_4_gram334 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_4_gram334_checked : box27034_4_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram333_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram334_run (by decide +kernel)

private def box27034_4_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram333_right.bind (run row27034Orientation.signs 5 0xb543534154b0b4605460))).map Grid.toRows)
private def box27034_4_gram335_run0 : Option (Grid 12) := box27034_4_gram335_run0Rows.map Grid.ofRows
private theorem box27034_4_gram335_run0_eq : (box27034_4_gram333_right.bind (run row27034Orientation.signs 5 0xb543534154b0b4605460)) = box27034_4_gram335_run0 := by decide +kernel

private theorem box27034_4_gram335_run : box27034_4_gram333_right.bind (run row27034Orientation.signs 5 0xb543534154b0b4605460) = box27034_4_gram335_run0 :=
  box27034_4_gram335_run0_eq

def box27034_4_gram335 : Tree 12 := .close 5 0xb543534154b0b4605460
private theorem box27034_4_gram335_checked : box27034_4_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram333_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram335_run (by decide +kernel)

def box27034_4_gram333 : Tree 12 := .split 10 0x65b050b69043906265b092b650b6936465b0b260 4 6 (-182168797330019) box27034_4_gram334 box27034_4_gram335
private theorem box27034_4_gram333_checked : box27034_4_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram332_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram333_run box27034_4_gram333_left_eq box27034_4_gram333_right_eq box27034_4_gram334_checked box27034_4_gram335_checked

private def box27034_4_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram332_right.bind (run row27034Orientation.signs 22 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b042b6b260))).map Grid.toRows)
private def box27034_4_gram336_run0 : Option (Grid 12) := box27034_4_gram336_run0Rows.map Grid.ofRows
private theorem box27034_4_gram336_run0_eq : (box27034_4_gram332_right.bind (run row27034Orientation.signs 22 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b042b6b260)) = box27034_4_gram336_run0 := by decide +kernel

private theorem box27034_4_gram336_run : box27034_4_gram332_right.bind (run row27034Orientation.signs 22 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b042b6b260) = box27034_4_gram336_run0 :=
  box27034_4_gram336_run0_eq

private def box27034_4_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram336_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram336_left : Option (Grid 12) := box27034_4_gram336_leftRows.map Grid.ofRows
private theorem box27034_4_gram336_left_eq : splitChild? row27034Orientation.signs box27034_4_gram336_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram336_left := by decide +kernel

private def box27034_4_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram336_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram336_right : Option (Grid 12) := box27034_4_gram336_rightRows.map Grid.ofRows
private theorem box27034_4_gram336_right_eq : splitChild? row27034Orientation.signs box27034_4_gram336_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram336_right := by decide +kernel

private def box27034_4_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram336_left.bind (run row27034Orientation.signs 11 0x4231426032606340214042b6b4966394423121b03210))).map Grid.toRows)
private def box27034_4_gram337_run0 : Option (Grid 12) := box27034_4_gram337_run0Rows.map Grid.ofRows
private theorem box27034_4_gram337_run0_eq : (box27034_4_gram336_left.bind (run row27034Orientation.signs 11 0x4231426032606340214042b6b4966394423121b03210)) = box27034_4_gram337_run0 := by decide +kernel

private theorem box27034_4_gram337_run : box27034_4_gram336_left.bind (run row27034Orientation.signs 11 0x4231426032606340214042b6b4966394423121b03210) = box27034_4_gram337_run0 :=
  box27034_4_gram337_run0_eq

def box27034_4_gram337 : Tree 12 := .close 11 0x4231426032606340214042b6b4966394423121b03210
private theorem box27034_4_gram337_checked : box27034_4_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram336_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram337_run (by decide +kernel)

private def box27034_4_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram336_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_4_gram338_run0 : Option (Grid 12) := box27034_4_gram338_run0Rows.map Grid.ofRows
private theorem box27034_4_gram338_run0_eq : (box27034_4_gram336_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_4_gram338_run0 := by decide +kernel

private theorem box27034_4_gram338_run : box27034_4_gram336_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_4_gram338_run0 :=
  box27034_4_gram338_run0_eq

def box27034_4_gram338 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_4_gram338_checked : box27034_4_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram336_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram338_run (by decide +kernel)

def box27034_4_gram336 : Tree 12 := .split 22 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b042b6b260 4 6 (-182168797330019) box27034_4_gram337 box27034_4_gram338
private theorem box27034_4_gram336_checked : box27034_4_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram332_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram336_run box27034_4_gram336_left_eq box27034_4_gram336_right_eq box27034_4_gram337_checked box27034_4_gram338_checked

def box27034_4_gram332 : Tree 12 := .split 1 0xb310 0 6 (41371205271068) box27034_4_gram333 box27034_4_gram336
private theorem box27034_4_gram332_checked : box27034_4_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram331_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram332_run box27034_4_gram332_left_eq box27034_4_gram332_right_eq box27034_4_gram333_checked box27034_4_gram336_checked

private def box27034_4_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram331_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_4_gram339_run0 : Option (Grid 12) := box27034_4_gram339_run0Rows.map Grid.ofRows
private theorem box27034_4_gram339_run0_eq : (box27034_4_gram331_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_4_gram339_run0 := by decide +kernel

private theorem box27034_4_gram339_run : box27034_4_gram331_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_4_gram339_run0 :=
  box27034_4_gram339_run0_eq

private def box27034_4_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram339_run0 0 0 0 6 (41371205271068) false).map Grid.toRows)
private def box27034_4_gram339_left : Option (Grid 12) := box27034_4_gram339_leftRows.map Grid.ofRows
private theorem box27034_4_gram339_left_eq : splitChild? row27034Orientation.signs box27034_4_gram339_run0 0 0 0 6 (41371205271068) false = box27034_4_gram339_left := by decide +kernel

private def box27034_4_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram339_run0 0 0 0 6 (41371205271068) true).map Grid.toRows)
private def box27034_4_gram339_right : Option (Grid 12) := box27034_4_gram339_rightRows.map Grid.ofRows
private theorem box27034_4_gram339_right_eq : splitChild? row27034Orientation.signs box27034_4_gram339_run0 0 0 0 6 (41371205271068) true = box27034_4_gram339_right := by decide +kernel

private def box27034_4_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram339_left.bind (run row27034Orientation.signs 16 0x65b050b665b050b665b050b665b050b69043906265b092b650b6936465b0b260))).map Grid.toRows)
private def box27034_4_gram340_run0 : Option (Grid 12) := box27034_4_gram340_run0Rows.map Grid.ofRows
private theorem box27034_4_gram340_run0_eq : (box27034_4_gram339_left.bind (run row27034Orientation.signs 16 0x65b050b665b050b665b050b665b050b69043906265b092b650b6936465b0b260)) = box27034_4_gram340_run0 := by decide +kernel

private theorem box27034_4_gram340_run : box27034_4_gram339_left.bind (run row27034Orientation.signs 16 0x65b050b665b050b665b050b665b050b69043906265b092b650b6936465b0b260) = box27034_4_gram340_run0 :=
  box27034_4_gram340_run0_eq

private def box27034_4_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram340_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram340_left : Option (Grid 12) := box27034_4_gram340_leftRows.map Grid.ofRows
private theorem box27034_4_gram340_left_eq : splitChild? row27034Orientation.signs box27034_4_gram340_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram340_left := by decide +kernel

private def box27034_4_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram340_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram340_right : Option (Grid 12) := box27034_4_gram340_rightRows.map Grid.ofRows
private theorem box27034_4_gram340_right_eq : splitChild? row27034Orientation.signs box27034_4_gram340_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram340_right := by decide +kernel

private def box27034_4_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram340_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_4_gram341_run0 : Option (Grid 12) := box27034_4_gram341_run0Rows.map Grid.ofRows
private theorem box27034_4_gram341_run0_eq : (box27034_4_gram340_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_4_gram341_run0 := by decide +kernel

private theorem box27034_4_gram341_run : box27034_4_gram340_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_4_gram341_run0 :=
  box27034_4_gram341_run0_eq

def box27034_4_gram341 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_4_gram341_checked : box27034_4_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram340_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram341_run (by decide +kernel)

private def box27034_4_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram340_right.bind (run row27034Orientation.signs 7 0xb054b4535341504154b0b4605460))).map Grid.toRows)
private def box27034_4_gram342_run0 : Option (Grid 12) := box27034_4_gram342_run0Rows.map Grid.ofRows
private theorem box27034_4_gram342_run0_eq : (box27034_4_gram340_right.bind (run row27034Orientation.signs 7 0xb054b4535341504154b0b4605460)) = box27034_4_gram342_run0 := by decide +kernel

private theorem box27034_4_gram342_run : box27034_4_gram340_right.bind (run row27034Orientation.signs 7 0xb054b4535341504154b0b4605460) = box27034_4_gram342_run0 :=
  box27034_4_gram342_run0_eq

def box27034_4_gram342 : Tree 12 := .close 7 0xb054b4535341504154b0b4605460
private theorem box27034_4_gram342_checked : box27034_4_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram340_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram342_run (by decide +kernel)

def box27034_4_gram340 : Tree 12 := .split 16 0x65b050b665b050b665b050b665b050b69043906265b092b650b6936465b0b260 4 6 (-182168797330019) box27034_4_gram341 box27034_4_gram342
private theorem box27034_4_gram340_checked : box27034_4_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram339_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram340_run box27034_4_gram340_left_eq box27034_4_gram340_right_eq box27034_4_gram341_checked box27034_4_gram342_checked

private def box27034_4_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram339_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_4_gram343_run0 : Option (Grid 12) := box27034_4_gram343_run0Rows.map Grid.ofRows
private theorem box27034_4_gram343_run0_eq : (box27034_4_gram339_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_4_gram343_run0 := by decide +kernel

private theorem box27034_4_gram343_run : box27034_4_gram339_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_4_gram343_run0 :=
  box27034_4_gram343_run0_eq

private def box27034_4_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram343_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram343_left : Option (Grid 12) := box27034_4_gram343_leftRows.map Grid.ofRows
private theorem box27034_4_gram343_left_eq : splitChild? row27034Orientation.signs box27034_4_gram343_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram343_left := by decide +kernel

private def box27034_4_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram343_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram343_right : Option (Grid 12) := box27034_4_gram343_rightRows.map Grid.ofRows
private theorem box27034_4_gram343_right_eq : splitChild? row27034Orientation.signs box27034_4_gram343_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram343_right := by decide +kernel

private def box27034_4_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram343_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064))).map Grid.toRows)
private def box27034_4_gram344_run0 : Option (Grid 12) := box27034_4_gram344_run0Rows.map Grid.ofRows
private theorem box27034_4_gram344_run0_eq : (box27034_4_gram343_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064)) = box27034_4_gram344_run0 := by decide +kernel

private theorem box27034_4_gram344_run : box27034_4_gram343_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064) = box27034_4_gram344_run0 :=
  box27034_4_gram344_run0_eq

def box27034_4_gram344 : Tree 12 := .close 6 0x903193606340914063949064
private theorem box27034_4_gram344_checked : box27034_4_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram343_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram344_run (by decide +kernel)

private def box27034_4_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram343_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_4_gram345_run0 : Option (Grid 12) := box27034_4_gram345_run0Rows.map Grid.ofRows
private theorem box27034_4_gram345_run0_eq : (box27034_4_gram343_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_4_gram345_run0 := by decide +kernel

private theorem box27034_4_gram345_run : box27034_4_gram343_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_4_gram345_run0 :=
  box27034_4_gram345_run0_eq

def box27034_4_gram345 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_4_gram345_checked : box27034_4_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram343_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram345_run (by decide +kernel)

def box27034_4_gram343 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-182168797330019) box27034_4_gram344 box27034_4_gram345
private theorem box27034_4_gram343_checked : box27034_4_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram339_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram343_run box27034_4_gram343_left_eq box27034_4_gram343_right_eq box27034_4_gram344_checked box27034_4_gram345_checked

def box27034_4_gram339 : Tree 12 := .split 1 0xb310 0 6 (41371205271068) box27034_4_gram340 box27034_4_gram343
private theorem box27034_4_gram339_checked : box27034_4_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram331_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram339_run box27034_4_gram339_left_eq box27034_4_gram339_right_eq box27034_4_gram340_checked box27034_4_gram343_checked

def box27034_4_gram331 : Tree 12 := .split 2 0xb4966394 0 11 (134385244250001) box27034_4_gram332 box27034_4_gram339
private theorem box27034_4_gram331_checked : box27034_4_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram330_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram331_run box27034_4_gram331_left_eq box27034_4_gram331_right_eq box27034_4_gram332_checked box27034_4_gram339_checked

private def box27034_4_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram330_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_4_gram346_run0 : Option (Grid 12) := box27034_4_gram346_run0Rows.map Grid.ofRows
private theorem box27034_4_gram346_run0_eq : (box27034_4_gram330_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_4_gram346_run0 := by decide +kernel

private theorem box27034_4_gram346_run : box27034_4_gram330_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_4_gram346_run0 :=
  box27034_4_gram346_run0_eq

private def box27034_4_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram346_run0 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram346_left : Option (Grid 12) := box27034_4_gram346_leftRows.map Grid.ofRows
private theorem box27034_4_gram346_left_eq : splitChild? row27034Orientation.signs box27034_4_gram346_run0 0 0 0 11 (134385244250001) false = box27034_4_gram346_left := by decide +kernel

private def box27034_4_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram346_run0 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram346_right : Option (Grid 12) := box27034_4_gram346_rightRows.map Grid.ofRows
private theorem box27034_4_gram346_right_eq : splitChild? row27034Orientation.signs box27034_4_gram346_run0 0 0 0 11 (134385244250001) true = box27034_4_gram346_right := by decide +kernel

private def box27034_4_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram346_left.bind (run row27034Orientation.signs 8 0x65b050b665b050b665b0b260b430b310))).map Grid.toRows)
private def box27034_4_gram347_run0 : Option (Grid 12) := box27034_4_gram347_run0Rows.map Grid.ofRows
private theorem box27034_4_gram347_run0_eq : (box27034_4_gram346_left.bind (run row27034Orientation.signs 8 0x65b050b665b050b665b0b260b430b310)) = box27034_4_gram347_run0 := by decide +kernel

private theorem box27034_4_gram347_run : box27034_4_gram346_left.bind (run row27034Orientation.signs 8 0x65b050b665b050b665b0b260b430b310) = box27034_4_gram347_run0 :=
  box27034_4_gram347_run0_eq

private def box27034_4_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram347_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram347_left : Option (Grid 12) := box27034_4_gram347_leftRows.map Grid.ofRows
private theorem box27034_4_gram347_left_eq : splitChild? row27034Orientation.signs box27034_4_gram347_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram347_left := by decide +kernel

private def box27034_4_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram347_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram347_right : Option (Grid 12) := box27034_4_gram347_rightRows.map Grid.ofRows
private theorem box27034_4_gram347_right_eq : splitChild? row27034Orientation.signs box27034_4_gram347_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram347_right := by decide +kernel

private def box27034_4_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram347_left.bind (run row27034Orientation.signs 12 0x631063b4b364614361b0b460b140b42042b6b49663946340))).map Grid.toRows)
private def box27034_4_gram348_run0 : Option (Grid 12) := box27034_4_gram348_run0Rows.map Grid.ofRows
private theorem box27034_4_gram348_run0_eq : (box27034_4_gram347_left.bind (run row27034Orientation.signs 12 0x631063b4b364614361b0b460b140b42042b6b49663946340)) = box27034_4_gram348_run0 := by decide +kernel

private theorem box27034_4_gram348_run : box27034_4_gram347_left.bind (run row27034Orientation.signs 12 0x631063b4b364614361b0b460b140b42042b6b49663946340) = box27034_4_gram348_run0 :=
  box27034_4_gram348_run0_eq

def box27034_4_gram348 : Tree 12 := .close 12 0x631063b4b364614361b0b460b140b42042b6b49663946340
private theorem box27034_4_gram348_checked : box27034_4_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram347_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram348_run (by decide +kernel)

private def box27034_4_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram347_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460))).map Grid.toRows)
private def box27034_4_gram349_run0 : Option (Grid 12) := box27034_4_gram349_run0Rows.map Grid.ofRows
private theorem box27034_4_gram349_run0_eq : (box27034_4_gram347_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460)) = box27034_4_gram349_run0 := by decide +kernel

private theorem box27034_4_gram349_run : box27034_4_gram347_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460) = box27034_4_gram349_run0 :=
  box27034_4_gram349_run0_eq

def box27034_4_gram349 : Tree 12 := .close 5 0x6054504154b0b4605460
private theorem box27034_4_gram349_checked : box27034_4_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram347_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram349_run (by decide +kernel)

def box27034_4_gram347 : Tree 12 := .split 8 0x65b050b665b050b665b0b260b430b310 4 6 (-135236266643703) box27034_4_gram348 box27034_4_gram349
private theorem box27034_4_gram347_checked : box27034_4_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram346_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram347_run box27034_4_gram347_left_eq box27034_4_gram347_right_eq box27034_4_gram348_checked box27034_4_gram349_checked

private def box27034_4_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram346_right.bind (run row27034Orientation.signs 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130))).map Grid.toRows)
private def box27034_4_gram350_run0 : Option (Grid 12) := box27034_4_gram350_run0Rows.map Grid.ofRows
private theorem box27034_4_gram350_run0_eq : (box27034_4_gram346_right.bind (run row27034Orientation.signs 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130)) = box27034_4_gram350_run0 := by decide +kernel

private theorem box27034_4_gram350_run : box27034_4_gram346_right.bind (run row27034Orientation.signs 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130) = box27034_4_gram350_run0 :=
  box27034_4_gram350_run0_eq

def box27034_4_gram350 : Tree 12 := .close 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130
private theorem box27034_4_gram350_checked : box27034_4_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram346_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram350_run (by decide +kernel)

def box27034_4_gram346 : Tree 12 := .split 1 0x4260 0 11 (134385244250001) box27034_4_gram347 box27034_4_gram350
private theorem box27034_4_gram346_checked : box27034_4_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram330_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram346_run box27034_4_gram346_left_eq box27034_4_gram346_right_eq box27034_4_gram347_checked box27034_4_gram350_checked

def box27034_4_gram330 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box27034_4_gram331 box27034_4_gram346
private theorem box27034_4_gram330_checked : box27034_4_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram329_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram330_run box27034_4_gram330_left_eq box27034_4_gram330_right_eq box27034_4_gram331_checked box27034_4_gram346_checked

private def box27034_4_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram329_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_4_gram351_run0 : Option (Grid 12) := box27034_4_gram351_run0Rows.map Grid.ofRows
private theorem box27034_4_gram351_run0_eq : (box27034_4_gram329_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_4_gram351_run0 := by decide +kernel

private theorem box27034_4_gram351_run : box27034_4_gram329_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_4_gram351_run0 :=
  box27034_4_gram351_run0_eq

private def box27034_4_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram351_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram351_left : Option (Grid 12) := box27034_4_gram351_leftRows.map Grid.ofRows
private theorem box27034_4_gram351_left_eq : splitChild? row27034Orientation.signs box27034_4_gram351_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram351_left := by decide +kernel

private def box27034_4_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram351_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram351_right : Option (Grid 12) := box27034_4_gram351_rightRows.map Grid.ofRows
private theorem box27034_4_gram351_right_eq : splitChild? row27034Orientation.signs box27034_4_gram351_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram351_right := by decide +kernel

private def box27034_4_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram351_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_4_gram352_run0 : Option (Grid 12) := box27034_4_gram352_run0Rows.map Grid.ofRows
private theorem box27034_4_gram352_run0_eq : (box27034_4_gram351_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_4_gram352_run0 := by decide +kernel

private theorem box27034_4_gram352_run : box27034_4_gram351_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_4_gram352_run0 :=
  box27034_4_gram352_run0_eq

private def box27034_4_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram352_run0 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram352_left : Option (Grid 12) := box27034_4_gram352_leftRows.map Grid.ofRows
private theorem box27034_4_gram352_left_eq : splitChild? row27034Orientation.signs box27034_4_gram352_run0 0 0 0 11 (134385244250001) false = box27034_4_gram352_left := by decide +kernel

private def box27034_4_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram352_run0 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram352_right : Option (Grid 12) := box27034_4_gram352_rightRows.map Grid.ofRows
private theorem box27034_4_gram352_right_eq : splitChild? row27034Orientation.signs box27034_4_gram352_run0 0 0 0 11 (134385244250001) true = box27034_4_gram352_right := by decide +kernel

private def box27034_4_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram352_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_4_gram353_run0 : Option (Grid 12) := box27034_4_gram353_run0Rows.map Grid.ofRows
private theorem box27034_4_gram353_run0_eq : (box27034_4_gram352_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_4_gram353_run0 := by decide +kernel

private theorem box27034_4_gram353_run : box27034_4_gram352_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_4_gram353_run0 :=
  box27034_4_gram353_run0_eq

private def box27034_4_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram353_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram353_left : Option (Grid 12) := box27034_4_gram353_leftRows.map Grid.ofRows
private theorem box27034_4_gram353_left_eq : splitChild? row27034Orientation.signs box27034_4_gram353_run0 0 0 0 6 (88303735957384) false = box27034_4_gram353_left := by decide +kernel

private def box27034_4_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram353_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram353_right : Option (Grid 12) := box27034_4_gram353_rightRows.map Grid.ofRows
private theorem box27034_4_gram353_right_eq : splitChild? row27034Orientation.signs box27034_4_gram353_run0 0 0 0 6 (88303735957384) true = box27034_4_gram353_right := by decide +kernel

private theorem box27034_4_gram354_run : box27034_4_gram353_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram353_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram353_left

private def box27034_4_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram353_left 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram354_left : Option (Grid 12) := box27034_4_gram354_leftRows.map Grid.ofRows
private theorem box27034_4_gram354_left_eq : splitChild? row27034Orientation.signs box27034_4_gram353_left 0 0 4 6 (-182168797330019) false = box27034_4_gram354_left := by decide +kernel

private def box27034_4_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram353_left 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram354_right : Option (Grid 12) := box27034_4_gram354_rightRows.map Grid.ofRows
private theorem box27034_4_gram354_right_eq : splitChild? row27034Orientation.signs box27034_4_gram353_left 0 0 4 6 (-182168797330019) true = box27034_4_gram354_right := by decide +kernel

private def box27034_4_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram354_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_4_gram355_run0 : Option (Grid 12) := box27034_4_gram355_run0Rows.map Grid.ofRows
private theorem box27034_4_gram355_run0_eq : (box27034_4_gram354_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_4_gram355_run0 := by decide +kernel

private theorem box27034_4_gram355_run : box27034_4_gram354_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_4_gram355_run0 :=
  box27034_4_gram355_run0_eq

def box27034_4_gram355 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_4_gram355_checked : box27034_4_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram354_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram355_run (by decide +kernel)

private def box27034_4_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram354_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_4_gram356_run0 : Option (Grid 12) := box27034_4_gram356_run0Rows.map Grid.ofRows
private theorem box27034_4_gram356_run0_eq : (box27034_4_gram354_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_4_gram356_run0 := by decide +kernel

private theorem box27034_4_gram356_run : box27034_4_gram354_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_4_gram356_run0 :=
  box27034_4_gram356_run0_eq

def box27034_4_gram356 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_4_gram356_checked : box27034_4_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram354_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram356_run (by decide +kernel)

def box27034_4_gram354 : Tree 12 := .split 0 0x0 4 6 (-182168797330019) box27034_4_gram355 box27034_4_gram356
private theorem box27034_4_gram354_checked : box27034_4_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram353_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram354_run box27034_4_gram354_left_eq box27034_4_gram354_right_eq box27034_4_gram355_checked box27034_4_gram356_checked

private def box27034_4_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram353_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260))).map Grid.toRows)
private def box27034_4_gram357_run0 : Option (Grid 12) := box27034_4_gram357_run0Rows.map Grid.ofRows
private theorem box27034_4_gram357_run0_eq : (box27034_4_gram353_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260)) = box27034_4_gram357_run0 := by decide +kernel

private theorem box27034_4_gram357_run : box27034_4_gram353_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260) = box27034_4_gram357_run0 :=
  box27034_4_gram357_run0_eq

private def box27034_4_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram357_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram357_left : Option (Grid 12) := box27034_4_gram357_leftRows.map Grid.ofRows
private theorem box27034_4_gram357_left_eq : splitChild? row27034Orientation.signs box27034_4_gram357_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram357_left := by decide +kernel

private def box27034_4_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram357_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram357_right : Option (Grid 12) := box27034_4_gram357_rightRows.map Grid.ofRows
private theorem box27034_4_gram357_right_eq : splitChild? row27034Orientation.signs box27034_4_gram357_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram357_right := by decide +kernel

private def box27034_4_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram357_left.bind (run row27034Orientation.signs 19 0x90649063906260429231426032104296936492b3b963914321b06340b140b496639493646340))).map Grid.toRows)
private def box27034_4_gram358_run0 : Option (Grid 12) := box27034_4_gram358_run0Rows.map Grid.ofRows
private theorem box27034_4_gram358_run0_eq : (box27034_4_gram357_left.bind (run row27034Orientation.signs 19 0x90649063906260429231426032104296936492b3b963914321b06340b140b496639493646340)) = box27034_4_gram358_run0 := by decide +kernel

private theorem box27034_4_gram358_run : box27034_4_gram357_left.bind (run row27034Orientation.signs 19 0x90649063906260429231426032104296936492b3b963914321b06340b140b496639493646340) = box27034_4_gram358_run0 :=
  box27034_4_gram358_run0_eq

def box27034_4_gram358 : Tree 12 := .close 19 0x90649063906260429231426032104296936492b3b963914321b06340b140b496639493646340
private theorem box27034_4_gram358_checked : box27034_4_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram357_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram358_run (by decide +kernel)

private def box27034_4_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram357_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340))).map Grid.toRows)
private def box27034_4_gram359_run0 : Option (Grid 12) := box27034_4_gram359_run0Rows.map Grid.ofRows
private theorem box27034_4_gram359_run0_eq : (box27034_4_gram357_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340)) = box27034_4_gram359_run0 := by decide +kernel

private theorem box27034_4_gram359_run : box27034_4_gram357_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340) = box27034_4_gram359_run0 :=
  box27034_4_gram359_run0_eq

def box27034_4_gram359 : Tree 12 := .close 4 0xb460b064b4636340
private theorem box27034_4_gram359_checked : box27034_4_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram357_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram359_run (by decide +kernel)

def box27034_4_gram357 : Tree 12 := .split 6 0xb3104231b120321021b0b260 4 6 (-182168797330019) box27034_4_gram358 box27034_4_gram359
private theorem box27034_4_gram357_checked : box27034_4_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram353_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram357_run box27034_4_gram357_left_eq box27034_4_gram357_right_eq box27034_4_gram358_checked box27034_4_gram359_checked

def box27034_4_gram353 : Tree 12 := .split 2 0xb140b310 0 6 (88303735957384) box27034_4_gram354 box27034_4_gram357
private theorem box27034_4_gram353_checked : box27034_4_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram352_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram353_run box27034_4_gram353_left_eq box27034_4_gram353_right_eq box27034_4_gram354_checked box27034_4_gram357_checked

private theorem box27034_4_gram360_run : box27034_4_gram352_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram352_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram352_right

private def box27034_4_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram352_right 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram360_left : Option (Grid 12) := box27034_4_gram360_leftRows.map Grid.ofRows
private theorem box27034_4_gram360_left_eq : splitChild? row27034Orientation.signs box27034_4_gram352_right 0 0 0 6 (88303735957384) false = box27034_4_gram360_left := by decide +kernel

private def box27034_4_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram352_right 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram360_right : Option (Grid 12) := box27034_4_gram360_rightRows.map Grid.ofRows
private theorem box27034_4_gram360_right_eq : splitChild? row27034Orientation.signs box27034_4_gram352_right 0 0 0 6 (88303735957384) true = box27034_4_gram360_right := by decide +kernel

private def box27034_4_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram360_left.bind (run row27034Orientation.signs 5 0xb16521b0b310b2606140))).map Grid.toRows)
private def box27034_4_gram361_run0 : Option (Grid 12) := box27034_4_gram361_run0Rows.map Grid.ofRows
private theorem box27034_4_gram361_run0_eq : (box27034_4_gram360_left.bind (run row27034Orientation.signs 5 0xb16521b0b310b2606140)) = box27034_4_gram361_run0 := by decide +kernel

private theorem box27034_4_gram361_run : box27034_4_gram360_left.bind (run row27034Orientation.signs 5 0xb16521b0b310b2606140) = box27034_4_gram361_run0 :=
  box27034_4_gram361_run0_eq

private def box27034_4_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram361_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram361_left : Option (Grid 12) := box27034_4_gram361_leftRows.map Grid.ofRows
private theorem box27034_4_gram361_left_eq : splitChild? row27034Orientation.signs box27034_4_gram361_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram361_left := by decide +kernel

private def box27034_4_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram361_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram361_right : Option (Grid 12) := box27034_4_gram361_rightRows.map Grid.ofRows
private theorem box27034_4_gram361_right_eq : splitChild? row27034Orientation.signs box27034_4_gram361_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram361_right := by decide +kernel

private def box27034_4_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram361_left.bind (run row27034Orientation.signs 11 0x40323241423142602140321042b6b496423121b03210))).map Grid.toRows)
private def box27034_4_gram362_run0 : Option (Grid 12) := box27034_4_gram362_run0Rows.map Grid.ofRows
private theorem box27034_4_gram362_run0_eq : (box27034_4_gram361_left.bind (run row27034Orientation.signs 11 0x40323241423142602140321042b6b496423121b03210)) = box27034_4_gram362_run0 := by decide +kernel

private theorem box27034_4_gram362_run : box27034_4_gram361_left.bind (run row27034Orientation.signs 11 0x40323241423142602140321042b6b496423121b03210) = box27034_4_gram362_run0 :=
  box27034_4_gram362_run0_eq

def box27034_4_gram362 : Tree 12 := .close 11 0x40323241423142602140321042b6b496423121b03210
private theorem box27034_4_gram362_checked : box27034_4_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram361_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram362_run (by decide +kernel)

private def box27034_4_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram361_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_4_gram363_run0 : Option (Grid 12) := box27034_4_gram363_run0Rows.map Grid.ofRows
private theorem box27034_4_gram363_run0_eq : (box27034_4_gram361_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_4_gram363_run0 := by decide +kernel

private theorem box27034_4_gram363_run : box27034_4_gram361_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_4_gram363_run0 :=
  box27034_4_gram363_run0_eq

def box27034_4_gram363 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_4_gram363_checked : box27034_4_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram361_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram363_run (by decide +kernel)

def box27034_4_gram361 : Tree 12 := .split 5 0xb16521b0b310b2606140 4 6 (-182168797330019) box27034_4_gram362 box27034_4_gram363
private theorem box27034_4_gram361_checked : box27034_4_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram360_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram361_run box27034_4_gram361_left_eq box27034_4_gram361_right_eq box27034_4_gram362_checked box27034_4_gram363_checked

private def box27034_4_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram360_right.bind (run row27034Orientation.signs 17 0x423121b03210b16561b021b0b16565b365b0b410b31050b6b12065b0b26063406140))).map Grid.toRows)
private def box27034_4_gram364_run0 : Option (Grid 12) := box27034_4_gram364_run0Rows.map Grid.ofRows
private theorem box27034_4_gram364_run0_eq : (box27034_4_gram360_right.bind (run row27034Orientation.signs 17 0x423121b03210b16561b021b0b16565b365b0b410b31050b6b12065b0b26063406140)) = box27034_4_gram364_run0 := by decide +kernel

private theorem box27034_4_gram364_run : box27034_4_gram360_right.bind (run row27034Orientation.signs 17 0x423121b03210b16561b021b0b16565b365b0b410b31050b6b12065b0b26063406140) = box27034_4_gram364_run0 :=
  box27034_4_gram364_run0_eq

private def box27034_4_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram364_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram364_left : Option (Grid 12) := box27034_4_gram364_leftRows.map Grid.ofRows
private theorem box27034_4_gram364_left_eq : splitChild? row27034Orientation.signs box27034_4_gram364_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram364_left := by decide +kernel

private def box27034_4_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram364_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram364_right : Option (Grid 12) := box27034_4_gram364_rightRows.map Grid.ofRows
private theorem box27034_4_gram364_right_eq : splitChild? row27034Orientation.signs box27034_4_gram364_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram364_right := by decide +kernel

private def box27034_4_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram364_left.bind (run row27034Orientation.signs 10 0x429692b4b96492b3b963b46242b6b49693644260))).map Grid.toRows)
private def box27034_4_gram365_run0 : Option (Grid 12) := box27034_4_gram365_run0Rows.map Grid.ofRows
private theorem box27034_4_gram365_run0_eq : (box27034_4_gram364_left.bind (run row27034Orientation.signs 10 0x429692b4b96492b3b963b46242b6b49693644260)) = box27034_4_gram365_run0 := by decide +kernel

private theorem box27034_4_gram365_run : box27034_4_gram364_left.bind (run row27034Orientation.signs 10 0x429692b4b96492b3b963b46242b6b49693644260) = box27034_4_gram365_run0 :=
  box27034_4_gram365_run0_eq

def box27034_4_gram365 : Tree 12 := .close 10 0x429692b4b96492b3b963b46242b6b49693644260
private theorem box27034_4_gram365_checked : box27034_4_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram364_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram365_run (by decide +kernel)

private def box27034_4_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram364_right.bind (run row27034Orientation.signs 5 0xb462b24142b0b4604260))).map Grid.toRows)
private def box27034_4_gram366_run0 : Option (Grid 12) := box27034_4_gram366_run0Rows.map Grid.ofRows
private theorem box27034_4_gram366_run0_eq : (box27034_4_gram364_right.bind (run row27034Orientation.signs 5 0xb462b24142b0b4604260)) = box27034_4_gram366_run0 := by decide +kernel

private theorem box27034_4_gram366_run : box27034_4_gram364_right.bind (run row27034Orientation.signs 5 0xb462b24142b0b4604260) = box27034_4_gram366_run0 :=
  box27034_4_gram366_run0_eq

def box27034_4_gram366 : Tree 12 := .close 5 0xb462b24142b0b4604260
private theorem box27034_4_gram366_checked : box27034_4_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram364_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram366_run (by decide +kernel)

def box27034_4_gram364 : Tree 12 := .split 17 0x423121b03210b16561b021b0b16565b365b0b410b31050b6b12065b0b26063406140 4 6 (-182168797330019) box27034_4_gram365 box27034_4_gram366
private theorem box27034_4_gram364_checked : box27034_4_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram360_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram364_run box27034_4_gram364_left_eq box27034_4_gram364_right_eq box27034_4_gram365_checked box27034_4_gram366_checked

def box27034_4_gram360 : Tree 12 := .split 0 0x0 0 6 (88303735957384) box27034_4_gram361 box27034_4_gram364
private theorem box27034_4_gram360_checked : box27034_4_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram352_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram360_run box27034_4_gram360_left_eq box27034_4_gram360_right_eq box27034_4_gram361_checked box27034_4_gram364_checked

def box27034_4_gram352 : Tree 12 := .split 3 0xb49642966394 0 11 (134385244250001) box27034_4_gram353 box27034_4_gram360
private theorem box27034_4_gram352_checked : box27034_4_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram351_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram352_run box27034_4_gram352_left_eq box27034_4_gram352_right_eq box27034_4_gram353_checked box27034_4_gram360_checked

private theorem box27034_4_gram367_run : box27034_4_gram351_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram351_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram351_right

private def box27034_4_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram351_right 0 0 0 11 (134385244250001) false).map Grid.toRows)
private def box27034_4_gram367_left : Option (Grid 12) := box27034_4_gram367_leftRows.map Grid.ofRows
private theorem box27034_4_gram367_left_eq : splitChild? row27034Orientation.signs box27034_4_gram351_right 0 0 0 11 (134385244250001) false = box27034_4_gram367_left := by decide +kernel

private def box27034_4_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram351_right 0 0 0 11 (134385244250001) true).map Grid.toRows)
private def box27034_4_gram367_right : Option (Grid 12) := box27034_4_gram367_rightRows.map Grid.ofRows
private theorem box27034_4_gram367_right_eq : splitChild? row27034Orientation.signs box27034_4_gram351_right 0 0 0 11 (134385244250001) true = box27034_4_gram367_right := by decide +kernel

private def box27034_4_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram367_left.bind (run row27034Orientation.signs 7 0x4210321021b0b260b430b130b310))).map Grid.toRows)
private def box27034_4_gram368_run0 : Option (Grid 12) := box27034_4_gram368_run0Rows.map Grid.ofRows
private theorem box27034_4_gram368_run0_eq : (box27034_4_gram367_left.bind (run row27034Orientation.signs 7 0x4210321021b0b260b430b130b310)) = box27034_4_gram368_run0 := by decide +kernel

private theorem box27034_4_gram368_run : box27034_4_gram367_left.bind (run row27034Orientation.signs 7 0x4210321021b0b260b430b130b310) = box27034_4_gram368_run0 :=
  box27034_4_gram368_run0_eq

private def box27034_4_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram368_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram368_left : Option (Grid 12) := box27034_4_gram368_leftRows.map Grid.ofRows
private theorem box27034_4_gram368_left_eq : splitChild? row27034Orientation.signs box27034_4_gram368_run0 0 0 0 6 (88303735957384) false = box27034_4_gram368_left := by decide +kernel

private def box27034_4_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram368_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram368_right : Option (Grid 12) := box27034_4_gram368_rightRows.map Grid.ofRows
private theorem box27034_4_gram368_right_eq : splitChild? row27034Orientation.signs box27034_4_gram368_run0 0 0 0 6 (88303735957384) true = box27034_4_gram368_right := by decide +kernel

private def box27034_4_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram368_left.bind (run row27034Orientation.signs 7 0x631042b6423165b061b021b0b260))).map Grid.toRows)
private def box27034_4_gram369_run0 : Option (Grid 12) := box27034_4_gram369_run0Rows.map Grid.ofRows
private theorem box27034_4_gram369_run0_eq : (box27034_4_gram368_left.bind (run row27034Orientation.signs 7 0x631042b6423165b061b021b0b260)) = box27034_4_gram369_run0 := by decide +kernel

private theorem box27034_4_gram369_run : box27034_4_gram368_left.bind (run row27034Orientation.signs 7 0x631042b6423165b061b021b0b260) = box27034_4_gram369_run0 :=
  box27034_4_gram369_run0_eq

private def box27034_4_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram369_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram369_left : Option (Grid 12) := box27034_4_gram369_leftRows.map Grid.ofRows
private theorem box27034_4_gram369_left_eq : splitChild? row27034Orientation.signs box27034_4_gram369_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram369_left := by decide +kernel

private def box27034_4_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram369_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram369_right : Option (Grid 12) := box27034_4_gram369_rightRows.map Grid.ofRows
private theorem box27034_4_gram369_right_eq : splitChild? row27034Orientation.signs box27034_4_gram369_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram369_right := by decide +kernel

private def box27034_4_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram369_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_4_gram370_run0 : Option (Grid 12) := box27034_4_gram370_run0Rows.map Grid.ofRows
private theorem box27034_4_gram370_run0_eq : (box27034_4_gram369_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_4_gram370_run0 := by decide +kernel

private theorem box27034_4_gram370_run : box27034_4_gram369_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_4_gram370_run0 :=
  box27034_4_gram370_run0_eq

def box27034_4_gram370 : Tree 12 := .close 3 0x429692644260
private theorem box27034_4_gram370_checked : box27034_4_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram369_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram370_run (by decide +kernel)

private def box27034_4_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram369_right.bind (run row27034Orientation.signs 4 0x654354b0b4606340))).map Grid.toRows)
private def box27034_4_gram371_run0 : Option (Grid 12) := box27034_4_gram371_run0Rows.map Grid.ofRows
private theorem box27034_4_gram371_run0_eq : (box27034_4_gram369_right.bind (run row27034Orientation.signs 4 0x654354b0b4606340)) = box27034_4_gram371_run0 := by decide +kernel

private theorem box27034_4_gram371_run : box27034_4_gram369_right.bind (run row27034Orientation.signs 4 0x654354b0b4606340) = box27034_4_gram371_run0 :=
  box27034_4_gram371_run0_eq

def box27034_4_gram371 : Tree 12 := .close 4 0x654354b0b4606340
private theorem box27034_4_gram371_checked : box27034_4_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram369_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram371_run (by decide +kernel)

def box27034_4_gram369 : Tree 12 := .split 7 0x631042b6423165b061b021b0b260 4 6 (-135236266643703) box27034_4_gram370 box27034_4_gram371
private theorem box27034_4_gram369_checked : box27034_4_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram368_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram369_run box27034_4_gram369_left_eq box27034_4_gram369_right_eq box27034_4_gram370_checked box27034_4_gram371_checked

private def box27034_4_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram368_right.bind (run row27034Orientation.signs 18 0xb294b964926492b3b96364b042b0b460b3409364b46363406310321061b021b0b2606120))).map Grid.toRows)
private def box27034_4_gram372_run0 : Option (Grid 12) := box27034_4_gram372_run0Rows.map Grid.ofRows
private theorem box27034_4_gram372_run0_eq : (box27034_4_gram368_right.bind (run row27034Orientation.signs 18 0xb294b964926492b3b96364b042b0b460b3409364b46363406310321061b021b0b2606120)) = box27034_4_gram372_run0 := by decide +kernel

private theorem box27034_4_gram372_run : box27034_4_gram368_right.bind (run row27034Orientation.signs 18 0xb294b964926492b3b96364b042b0b460b3409364b46363406310321061b021b0b2606120) = box27034_4_gram372_run0 :=
  box27034_4_gram372_run0_eq

def box27034_4_gram372 : Tree 12 := .close 18 0xb294b964926492b3b96364b042b0b460b3409364b46363406310321061b021b0b2606120
private theorem box27034_4_gram372_checked : box27034_4_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram368_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram372_run (by decide +kernel)

def box27034_4_gram368 : Tree 12 := .split 7 0x4210321021b0b260b430b130b310 0 6 (88303735957384) box27034_4_gram369 box27034_4_gram372
private theorem box27034_4_gram368_checked : box27034_4_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram367_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram368_run box27034_4_gram368_left_eq box27034_4_gram368_right_eq box27034_4_gram369_checked box27034_4_gram372_checked

private def box27034_4_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram367_right.bind (run row27034Orientation.signs 8 0x42314210321042b621b0b260b430b130))).map Grid.toRows)
private def box27034_4_gram373_run0 : Option (Grid 12) := box27034_4_gram373_run0Rows.map Grid.ofRows
private theorem box27034_4_gram373_run0_eq : (box27034_4_gram367_right.bind (run row27034Orientation.signs 8 0x42314210321042b621b0b260b430b130)) = box27034_4_gram373_run0 := by decide +kernel

private theorem box27034_4_gram373_run : box27034_4_gram367_right.bind (run row27034Orientation.signs 8 0x42314210321042b621b0b260b430b130) = box27034_4_gram373_run0 :=
  box27034_4_gram373_run0_eq

private def box27034_4_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram373_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram373_left : Option (Grid 12) := box27034_4_gram373_leftRows.map Grid.ofRows
private theorem box27034_4_gram373_left_eq : splitChild? row27034Orientation.signs box27034_4_gram373_run0 0 0 0 6 (88303735957384) false = box27034_4_gram373_left := by decide +kernel

private def box27034_4_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram373_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram373_right : Option (Grid 12) := box27034_4_gram373_rightRows.map Grid.ofRows
private theorem box27034_4_gram373_right_eq : splitChild? row27034Orientation.signs box27034_4_gram373_run0 0 0 0 6 (88303735957384) true = box27034_4_gram373_right := by decide +kernel

private def box27034_4_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram373_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260))).map Grid.toRows)
private def box27034_4_gram374_run0 : Option (Grid 12) := box27034_4_gram374_run0Rows.map Grid.ofRows
private theorem box27034_4_gram374_run0_eq : (box27034_4_gram373_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260)) = box27034_4_gram374_run0 := by decide +kernel

private theorem box27034_4_gram374_run : box27034_4_gram373_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260) = box27034_4_gram374_run0 :=
  box27034_4_gram374_run0_eq

def box27034_4_gram374 : Tree 12 := .close 6 0x642042b6423121b0b460b260
private theorem box27034_4_gram374_checked : box27034_4_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram373_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram374_run (by decide +kernel)

private def box27034_4_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram373_right.bind (run row27034Orientation.signs 2 0x60424260))).map Grid.toRows)
private def box27034_4_gram375_run0 : Option (Grid 12) := box27034_4_gram375_run0Rows.map Grid.ofRows
private theorem box27034_4_gram375_run0_eq : (box27034_4_gram373_right.bind (run row27034Orientation.signs 2 0x60424260)) = box27034_4_gram375_run0 := by decide +kernel

private theorem box27034_4_gram375_run : box27034_4_gram373_right.bind (run row27034Orientation.signs 2 0x60424260) = box27034_4_gram375_run0 :=
  box27034_4_gram375_run0_eq

def box27034_4_gram375 : Tree 12 := .close 2 0x60424260
private theorem box27034_4_gram375_checked : box27034_4_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram373_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram375_run (by decide +kernel)

def box27034_4_gram373 : Tree 12 := .split 8 0x42314210321042b621b0b260b430b130 0 6 (88303735957384) box27034_4_gram374 box27034_4_gram375
private theorem box27034_4_gram373_checked : box27034_4_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram367_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram373_run box27034_4_gram373_left_eq box27034_4_gram373_right_eq box27034_4_gram374_checked box27034_4_gram375_checked

def box27034_4_gram367 : Tree 12 := .split 0 0x0 0 11 (134385244250001) box27034_4_gram368 box27034_4_gram373
private theorem box27034_4_gram367_checked : box27034_4_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram351_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram367_run box27034_4_gram367_left_eq box27034_4_gram367_right_eq box27034_4_gram368_checked box27034_4_gram373_checked

def box27034_4_gram351 : Tree 12 := .split 1 0x6120 4 6 (-158702531986861) box27034_4_gram352 box27034_4_gram367
private theorem box27034_4_gram351_checked : box27034_4_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram329_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram351_run box27034_4_gram351_left_eq box27034_4_gram351_right_eq box27034_4_gram352_checked box27034_4_gram367_checked

def box27034_4_gram329 : Tree 12 := .split 0 0x0 0 6 (64837470614226) box27034_4_gram330 box27034_4_gram351
private theorem box27034_4_gram329_checked : box27034_4_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram328_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram329_run box27034_4_gram329_left_eq box27034_4_gram329_right_eq box27034_4_gram330_checked box27034_4_gram351_checked

private def box27034_4_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram328_right.bind (run row27034Orientation.signs 5 0x50b3b143b430b120b310))).map Grid.toRows)
private def box27034_4_gram376_run0 : Option (Grid 12) := box27034_4_gram376_run0Rows.map Grid.ofRows
private theorem box27034_4_gram376_run0_eq : (box27034_4_gram328_right.bind (run row27034Orientation.signs 5 0x50b3b143b430b120b310)) = box27034_4_gram376_run0 := by decide +kernel

private theorem box27034_4_gram376_run : box27034_4_gram328_right.bind (run row27034Orientation.signs 5 0x50b3b143b430b120b310) = box27034_4_gram376_run0 :=
  box27034_4_gram376_run0_eq

private def box27034_4_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram376_run0 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram376_left : Option (Grid 12) := box27034_4_gram376_leftRows.map Grid.ofRows
private theorem box27034_4_gram376_left_eq : splitChild? row27034Orientation.signs box27034_4_gram376_run0 0 0 0 6 (64837470614226) false = box27034_4_gram376_left := by decide +kernel

private def box27034_4_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram376_run0 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram376_right : Option (Grid 12) := box27034_4_gram376_rightRows.map Grid.ofRows
private theorem box27034_4_gram376_right_eq : splitChild? row27034Orientation.signs box27034_4_gram376_run0 0 0 0 6 (64837470614226) true = box27034_4_gram376_right := by decide +kernel

private def box27034_4_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram376_left.bind (run row27034Orientation.signs 5 0x906292b663b0b2606140))).map Grid.toRows)
private def box27034_4_gram377_run0 : Option (Grid 12) := box27034_4_gram377_run0Rows.map Grid.ofRows
private theorem box27034_4_gram377_run0_eq : (box27034_4_gram376_left.bind (run row27034Orientation.signs 5 0x906292b663b0b2606140)) = box27034_4_gram377_run0 := by decide +kernel

private theorem box27034_4_gram377_run : box27034_4_gram376_left.bind (run row27034Orientation.signs 5 0x906292b663b0b2606140) = box27034_4_gram377_run0 :=
  box27034_4_gram377_run0_eq

private def box27034_4_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram377_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram377_left : Option (Grid 12) := box27034_4_gram377_leftRows.map Grid.ofRows
private theorem box27034_4_gram377_left_eq : splitChild? row27034Orientation.signs box27034_4_gram377_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram377_left := by decide +kernel

private def box27034_4_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram377_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram377_right : Option (Grid 12) := box27034_4_gram377_rightRows.map Grid.ofRows
private theorem box27034_4_gram377_right_eq : splitChild? row27034Orientation.signs box27034_4_gram377_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram377_right := by decide +kernel

private def box27034_4_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram377_left.bind (run row27034Orientation.signs 2 0x63946140))).map Grid.toRows)
private def box27034_4_gram378_run0 : Option (Grid 12) := box27034_4_gram378_run0Rows.map Grid.ofRows
private theorem box27034_4_gram378_run0_eq : (box27034_4_gram377_left.bind (run row27034Orientation.signs 2 0x63946140)) = box27034_4_gram378_run0 := by decide +kernel

private theorem box27034_4_gram378_run : box27034_4_gram377_left.bind (run row27034Orientation.signs 2 0x63946140) = box27034_4_gram378_run0 :=
  box27034_4_gram378_run0_eq

private def box27034_4_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram378_run0 0 0 0 11 (181885123198785) false).map Grid.toRows)
private def box27034_4_gram378_left : Option (Grid 12) := box27034_4_gram378_leftRows.map Grid.ofRows
private theorem box27034_4_gram378_left_eq : splitChild? row27034Orientation.signs box27034_4_gram378_run0 0 0 0 11 (181885123198785) false = box27034_4_gram378_left := by decide +kernel

private def box27034_4_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram378_run0 0 0 0 11 (181885123198785) true).map Grid.toRows)
private def box27034_4_gram378_right : Option (Grid 12) := box27034_4_gram378_rightRows.map Grid.ofRows
private theorem box27034_4_gram378_right_eq : splitChild? row27034Orientation.signs box27034_4_gram378_run0 0 0 0 11 (181885123198785) true = box27034_4_gram378_right := by decide +kernel

private def box27034_4_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram378_left.bind (run row27034Orientation.signs 6 0x4231321042b680b321b0b430))).map Grid.toRows)
private def box27034_4_gram379_run0 : Option (Grid 12) := box27034_4_gram379_run0Rows.map Grid.ofRows
private theorem box27034_4_gram379_run0_eq : (box27034_4_gram378_left.bind (run row27034Orientation.signs 6 0x4231321042b680b321b0b430)) = box27034_4_gram379_run0 := by decide +kernel

private theorem box27034_4_gram379_run : box27034_4_gram378_left.bind (run row27034Orientation.signs 6 0x4231321042b680b321b0b430) = box27034_4_gram379_run0 :=
  box27034_4_gram379_run0_eq

private def box27034_4_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram379_run0 0 0 0 6 (41371205271068) false).map Grid.toRows)
private def box27034_4_gram379_left : Option (Grid 12) := box27034_4_gram379_leftRows.map Grid.ofRows
private theorem box27034_4_gram379_left_eq : splitChild? row27034Orientation.signs box27034_4_gram379_run0 0 0 0 6 (41371205271068) false = box27034_4_gram379_left := by decide +kernel

private def box27034_4_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram379_run0 0 0 0 6 (41371205271068) true).map Grid.toRows)
private def box27034_4_gram379_right : Option (Grid 12) := box27034_4_gram379_rightRows.map Grid.ofRows
private theorem box27034_4_gram379_right_eq : splitChild? row27034Orientation.signs box27034_4_gram379_run0 0 0 0 6 (41371205271068) true = box27034_4_gram379_right := by decide +kernel

private def box27034_4_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram379_left.bind (run row27034Orientation.signs 28 0x914391829872214098b693b692b682b642b663b4b964b943423121b0b46086408430b420b31080b6b1659364b06286b063b06180b2606340))).map Grid.toRows)
private def box27034_4_gram380_run0 : Option (Grid 12) := box27034_4_gram380_run0Rows.map Grid.ofRows
private theorem box27034_4_gram380_run0_eq : (box27034_4_gram379_left.bind (run row27034Orientation.signs 28 0x914391829872214098b693b692b682b642b663b4b964b943423121b0b46086408430b420b31080b6b1659364b06286b063b06180b2606340)) = box27034_4_gram380_run0 := by decide +kernel

private theorem box27034_4_gram380_run : box27034_4_gram379_left.bind (run row27034Orientation.signs 28 0x914391829872214098b693b692b682b642b663b4b964b943423121b0b46086408430b420b31080b6b1659364b06286b063b06180b2606340) = box27034_4_gram380_run0 :=
  box27034_4_gram380_run0_eq

def box27034_4_gram380 : Tree 12 := .close 28 0x914391829872214098b693b692b682b642b663b4b964b943423121b0b46086408430b420b31080b6b1659364b06286b063b06180b2606340
private theorem box27034_4_gram380_checked : box27034_4_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram379_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram380_run (by decide +kernel)

private def box27034_4_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram379_right.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_4_gram381_run0 : Option (Grid 12) := box27034_4_gram381_run0Rows.map Grid.ofRows
private theorem box27034_4_gram381_run0_eq : (box27034_4_gram379_right.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_4_gram381_run0 := by decide +kernel

private theorem box27034_4_gram381_run : box27034_4_gram379_right.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_4_gram381_run0 :=
  box27034_4_gram381_run0_eq

private def box27034_4_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram381_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram381_left : Option (Grid 12) := box27034_4_gram381_leftRows.map Grid.ofRows
private theorem box27034_4_gram381_left_eq : splitChild? row27034Orientation.signs box27034_4_gram381_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram381_left := by decide +kernel

private def box27034_4_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram381_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram381_right : Option (Grid 12) := box27034_4_gram381_rightRows.map Grid.ofRows
private theorem box27034_4_gram381_right_eq : splitChild? row27034Orientation.signs box27034_4_gram381_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram381_right := by decide +kernel

private def box27034_4_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram381_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064))).map Grid.toRows)
private def box27034_4_gram382_run0 : Option (Grid 12) := box27034_4_gram382_run0Rows.map Grid.ofRows
private theorem box27034_4_gram382_run0_eq : (box27034_4_gram381_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064)) = box27034_4_gram382_run0 := by decide +kernel

private theorem box27034_4_gram382_run : box27034_4_gram381_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064) = box27034_4_gram382_run0 :=
  box27034_4_gram382_run0_eq

def box27034_4_gram382 : Tree 12 := .close 6 0x903193606340914063949064
private theorem box27034_4_gram382_checked : box27034_4_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram381_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram382_run (by decide +kernel)

private def box27034_4_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram381_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_4_gram383_run0 : Option (Grid 12) := box27034_4_gram383_run0Rows.map Grid.ofRows
private theorem box27034_4_gram383_run0_eq : (box27034_4_gram381_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_4_gram383_run0 := by decide +kernel

private theorem box27034_4_gram383_run : box27034_4_gram381_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_4_gram383_run0 :=
  box27034_4_gram383_run0_eq

def box27034_4_gram383 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_4_gram383_checked : box27034_4_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram381_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram383_run (by decide +kernel)

def box27034_4_gram381 : Tree 12 := .split 3 0x904393646340 4 6 (-182168797330019) box27034_4_gram382 box27034_4_gram383
private theorem box27034_4_gram381_checked : box27034_4_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram379_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram381_run box27034_4_gram381_left_eq box27034_4_gram381_right_eq box27034_4_gram382_checked box27034_4_gram383_checked

def box27034_4_gram379 : Tree 12 := .split 6 0x4231321042b680b321b0b430 0 6 (41371205271068) box27034_4_gram380 box27034_4_gram381
private theorem box27034_4_gram379_checked : box27034_4_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram378_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram379_run box27034_4_gram379_left_eq box27034_4_gram379_right_eq box27034_4_gram380_checked box27034_4_gram381_checked

private def box27034_4_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram378_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_4_gram384_run0 : Option (Grid 12) := box27034_4_gram384_run0Rows.map Grid.ofRows
private theorem box27034_4_gram384_run0_eq : (box27034_4_gram378_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_4_gram384_run0 := by decide +kernel

private theorem box27034_4_gram384_run : box27034_4_gram378_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_4_gram384_run0 :=
  box27034_4_gram384_run0_eq

def box27034_4_gram384 : Tree 12 := .close 1 0xb130
private theorem box27034_4_gram384_checked : box27034_4_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram378_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram384_run (by decide +kernel)

def box27034_4_gram378 : Tree 12 := .split 2 0x63946140 0 11 (181885123198785) box27034_4_gram379 box27034_4_gram384
private theorem box27034_4_gram378_checked : box27034_4_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram377_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram378_run box27034_4_gram378_left_eq box27034_4_gram378_right_eq box27034_4_gram379_checked box27034_4_gram384_checked

private def box27034_4_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram377_right.bind (run row27034Orientation.signs 6 0xb06161406143631061436340))).map Grid.toRows)
private def box27034_4_gram385_run0 : Option (Grid 12) := box27034_4_gram385_run0Rows.map Grid.ofRows
private theorem box27034_4_gram385_run0_eq : (box27034_4_gram377_right.bind (run row27034Orientation.signs 6 0xb06161406143631061436340)) = box27034_4_gram385_run0 := by decide +kernel

private theorem box27034_4_gram385_run : box27034_4_gram377_right.bind (run row27034Orientation.signs 6 0xb06161406143631061436340) = box27034_4_gram385_run0 :=
  box27034_4_gram385_run0_eq

def box27034_4_gram385 : Tree 12 := .close 6 0xb06161406143631061436340
private theorem box27034_4_gram385_checked : box27034_4_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram377_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram385_run (by decide +kernel)

def box27034_4_gram377 : Tree 12 := .split 5 0x906292b663b0b2606140 4 6 (-158702531986861) box27034_4_gram378 box27034_4_gram385
private theorem box27034_4_gram377_checked : box27034_4_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram376_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram377_run box27034_4_gram377_left_eq box27034_4_gram377_right_eq box27034_4_gram378_checked box27034_4_gram385_checked

private theorem box27034_4_gram386_run : box27034_4_gram376_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram376_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram376_right

private def box27034_4_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram376_right 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram386_left : Option (Grid 12) := box27034_4_gram386_leftRows.map Grid.ofRows
private theorem box27034_4_gram386_left_eq : splitChild? row27034Orientation.signs box27034_4_gram376_right 0 0 4 6 (-158702531986861) false = box27034_4_gram386_left := by decide +kernel

private def box27034_4_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram376_right 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram386_right : Option (Grid 12) := box27034_4_gram386_rightRows.map Grid.ofRows
private theorem box27034_4_gram386_right_eq : splitChild? row27034Orientation.signs box27034_4_gram376_right 0 0 4 6 (-158702531986861) true = box27034_4_gram386_right := by decide +kernel

private def box27034_4_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram386_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_4_gram387_run0 : Option (Grid 12) := box27034_4_gram387_run0Rows.map Grid.ofRows
private theorem box27034_4_gram387_run0_eq : (box27034_4_gram386_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_4_gram387_run0 := by decide +kernel

private theorem box27034_4_gram387_run : box27034_4_gram386_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_4_gram387_run0 :=
  box27034_4_gram387_run0_eq

private def box27034_4_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram387_run0 0 0 0 11 (181885123198785) false).map Grid.toRows)
private def box27034_4_gram387_left : Option (Grid 12) := box27034_4_gram387_leftRows.map Grid.ofRows
private theorem box27034_4_gram387_left_eq : splitChild? row27034Orientation.signs box27034_4_gram387_run0 0 0 0 11 (181885123198785) false = box27034_4_gram387_left := by decide +kernel

private def box27034_4_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram387_run0 0 0 0 11 (181885123198785) true).map Grid.toRows)
private def box27034_4_gram387_right : Option (Grid 12) := box27034_4_gram387_rightRows.map Grid.ofRows
private theorem box27034_4_gram387_right_eq : splitChild? row27034Orientation.signs box27034_4_gram387_run0 0 0 0 11 (181885123198785) true = box27034_4_gram387_right := by decide +kernel

private def box27034_4_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram387_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_4_gram388_run0 : Option (Grid 12) := box27034_4_gram388_run0Rows.map Grid.ofRows
private theorem box27034_4_gram388_run0_eq : (box27034_4_gram387_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_4_gram388_run0 := by decide +kernel

private theorem box27034_4_gram388_run : box27034_4_gram387_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_4_gram388_run0 :=
  box27034_4_gram388_run0_eq

private def box27034_4_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram388_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram388_left : Option (Grid 12) := box27034_4_gram388_leftRows.map Grid.ofRows
private theorem box27034_4_gram388_left_eq : splitChild? row27034Orientation.signs box27034_4_gram388_run0 0 0 0 6 (88303735957384) false = box27034_4_gram388_left := by decide +kernel

private def box27034_4_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram388_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram388_right : Option (Grid 12) := box27034_4_gram388_rightRows.map Grid.ofRows
private theorem box27034_4_gram388_right_eq : splitChild? row27034Orientation.signs box27034_4_gram388_run0 0 0 0 6 (88303735957384) true = box27034_4_gram388_right := by decide +kernel

private def box27034_4_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram388_left.bind (run row27034Orientation.signs 20 0x6432426063403240642063203210324142312140321042312140423121b0b120321042b621b0b260))).map Grid.toRows)
private def box27034_4_gram389_run0 : Option (Grid 12) := box27034_4_gram389_run0Rows.map Grid.ofRows
private theorem box27034_4_gram389_run0_eq : (box27034_4_gram388_left.bind (run row27034Orientation.signs 20 0x6432426063403240642063203210324142312140321042312140423121b0b120321042b621b0b260)) = box27034_4_gram389_run0 := by decide +kernel

private theorem box27034_4_gram389_run : box27034_4_gram388_left.bind (run row27034Orientation.signs 20 0x6432426063403240642063203210324142312140321042312140423121b0b120321042b621b0b260) = box27034_4_gram389_run0 :=
  box27034_4_gram389_run0_eq

def box27034_4_gram389 : Tree 12 := .close 20 0x6432426063403240642063203210324142312140321042312140423121b0b120321042b621b0b260
private theorem box27034_4_gram389_checked : box27034_4_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram388_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram389_run (by decide +kernel)

private def box27034_4_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram388_right.bind (run row27034Orientation.signs 32 0x429692b4b96492b3b963b4624260634064204296936492b3b9634260321063949364634021406420426042312140b410b3103210423121b0b120321042b621b0b260b1606120))).map Grid.toRows)
private def box27034_4_gram390_run0 : Option (Grid 12) := box27034_4_gram390_run0Rows.map Grid.ofRows
private theorem box27034_4_gram390_run0_eq : (box27034_4_gram388_right.bind (run row27034Orientation.signs 32 0x429692b4b96492b3b963b4624260634064204296936492b3b9634260321063949364634021406420426042312140b410b3103210423121b0b120321042b621b0b260b1606120)) = box27034_4_gram390_run0 := by decide +kernel

private def box27034_4_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram390_run0.bind (run row27034Orientation.signs 3 0x429692b4b964))).map Grid.toRows)
private def box27034_4_gram390_run32 : Option (Grid 12) := box27034_4_gram390_run32Rows.map Grid.ofRows
private theorem box27034_4_gram390_run32_eq : (box27034_4_gram390_run0.bind (run row27034Orientation.signs 3 0x429692b4b964)) = box27034_4_gram390_run32 := by decide +kernel

private theorem box27034_4_gram390_run : box27034_4_gram388_right.bind (run row27034Orientation.signs 35 0x429692b4b96492b3b963b4624260634064204296936492b3b9634260321063949364634021406420426042312140b410b3103210423121b0b120321042b621b0b260b1606120) = box27034_4_gram390_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0x429692b4b96492b3b963b4624260634064204296936492b3b9634260321063949364634021406420426042312140b410b3103210423121b0b120321042b621b0b260b1606120 box27034_4_gram390_run0_eq (box27034_4_gram390_run32_eq)

def box27034_4_gram390 : Tree 12 := .close 35 0x429692b4b96492b3b963b4624260634064204296936492b3b9634260321063949364634021406420426042312140b410b3103210423121b0b120321042b621b0b260b1606120
private theorem box27034_4_gram390_checked : box27034_4_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram388_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram390_run (by decide +kernel)

def box27034_4_gram388 : Tree 12 := .split 2 0xb430b130 0 6 (88303735957384) box27034_4_gram389 box27034_4_gram390
private theorem box27034_4_gram388_checked : box27034_4_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram387_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram388_run box27034_4_gram388_left_eq box27034_4_gram388_right_eq box27034_4_gram389_checked box27034_4_gram390_checked

private def box27034_4_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram387_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_4_gram391_run0 : Option (Grid 12) := box27034_4_gram391_run0Rows.map Grid.ofRows
private theorem box27034_4_gram391_run0_eq : (box27034_4_gram387_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_4_gram391_run0 := by decide +kernel

private theorem box27034_4_gram391_run : box27034_4_gram387_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_4_gram391_run0 :=
  box27034_4_gram391_run0_eq

def box27034_4_gram391 : Tree 12 := .close 1 0xb130
private theorem box27034_4_gram391_checked : box27034_4_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram387_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram391_run (by decide +kernel)

def box27034_4_gram387 : Tree 12 := .split 1 0x6394 0 11 (181885123198785) box27034_4_gram388 box27034_4_gram391
private theorem box27034_4_gram387_checked : box27034_4_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram386_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram387_run box27034_4_gram387_left_eq box27034_4_gram387_right_eq box27034_4_gram388_checked box27034_4_gram391_checked

private theorem box27034_4_gram392_run : box27034_4_gram386_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram386_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram386_right

private def box27034_4_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram386_right 0 0 0 11 (181885123198785) false).map Grid.toRows)
private def box27034_4_gram392_left : Option (Grid 12) := box27034_4_gram392_leftRows.map Grid.ofRows
private theorem box27034_4_gram392_left_eq : splitChild? row27034Orientation.signs box27034_4_gram386_right 0 0 0 11 (181885123198785) false = box27034_4_gram392_left := by decide +kernel

private def box27034_4_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram386_right 0 0 0 11 (181885123198785) true).map Grid.toRows)
private def box27034_4_gram392_right : Option (Grid 12) := box27034_4_gram392_rightRows.map Grid.ofRows
private theorem box27034_4_gram392_right_eq : splitChild? row27034Orientation.signs box27034_4_gram386_right 0 0 0 11 (181885123198785) true = box27034_4_gram392_right := by decide +kernel

private def box27034_4_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram392_left.bind (run row27034Orientation.signs 28 0x5064605465b3604253415041423121b0546065405410b2104210321042b650b665b321b06540b1405410b21063b454b3b14365b0b460b310))).map Grid.toRows)
private def box27034_4_gram393_run0 : Option (Grid 12) := box27034_4_gram393_run0Rows.map Grid.ofRows
private theorem box27034_4_gram393_run0_eq : (box27034_4_gram392_left.bind (run row27034Orientation.signs 28 0x5064605465b3604253415041423121b0546065405410b2104210321042b650b665b321b06540b1405410b21063b454b3b14365b0b460b310)) = box27034_4_gram393_run0 := by decide +kernel

private theorem box27034_4_gram393_run : box27034_4_gram392_left.bind (run row27034Orientation.signs 28 0x5064605465b3604253415041423121b0546065405410b2104210321042b650b665b321b06540b1405410b21063b454b3b14365b0b460b310) = box27034_4_gram393_run0 :=
  box27034_4_gram393_run0_eq

def box27034_4_gram393 : Tree 12 := .close 28 0x5064605465b3604253415041423121b0546065405410b2104210321042b650b665b321b06540b1405410b21063b454b3b14365b0b460b310
private theorem box27034_4_gram393_checked : box27034_4_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram392_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram393_run (by decide +kernel)

private def box27034_4_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram392_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_4_gram394_run0 : Option (Grid 12) := box27034_4_gram394_run0Rows.map Grid.ofRows
private theorem box27034_4_gram394_run0_eq : (box27034_4_gram392_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_4_gram394_run0 := by decide +kernel

private theorem box27034_4_gram394_run : box27034_4_gram392_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_4_gram394_run0 :=
  box27034_4_gram394_run0_eq

def box27034_4_gram394 : Tree 12 := .close 1 0xb130
private theorem box27034_4_gram394_checked : box27034_4_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram392_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram394_run (by decide +kernel)

def box27034_4_gram392 : Tree 12 := .split 0 0x0 0 11 (181885123198785) box27034_4_gram393 box27034_4_gram394
private theorem box27034_4_gram392_checked : box27034_4_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram392_run box27034_4_gram392_left_eq box27034_4_gram392_right_eq box27034_4_gram393_checked box27034_4_gram394_checked

def box27034_4_gram386 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box27034_4_gram387 box27034_4_gram392
private theorem box27034_4_gram386_checked : box27034_4_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram376_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram386_run box27034_4_gram386_left_eq box27034_4_gram386_right_eq box27034_4_gram387_checked box27034_4_gram392_checked

def box27034_4_gram376 : Tree 12 := .split 5 0x50b3b143b430b120b310 0 6 (64837470614226) box27034_4_gram377 box27034_4_gram386
private theorem box27034_4_gram376_checked : box27034_4_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram328_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram376_run box27034_4_gram376_left_eq box27034_4_gram376_right_eq box27034_4_gram377_checked box27034_4_gram386_checked

def box27034_4_gram328 : Tree 12 := .split 1 0x6394 0 11 (158135183724393) box27034_4_gram329 box27034_4_gram376
private theorem box27034_4_gram328_checked : box27034_4_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram327_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram328_run box27034_4_gram328_left_eq box27034_4_gram328_right_eq box27034_4_gram329_checked box27034_4_gram376_checked

private theorem box27034_4_gram395_run : box27034_4_gram327_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram327_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram327_right

private def box27034_4_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram327_right 0 0 0 11 (158135183724393) false).map Grid.toRows)
private def box27034_4_gram395_left : Option (Grid 12) := box27034_4_gram395_leftRows.map Grid.ofRows
private theorem box27034_4_gram395_left_eq : splitChild? row27034Orientation.signs box27034_4_gram327_right 0 0 0 11 (158135183724393) false = box27034_4_gram395_left := by decide +kernel

private def box27034_4_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram327_right 0 0 0 11 (158135183724393) true).map Grid.toRows)
private def box27034_4_gram395_right : Option (Grid 12) := box27034_4_gram395_rightRows.map Grid.ofRows
private theorem box27034_4_gram395_right_eq : splitChild? row27034Orientation.signs box27034_4_gram327_right 0 0 0 11 (158135183724393) true = box27034_4_gram395_right := by decide +kernel

private def box27034_4_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram395_left.bind (run row27034Orientation.signs 3 0x61b0b430b310))).map Grid.toRows)
private def box27034_4_gram396_run0 : Option (Grid 12) := box27034_4_gram396_run0Rows.map Grid.ofRows
private theorem box27034_4_gram396_run0_eq : (box27034_4_gram395_left.bind (run row27034Orientation.signs 3 0x61b0b430b310)) = box27034_4_gram396_run0 := by decide +kernel

private theorem box27034_4_gram396_run : box27034_4_gram395_left.bind (run row27034Orientation.signs 3 0x61b0b430b310) = box27034_4_gram396_run0 :=
  box27034_4_gram396_run0_eq

private def box27034_4_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram396_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram396_left : Option (Grid 12) := box27034_4_gram396_leftRows.map Grid.ofRows
private theorem box27034_4_gram396_left_eq : splitChild? row27034Orientation.signs box27034_4_gram396_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram396_left := by decide +kernel

private def box27034_4_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram396_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram396_right : Option (Grid 12) := box27034_4_gram396_rightRows.map Grid.ofRows
private theorem box27034_4_gram396_right_eq : splitChild? row27034Orientation.signs box27034_4_gram396_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram396_right := by decide +kernel

private theorem box27034_4_gram397_run : box27034_4_gram396_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram396_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram396_left

private def box27034_4_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram396_left 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram397_left : Option (Grid 12) := box27034_4_gram397_leftRows.map Grid.ofRows
private theorem box27034_4_gram397_left_eq : splitChild? row27034Orientation.signs box27034_4_gram396_left 0 0 0 6 (64837470614226) false = box27034_4_gram397_left := by decide +kernel

private def box27034_4_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram396_left 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram397_right : Option (Grid 12) := box27034_4_gram397_rightRows.map Grid.ofRows
private theorem box27034_4_gram397_right_eq : splitChild? row27034Orientation.signs box27034_4_gram396_left 0 0 0 6 (64837470614226) true = box27034_4_gram397_right := by decide +kernel

private def box27034_4_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram397_left.bind (run row27034Orientation.signs 7 0xb160b14061406143b46063406320))).map Grid.toRows)
private def box27034_4_gram398_run0 : Option (Grid 12) := box27034_4_gram398_run0Rows.map Grid.ofRows
private theorem box27034_4_gram398_run0_eq : (box27034_4_gram397_left.bind (run row27034Orientation.signs 7 0xb160b14061406143b46063406320)) = box27034_4_gram398_run0 := by decide +kernel

private theorem box27034_4_gram398_run : box27034_4_gram397_left.bind (run row27034Orientation.signs 7 0xb160b14061406143b46063406320) = box27034_4_gram398_run0 :=
  box27034_4_gram398_run0_eq

def box27034_4_gram398 : Tree 12 := .close 7 0xb160b14061406143b46063406320
private theorem box27034_4_gram398_checked : box27034_4_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram397_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram398_run (by decide +kernel)

private def box27034_4_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram397_right.bind (run row27034Orientation.signs 12 0x40624231216061404210321061b021b0b14042b6b460b260))).map Grid.toRows)
private def box27034_4_gram399_run0 : Option (Grid 12) := box27034_4_gram399_run0Rows.map Grid.ofRows
private theorem box27034_4_gram399_run0_eq : (box27034_4_gram397_right.bind (run row27034Orientation.signs 12 0x40624231216061404210321061b021b0b14042b6b460b260)) = box27034_4_gram399_run0 := by decide +kernel

private theorem box27034_4_gram399_run : box27034_4_gram397_right.bind (run row27034Orientation.signs 12 0x40624231216061404210321061b021b0b14042b6b460b260) = box27034_4_gram399_run0 :=
  box27034_4_gram399_run0_eq

def box27034_4_gram399 : Tree 12 := .close 12 0x40624231216061404210321061b021b0b14042b6b460b260
private theorem box27034_4_gram399_checked : box27034_4_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram397_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram399_run (by decide +kernel)

def box27034_4_gram397 : Tree 12 := .split 0 0x0 0 6 (64837470614226) box27034_4_gram398 box27034_4_gram399
private theorem box27034_4_gram397_checked : box27034_4_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram396_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram397_run box27034_4_gram397_left_eq box27034_4_gram397_right_eq box27034_4_gram398_checked box27034_4_gram399_checked

private def box27034_4_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram396_right.bind (run row27034Orientation.signs 8 0xb463634161b0b14063106143b4606340))).map Grid.toRows)
private def box27034_4_gram400_run0 : Option (Grid 12) := box27034_4_gram400_run0Rows.map Grid.ofRows
private theorem box27034_4_gram400_run0_eq : (box27034_4_gram396_right.bind (run row27034Orientation.signs 8 0xb463634161b0b14063106143b4606340)) = box27034_4_gram400_run0 := by decide +kernel

private theorem box27034_4_gram400_run : box27034_4_gram396_right.bind (run row27034Orientation.signs 8 0xb463634161b0b14063106143b4606340) = box27034_4_gram400_run0 :=
  box27034_4_gram400_run0_eq

def box27034_4_gram400 : Tree 12 := .close 8 0xb463634161b0b14063106143b4606340
private theorem box27034_4_gram400_checked : box27034_4_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram396_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram400_run (by decide +kernel)

def box27034_4_gram396 : Tree 12 := .split 3 0x61b0b430b310 4 6 (-64837470614227) box27034_4_gram397 box27034_4_gram400
private theorem box27034_4_gram396_checked : box27034_4_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram395_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram396_run box27034_4_gram396_left_eq box27034_4_gram396_right_eq box27034_4_gram397_checked box27034_4_gram400_checked

private def box27034_4_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram395_right.bind (run row27034Orientation.signs 7 0x80b3b143b31063b0b260b430b120))).map Grid.toRows)
private def box27034_4_gram401_run0 : Option (Grid 12) := box27034_4_gram401_run0Rows.map Grid.ofRows
private theorem box27034_4_gram401_run0_eq : (box27034_4_gram395_right.bind (run row27034Orientation.signs 7 0x80b3b143b31063b0b260b430b120)) = box27034_4_gram401_run0 := by decide +kernel

private theorem box27034_4_gram401_run : box27034_4_gram395_right.bind (run row27034Orientation.signs 7 0x80b3b143b31063b0b260b430b120) = box27034_4_gram401_run0 :=
  box27034_4_gram401_run0_eq

private def box27034_4_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram401_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram401_left : Option (Grid 12) := box27034_4_gram401_leftRows.map Grid.ofRows
private theorem box27034_4_gram401_left_eq : splitChild? row27034Orientation.signs box27034_4_gram401_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram401_left := by decide +kernel

private def box27034_4_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram401_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram401_right : Option (Grid 12) := box27034_4_gram401_rightRows.map Grid.ofRows
private theorem box27034_4_gram401_right_eq : splitChild? row27034Orientation.signs box27034_4_gram401_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram401_right := by decide +kernel

private def box27034_4_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram401_left.bind (run row27034Orientation.signs 10 0x614363b8864084b6864084b6864084b663b48640))).map Grid.toRows)
private def box27034_4_gram402_run0 : Option (Grid 12) := box27034_4_gram402_run0Rows.map Grid.ofRows
private theorem box27034_4_gram402_run0_eq : (box27034_4_gram401_left.bind (run row27034Orientation.signs 10 0x614363b8864084b6864084b6864084b663b48640)) = box27034_4_gram402_run0 := by decide +kernel

private theorem box27034_4_gram402_run : box27034_4_gram401_left.bind (run row27034Orientation.signs 10 0x614363b8864084b6864084b6864084b663b48640) = box27034_4_gram402_run0 :=
  box27034_4_gram402_run0_eq

private def box27034_4_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram402_run0 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram402_left : Option (Grid 12) := box27034_4_gram402_leftRows.map Grid.ofRows
private theorem box27034_4_gram402_left_eq : splitChild? row27034Orientation.signs box27034_4_gram402_run0 0 0 0 6 (64837470614226) false = box27034_4_gram402_left := by decide +kernel

private def box27034_4_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram402_run0 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram402_right : Option (Grid 12) := box27034_4_gram402_rightRows.map Grid.ofRows
private theorem box27034_4_gram402_right_eq : splitChild? row27034Orientation.signs box27034_4_gram402_run0 0 0 0 6 (64837470614226) true = box27034_4_gram402_right := by decide +kernel

private def box27034_4_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram402_left.bind (run row27034Orientation.signs 2 0xb0616140))).map Grid.toRows)
private def box27034_4_gram403_run0 : Option (Grid 12) := box27034_4_gram403_run0Rows.map Grid.ofRows
private theorem box27034_4_gram403_run0_eq : (box27034_4_gram402_left.bind (run row27034Orientation.signs 2 0xb0616140)) = box27034_4_gram403_run0 := by decide +kernel

private theorem box27034_4_gram403_run : box27034_4_gram402_left.bind (run row27034Orientation.signs 2 0xb0616140) = box27034_4_gram403_run0 :=
  box27034_4_gram403_run0_eq

def box27034_4_gram403 : Tree 12 := .close 2 0xb0616140
private theorem box27034_4_gram403_checked : box27034_4_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram402_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram403_run (by decide +kernel)

private def box27034_4_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram402_right.bind (run row27034Orientation.signs 11 0x1063614361b0b1606340631063b4b463614361b06340))).map Grid.toRows)
private def box27034_4_gram404_run0 : Option (Grid 12) := box27034_4_gram404_run0Rows.map Grid.ofRows
private theorem box27034_4_gram404_run0_eq : (box27034_4_gram402_right.bind (run row27034Orientation.signs 11 0x1063614361b0b1606340631063b4b463614361b06340)) = box27034_4_gram404_run0 := by decide +kernel

private theorem box27034_4_gram404_run : box27034_4_gram402_right.bind (run row27034Orientation.signs 11 0x1063614361b0b1606340631063b4b463614361b06340) = box27034_4_gram404_run0 :=
  box27034_4_gram404_run0_eq

def box27034_4_gram404 : Tree 12 := .close 11 0x1063614361b0b1606340631063b4b463614361b06340
private theorem box27034_4_gram404_checked : box27034_4_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram402_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram404_run (by decide +kernel)

def box27034_4_gram402 : Tree 12 := .split 10 0x614363b8864084b6864084b6864084b663b48640 0 6 (64837470614226) box27034_4_gram403 box27034_4_gram404
private theorem box27034_4_gram402_checked : box27034_4_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram401_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram402_run box27034_4_gram402_left_eq box27034_4_gram402_right_eq box27034_4_gram403_checked box27034_4_gram404_checked

private def box27034_4_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram401_right.bind (run row27034Orientation.signs 8 0x43212140213042b632b663b4b4636340))).map Grid.toRows)
private def box27034_4_gram405_run0 : Option (Grid 12) := box27034_4_gram405_run0Rows.map Grid.ofRows
private theorem box27034_4_gram405_run0_eq : (box27034_4_gram401_right.bind (run row27034Orientation.signs 8 0x43212140213042b632b663b4b4636340)) = box27034_4_gram405_run0 := by decide +kernel

private theorem box27034_4_gram405_run : box27034_4_gram401_right.bind (run row27034Orientation.signs 8 0x43212140213042b632b663b4b4636340) = box27034_4_gram405_run0 :=
  box27034_4_gram405_run0_eq

def box27034_4_gram405 : Tree 12 := .close 8 0x43212140213042b632b663b4b4636340
private theorem box27034_4_gram405_checked : box27034_4_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram401_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram405_run (by decide +kernel)

def box27034_4_gram401 : Tree 12 := .split 7 0x80b3b143b31063b0b260b430b120 4 6 (-64837470614227) box27034_4_gram402 box27034_4_gram405
private theorem box27034_4_gram401_checked : box27034_4_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram395_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram401_run box27034_4_gram401_left_eq box27034_4_gram401_right_eq box27034_4_gram402_checked box27034_4_gram405_checked

def box27034_4_gram395 : Tree 12 := .split 0 0x0 0 11 (158135183724393) box27034_4_gram396 box27034_4_gram401
private theorem box27034_4_gram395_checked : box27034_4_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram327_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram395_run box27034_4_gram395_left_eq box27034_4_gram395_right_eq box27034_4_gram396_checked box27034_4_gram401_checked

def box27034_4_gram327 : Tree 12 := .split 1 0x6320 4 6 (-111770001300544) box27034_4_gram328 box27034_4_gram395
theorem box27034_4_gram327_checked : box27034_4_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram326_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram327_run box27034_4_gram327_left_eq box27034_4_gram327_right_eq box27034_4_gram328_checked box27034_4_gram395_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
