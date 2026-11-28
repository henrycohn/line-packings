module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram585_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_27_gram601_run0 : Option (Grid 12) := box30328_27_gram601_run0Rows.map Grid.ofRows
private theorem box30328_27_gram601_run0_eq : (box30328_27_gram585_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_27_gram601_run0 := by decide +kernel

private theorem box30328_27_gram601_run : box30328_27_gram585_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_27_gram601_run0 :=
  box30328_27_gram601_run0_eq

private def box30328_27_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram601_run0 0 0 5 7 (-90521301504966) false).map Grid.toRows)
private def box30328_27_gram601_left : Option (Grid 12) := box30328_27_gram601_leftRows.map Grid.ofRows
private theorem box30328_27_gram601_left_eq : splitChild? row30328Orientation.signs box30328_27_gram601_run0 0 0 5 7 (-90521301504966) false = box30328_27_gram601_left := by decide +kernel

private def box30328_27_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram601_run0 0 0 5 7 (-90521301504966) true).map Grid.toRows)
private def box30328_27_gram601_right : Option (Grid 12) := box30328_27_gram601_rightRows.map Grid.ofRows
private theorem box30328_27_gram601_right_eq : splitChild? row30328Orientation.signs box30328_27_gram601_run0 0 0 5 7 (-90521301504966) true = box30328_27_gram601_right := by decide +kernel

private def box30328_27_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram601_left.bind (run row30328Orientation.signs 5 0xb2a672a6a6b765b7ba75))).map Grid.toRows)
private def box30328_27_gram602_run0 : Option (Grid 12) := box30328_27_gram602_run0Rows.map Grid.ofRows
private theorem box30328_27_gram602_run0_eq : (box30328_27_gram601_left.bind (run row30328Orientation.signs 5 0xb2a672a6a6b765b7ba75)) = box30328_27_gram602_run0 := by decide +kernel

private theorem box30328_27_gram602_run : box30328_27_gram601_left.bind (run row30328Orientation.signs 5 0xb2a672a6a6b765b7ba75) = box30328_27_gram602_run0 :=
  box30328_27_gram602_run0_eq

private def box30328_27_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram602_run0 0 0 0 5 (186368748198401) false).map Grid.toRows)
private def box30328_27_gram602_left : Option (Grid 12) := box30328_27_gram602_leftRows.map Grid.ofRows
private theorem box30328_27_gram602_left_eq : splitChild? row30328Orientation.signs box30328_27_gram602_run0 0 0 0 5 (186368748198401) false = box30328_27_gram602_left := by decide +kernel

private def box30328_27_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram602_run0 0 0 0 5 (186368748198401) true).map Grid.toRows)
private def box30328_27_gram602_right : Option (Grid 12) := box30328_27_gram602_rightRows.map Grid.ofRows
private theorem box30328_27_gram602_right_eq : splitChild? row30328Orientation.signs box30328_27_gram602_run0 0 0 0 5 (186368748198401) true = box30328_27_gram602_right := by decide +kernel

private def box30328_27_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram602_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_27_gram603_run0 : Option (Grid 12) := box30328_27_gram603_run0Rows.map Grid.ofRows
private theorem box30328_27_gram603_run0_eq : (box30328_27_gram602_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_27_gram603_run0 := by decide +kernel

private theorem box30328_27_gram603_run : box30328_27_gram602_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_27_gram603_run0 :=
  box30328_27_gram603_run0_eq

private def box30328_27_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram603_run0 0 0 0 7 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram603_left : Option (Grid 12) := box30328_27_gram603_leftRows.map Grid.ofRows
private theorem box30328_27_gram603_left_eq : splitChild? row30328Orientation.signs box30328_27_gram603_run0 0 0 0 7 (96003797649717) false = box30328_27_gram603_left := by decide +kernel

private def box30328_27_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram603_run0 0 0 0 7 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram603_right : Option (Grid 12) := box30328_27_gram603_rightRows.map Grid.ofRows
private theorem box30328_27_gram603_right_eq : splitChild? row30328Orientation.signs box30328_27_gram603_run0 0 0 0 7 (96003797649717) true = box30328_27_gram603_right := by decide +kernel

private theorem box30328_27_gram604_run : box30328_27_gram603_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram603_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram603_left

private def box30328_27_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram603_left 0 0 5 7 (-109254211752407) false).map Grid.toRows)
private def box30328_27_gram604_left : Option (Grid 12) := box30328_27_gram604_leftRows.map Grid.ofRows
private theorem box30328_27_gram604_left_eq : splitChild? row30328Orientation.signs box30328_27_gram603_left 0 0 5 7 (-109254211752407) false = box30328_27_gram604_left := by decide +kernel

private def box30328_27_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram603_left 0 0 5 7 (-109254211752407) true).map Grid.toRows)
private def box30328_27_gram604_right : Option (Grid 12) := box30328_27_gram604_rightRows.map Grid.ofRows
private theorem box30328_27_gram604_right_eq : splitChild? row30328Orientation.signs box30328_27_gram603_left 0 0 5 7 (-109254211752407) true = box30328_27_gram604_right := by decide +kernel

private def box30328_27_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram604_left.bind (run row30328Orientation.signs 32 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376b275a17587658673807365726072b052805271b082a072a0637063b8a8b7a0b7b0a782b6b3768675b275876565726072b052a05172a06370b1a5b275a17563726072a05171b072a032707210a1b7a0b7b0a7b1a571a5807363a2b052a0517120a1b7b2a6a2b572b5b1a58765a1527120a6b765b7b3a7b2a6a2b572b571a5ba75))).map Grid.toRows)
private def box30328_27_gram605_run0 : Option (Grid 12) := box30328_27_gram605_run0Rows.map Grid.ofRows
private theorem box30328_27_gram605_run0_eq : (box30328_27_gram604_left.bind (run row30328Orientation.signs 32 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376b275a17587658673807365726072b052805271b082a072a0637063b8a8b7a0b7b0a782b6b3768675b275876565726072b052a05172a06370b1a5b275a17563726072a05171b072a032707210a1b7a0b7b0a7b1a571a5807363a2b052a0517120a1b7b2a6a2b572b5b1a58765a1527120a6b765b7b3a7b2a6a2b572b571a5ba75)) = box30328_27_gram605_run0 := by decide +kernel

private def box30328_27_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram605_run0.bind (run row30328Orientation.signs 32 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376b275a17587658673807365726072b052805271b082a072a0637063b8a8b7a0b7b0a782b6b3768675b275876565726072b052a05172a06370b1a5b275a1756372))).map Grid.toRows)
private def box30328_27_gram605_run32 : Option (Grid 12) := box30328_27_gram605_run32Rows.map Grid.ofRows
private theorem box30328_27_gram605_run32_eq : (box30328_27_gram605_run0.bind (run row30328Orientation.signs 32 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376b275a17587658673807365726072b052805271b082a072a0637063b8a8b7a0b7b0a782b6b3768675b275876565726072b052a05172a06370b1a5b275a1756372)) = box30328_27_gram605_run32 := by decide +kernel

private def box30328_27_gram605_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram605_run32.bind (run row30328Orientation.signs 30 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376))).map Grid.toRows)
private def box30328_27_gram605_run64 : Option (Grid 12) := box30328_27_gram605_run64Rows.map Grid.ofRows
private theorem box30328_27_gram605_run64_eq : (box30328_27_gram605_run32.bind (run row30328Orientation.signs 30 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376)) = box30328_27_gram605_run64 := by decide +kernel

private theorem box30328_27_gram605_run : box30328_27_gram604_left.bind (run row30328Orientation.signs 94 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376b275a17587658673807365726072b052805271b082a072a0637063b8a8b7a0b7b0a782b6b3768675b275876565726072b052a05172a06370b1a5b275a17563726072a05171b072a032707210a1b7a0b7b0a7b1a571a5807363a2b052a0517120a1b7b2a6a2b572b5b1a58765a1527120a6b765b7b3a7b2a6a2b572b571a5ba75) = box30328_27_gram605_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376b275a17587658673807365726072b052805271b082a072a0637063b8a8b7a0b7b0a782b6b3768675b275876565726072b052a05172a06370b1a5b275a17563726072a05171b072a032707210a1b7a0b7b0a7b1a571a5807363a2b052a0517120a1b7b2a6a2b572b5b1a58765a1527120a6b765b7b3a7b2a6a2b572b571a5ba75 box30328_27_gram605_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376b275a17587658673807365726072b052805271b082a072a0637063b8a8b7a0b7b0a782b6b3768675b275876565726072b052a05172a06370b1a5b275a1756372 box30328_27_gram605_run32_eq (box30328_27_gram605_run64_eq))

def box30328_27_gram605 : Tree 12 := .close 94 0x762060b8b0a772857083807387528052a05182a072a0a8708730a0b782b6a17586738073b0528052a05171b082a06370873063b8a8b7a0b782b6b376b275a17587658673807365726072b052805271b082a072a0637063b8a8b7a0b7b0a782b6b3768675b275876565726072b052a05172a06370b1a5b275a17563726072a05171b072a032707210a1b7a0b7b0a7b1a571a5807363a2b052a0517120a1b7b2a6a2b572b5b1a58765a1527120a6b765b7b3a7b2a6a2b572b571a5ba75
private theorem box30328_27_gram605_checked : box30328_27_gram605.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram604_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram605_run (by decide +kernel)

private def box30328_27_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram604_right.bind (run row30328Orientation.signs 13 0x51707150712072a6a6b5a2b576a571a5ba75b265a16561526570))).map Grid.toRows)
private def box30328_27_gram606_run0 : Option (Grid 12) := box30328_27_gram606_run0Rows.map Grid.ofRows
private theorem box30328_27_gram606_run0_eq : (box30328_27_gram604_right.bind (run row30328Orientation.signs 13 0x51707150712072a6a6b5a2b576a571a5ba75b265a16561526570)) = box30328_27_gram606_run0 := by decide +kernel

private theorem box30328_27_gram606_run : box30328_27_gram604_right.bind (run row30328Orientation.signs 13 0x51707150712072a6a6b5a2b576a571a5ba75b265a16561526570) = box30328_27_gram606_run0 :=
  box30328_27_gram606_run0_eq

def box30328_27_gram606 : Tree 12 := .close 13 0x51707150712072a6a6b5a2b576a571a5ba75b265a16561526570
private theorem box30328_27_gram606_checked : box30328_27_gram606.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram604_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram606_run (by decide +kernel)

def box30328_27_gram604 : Tree 12 := .split 0 0x0 5 7 (-109254211752407) box30328_27_gram605 box30328_27_gram606
private theorem box30328_27_gram604_checked : box30328_27_gram604.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram603_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram604_run box30328_27_gram604_left_eq box30328_27_gram604_right_eq box30328_27_gram605_checked box30328_27_gram606_checked

private theorem box30328_27_gram607_run : box30328_27_gram603_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram603_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram603_right

private def box30328_27_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram603_right 0 0 5 7 (-109254211752407) false).map Grid.toRows)
private def box30328_27_gram607_left : Option (Grid 12) := box30328_27_gram607_leftRows.map Grid.ofRows
private theorem box30328_27_gram607_left_eq : splitChild? row30328Orientation.signs box30328_27_gram603_right 0 0 5 7 (-109254211752407) false = box30328_27_gram607_left := by decide +kernel

private def box30328_27_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram603_right 0 0 5 7 (-109254211752407) true).map Grid.toRows)
private def box30328_27_gram607_right : Option (Grid 12) := box30328_27_gram607_rightRows.map Grid.ofRows
private theorem box30328_27_gram607_right_eq : splitChild? row30328Orientation.signs box30328_27_gram603_right 0 0 5 7 (-109254211752407) true = box30328_27_gram607_right := by decide +kernel

private def box30328_27_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram607_left.bind (run row30328Orientation.signs 32 0x8073805282a08730a8b7a0b782b680b686758765b265b065b06260526520607363b8b376867363b8b376807363a26370a2b58675876563726052327065b7b3a772b5a0b5ba75))).map Grid.toRows)
private def box30328_27_gram608_run0 : Option (Grid 12) := box30328_27_gram608_run0Rows.map Grid.ofRows
private theorem box30328_27_gram608_run0_eq : (box30328_27_gram607_left.bind (run row30328Orientation.signs 32 0x8073805282a08730a8b7a0b782b680b686758765b265b065b06260526520607363b8b376867363b8b376807363a26370a2b58675876563726052327065b7b3a772b5a0b5ba75)) = box30328_27_gram608_run0 := by decide +kernel

private def box30328_27_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram608_run0.bind (run row30328Orientation.signs 3 0x8073805282a0))).map Grid.toRows)
private def box30328_27_gram608_run32 : Option (Grid 12) := box30328_27_gram608_run32Rows.map Grid.ofRows
private theorem box30328_27_gram608_run32_eq : (box30328_27_gram608_run0.bind (run row30328Orientation.signs 3 0x8073805282a0)) = box30328_27_gram608_run32 := by decide +kernel

private theorem box30328_27_gram608_run : box30328_27_gram607_left.bind (run row30328Orientation.signs 35 0x8073805282a08730a8b7a0b782b680b686758765b265b065b06260526520607363b8b376867363b8b376807363a26370a2b58675876563726052327065b7b3a772b5a0b5ba75) = box30328_27_gram608_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x8073805282a08730a8b7a0b782b680b686758765b265b065b06260526520607363b8b376867363b8b376807363a26370a2b58675876563726052327065b7b3a772b5a0b5ba75 box30328_27_gram608_run0_eq (box30328_27_gram608_run32_eq)

def box30328_27_gram608 : Tree 12 := .close 35 0x8073805282a08730a8b7a0b782b680b686758765b265b065b06260526520607363b8b376867363b8b376807363a26370a2b58675876563726052327065b7b3a772b5a0b5ba75
private theorem box30328_27_gram608_checked : box30328_27_gram608.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram607_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram608_run (by decide +kernel)

private def box30328_27_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram607_right.bind (run row30328Orientation.signs 13 0x76808760873080b686758073b052605265b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_27_gram609_run0 : Option (Grid 12) := box30328_27_gram609_run0Rows.map Grid.ofRows
private theorem box30328_27_gram609_run0_eq : (box30328_27_gram607_right.bind (run row30328Orientation.signs 13 0x76808760873080b686758073b052605265b765a7b2a687b5ba75)) = box30328_27_gram609_run0 := by decide +kernel

private theorem box30328_27_gram609_run : box30328_27_gram607_right.bind (run row30328Orientation.signs 13 0x76808760873080b686758073b052605265b765a7b2a687b5ba75) = box30328_27_gram609_run0 :=
  box30328_27_gram609_run0_eq

def box30328_27_gram609 : Tree 12 := .close 13 0x76808760873080b686758073b052605265b765a7b2a687b5ba75
private theorem box30328_27_gram609_checked : box30328_27_gram609.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram607_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram609_run (by decide +kernel)

def box30328_27_gram607 : Tree 12 := .split 0 0x0 5 7 (-109254211752407) box30328_27_gram608 box30328_27_gram609
private theorem box30328_27_gram607_checked : box30328_27_gram607.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram603_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram607_run box30328_27_gram607_left_eq box30328_27_gram607_right_eq box30328_27_gram608_checked box30328_27_gram609_checked

def box30328_27_gram603 : Tree 12 := .split 2 0x60522150 0 7 (96003797649717) box30328_27_gram604 box30328_27_gram607
private theorem box30328_27_gram603_checked : box30328_27_gram603.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram602_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram603_run box30328_27_gram603_left_eq box30328_27_gram603_right_eq box30328_27_gram604_checked box30328_27_gram607_checked

private theorem box30328_27_gram610_run : box30328_27_gram602_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram602_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram602_right

private def box30328_27_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram602_right 0 0 0 7 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram610_left : Option (Grid 12) := box30328_27_gram610_leftRows.map Grid.ofRows
private theorem box30328_27_gram610_left_eq : splitChild? row30328Orientation.signs box30328_27_gram602_right 0 0 0 7 (96003797649717) false = box30328_27_gram610_left := by decide +kernel

private def box30328_27_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram602_right 0 0 0 7 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram610_right : Option (Grid 12) := box30328_27_gram610_rightRows.map Grid.ofRows
private theorem box30328_27_gram610_right_eq : splitChild? row30328Orientation.signs box30328_27_gram602_right 0 0 0 7 (96003797649717) true = box30328_27_gram610_right := by decide +kernel

private theorem box30328_27_gram611_run : box30328_27_gram610_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram610_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram610_left

private def box30328_27_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram610_left 0 0 5 7 (-109254211752407) false).map Grid.toRows)
private def box30328_27_gram611_left : Option (Grid 12) := box30328_27_gram611_leftRows.map Grid.ofRows
private theorem box30328_27_gram611_left_eq : splitChild? row30328Orientation.signs box30328_27_gram610_left 0 0 5 7 (-109254211752407) false = box30328_27_gram611_left := by decide +kernel

private def box30328_27_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram610_left 0 0 5 7 (-109254211752407) true).map Grid.toRows)
private def box30328_27_gram611_right : Option (Grid 12) := box30328_27_gram611_rightRows.map Grid.ofRows
private theorem box30328_27_gram611_right_eq : splitChild? row30328Orientation.signs box30328_27_gram610_left 0 0 5 7 (-109254211752407) true = box30328_27_gram611_right := by decide +kernel

private def box30328_27_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram611_left.bind (run row30328Orientation.signs 13 0x63a26372327072a6a2b572b5a8b7a6b765b7b3a7b2a6ba758765))).map Grid.toRows)
private def box30328_27_gram612_run0 : Option (Grid 12) := box30328_27_gram612_run0Rows.map Grid.ofRows
private theorem box30328_27_gram612_run0_eq : (box30328_27_gram611_left.bind (run row30328Orientation.signs 13 0x63a26372327072a6a2b572b5a8b7a6b765b7b3a7b2a6ba758765)) = box30328_27_gram612_run0 := by decide +kernel

private theorem box30328_27_gram612_run : box30328_27_gram611_left.bind (run row30328Orientation.signs 13 0x63a26372327072a6a2b572b5a8b7a6b765b7b3a7b2a6ba758765) = box30328_27_gram612_run0 :=
  box30328_27_gram612_run0_eq

private def box30328_27_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram612_run0 0 0 0 5 (197664367016987) false).map Grid.toRows)
private def box30328_27_gram612_left : Option (Grid 12) := box30328_27_gram612_leftRows.map Grid.ofRows
private theorem box30328_27_gram612_left_eq : splitChild? row30328Orientation.signs box30328_27_gram612_run0 0 0 0 5 (197664367016987) false = box30328_27_gram612_left := by decide +kernel

private def box30328_27_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram612_run0 0 0 0 5 (197664367016987) true).map Grid.toRows)
private def box30328_27_gram612_right : Option (Grid 12) := box30328_27_gram612_rightRows.map Grid.ofRows
private theorem box30328_27_gram612_right_eq : splitChild? row30328Orientation.signs box30328_27_gram612_run0 0 0 0 5 (197664367016987) true = box30328_27_gram612_right := by decide +kernel

private def box30328_27_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram612_left.bind (run row30328Orientation.signs 19 0x63b8b37663b8b37663b8b376867587656370652063726072b05232707210b1a571a5a1522150))).map Grid.toRows)
private def box30328_27_gram613_run0 : Option (Grid 12) := box30328_27_gram613_run0Rows.map Grid.ofRows
private theorem box30328_27_gram613_run0_eq : (box30328_27_gram612_left.bind (run row30328Orientation.signs 19 0x63b8b37663b8b37663b8b376867587656370652063726072b05232707210b1a571a5a1522150)) = box30328_27_gram613_run0 := by decide +kernel

private theorem box30328_27_gram613_run : box30328_27_gram612_left.bind (run row30328Orientation.signs 19 0x63b8b37663b8b37663b8b376867587656370652063726072b05232707210b1a571a5a1522150) = box30328_27_gram613_run0 :=
  box30328_27_gram613_run0_eq

private def box30328_27_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram613_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram613_left : Option (Grid 12) := box30328_27_gram613_leftRows.map Grid.ofRows
private theorem box30328_27_gram613_left_eq : splitChild? row30328Orientation.signs box30328_27_gram613_run0 0 0 0 7 (84708178831131) false = box30328_27_gram613_left := by decide +kernel

private def box30328_27_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram613_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram613_right : Option (Grid 12) := box30328_27_gram613_rightRows.map Grid.ofRows
private theorem box30328_27_gram613_right_eq : splitChild? row30328Orientation.signs box30328_27_gram613_run0 0 0 0 7 (84708178831131) true = box30328_27_gram613_right := by decide +kernel

private def box30328_27_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram613_left.bind (run row30328Orientation.signs 32 0x52808250852082b6867380738752805282a072a0873063b882b680b686738073a0516370b31063b8a8b7b3768675a175876565723172a0726072b052b271b0716370327071207210))).map Grid.toRows)
private def box30328_27_gram614_run0 : Option (Grid 12) := box30328_27_gram614_run0Rows.map Grid.ofRows
private theorem box30328_27_gram614_run0_eq : (box30328_27_gram613_left.bind (run row30328Orientation.signs 32 0x52808250852082b6867380738752805282a072a0873063b882b680b686738073a0516370b31063b8a8b7b3768675a175876565723172a0726072b052b271b0716370327071207210)) = box30328_27_gram614_run0 := by decide +kernel

private def box30328_27_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram614_run0.bind (run row30328Orientation.signs 4 0x52808250852082b6))).map Grid.toRows)
private def box30328_27_gram614_run32 : Option (Grid 12) := box30328_27_gram614_run32Rows.map Grid.ofRows
private theorem box30328_27_gram614_run32_eq : (box30328_27_gram614_run0.bind (run row30328Orientation.signs 4 0x52808250852082b6)) = box30328_27_gram614_run32 := by decide +kernel

private theorem box30328_27_gram614_run : box30328_27_gram613_left.bind (run row30328Orientation.signs 36 0x52808250852082b6867380738752805282a072a0873063b882b680b686738073a0516370b31063b8a8b7b3768675a175876565723172a0726072b052b271b0716370327071207210) = box30328_27_gram614_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x52808250852082b6867380738752805282a072a0873063b882b680b686738073a0516370b31063b8a8b7b3768675a175876565723172a0726072b052b271b0716370327071207210 box30328_27_gram614_run0_eq (box30328_27_gram614_run32_eq)

def box30328_27_gram614 : Tree 12 := .close 36 0x52808250852082b6867380738752805282a072a0873063b882b680b686738073a0516370b31063b8a8b7b3768675a175876565723172a0726072b052b271b0716370327071207210
private theorem box30328_27_gram614_checked : box30328_27_gram614.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram613_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram614_run (by decide +kernel)

private def box30328_27_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram613_right.bind (run row30328Orientation.signs 27 0x80b6b08686738073b0626052637087306520876560738052605282a0652063b882b6b37686736073a07263b8b3768673a07380736370))).map Grid.toRows)
private def box30328_27_gram615_run0 : Option (Grid 12) := box30328_27_gram615_run0Rows.map Grid.ofRows
private theorem box30328_27_gram615_run0_eq : (box30328_27_gram613_right.bind (run row30328Orientation.signs 27 0x80b6b08686738073b0626052637087306520876560738052605282a0652063b882b6b37686736073a07263b8b3768673a07380736370)) = box30328_27_gram615_run0 := by decide +kernel

private theorem box30328_27_gram615_run : box30328_27_gram613_right.bind (run row30328Orientation.signs 27 0x80b6b08686738073b0626052637087306520876560738052605282a0652063b882b6b37686736073a07263b8b3768673a07380736370) = box30328_27_gram615_run0 :=
  box30328_27_gram615_run0_eq

def box30328_27_gram615 : Tree 12 := .close 27 0x80b6b08686738073b0626052637087306520876560738052605282a0652063b882b6b37686736073a07263b8b3768673a07380736370
private theorem box30328_27_gram615_checked : box30328_27_gram615.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram613_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram615_run (by decide +kernel)

def box30328_27_gram613 : Tree 12 := .split 19 0x63b8b37663b8b37663b8b376867587656370652063726072b05232707210b1a571a5a1522150 0 7 (84708178831131) box30328_27_gram614 box30328_27_gram615
private theorem box30328_27_gram613_checked : box30328_27_gram613.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram612_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram613_run box30328_27_gram613_left_eq box30328_27_gram613_right_eq box30328_27_gram614_checked box30328_27_gram615_checked

private def box30328_27_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram612_right.bind (run row30328Orientation.signs 15 0x605265206052652060526520605265206052652071a5a152a05260522150))).map Grid.toRows)
private def box30328_27_gram616_run0 : Option (Grid 12) := box30328_27_gram616_run0Rows.map Grid.ofRows
private theorem box30328_27_gram616_run0_eq : (box30328_27_gram612_right.bind (run row30328Orientation.signs 15 0x605265206052652060526520605265206052652071a5a152a05260522150)) = box30328_27_gram616_run0 := by decide +kernel

private theorem box30328_27_gram616_run : box30328_27_gram612_right.bind (run row30328Orientation.signs 15 0x605265206052652060526520605265206052652071a5a152a05260522150) = box30328_27_gram616_run0 :=
  box30328_27_gram616_run0_eq

private def box30328_27_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram616_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram616_left : Option (Grid 12) := box30328_27_gram616_leftRows.map Grid.ofRows
private theorem box30328_27_gram616_left_eq : splitChild? row30328Orientation.signs box30328_27_gram616_run0 0 0 0 7 (84708178831131) false = box30328_27_gram616_left := by decide +kernel

private def box30328_27_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram616_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram616_right : Option (Grid 12) := box30328_27_gram616_rightRows.map Grid.ofRows
private theorem box30328_27_gram616_right_eq : splitChild? row30328Orientation.signs box30328_27_gram616_run0 0 0 0 7 (84708178831131) true = box30328_27_gram616_right := by decide +kernel

private def box30328_27_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram616_left.bind (run row30328Orientation.signs 30 0xb37680a263b8a8b7a3b782b6b3768673873063b8b37680a282b6867382a063b882b6b3768673807363b8a8b7b3768675876563706520637260727210))).map Grid.toRows)
private def box30328_27_gram617_run0 : Option (Grid 12) := box30328_27_gram617_run0Rows.map Grid.ofRows
private theorem box30328_27_gram617_run0_eq : (box30328_27_gram616_left.bind (run row30328Orientation.signs 30 0xb37680a263b8a8b7a3b782b6b3768673873063b8b37680a282b6867382a063b882b6b3768673807363b8a8b7b3768675876563706520637260727210)) = box30328_27_gram617_run0 := by decide +kernel

private theorem box30328_27_gram617_run : box30328_27_gram616_left.bind (run row30328Orientation.signs 30 0xb37680a263b8a8b7a3b782b6b3768673873063b8b37680a282b6867382a063b882b6b3768673807363b8a8b7b3768675876563706520637260727210) = box30328_27_gram617_run0 :=
  box30328_27_gram617_run0_eq

private def box30328_27_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram617_run0 0 0 5 7 (-118620666876127) false).map Grid.toRows)
private def box30328_27_gram617_left : Option (Grid 12) := box30328_27_gram617_leftRows.map Grid.ofRows
private theorem box30328_27_gram617_left_eq : splitChild? row30328Orientation.signs box30328_27_gram617_run0 0 0 5 7 (-118620666876127) false = box30328_27_gram617_left := by decide +kernel

private def box30328_27_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram617_run0 0 0 5 7 (-118620666876127) true).map Grid.toRows)
private def box30328_27_gram617_right : Option (Grid 12) := box30328_27_gram617_rightRows.map Grid.ofRows
private theorem box30328_27_gram617_right_eq : splitChild? row30328Orientation.signs box30328_27_gram617_run0 0 0 5 7 (-118620666876127) true = box30328_27_gram617_right := by decide +kernel

private def box30328_27_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram617_left.bind (run row30328Orientation.signs 32 0x807380a2a072a05182a0a8b782b6a2b586758765a152b25187306520a2b5b1a58073607380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba75876586738730))).map Grid.toRows)
private def box30328_27_gram618_run0 : Option (Grid 12) := box30328_27_gram618_run0Rows.map Grid.ofRows
private theorem box30328_27_gram618_run0_eq : (box30328_27_gram617_left.bind (run row30328Orientation.signs 32 0x807380a2a072a05182a0a8b782b6a2b586758765a152b25187306520a2b5b1a58073607380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba75876586738730)) = box30328_27_gram618_run0 := by decide +kernel

private def box30328_27_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram618_run0.bind (run row30328Orientation.signs 4 0x807380a2a072a051))).map Grid.toRows)
private def box30328_27_gram618_run32 : Option (Grid 12) := box30328_27_gram618_run32Rows.map Grid.ofRows
private theorem box30328_27_gram618_run32_eq : (box30328_27_gram618_run0.bind (run row30328Orientation.signs 4 0x807380a2a072a051)) = box30328_27_gram618_run32 := by decide +kernel

private theorem box30328_27_gram618_run : box30328_27_gram617_left.bind (run row30328Orientation.signs 36 0x807380a2a072a05182a0a8b782b6a2b586758765a152b25187306520a2b5b1a58073607380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba75876586738730) = box30328_27_gram618_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x807380a2a072a05182a0a8b782b6a2b586758765a152b25187306520a2b5b1a58073607380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba75876586738730 box30328_27_gram618_run0_eq (box30328_27_gram618_run32_eq)

def box30328_27_gram618 : Tree 12 := .close 36 0x807380a2a072a05182a0a8b782b6a2b586758765a152b25187306520a2b5b1a58073607380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba75876586738730
private theorem box30328_27_gram618_checked : box30328_27_gram618.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram617_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram618_run (by decide +kernel)

private def box30328_27_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram617_right.bind (run row30328Orientation.signs 13 0x8752873232707260762060736072721063b8b3a772b571a5ba75))).map Grid.toRows)
private def box30328_27_gram619_run0 : Option (Grid 12) := box30328_27_gram619_run0Rows.map Grid.ofRows
private theorem box30328_27_gram619_run0_eq : (box30328_27_gram617_right.bind (run row30328Orientation.signs 13 0x8752873232707260762060736072721063b8b3a772b571a5ba75)) = box30328_27_gram619_run0 := by decide +kernel

private theorem box30328_27_gram619_run : box30328_27_gram617_right.bind (run row30328Orientation.signs 13 0x8752873232707260762060736072721063b8b3a772b571a5ba75) = box30328_27_gram619_run0 :=
  box30328_27_gram619_run0_eq

def box30328_27_gram619 : Tree 12 := .close 13 0x8752873232707260762060736072721063b8b3a772b571a5ba75
private theorem box30328_27_gram619_checked : box30328_27_gram619.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram617_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram619_run (by decide +kernel)

def box30328_27_gram617 : Tree 12 := .split 30 0xb37680a263b8a8b7a3b782b6b3768673873063b8b37680a282b6867382a063b882b6b3768673807363b8a8b7b3768675876563706520637260727210 5 7 (-118620666876127) box30328_27_gram618 box30328_27_gram619
private theorem box30328_27_gram617_checked : box30328_27_gram617.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram616_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram617_run box30328_27_gram617_left_eq box30328_27_gram617_right_eq box30328_27_gram618_checked box30328_27_gram619_checked

private def box30328_27_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram616_right.bind (run row30328Orientation.signs 32 0x876363708730763063b8b376867587658073607380a2605263708730652063b8a8b782b6b37687658673607380a282a06370652063b882b6b37686738073607272a063b8a8b7b37686758765a07363706520))).map Grid.toRows)
private def box30328_27_gram620_run0 : Option (Grid 12) := box30328_27_gram620_run0Rows.map Grid.ofRows
private theorem box30328_27_gram620_run0_eq : (box30328_27_gram616_right.bind (run row30328Orientation.signs 32 0x876363708730763063b8b376867587658073607380a2605263708730652063b8a8b782b6b37687658673607380a282a06370652063b882b6b37686738073607272a063b8a8b7b37686758765a07363706520)) = box30328_27_gram620_run0 := by decide +kernel

private def box30328_27_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram620_run0.bind (run row30328Orientation.signs 9 0x876363708730763063b8b376867587658073))).map Grid.toRows)
private def box30328_27_gram620_run32 : Option (Grid 12) := box30328_27_gram620_run32Rows.map Grid.ofRows
private theorem box30328_27_gram620_run32_eq : (box30328_27_gram620_run0.bind (run row30328Orientation.signs 9 0x876363708730763063b8b376867587658073)) = box30328_27_gram620_run32 := by decide +kernel

private theorem box30328_27_gram620_run : box30328_27_gram616_right.bind (run row30328Orientation.signs 41 0x876363708730763063b8b376867587658073607380a2605263708730652063b8a8b782b6b37687658673607380a282a06370652063b882b6b37686738073607272a063b8a8b7b37686758765a07363706520) = box30328_27_gram620_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x876363708730763063b8b376867587658073607380a2605263708730652063b8a8b782b6b37687658673607380a282a06370652063b882b6b37686738073607272a063b8a8b7b37686758765a07363706520 box30328_27_gram620_run0_eq (box30328_27_gram620_run32_eq)

def box30328_27_gram620 : Tree 12 := .close 41 0x876363708730763063b8b376867587658073607380a2605263708730652063b8a8b782b6b37687658673607380a282a06370652063b882b6b37686738073607272a063b8a8b7b37686758765a07363706520
private theorem box30328_27_gram620_checked : box30328_27_gram620.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram616_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram620_run (by decide +kernel)

def box30328_27_gram616 : Tree 12 := .split 15 0x605265206052652060526520605265206052652071a5a152a05260522150 0 7 (84708178831131) box30328_27_gram617 box30328_27_gram620
private theorem box30328_27_gram616_checked : box30328_27_gram616.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram612_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram616_run box30328_27_gram616_left_eq box30328_27_gram616_right_eq box30328_27_gram617_checked box30328_27_gram620_checked

def box30328_27_gram612 : Tree 12 := .split 13 0x63a26372327072a6a2b572b5a8b7a6b765b7b3a7b2a6ba758765 0 5 (197664367016987) box30328_27_gram613 box30328_27_gram616
private theorem box30328_27_gram612_checked : box30328_27_gram612.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram611_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram612_run box30328_27_gram612_left_eq box30328_27_gram612_right_eq box30328_27_gram613_checked box30328_27_gram616_checked

private def box30328_27_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram611_right.bind (run row30328Orientation.signs 32 0x632060b832a8a8b7a3b782b680b6b086b37686738073607387608730763063b8b3768073805282a086706370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75))).map Grid.toRows)
private def box30328_27_gram621_run0 : Option (Grid 12) := box30328_27_gram621_run0Rows.map Grid.ofRows
private theorem box30328_27_gram621_run0_eq : (box30328_27_gram611_right.bind (run row30328Orientation.signs 32 0x632060b832a8a8b7a3b782b680b6b086b37686738073607387608730763063b8b3768073805282a086706370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75)) = box30328_27_gram621_run0 := by decide +kernel

private def box30328_27_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram621_run0.bind (run row30328Orientation.signs 13 0x632060b832a8a8b7a3b782b680b6b086b3768673807360738760))).map Grid.toRows)
private def box30328_27_gram621_run32 : Option (Grid 12) := box30328_27_gram621_run32Rows.map Grid.ofRows
private theorem box30328_27_gram621_run32_eq : (box30328_27_gram621_run0.bind (run row30328Orientation.signs 13 0x632060b832a8a8b7a3b782b680b6b086b3768673807360738760)) = box30328_27_gram621_run32 := by decide +kernel

private theorem box30328_27_gram621_run : box30328_27_gram611_right.bind (run row30328Orientation.signs 45 0x632060b832a8a8b7a3b782b680b6b086b37686738073607387608730763063b8b3768073805282a086706370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75) = box30328_27_gram621_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x632060b832a8a8b7a3b782b680b6b086b37686738073607387608730763063b8b3768073805282a086706370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75 box30328_27_gram621_run0_eq (box30328_27_gram621_run32_eq)

def box30328_27_gram621 : Tree 12 := .close 45 0x632060b832a8a8b7a3b782b680b6b086b37686738073607387608730763063b8b3768073805282a086706370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75
private theorem box30328_27_gram621_checked : box30328_27_gram621.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram611_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram621_run (by decide +kernel)

def box30328_27_gram611 : Tree 12 := .split 0 0x0 5 7 (-109254211752407) box30328_27_gram612 box30328_27_gram621
private theorem box30328_27_gram611_checked : box30328_27_gram611.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram610_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram611_run box30328_27_gram611_left_eq box30328_27_gram611_right_eq box30328_27_gram612_checked box30328_27_gram621_checked

private def box30328_27_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram610_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_27_gram622_run0 : Option (Grid 12) := box30328_27_gram622_run0Rows.map Grid.ofRows
private theorem box30328_27_gram622_run0_eq : (box30328_27_gram610_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_27_gram622_run0 := by decide +kernel

private theorem box30328_27_gram622_run : box30328_27_gram610_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_27_gram622_run0 :=
  box30328_27_gram622_run0_eq

private def box30328_27_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram622_run0 0 0 5 7 (-109254211752407) false).map Grid.toRows)
private def box30328_27_gram622_left : Option (Grid 12) := box30328_27_gram622_leftRows.map Grid.ofRows
private theorem box30328_27_gram622_left_eq : splitChild? row30328Orientation.signs box30328_27_gram622_run0 0 0 5 7 (-109254211752407) false = box30328_27_gram622_left := by decide +kernel

private def box30328_27_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram622_run0 0 0 5 7 (-109254211752407) true).map Grid.toRows)
private def box30328_27_gram622_right : Option (Grid 12) := box30328_27_gram622_rightRows.map Grid.ofRows
private theorem box30328_27_gram622_right_eq : splitChild? row30328Orientation.signs box30328_27_gram622_run0 0 0 5 7 (-109254211752407) true = box30328_27_gram622_right := by decide +kernel

private def box30328_27_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram622_left.bind (run row30328Orientation.signs 32 0x708676858765708386738073607380a2a86087608730652063b8a8b782b6b376876586738073607380a260526370652063b8a8b782b6b37686758765607360526370652063b8b3768673607363b8b376867363b8b376867363b8b376a0526370a2b58675876563a2637260523270a6b765b7b3a7b2a6a2b572b5ba75))).map Grid.toRows)
private def box30328_27_gram623_run0 : Option (Grid 12) := box30328_27_gram623_run0Rows.map Grid.ofRows
private theorem box30328_27_gram623_run0_eq : (box30328_27_gram622_left.bind (run row30328Orientation.signs 32 0x708676858765708386738073607380a2a86087608730652063b8a8b782b6b376876586738073607380a260526370652063b8a8b782b6b37686758765607360526370652063b8b3768673607363b8b376867363b8b376867363b8b376a0526370a2b58675876563a2637260523270a6b765b7b3a7b2a6a2b572b5ba75)) = box30328_27_gram623_run0 := by decide +kernel

private def box30328_27_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram623_run0.bind (run row30328Orientation.signs 30 0x708676858765708386738073607380a2a86087608730652063b8a8b782b6b376876586738073607380a260526370652063b8a8b782b6b37686758765))).map Grid.toRows)
private def box30328_27_gram623_run32 : Option (Grid 12) := box30328_27_gram623_run32Rows.map Grid.ofRows
private theorem box30328_27_gram623_run32_eq : (box30328_27_gram623_run0.bind (run row30328Orientation.signs 30 0x708676858765708386738073607380a2a86087608730652063b8a8b782b6b376876586738073607380a260526370652063b8a8b782b6b37686758765)) = box30328_27_gram623_run32 := by decide +kernel

private theorem box30328_27_gram623_run : box30328_27_gram622_left.bind (run row30328Orientation.signs 62 0x708676858765708386738073607380a2a86087608730652063b8a8b782b6b376876586738073607380a260526370652063b8a8b782b6b37686758765607360526370652063b8b3768673607363b8b376867363b8b376867363b8b376a0526370a2b58675876563a2637260523270a6b765b7b3a7b2a6a2b572b5ba75) = box30328_27_gram623_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x708676858765708386738073607380a2a86087608730652063b8a8b782b6b376876586738073607380a260526370652063b8a8b782b6b37686758765607360526370652063b8b3768673607363b8b376867363b8b376867363b8b376a0526370a2b58675876563a2637260523270a6b765b7b3a7b2a6a2b572b5ba75 box30328_27_gram623_run0_eq (box30328_27_gram623_run32_eq)

def box30328_27_gram623 : Tree 12 := .close 62 0x708676858765708386738073607380a2a86087608730652063b8a8b782b6b376876586738073607380a260526370652063b8a8b782b6b37686758765607360526370652063b8b3768673607363b8b376867363b8b376867363b8b376a0526370a2b58675876563a2637260523270a6b765b7b3a7b2a6a2b572b5ba75
private theorem box30328_27_gram623_checked : box30328_27_gram623.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram622_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram623_run (by decide +kernel)

private def box30328_27_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram622_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675))).map Grid.toRows)
private def box30328_27_gram624_run0 : Option (Grid 12) := box30328_27_gram624_run0Rows.map Grid.ofRows
private theorem box30328_27_gram624_run0_eq : (box30328_27_gram622_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675)) = box30328_27_gram624_run0 := by decide +kernel

private theorem box30328_27_gram624_run : box30328_27_gram622_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675) = box30328_27_gram624_run0 :=
  box30328_27_gram624_run0_eq

def box30328_27_gram624 : Tree 12 := .close 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675
private theorem box30328_27_gram624_checked : box30328_27_gram624.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram622_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram624_run (by decide +kernel)

def box30328_27_gram622 : Tree 12 := .split 1 0xa073 5 7 (-109254211752407) box30328_27_gram623 box30328_27_gram624
private theorem box30328_27_gram622_checked : box30328_27_gram622.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram610_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram622_run box30328_27_gram622_left_eq box30328_27_gram622_right_eq box30328_27_gram623_checked box30328_27_gram624_checked

def box30328_27_gram610 : Tree 12 := .split 0 0x0 0 7 (96003797649717) box30328_27_gram611 box30328_27_gram622
private theorem box30328_27_gram610_checked : box30328_27_gram610.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram602_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram610_run box30328_27_gram610_left_eq box30328_27_gram610_right_eq box30328_27_gram611_checked box30328_27_gram622_checked

def box30328_27_gram602 : Tree 12 := .split 5 0xb2a672a6a6b765b7ba75 0 5 (186368748198401) box30328_27_gram603 box30328_27_gram610
private theorem box30328_27_gram602_checked : box30328_27_gram602.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram601_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram602_run box30328_27_gram602_left_eq box30328_27_gram602_right_eq box30328_27_gram603_checked box30328_27_gram610_checked

private def box30328_27_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram601_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_27_gram625_run0 : Option (Grid 12) := box30328_27_gram625_run0Rows.map Grid.ofRows
private theorem box30328_27_gram625_run0_eq : (box30328_27_gram601_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_27_gram625_run0 := by decide +kernel

private theorem box30328_27_gram625_run : box30328_27_gram601_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_27_gram625_run0 :=
  box30328_27_gram625_run0_eq

def box30328_27_gram625 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_27_gram625_checked : box30328_27_gram625.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram601_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram625_run (by decide +kernel)

def box30328_27_gram601 : Tree 12 := .split 1 0xa073 5 7 (-90521301504966) box30328_27_gram602 box30328_27_gram625
theorem box30328_27_gram601_checked : box30328_27_gram601.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram585_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram601_run box30328_27_gram601_left_eq box30328_27_gram601_right_eq box30328_27_gram602_checked box30328_27_gram625_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
