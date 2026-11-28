module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram252_right.bind (run row12112Orientation.signs 17 0x91728231213032107283213032102130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_2_gram324_run0 : Option (Grid 12) := box12112_2_gram324_run0Rows.map Grid.ofRows
private theorem box12112_2_gram324_run0_eq : (box12112_2_gram252_right.bind (run row12112Orientation.signs 17 0x91728231213032107283213032102130321021303210613021303210603272302130)) = box12112_2_gram324_run0 := by decide +kernel

private theorem box12112_2_gram324_run : box12112_2_gram252_right.bind (run row12112Orientation.signs 17 0x91728231213032107283213032102130321021303210613021303210603272302130) = box12112_2_gram324_run0 :=
  box12112_2_gram324_run0_eq

private def box12112_2_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram324_run0 0 0 3 6 (58779072844155) false).map Grid.toRows)
private def box12112_2_gram324_left : Option (Grid 12) := box12112_2_gram324_leftRows.map Grid.ofRows
private theorem box12112_2_gram324_left_eq : splitChild? row12112Orientation.signs box12112_2_gram324_run0 0 0 3 6 (58779072844155) false = box12112_2_gram324_left := by decide +kernel

private def box12112_2_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram324_run0 0 0 3 6 (58779072844155) true).map Grid.toRows)
private def box12112_2_gram324_right : Option (Grid 12) := box12112_2_gram324_rightRows.map Grid.ofRows
private theorem box12112_2_gram324_right_eq : splitChild? row12112Orientation.signs box12112_2_gram324_run0 0 0 3 6 (58779072844155) true = box12112_2_gram324_right := by decide +kernel

private def box12112_2_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram324_left.bind (run row12112Orientation.signs 7 0x7521869251329271516265326132))).map Grid.toRows)
private def box12112_2_gram325_run0 : Option (Grid 12) := box12112_2_gram325_run0Rows.map Grid.ofRows
private theorem box12112_2_gram325_run0_eq : (box12112_2_gram324_left.bind (run row12112Orientation.signs 7 0x7521869251329271516265326132)) = box12112_2_gram325_run0 := by decide +kernel

private theorem box12112_2_gram325_run : box12112_2_gram324_left.bind (run row12112Orientation.signs 7 0x7521869251329271516265326132) = box12112_2_gram325_run0 :=
  box12112_2_gram325_run0_eq

private def box12112_2_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram325_run0 0 0 3 6 (34518578818362) false).map Grid.toRows)
private def box12112_2_gram325_left : Option (Grid 12) := box12112_2_gram325_leftRows.map Grid.ofRows
private theorem box12112_2_gram325_left_eq : splitChild? row12112Orientation.signs box12112_2_gram325_run0 0 0 3 6 (34518578818362) false = box12112_2_gram325_left := by decide +kernel

private def box12112_2_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram325_run0 0 0 3 6 (34518578818362) true).map Grid.toRows)
private def box12112_2_gram325_right : Option (Grid 12) := box12112_2_gram325_rightRows.map Grid.ofRows
private theorem box12112_2_gram325_right_eq : splitChild? row12112Orientation.signs box12112_2_gram325_run0 0 0 3 6 (34518578818362) true = box12112_2_gram325_right := by decide +kernel

private def box12112_2_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram325_left.bind (run row12112Orientation.signs 3 0x936286326032))).map Grid.toRows)
private def box12112_2_gram326_run0 : Option (Grid 12) := box12112_2_gram326_run0Rows.map Grid.ofRows
private theorem box12112_2_gram326_run0_eq : (box12112_2_gram325_left.bind (run row12112Orientation.signs 3 0x936286326032)) = box12112_2_gram326_run0 := by decide +kernel

private theorem box12112_2_gram326_run : box12112_2_gram325_left.bind (run row12112Orientation.signs 3 0x936286326032) = box12112_2_gram326_run0 :=
  box12112_2_gram326_run0_eq

private def box12112_2_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram326_run0 0 0 2 8 (-131743734647875) false).map Grid.toRows)
private def box12112_2_gram326_left : Option (Grid 12) := box12112_2_gram326_leftRows.map Grid.ofRows
private theorem box12112_2_gram326_left_eq : splitChild? row12112Orientation.signs box12112_2_gram326_run0 0 0 2 8 (-131743734647875) false = box12112_2_gram326_left := by decide +kernel

private def box12112_2_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram326_run0 0 0 2 8 (-131743734647875) true).map Grid.toRows)
private def box12112_2_gram326_right : Option (Grid 12) := box12112_2_gram326_rightRows.map Grid.ofRows
private theorem box12112_2_gram326_right_eq : splitChild? row12112Orientation.signs box12112_2_gram326_run0 0 0 2 8 (-131743734647875) true = box12112_2_gram326_right := by decide +kernel

private def box12112_2_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram326_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_2_gram327_run0 : Option (Grid 12) := box12112_2_gram327_run0Rows.map Grid.ofRows
private theorem box12112_2_gram327_run0_eq : (box12112_2_gram326_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_2_gram327_run0 := by decide +kernel

private theorem box12112_2_gram327_run : box12112_2_gram326_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_2_gram327_run0 :=
  box12112_2_gram327_run0_eq

def box12112_2_gram327 : Tree 12 := .close 1 0x8032
private theorem box12112_2_gram327_checked : box12112_2_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram326_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram327_run (by decide +kernel)

private def box12112_2_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram326_right.bind (run row12112Orientation.signs 10 0x4031869076834391907170329031728591838132))).map Grid.toRows)
private def box12112_2_gram328_run0 : Option (Grid 12) := box12112_2_gram328_run0Rows.map Grid.ofRows
private theorem box12112_2_gram328_run0_eq : (box12112_2_gram326_right.bind (run row12112Orientation.signs 10 0x4031869076834391907170329031728591838132)) = box12112_2_gram328_run0 := by decide +kernel

private theorem box12112_2_gram328_run : box12112_2_gram326_right.bind (run row12112Orientation.signs 10 0x4031869076834391907170329031728591838132) = box12112_2_gram328_run0 :=
  box12112_2_gram328_run0_eq

private def box12112_2_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram328_run0 0 0 3 6 (22388331805466) false).map Grid.toRows)
private def box12112_2_gram328_left : Option (Grid 12) := box12112_2_gram328_leftRows.map Grid.ofRows
private theorem box12112_2_gram328_left_eq : splitChild? row12112Orientation.signs box12112_2_gram328_run0 0 0 3 6 (22388331805466) false = box12112_2_gram328_left := by decide +kernel

private def box12112_2_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram328_run0 0 0 3 6 (22388331805466) true).map Grid.toRows)
private def box12112_2_gram328_right : Option (Grid 12) := box12112_2_gram328_rightRows.map Grid.ofRows
private theorem box12112_2_gram328_right_eq : splitChild? row12112Orientation.signs box12112_2_gram328_run0 0 0 3 6 (22388331805466) true = box12112_2_gram328_right := by decide +kernel

private def box12112_2_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram328_left.bind (run row12112Orientation.signs 18 0x619464536582432186905496429692868063658295628690648092868632653261326032))).map Grid.toRows)
private def box12112_2_gram329_run0 : Option (Grid 12) := box12112_2_gram329_run0Rows.map Grid.ofRows
private theorem box12112_2_gram329_run0_eq : (box12112_2_gram328_left.bind (run row12112Orientation.signs 18 0x619464536582432186905496429692868063658295628690648092868632653261326032)) = box12112_2_gram329_run0 := by decide +kernel

private theorem box12112_2_gram329_run : box12112_2_gram328_left.bind (run row12112Orientation.signs 18 0x619464536582432186905496429692868063658295628690648092868632653261326032) = box12112_2_gram329_run0 :=
  box12112_2_gram329_run0_eq

def box12112_2_gram329 : Tree 12 := .close 18 0x619464536582432186905496429692868063658295628690648092868632653261326032
private theorem box12112_2_gram329_checked : box12112_2_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram328_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram329_run (by decide +kernel)

private def box12112_2_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram328_right.bind (run row12112Orientation.signs 17 0x60316321619464808063403186908063439190718690918370639362906261326032))).map Grid.toRows)
private def box12112_2_gram330_run0 : Option (Grid 12) := box12112_2_gram330_run0Rows.map Grid.ofRows
private theorem box12112_2_gram330_run0_eq : (box12112_2_gram328_right.bind (run row12112Orientation.signs 17 0x60316321619464808063403186908063439190718690918370639362906261326032)) = box12112_2_gram330_run0 := by decide +kernel

private theorem box12112_2_gram330_run : box12112_2_gram328_right.bind (run row12112Orientation.signs 17 0x60316321619464808063403186908063439190718690918370639362906261326032) = box12112_2_gram330_run0 :=
  box12112_2_gram330_run0_eq

def box12112_2_gram330 : Tree 12 := .close 17 0x60316321619464808063403186908063439190718690918370639362906261326032
private theorem box12112_2_gram330_checked : box12112_2_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram328_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram330_run (by decide +kernel)

def box12112_2_gram328 : Tree 12 := .split 10 0x4031869076834391907170329031728591838132 3 6 (22388331805466) box12112_2_gram329 box12112_2_gram330
private theorem box12112_2_gram328_checked : box12112_2_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram328_run box12112_2_gram328_left_eq box12112_2_gram328_right_eq box12112_2_gram329_checked box12112_2_gram330_checked

def box12112_2_gram326 : Tree 12 := .split 3 0x936286326032 2 8 (-131743734647875) box12112_2_gram327 box12112_2_gram328
private theorem box12112_2_gram326_checked : box12112_2_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram325_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram326_run box12112_2_gram326_left_eq box12112_2_gram326_right_eq box12112_2_gram327_checked box12112_2_gram328_checked

private def box12112_2_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram325_right.bind (run row12112Orientation.signs 2 0x9362b162))).map Grid.toRows)
private def box12112_2_gram331_run0 : Option (Grid 12) := box12112_2_gram331_run0Rows.map Grid.ofRows
private theorem box12112_2_gram331_run0_eq : (box12112_2_gram325_right.bind (run row12112Orientation.signs 2 0x9362b162)) = box12112_2_gram331_run0 := by decide +kernel

private theorem box12112_2_gram331_run : box12112_2_gram325_right.bind (run row12112Orientation.signs 2 0x9362b162) = box12112_2_gram331_run0 :=
  box12112_2_gram331_run0_eq

private def box12112_2_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram331_run0 0 0 2 8 (-131743734647875) false).map Grid.toRows)
private def box12112_2_gram331_left : Option (Grid 12) := box12112_2_gram331_leftRows.map Grid.ofRows
private theorem box12112_2_gram331_left_eq : splitChild? row12112Orientation.signs box12112_2_gram331_run0 0 0 2 8 (-131743734647875) false = box12112_2_gram331_left := by decide +kernel

private def box12112_2_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram331_run0 0 0 2 8 (-131743734647875) true).map Grid.toRows)
private def box12112_2_gram331_right : Option (Grid 12) := box12112_2_gram331_rightRows.map Grid.ofRows
private theorem box12112_2_gram331_right_eq : splitChild? row12112Orientation.signs box12112_2_gram331_run0 0 0 2 8 (-131743734647875) true = box12112_2_gram331_right := by decide +kernel

private def box12112_2_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram331_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_2_gram332_run0 : Option (Grid 12) := box12112_2_gram332_run0Rows.map Grid.ofRows
private theorem box12112_2_gram332_run0_eq : (box12112_2_gram331_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_2_gram332_run0 := by decide +kernel

private theorem box12112_2_gram332_run : box12112_2_gram331_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_2_gram332_run0 :=
  box12112_2_gram332_run0_eq

def box12112_2_gram332 : Tree 12 := .close 1 0x8032
private theorem box12112_2_gram332_checked : box12112_2_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram331_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram332_run (by decide +kernel)

private def box12112_2_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram331_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b2634031a72143919271a2517285a19491838132))).map Grid.toRows)
private def box12112_2_gram333_run0 : Option (Grid 12) := box12112_2_gram333_run0Rows.map Grid.ofRows
private theorem box12112_2_gram333_run0_eq : (box12112_2_gram331_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b2634031a72143919271a2517285a19491838132)) = box12112_2_gram333_run0 := by decide +kernel

private theorem box12112_2_gram333_run : box12112_2_gram331_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b2634031a72143919271a2517285a19491838132) = box12112_2_gram333_run0 :=
  box12112_2_gram333_run0_eq

private def box12112_2_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram333_run0 0 0 3 6 (46648825831258) false).map Grid.toRows)
private def box12112_2_gram333_left : Option (Grid 12) := box12112_2_gram333_leftRows.map Grid.ofRows
private theorem box12112_2_gram333_left_eq : splitChild? row12112Orientation.signs box12112_2_gram333_run0 0 0 3 6 (46648825831258) false = box12112_2_gram333_left := by decide +kernel

private def box12112_2_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram333_run0 0 0 3 6 (46648825831258) true).map Grid.toRows)
private def box12112_2_gram333_right : Option (Grid 12) := box12112_2_gram333_rightRows.map Grid.ofRows
private theorem box12112_2_gram333_right_eq : splitChild? row12112Orientation.signs box12112_2_gram333_run0 0 0 3 6 (46648825831258) true = box12112_2_gram333_right := by decide +kernel

private def box12112_2_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram333_left.bind (run row12112Orientation.signs 32 0x427372634263764374b2b43243617421643042304310421074ba61947483b263726340638453b372b432403143216480421042967683b2638063b372403186906430b263b372439190719183b2637063b37293629062763261326032))).map Grid.toRows)
private def box12112_2_gram334_run0 : Option (Grid 12) := box12112_2_gram334_run0Rows.map Grid.ofRows
private theorem box12112_2_gram334_run0_eq : (box12112_2_gram333_left.bind (run row12112Orientation.signs 32 0x427372634263764374b2b43243617421643042304310421074ba61947483b263726340638453b372b432403143216480421042967683b2638063b372403186906430b263b372439190719183b2637063b37293629062763261326032)) = box12112_2_gram334_run0 := by decide +kernel

private def box12112_2_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram334_run0.bind (run row12112Orientation.signs 14 0x427372634263764374b2b43243617421643042304310421074ba6194))).map Grid.toRows)
private def box12112_2_gram334_run32 : Option (Grid 12) := box12112_2_gram334_run32Rows.map Grid.ofRows
private theorem box12112_2_gram334_run32_eq : (box12112_2_gram334_run0.bind (run row12112Orientation.signs 14 0x427372634263764374b2b43243617421643042304310421074ba6194)) = box12112_2_gram334_run32 := by decide +kernel

private theorem box12112_2_gram334_run : box12112_2_gram333_left.bind (run row12112Orientation.signs 46 0x427372634263764374b2b43243617421643042304310421074ba61947483b263726340638453b372b432403143216480421042967683b2638063b372403186906430b263b372439190719183b2637063b37293629062763261326032) = box12112_2_gram334_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x427372634263764374b2b43243617421643042304310421074ba61947483b263726340638453b372b432403143216480421042967683b2638063b372403186906430b263b372439190719183b2637063b37293629062763261326032 box12112_2_gram334_run0_eq (box12112_2_gram334_run32_eq)

def box12112_2_gram334 : Tree 12 := .close 46 0x427372634263764374b2b43243617421643042304310421074ba61947483b263726340638453b372b432403143216480421042967683b2638063b372403186906430b263b372439190719183b2637063b37293629062763261326032
private theorem box12112_2_gram334_checked : box12112_2_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram333_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram334_run (by decide +kernel)

private def box12112_2_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram333_right.bind (run row12112Orientation.signs 28 0xb241b42142304296b172b43264324031432142104296b1a5b563b263648040318690b372439190719183b2637063b3729362906265326032))).map Grid.toRows)
private def box12112_2_gram335_run0 : Option (Grid 12) := box12112_2_gram335_run0Rows.map Grid.ofRows
private theorem box12112_2_gram335_run0_eq : (box12112_2_gram333_right.bind (run row12112Orientation.signs 28 0xb241b42142304296b172b43264324031432142104296b1a5b563b263648040318690b372439190719183b2637063b3729362906265326032)) = box12112_2_gram335_run0 := by decide +kernel

private theorem box12112_2_gram335_run : box12112_2_gram333_right.bind (run row12112Orientation.signs 28 0xb241b42142304296b172b43264324031432142104296b1a5b563b263648040318690b372439190719183b2637063b3729362906265326032) = box12112_2_gram335_run0 :=
  box12112_2_gram335_run0_eq

def box12112_2_gram335 : Tree 12 := .close 28 0xb241b42142304296b172b43264324031432142104296b1a5b563b263648040318690b372439190719183b2637063b3729362906265326032
private theorem box12112_2_gram335_checked : box12112_2_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram333_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram335_run (by decide +kernel)

def box12112_2_gram333 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b2634031a72143919271a2517285a19491838132 3 6 (46648825831258) box12112_2_gram334 box12112_2_gram335
private theorem box12112_2_gram333_checked : box12112_2_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram333_run box12112_2_gram333_left_eq box12112_2_gram333_right_eq box12112_2_gram334_checked box12112_2_gram335_checked

def box12112_2_gram331 : Tree 12 := .split 2 0x9362b162 2 8 (-131743734647875) box12112_2_gram332 box12112_2_gram333
private theorem box12112_2_gram331_checked : box12112_2_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram325_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram331_run box12112_2_gram331_left_eq box12112_2_gram331_right_eq box12112_2_gram332_checked box12112_2_gram333_checked

def box12112_2_gram325 : Tree 12 := .split 7 0x7521869251329271516265326132 3 6 (34518578818362) box12112_2_gram326 box12112_2_gram331
private theorem box12112_2_gram325_checked : box12112_2_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram324_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram325_run box12112_2_gram325_left_eq box12112_2_gram325_right_eq box12112_2_gram326_checked box12112_2_gram331_checked

private def box12112_2_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram324_right.bind (run row12112Orientation.signs 6 0x752151329271516265326132))).map Grid.toRows)
private def box12112_2_gram336_run0 : Option (Grid 12) := box12112_2_gram336_run0Rows.map Grid.ofRows
private theorem box12112_2_gram336_run0_eq : (box12112_2_gram324_right.bind (run row12112Orientation.signs 6 0x752151329271516265326132)) = box12112_2_gram336_run0 := by decide +kernel

private theorem box12112_2_gram336_run : box12112_2_gram324_right.bind (run row12112Orientation.signs 6 0x752151329271516265326132) = box12112_2_gram336_run0 :=
  box12112_2_gram336_run0_eq

private def box12112_2_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram336_run0 0 0 3 6 (83039566869948) false).map Grid.toRows)
private def box12112_2_gram336_left : Option (Grid 12) := box12112_2_gram336_leftRows.map Grid.ofRows
private theorem box12112_2_gram336_left_eq : splitChild? row12112Orientation.signs box12112_2_gram336_run0 0 0 3 6 (83039566869948) false = box12112_2_gram336_left := by decide +kernel

private def box12112_2_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram336_run0 0 0 3 6 (83039566869948) true).map Grid.toRows)
private def box12112_2_gram336_right : Option (Grid 12) := box12112_2_gram336_rightRows.map Grid.ofRows
private theorem box12112_2_gram336_right_eq : splitChild? row12112Orientation.signs box12112_2_gram336_run0 0 0 3 6 (83039566869948) true = box12112_2_gram336_right := by decide +kernel

private def box12112_2_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram336_left.bind (run row12112Orientation.signs 13 0x42104031869043919071706386539362b1629162906261326032))).map Grid.toRows)
private def box12112_2_gram337_run0 : Option (Grid 12) := box12112_2_gram337_run0Rows.map Grid.ofRows
private theorem box12112_2_gram337_run0_eq : (box12112_2_gram336_left.bind (run row12112Orientation.signs 13 0x42104031869043919071706386539362b1629162906261326032)) = box12112_2_gram337_run0 := by decide +kernel

private theorem box12112_2_gram337_run : box12112_2_gram336_left.bind (run row12112Orientation.signs 13 0x42104031869043919071706386539362b1629162906261326032) = box12112_2_gram337_run0 :=
  box12112_2_gram337_run0_eq

private def box12112_2_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram337_run0 0 0 2 8 (-131743734647875) false).map Grid.toRows)
private def box12112_2_gram337_left : Option (Grid 12) := box12112_2_gram337_leftRows.map Grid.ofRows
private theorem box12112_2_gram337_left_eq : splitChild? row12112Orientation.signs box12112_2_gram337_run0 0 0 2 8 (-131743734647875) false = box12112_2_gram337_left := by decide +kernel

private def box12112_2_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram337_run0 0 0 2 8 (-131743734647875) true).map Grid.toRows)
private def box12112_2_gram337_right : Option (Grid 12) := box12112_2_gram337_rightRows.map Grid.ofRows
private theorem box12112_2_gram337_right_eq : splitChild? row12112Orientation.signs box12112_2_gram337_run0 0 0 2 8 (-131743734647875) true = box12112_2_gram337_right := by decide +kernel

private def box12112_2_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram337_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_2_gram338_run0 : Option (Grid 12) := box12112_2_gram338_run0Rows.map Grid.ofRows
private theorem box12112_2_gram338_run0_eq : (box12112_2_gram337_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_2_gram338_run0 := by decide +kernel

private theorem box12112_2_gram338_run : box12112_2_gram337_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_2_gram338_run0 :=
  box12112_2_gram338_run0_eq

def box12112_2_gram338 : Tree 12 := .close 1 0x8032
private theorem box12112_2_gram338_checked : box12112_2_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram337_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram338_run (by decide +kernel)

private def box12112_2_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram337_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_2_gram339_run0 : Option (Grid 12) := box12112_2_gram339_run0Rows.map Grid.ofRows
private theorem box12112_2_gram339_run0_eq : (box12112_2_gram337_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263)) = box12112_2_gram339_run0 := by decide +kernel

private theorem box12112_2_gram339_run : box12112_2_gram337_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263) = box12112_2_gram339_run0 :=
  box12112_2_gram339_run0_eq

private def box12112_2_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram339_run0 0 0 3 6 (70909319857051) false).map Grid.toRows)
private def box12112_2_gram339_left : Option (Grid 12) := box12112_2_gram339_leftRows.map Grid.ofRows
private theorem box12112_2_gram339_left_eq : splitChild? row12112Orientation.signs box12112_2_gram339_run0 0 0 3 6 (70909319857051) false = box12112_2_gram339_left := by decide +kernel

private def box12112_2_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram339_run0 0 0 3 6 (70909319857051) true).map Grid.toRows)
private def box12112_2_gram339_right : Option (Grid 12) := box12112_2_gram339_rightRows.map Grid.ofRows
private theorem box12112_2_gram339_right_eq : splitChild? row12112Orientation.signs box12112_2_gram339_run0 0 0 3 6 (70909319857051) true = box12112_2_gram339_right := by decide +kernel

private def box12112_2_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram339_left.bind (run row12112Orientation.signs 22 0xb1a4b172a152b432a2b143214296b263b372a152a2b16480b1a5a194b563b263b372b1729162653261326032))).map Grid.toRows)
private def box12112_2_gram340_run0 : Option (Grid 12) := box12112_2_gram340_run0Rows.map Grid.ofRows
private theorem box12112_2_gram340_run0_eq : (box12112_2_gram339_left.bind (run row12112Orientation.signs 22 0xb1a4b172a152b432a2b143214296b263b372a152a2b16480b1a5a194b563b263b372b1729162653261326032)) = box12112_2_gram340_run0 := by decide +kernel

private theorem box12112_2_gram340_run : box12112_2_gram339_left.bind (run row12112Orientation.signs 22 0xb1a4b172a152b432a2b143214296b263b372a152a2b16480b1a5a194b563b263b372b1729162653261326032) = box12112_2_gram340_run0 :=
  box12112_2_gram340_run0_eq

def box12112_2_gram340 : Tree 12 := .close 22 0xb1a4b172a152b432a2b143214296b263b372a152a2b16480b1a5a194b563b263b372b1729162653261326032
private theorem box12112_2_gram340_checked : box12112_2_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram339_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram340_run (by decide +kernel)

private def box12112_2_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram339_right.bind (run row12112Orientation.signs 23 0xb1a4a194b172a152b432a2b1a941432142a5b263b372a152a2b14391b1a5a194b563b263b372b172916265326132))).map Grid.toRows)
private def box12112_2_gram341_run0 : Option (Grid 12) := box12112_2_gram341_run0Rows.map Grid.ofRows
private theorem box12112_2_gram341_run0_eq : (box12112_2_gram339_right.bind (run row12112Orientation.signs 23 0xb1a4a194b172a152b432a2b1a941432142a5b263b372a152a2b14391b1a5a194b563b263b372b172916265326132)) = box12112_2_gram341_run0 := by decide +kernel

private theorem box12112_2_gram341_run : box12112_2_gram339_right.bind (run row12112Orientation.signs 23 0xb1a4a194b172a152b432a2b1a941432142a5b263b372a152a2b14391b1a5a194b563b263b372b172916265326132) = box12112_2_gram341_run0 :=
  box12112_2_gram341_run0_eq

def box12112_2_gram341 : Tree 12 := .close 23 0xb1a4a194b172a152b432a2b1a941432142a5b263b372a152a2b14391b1a5a194b563b263b372b172916265326132
private theorem box12112_2_gram341_checked : box12112_2_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram339_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram341_run (by decide +kernel)

def box12112_2_gram339 : Tree 12 := .split 8 0xb263b372b263b372b263b3727285b263 3 6 (70909319857051) box12112_2_gram340 box12112_2_gram341
private theorem box12112_2_gram339_checked : box12112_2_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram337_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram339_run box12112_2_gram339_left_eq box12112_2_gram339_right_eq box12112_2_gram340_checked box12112_2_gram341_checked

def box12112_2_gram337 : Tree 12 := .split 13 0x42104031869043919071706386539362b1629162906261326032 2 8 (-131743734647875) box12112_2_gram338 box12112_2_gram339
private theorem box12112_2_gram337_checked : box12112_2_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram336_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram337_run box12112_2_gram337_left_eq box12112_2_gram337_right_eq box12112_2_gram338_checked box12112_2_gram339_checked

private def box12112_2_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram336_right.bind (run row12112Orientation.signs 14 0x4031421043914031936243919271b120a194b0639362916261326032))).map Grid.toRows)
private def box12112_2_gram342_run0 : Option (Grid 12) := box12112_2_gram342_run0Rows.map Grid.ofRows
private theorem box12112_2_gram342_run0_eq : (box12112_2_gram336_right.bind (run row12112Orientation.signs 14 0x4031421043914031936243919271b120a194b0639362916261326032)) = box12112_2_gram342_run0 := by decide +kernel

private theorem box12112_2_gram342_run : box12112_2_gram336_right.bind (run row12112Orientation.signs 14 0x4031421043914031936243919271b120a194b0639362916261326032) = box12112_2_gram342_run0 :=
  box12112_2_gram342_run0_eq

private def box12112_2_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram342_run0 0 0 2 8 (-131743734647875) false).map Grid.toRows)
private def box12112_2_gram342_left : Option (Grid 12) := box12112_2_gram342_leftRows.map Grid.ofRows
private theorem box12112_2_gram342_left_eq : splitChild? row12112Orientation.signs box12112_2_gram342_run0 0 0 2 8 (-131743734647875) false = box12112_2_gram342_left := by decide +kernel

private def box12112_2_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram342_run0 0 0 2 8 (-131743734647875) true).map Grid.toRows)
private def box12112_2_gram342_right : Option (Grid 12) := box12112_2_gram342_rightRows.map Grid.ofRows
private theorem box12112_2_gram342_right_eq : splitChild? row12112Orientation.signs box12112_2_gram342_run0 0 0 2 8 (-131743734647875) true = box12112_2_gram342_right := by decide +kernel

private def box12112_2_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram342_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_2_gram343_run0 : Option (Grid 12) := box12112_2_gram343_run0Rows.map Grid.ofRows
private theorem box12112_2_gram343_run0_eq : (box12112_2_gram342_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_2_gram343_run0 := by decide +kernel

private theorem box12112_2_gram343_run : box12112_2_gram342_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_2_gram343_run0 :=
  box12112_2_gram343_run0_eq

def box12112_2_gram343 : Tree 12 := .close 1 0x8032
private theorem box12112_2_gram343_checked : box12112_2_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram343_run (by decide +kernel)

private def box12112_2_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram342_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b362b263b372429664808673b263b37276327285b263))).map Grid.toRows)
private def box12112_2_gram344_run0 : Option (Grid 12) := box12112_2_gram344_run0Rows.map Grid.ofRows
private theorem box12112_2_gram344_run0_eq : (box12112_2_gram342_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b362b263b372429664808673b263b37276327285b263)) = box12112_2_gram344_run0 := by decide +kernel

private theorem box12112_2_gram344_run : box12112_2_gram342_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b362b263b372429664808673b263b37276327285b263) = box12112_2_gram344_run0 :=
  box12112_2_gram344_run0_eq

private def box12112_2_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram344_run0 0 0 3 6 (95169813882844) false).map Grid.toRows)
private def box12112_2_gram344_left : Option (Grid 12) := box12112_2_gram344_leftRows.map Grid.ofRows
private theorem box12112_2_gram344_left_eq : splitChild? row12112Orientation.signs box12112_2_gram344_run0 0 0 3 6 (95169813882844) false = box12112_2_gram344_left := by decide +kernel

private def box12112_2_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram344_run0 0 0 3 6 (95169813882844) true).map Grid.toRows)
private def box12112_2_gram344_right : Option (Grid 12) := box12112_2_gram344_rightRows.map Grid.ofRows
private theorem box12112_2_gram344_right_eq : splitChild? row12112Orientation.signs box12112_2_gram344_run0 0 0 3 6 (95169813882844) true = box12112_2_gram344_right := by decide +kernel

private def box12112_2_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram344_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2b172a152a2b1a25151ba7285b1a47563b2637263b372b172b362a152b432a2b143914296b1a57683b563b263b372b17293629162653261326430))).map Grid.toRows)
private def box12112_2_gram345_run0 : Option (Grid 12) := box12112_2_gram345_run0Rows.map Grid.ofRows
private theorem box12112_2_gram345_run0_eq : (box12112_2_gram344_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2b172a152a2b1a25151ba7285b1a47563b2637263b372b172b362a152b432a2b143914296b1a57683b563b263b372b17293629162653261326430)) = box12112_2_gram345_run0 := by decide +kernel

private theorem box12112_2_gram345_run : box12112_2_gram344_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2b172a152a2b1a25151ba7285b1a47563b2637263b372b172b362a152b432a2b143914296b1a57683b563b263b372b17293629162653261326430) = box12112_2_gram345_run0 :=
  box12112_2_gram345_run0_eq

def box12112_2_gram345 : Tree 12 := .close 31 0xa1b2b1a2b172a152a2b1a25151ba7285b1a47563b2637263b372b172b362a152b432a2b143914296b1a57683b563b263b372b17293629162653261326430
private theorem box12112_2_gram345_checked : box12112_2_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram344_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram345_run (by decide +kernel)

private def box12112_2_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram344_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a4a152b432a2b14391b1a5b563b263b172b3629362916265326132))).map Grid.toRows)
private def box12112_2_gram346_run0 : Option (Grid 12) := box12112_2_gram346_run0Rows.map Grid.ofRows
private theorem box12112_2_gram346_run0_eq : (box12112_2_gram344_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a4a152b432a2b14391b1a5b563b263b172b3629362916265326132)) = box12112_2_gram346_run0 := by decide +kernel

private theorem box12112_2_gram346_run : box12112_2_gram344_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a4a152b432a2b14391b1a5b563b263b172b3629362916265326132) = box12112_2_gram346_run0 :=
  box12112_2_gram346_run0_eq

def box12112_2_gram346 : Tree 12 := .close 19 0xb1a2a152a2b1a25151bab1a4a152b432a2b14391b1a5b563b263b172b3629362916265326132
private theorem box12112_2_gram346_checked : box12112_2_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram344_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram346_run (by decide +kernel)

def box12112_2_gram344 : Tree 12 := .split 19 0xb263b372b362b263b372b362b263b372b362b263b372429664808673b263b37276327285b263 3 6 (95169813882844) box12112_2_gram345 box12112_2_gram346
private theorem box12112_2_gram344_checked : box12112_2_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram342_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram344_run box12112_2_gram344_left_eq box12112_2_gram344_right_eq box12112_2_gram345_checked box12112_2_gram346_checked

def box12112_2_gram342 : Tree 12 := .split 14 0x4031421043914031936243919271b120a194b0639362916261326032 2 8 (-131743734647875) box12112_2_gram343 box12112_2_gram344
private theorem box12112_2_gram342_checked : box12112_2_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram342_run box12112_2_gram342_left_eq box12112_2_gram342_right_eq box12112_2_gram343_checked box12112_2_gram344_checked

def box12112_2_gram336 : Tree 12 := .split 6 0x752151329271516265326132 3 6 (83039566869948) box12112_2_gram337 box12112_2_gram342
private theorem box12112_2_gram336_checked : box12112_2_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram336_run box12112_2_gram336_left_eq box12112_2_gram336_right_eq box12112_2_gram337_checked box12112_2_gram342_checked

def box12112_2_gram324 : Tree 12 := .split 17 0x91728231213032107283213032102130321021303210613021303210603272302130 3 6 (58779072844155) box12112_2_gram325 box12112_2_gram336
theorem box12112_2_gram324_checked : box12112_2_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram252_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram324_run box12112_2_gram324_left_eq box12112_2_gram324_right_eq box12112_2_gram325_checked box12112_2_gram336_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
