module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.Bounds

/-! # Gram checks for row 11439 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_10_gram68_run : box11439_10_gram2_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram2_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram2_right

private def box11439_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram2_right 0 0 0 5 (113523452323222) false).map Grid.toRows)
private def box11439_10_gram68_left : Option (Grid 12) := box11439_10_gram68_leftRows.map Grid.ofRows
private theorem box11439_10_gram68_left_eq : splitChild? row11439Orientation.signs box11439_10_gram2_right 0 0 0 5 (113523452323222) false = box11439_10_gram68_left := by decide +kernel

private def box11439_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram2_right 0 0 0 5 (113523452323222) true).map Grid.toRows)
private def box11439_10_gram68_right : Option (Grid 12) := box11439_10_gram68_rightRows.map Grid.ofRows
private theorem box11439_10_gram68_right_eq : splitChild? row11439Orientation.signs box11439_10_gram2_right 0 0 0 5 (113523452323222) true = box11439_10_gram68_right := by decide +kernel

private theorem box11439_10_gram69_run : box11439_10_gram68_left.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram68_left :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram68_left

private def box11439_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram68_left 0 0 3 5 (-70267208676881) false).map Grid.toRows)
private def box11439_10_gram69_left : Option (Grid 12) := box11439_10_gram69_leftRows.map Grid.ofRows
private theorem box11439_10_gram69_left_eq : splitChild? row11439Orientation.signs box11439_10_gram68_left 0 0 3 5 (-70267208676881) false = box11439_10_gram69_left := by decide +kernel

private def box11439_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram68_left 0 0 3 5 (-70267208676881) true).map Grid.toRows)
private def box11439_10_gram69_right : Option (Grid 12) := box11439_10_gram69_rightRows.map Grid.ofRows
private theorem box11439_10_gram69_right_eq : splitChild? row11439Orientation.signs box11439_10_gram68_left 0 0 3 5 (-70267208676881) true = box11439_10_gram69_right := by decide +kernel

private def box11439_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram69_left.bind (run row11439Orientation.signs 1 0x4253))).map Grid.toRows)
private def box11439_10_gram70_run0 : Option (Grid 12) := box11439_10_gram70_run0Rows.map Grid.ofRows
private theorem box11439_10_gram70_run0_eq : (box11439_10_gram69_left.bind (run row11439Orientation.signs 1 0x4253)) = box11439_10_gram70_run0 := by decide +kernel

private theorem box11439_10_gram70_run : box11439_10_gram69_left.bind (run row11439Orientation.signs 1 0x4253) = box11439_10_gram70_run0 :=
  box11439_10_gram70_run0_eq

private def box11439_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram70_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box11439_10_gram70_left : Option (Grid 12) := box11439_10_gram70_leftRows.map Grid.ofRows
private theorem box11439_10_gram70_left_eq : splitChild? row11439Orientation.signs box11439_10_gram70_run0 0 0 3 10 (-70267208676881) false = box11439_10_gram70_left := by decide +kernel

private def box11439_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram70_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box11439_10_gram70_right : Option (Grid 12) := box11439_10_gram70_rightRows.map Grid.ofRows
private theorem box11439_10_gram70_right_eq : splitChild? row11439Orientation.signs box11439_10_gram70_run0 0 0 3 10 (-70267208676881) true = box11439_10_gram70_right := by decide +kernel

private def box11439_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram70_left.bind (run row11439Orientation.signs 3 0xa27585a3a753))).map Grid.toRows)
private def box11439_10_gram71_run0 : Option (Grid 12) := box11439_10_gram71_run0Rows.map Grid.ofRows
private theorem box11439_10_gram71_run0_eq : (box11439_10_gram70_left.bind (run row11439Orientation.signs 3 0xa27585a3a753)) = box11439_10_gram71_run0 := by decide +kernel

private theorem box11439_10_gram71_run : box11439_10_gram70_left.bind (run row11439Orientation.signs 3 0xa27585a3a753) = box11439_10_gram71_run0 :=
  box11439_10_gram71_run0_eq

private def box11439_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram71_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box11439_10_gram71_left : Option (Grid 12) := box11439_10_gram71_leftRows.map Grid.ofRows
private theorem box11439_10_gram71_left_eq : splitChild? row11439Orientation.signs box11439_10_gram71_run0 0 0 0 5 (68964585593736) false = box11439_10_gram71_left := by decide +kernel

private def box11439_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram71_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box11439_10_gram71_right : Option (Grid 12) := box11439_10_gram71_rightRows.map Grid.ofRows
private theorem box11439_10_gram71_right_eq : splitChild? row11439Orientation.signs box11439_10_gram71_run0 0 0 0 5 (68964585593736) true = box11439_10_gram71_right := by decide +kernel

private def box11439_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram71_left.bind (run row11439Orientation.signs 28 0xa372a73272a1a2713241a72143212130432032a5a183a352a152a27140218150213051203210a183a1528150213051203210213032102150))).map Grid.toRows)
private def box11439_10_gram72_run0 : Option (Grid 12) := box11439_10_gram72_run0Rows.map Grid.ofRows
private theorem box11439_10_gram72_run0_eq : (box11439_10_gram71_left.bind (run row11439Orientation.signs 28 0xa372a73272a1a2713241a72143212130432032a5a183a352a152a27140218150213051203210a183a1528150213051203210213032102150)) = box11439_10_gram72_run0 := by decide +kernel

private theorem box11439_10_gram72_run : box11439_10_gram71_left.bind (run row11439Orientation.signs 28 0xa372a73272a1a2713241a72143212130432032a5a183a352a152a27140218150213051203210a183a1528150213051203210213032102150) = box11439_10_gram72_run0 :=
  box11439_10_gram72_run0_eq

def box11439_10_gram72 : Tree 12 := .close 28 0xa372a73272a1a2713241a72143212130432032a5a183a352a152a27140218150213051203210a183a1528150213051203210213032102150
private theorem box11439_10_gram72_checked : box11439_10_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram71_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram72_run (by decide +kernel)

private def box11439_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram71_right.bind (run row11439Orientation.signs 4 0x4031435040314350))).map Grid.toRows)
private def box11439_10_gram73_run0 : Option (Grid 12) := box11439_10_gram73_run0Rows.map Grid.ofRows
private theorem box11439_10_gram73_run0_eq : (box11439_10_gram71_right.bind (run row11439Orientation.signs 4 0x4031435040314350)) = box11439_10_gram73_run0 := by decide +kernel

private theorem box11439_10_gram73_run : box11439_10_gram71_right.bind (run row11439Orientation.signs 4 0x4031435040314350) = box11439_10_gram73_run0 :=
  box11439_10_gram73_run0_eq

private def box11439_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram73_run0 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box11439_10_gram73_left : Option (Grid 12) := box11439_10_gram73_leftRows.map Grid.ofRows
private theorem box11439_10_gram73_left_eq : splitChild? row11439Orientation.signs box11439_10_gram73_run0 0 0 3 5 (-93197953583197) false = box11439_10_gram73_left := by decide +kernel

private def box11439_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram73_run0 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box11439_10_gram73_right : Option (Grid 12) := box11439_10_gram73_rightRows.map Grid.ofRows
private theorem box11439_10_gram73_right_eq : splitChild? row11439Orientation.signs box11439_10_gram73_run0 0 0 3 5 (-93197953583197) true = box11439_10_gram73_right := by decide +kernel

private def box11439_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram73_left.bind (run row11439Orientation.signs 23 0x432032a540a34253a043a052a2714031425021304310321021a7a075a154a1838173a75387534053403143505130))).map Grid.toRows)
private def box11439_10_gram74_run0 : Option (Grid 12) := box11439_10_gram74_run0Rows.map Grid.ofRows
private theorem box11439_10_gram74_run0_eq : (box11439_10_gram73_left.bind (run row11439Orientation.signs 23 0x432032a540a34253a043a052a2714031425021304310321021a7a075a154a1838173a75387534053403143505130)) = box11439_10_gram74_run0 := by decide +kernel

private theorem box11439_10_gram74_run : box11439_10_gram73_left.bind (run row11439Orientation.signs 23 0x432032a540a34253a043a052a2714031425021304310321021a7a075a154a1838173a75387534053403143505130) = box11439_10_gram74_run0 :=
  box11439_10_gram74_run0_eq

def box11439_10_gram74 : Tree 12 := .close 23 0x432032a540a34253a043a052a2714031425021304310321021a7a075a154a1838173a75387534053403143505130
private theorem box11439_10_gram74_checked : box11439_10_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram74_run (by decide +kernel)

private def box11439_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram73_right.bind (run row11439Orientation.signs 32 0xa180a1708170a13070a3a183a073a052a271a780a180817070a5708380738753a052a27185a02130a183a0733270817070838073875385a0a0737083875385a0a07370a570838753a052a27585a3a753))).map Grid.toRows)
private def box11439_10_gram75_run0 : Option (Grid 12) := box11439_10_gram75_run0Rows.map Grid.ofRows
private theorem box11439_10_gram75_run0_eq : (box11439_10_gram73_right.bind (run row11439Orientation.signs 32 0xa180a1708170a13070a3a183a073a052a271a780a180817070a5708380738753a052a27185a02130a183a0733270817070838073875385a0a0737083875385a0a07370a570838753a052a27585a3a753)) = box11439_10_gram75_run0 := by decide +kernel

private def box11439_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram75_run0.bind (run row11439Orientation.signs 8 0xa180a1708170a13070a3a183a073a052))).map Grid.toRows)
private def box11439_10_gram75_run32 : Option (Grid 12) := box11439_10_gram75_run32Rows.map Grid.ofRows
private theorem box11439_10_gram75_run32_eq : (box11439_10_gram75_run0.bind (run row11439Orientation.signs 8 0xa180a1708170a13070a3a183a073a052)) = box11439_10_gram75_run32 := by decide +kernel

private theorem box11439_10_gram75_run : box11439_10_gram73_right.bind (run row11439Orientation.signs 40 0xa180a1708170a13070a3a183a073a052a271a780a180817070a5708380738753a052a27185a02130a183a0733270817070838073875385a0a0737083875385a0a07370a570838753a052a27585a3a753) = box11439_10_gram75_run32 :=
  run_from_eq row11439Orientation.signs 32 8 0xa180a1708170a13070a3a183a073a052a271a780a180817070a5708380738753a052a27185a02130a183a0733270817070838073875385a0a0737083875385a0a07370a570838753a052a27585a3a753 box11439_10_gram75_run0_eq (box11439_10_gram75_run32_eq)

def box11439_10_gram75 : Tree 12 := .close 40 0xa180a1708170a13070a3a183a073a052a271a780a180817070a5708380738753a052a27185a02130a183a0733270817070838073875385a0a0737083875385a0a07370a570838753a052a27585a3a753
private theorem box11439_10_gram75_checked : box11439_10_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram75_run (by decide +kernel)

def box11439_10_gram73 : Tree 12 := .split 4 0x4031435040314350 3 5 (-93197953583197) box11439_10_gram74 box11439_10_gram75
private theorem box11439_10_gram73_checked : box11439_10_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram73_run box11439_10_gram73_left_eq box11439_10_gram73_right_eq box11439_10_gram74_checked box11439_10_gram75_checked

def box11439_10_gram71 : Tree 12 := .split 3 0xa27585a3a753 0 5 (68964585593736) box11439_10_gram72 box11439_10_gram73
private theorem box11439_10_gram71_checked : box11439_10_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram71_run box11439_10_gram71_left_eq box11439_10_gram71_right_eq box11439_10_gram72_checked box11439_10_gram73_checked

private def box11439_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram70_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753))).map Grid.toRows)
private def box11439_10_gram76_run0 : Option (Grid 12) := box11439_10_gram76_run0Rows.map Grid.ofRows
private theorem box11439_10_gram76_run0_eq : (box11439_10_gram70_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753)) = box11439_10_gram76_run0 := by decide +kernel

private theorem box11439_10_gram76_run : box11439_10_gram70_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753) = box11439_10_gram76_run0 :=
  box11439_10_gram76_run0_eq

private def box11439_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram76_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box11439_10_gram76_left : Option (Grid 12) := box11439_10_gram76_leftRows.map Grid.ofRows
private theorem box11439_10_gram76_left_eq : splitChild? row11439Orientation.signs box11439_10_gram76_run0 0 0 0 5 (68964585593736) false = box11439_10_gram76_left := by decide +kernel

private def box11439_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram76_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box11439_10_gram76_right : Option (Grid 12) := box11439_10_gram76_rightRows.map Grid.ofRows
private theorem box11439_10_gram76_right_eq : splitChild? row11439Orientation.signs box11439_10_gram76_run0 0 0 0 5 (68964585593736) true = box11439_10_gram76_right := by decide +kernel

private def box11439_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram76_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150))).map Grid.toRows)
private def box11439_10_gram77_run0 : Option (Grid 12) := box11439_10_gram77_run0Rows.map Grid.ofRows
private theorem box11439_10_gram77_run0_eq : (box11439_10_gram76_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150)) = box11439_10_gram77_run0 := by decide +kernel

private theorem box11439_10_gram77_run : box11439_10_gram76_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150) = box11439_10_gram77_run0 :=
  box11439_10_gram77_run0_eq

def box11439_10_gram77 : Tree 12 := .close 5 0x312032a5a24332102150
private theorem box11439_10_gram77_checked : box11439_10_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram77_run (by decide +kernel)

private def box11439_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram76_right.bind (run row11439Orientation.signs 2 0x40a3a052))).map Grid.toRows)
private def box11439_10_gram78_run0 : Option (Grid 12) := box11439_10_gram78_run0Rows.map Grid.ofRows
private theorem box11439_10_gram78_run0_eq : (box11439_10_gram76_right.bind (run row11439Orientation.signs 2 0x40a3a052)) = box11439_10_gram78_run0 := by decide +kernel

private theorem box11439_10_gram78_run : box11439_10_gram76_right.bind (run row11439Orientation.signs 2 0x40a3a052) = box11439_10_gram78_run0 :=
  box11439_10_gram78_run0_eq

def box11439_10_gram78 : Tree 12 := .close 2 0x40a3a052
private theorem box11439_10_gram78_checked : box11439_10_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram78_run (by decide +kernel)

def box11439_10_gram76 : Tree 12 := .split 6 0xa043403143a5a275a083a753 0 5 (68964585593736) box11439_10_gram77 box11439_10_gram78
private theorem box11439_10_gram76_checked : box11439_10_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram70_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram76_run box11439_10_gram76_left_eq box11439_10_gram76_right_eq box11439_10_gram77_checked box11439_10_gram78_checked

def box11439_10_gram70 : Tree 12 := .split 1 0x4253 3 10 (-70267208676881) box11439_10_gram71 box11439_10_gram76
private theorem box11439_10_gram70_checked : box11439_10_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram69_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram70_run box11439_10_gram70_left_eq box11439_10_gram70_right_eq box11439_10_gram71_checked box11439_10_gram76_checked

private theorem box11439_10_gram79_run : box11439_10_gram69_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram69_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram69_right

private def box11439_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram69_right 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box11439_10_gram79_left : Option (Grid 12) := box11439_10_gram79_leftRows.map Grid.ofRows
private theorem box11439_10_gram79_left_eq : splitChild? row11439Orientation.signs box11439_10_gram69_right 0 0 3 10 (-70267208676881) false = box11439_10_gram79_left := by decide +kernel

private def box11439_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram69_right 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box11439_10_gram79_right : Option (Grid 12) := box11439_10_gram79_rightRows.map Grid.ofRows
private theorem box11439_10_gram79_right_eq : splitChild? row11439Orientation.signs box11439_10_gram69_right 0 0 3 10 (-70267208676881) true = box11439_10_gram79_right := by decide +kernel

private theorem box11439_10_gram80_run : box11439_10_gram79_left.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram79_left :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram79_left

private def box11439_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram79_left 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box11439_10_gram80_left : Option (Grid 12) := box11439_10_gram80_leftRows.map Grid.ofRows
private theorem box11439_10_gram80_left_eq : splitChild? row11439Orientation.signs box11439_10_gram79_left 0 0 0 5 (68964585593736) false = box11439_10_gram80_left := by decide +kernel

private def box11439_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram79_left 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box11439_10_gram80_right : Option (Grid 12) := box11439_10_gram80_rightRows.map Grid.ofRows
private theorem box11439_10_gram80_right_eq : splitChild? row11439Orientation.signs box11439_10_gram79_left 0 0 0 5 (68964585593736) true = box11439_10_gram80_right := by decide +kernel

private def box11439_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram80_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_10_gram81_run0 : Option (Grid 12) := box11439_10_gram81_run0Rows.map Grid.ofRows
private theorem box11439_10_gram81_run0_eq : (box11439_10_gram80_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_10_gram81_run0 := by decide +kernel

private theorem box11439_10_gram81_run : box11439_10_gram80_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_10_gram81_run0 :=
  box11439_10_gram81_run0_eq

def box11439_10_gram81 : Tree 12 := .close 3 0x312021505130
private theorem box11439_10_gram81_checked : box11439_10_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram81_run (by decide +kernel)

private def box11439_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram80_right.bind (run row11439Orientation.signs 4 0x2130321021505130))).map Grid.toRows)
private def box11439_10_gram82_run0 : Option (Grid 12) := box11439_10_gram82_run0Rows.map Grid.ofRows
private theorem box11439_10_gram82_run0_eq : (box11439_10_gram80_right.bind (run row11439Orientation.signs 4 0x2130321021505130)) = box11439_10_gram82_run0 := by decide +kernel

private theorem box11439_10_gram82_run : box11439_10_gram80_right.bind (run row11439Orientation.signs 4 0x2130321021505130) = box11439_10_gram82_run0 :=
  box11439_10_gram82_run0_eq

private def box11439_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram82_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box11439_10_gram82_left : Option (Grid 12) := box11439_10_gram82_leftRows.map Grid.ofRows
private theorem box11439_10_gram82_left_eq : splitChild? row11439Orientation.signs box11439_10_gram82_run0 0 0 3 5 (-47336463770566) false = box11439_10_gram82_left := by decide +kernel

private def box11439_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram82_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box11439_10_gram82_right : Option (Grid 12) := box11439_10_gram82_rightRows.map Grid.ofRows
private theorem box11439_10_gram82_right_eq : splitChild? row11439Orientation.signs box11439_10_gram82_run0 0 0 3 5 (-47336463770566) true = box11439_10_gram82_right := by decide +kernel

private def box11439_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram82_left.bind (run row11439Orientation.signs 1 0x7053))).map Grid.toRows)
private def box11439_10_gram83_run0 : Option (Grid 12) := box11439_10_gram83_run0Rows.map Grid.ofRows
private theorem box11439_10_gram83_run0_eq : (box11439_10_gram82_left.bind (run row11439Orientation.signs 1 0x7053)) = box11439_10_gram83_run0 := by decide +kernel

private theorem box11439_10_gram83_run : box11439_10_gram82_left.bind (run row11439Orientation.signs 1 0x7053) = box11439_10_gram83_run0 :=
  box11439_10_gram83_run0_eq

private def box11439_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram83_run0 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box11439_10_gram83_left : Option (Grid 12) := box11439_10_gram83_leftRows.map Grid.ofRows
private theorem box11439_10_gram83_left_eq : splitChild? row11439Orientation.signs box11439_10_gram83_run0 0 0 3 10 (-93197953583197) false = box11439_10_gram83_left := by decide +kernel

private def box11439_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram83_run0 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box11439_10_gram83_right : Option (Grid 12) := box11439_10_gram83_rightRows.map Grid.ofRows
private theorem box11439_10_gram83_right_eq : splitChild? row11439Orientation.signs box11439_10_gram83_run0 0 0 3 10 (-93197953583197) true = box11439_10_gram83_right := by decide +kernel

private def box11439_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram83_left.bind (run row11439Orientation.signs 5 0xa0737083875385a3a753))).map Grid.toRows)
private def box11439_10_gram84_run0 : Option (Grid 12) := box11439_10_gram84_run0Rows.map Grid.ofRows
private theorem box11439_10_gram84_run0_eq : (box11439_10_gram83_left.bind (run row11439Orientation.signs 5 0xa0737083875385a3a753)) = box11439_10_gram84_run0 := by decide +kernel

private theorem box11439_10_gram84_run : box11439_10_gram83_left.bind (run row11439Orientation.signs 5 0xa0737083875385a3a753) = box11439_10_gram84_run0 :=
  box11439_10_gram84_run0_eq

private def box11439_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram84_run0 0 0 0 5 (91244018958479) false).map Grid.toRows)
private def box11439_10_gram84_left : Option (Grid 12) := box11439_10_gram84_leftRows.map Grid.ofRows
private theorem box11439_10_gram84_left_eq : splitChild? row11439Orientation.signs box11439_10_gram84_run0 0 0 0 5 (91244018958479) false = box11439_10_gram84_left := by decide +kernel

private def box11439_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram84_run0 0 0 0 5 (91244018958479) true).map Grid.toRows)
private def box11439_10_gram84_right : Option (Grid 12) := box11439_10_gram84_rightRows.map Grid.ofRows
private theorem box11439_10_gram84_right_eq : splitChild? row11439Orientation.signs box11439_10_gram84_run0 0 0 0 5 (91244018958479) true = box11439_10_gram84_right := by decide +kernel

private def box11439_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram84_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130))).map Grid.toRows)
private def box11439_10_gram85_run0 : Option (Grid 12) := box11439_10_gram85_run0Rows.map Grid.ofRows
private theorem box11439_10_gram85_run0_eq : (box11439_10_gram84_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130)) = box11439_10_gram85_run0 := by decide +kernel

private theorem box11439_10_gram85_run : box11439_10_gram84_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130) = box11439_10_gram85_run0 :=
  box11439_10_gram85_run0_eq

def box11439_10_gram85 : Tree 12 := .close 9 0xa052a27121303210a183a053815021505130
private theorem box11439_10_gram85_checked : box11439_10_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram85_run (by decide +kernel)

private def box11439_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram84_right.bind (run row11439Orientation.signs 8 0xa052a271a150a1835183a05381505130))).map Grid.toRows)
private def box11439_10_gram86_run0 : Option (Grid 12) := box11439_10_gram86_run0Rows.map Grid.ofRows
private theorem box11439_10_gram86_run0_eq : (box11439_10_gram84_right.bind (run row11439Orientation.signs 8 0xa052a271a150a1835183a05381505130)) = box11439_10_gram86_run0 := by decide +kernel

private theorem box11439_10_gram86_run : box11439_10_gram84_right.bind (run row11439Orientation.signs 8 0xa052a271a150a1835183a05381505130) = box11439_10_gram86_run0 :=
  box11439_10_gram86_run0_eq

def box11439_10_gram86 : Tree 12 := .close 8 0xa052a271a150a1835183a05381505130
private theorem box11439_10_gram86_checked : box11439_10_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram86_run (by decide +kernel)

def box11439_10_gram84 : Tree 12 := .split 5 0xa0737083875385a3a753 0 5 (91244018958479) box11439_10_gram85 box11439_10_gram86
private theorem box11439_10_gram84_checked : box11439_10_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram84_run box11439_10_gram84_left_eq box11439_10_gram84_right_eq box11439_10_gram85_checked box11439_10_gram86_checked

private def box11439_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram83_right.bind (run row11439Orientation.signs 20 0x80a5a053a052a271a130a183a073817282302130321070838753a052213082a532a5a27585a3a753))).map Grid.toRows)
private def box11439_10_gram87_run0 : Option (Grid 12) := box11439_10_gram87_run0Rows.map Grid.ofRows
private theorem box11439_10_gram87_run0_eq : (box11439_10_gram83_right.bind (run row11439Orientation.signs 20 0x80a5a053a052a271a130a183a073817282302130321070838753a052213082a532a5a27585a3a753)) = box11439_10_gram87_run0 := by decide +kernel

private theorem box11439_10_gram87_run : box11439_10_gram83_right.bind (run row11439Orientation.signs 20 0x80a5a053a052a271a130a183a073817282302130321070838753a052213082a532a5a27585a3a753) = box11439_10_gram87_run0 :=
  box11439_10_gram87_run0_eq

def box11439_10_gram87 : Tree 12 := .close 20 0x80a5a053a052a271a130a183a073817282302130321070838753a052213082a532a5a27585a3a753
private theorem box11439_10_gram87_checked : box11439_10_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram87_run (by decide +kernel)

def box11439_10_gram83 : Tree 12 := .split 1 0x7053 3 10 (-93197953583197) box11439_10_gram84 box11439_10_gram87
private theorem box11439_10_gram83_checked : box11439_10_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram82_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram83_run box11439_10_gram83_left_eq box11439_10_gram83_right_eq box11439_10_gram84_checked box11439_10_gram87_checked

private def box11439_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram82_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130))).map Grid.toRows)
private def box11439_10_gram88_run0 : Option (Grid 12) := box11439_10_gram88_run0Rows.map Grid.ofRows
private theorem box11439_10_gram88_run0_eq : (box11439_10_gram82_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130)) = box11439_10_gram88_run0 := by decide +kernel

private theorem box11439_10_gram88_run : box11439_10_gram82_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130) = box11439_10_gram88_run0 :=
  box11439_10_gram88_run0_eq

def box11439_10_gram88 : Tree 12 := .close 7 0x312032a5a2733210a75321505130
private theorem box11439_10_gram88_checked : box11439_10_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram82_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram88_run (by decide +kernel)

def box11439_10_gram82 : Tree 12 := .split 4 0x2130321021505130 3 5 (-47336463770566) box11439_10_gram83 box11439_10_gram88
private theorem box11439_10_gram82_checked : box11439_10_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram82_run box11439_10_gram82_left_eq box11439_10_gram82_right_eq box11439_10_gram83_checked box11439_10_gram88_checked

def box11439_10_gram80 : Tree 12 := .split 0 0x0 0 5 (68964585593736) box11439_10_gram81 box11439_10_gram82
private theorem box11439_10_gram80_checked : box11439_10_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram79_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram80_run box11439_10_gram80_left_eq box11439_10_gram80_right_eq box11439_10_gram81_checked box11439_10_gram82_checked

private theorem box11439_10_gram89_run : box11439_10_gram79_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram79_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram79_right

private def box11439_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram79_right 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box11439_10_gram89_left : Option (Grid 12) := box11439_10_gram89_leftRows.map Grid.ofRows
private theorem box11439_10_gram89_left_eq : splitChild? row11439Orientation.signs box11439_10_gram79_right 0 0 0 5 (68964585593736) false = box11439_10_gram89_left := by decide +kernel

private def box11439_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram79_right 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box11439_10_gram89_right : Option (Grid 12) := box11439_10_gram89_rightRows.map Grid.ofRows
private theorem box11439_10_gram89_right_eq : splitChild? row11439Orientation.signs box11439_10_gram79_right 0 0 0 5 (68964585593736) true = box11439_10_gram89_right := by decide +kernel

private def box11439_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram89_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_10_gram90_run0 : Option (Grid 12) := box11439_10_gram90_run0Rows.map Grid.ofRows
private theorem box11439_10_gram90_run0_eq : (box11439_10_gram89_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_10_gram90_run0 := by decide +kernel

private theorem box11439_10_gram90_run : box11439_10_gram89_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_10_gram90_run0 :=
  box11439_10_gram90_run0_eq

def box11439_10_gram90 : Tree 12 := .close 3 0x312021505130
private theorem box11439_10_gram90_checked : box11439_10_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram89_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram90_run (by decide +kernel)

private def box11439_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram89_right.bind (run row11439Orientation.signs 3 0x321021505130))).map Grid.toRows)
private def box11439_10_gram91_run0 : Option (Grid 12) := box11439_10_gram91_run0Rows.map Grid.ofRows
private theorem box11439_10_gram91_run0_eq : (box11439_10_gram89_right.bind (run row11439Orientation.signs 3 0x321021505130)) = box11439_10_gram91_run0 := by decide +kernel

private theorem box11439_10_gram91_run : box11439_10_gram89_right.bind (run row11439Orientation.signs 3 0x321021505130) = box11439_10_gram91_run0 :=
  box11439_10_gram91_run0_eq

private def box11439_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram91_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box11439_10_gram91_left : Option (Grid 12) := box11439_10_gram91_leftRows.map Grid.ofRows
private theorem box11439_10_gram91_left_eq : splitChild? row11439Orientation.signs box11439_10_gram91_run0 0 0 3 5 (-47336463770566) false = box11439_10_gram91_left := by decide +kernel

private def box11439_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram91_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box11439_10_gram91_right : Option (Grid 12) := box11439_10_gram91_rightRows.map Grid.ofRows
private theorem box11439_10_gram91_right_eq : splitChild? row11439Orientation.signs box11439_10_gram91_run0 0 0 3 5 (-47336463770566) true = box11439_10_gram91_right := by decide +kernel

private def box11439_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram91_left.bind (run row11439Orientation.signs 8 0x50323241213043a532a5a275a7534253))).map Grid.toRows)
private def box11439_10_gram92_run0 : Option (Grid 12) := box11439_10_gram92_run0Rows.map Grid.ofRows
private theorem box11439_10_gram92_run0_eq : (box11439_10_gram91_left.bind (run row11439Orientation.signs 8 0x50323241213043a532a5a275a7534253)) = box11439_10_gram92_run0 := by decide +kernel

private theorem box11439_10_gram92_run : box11439_10_gram91_left.bind (run row11439Orientation.signs 8 0x50323241213043a532a5a275a7534253) = box11439_10_gram92_run0 :=
  box11439_10_gram92_run0_eq

def box11439_10_gram92 : Tree 12 := .close 8 0x50323241213043a532a5a275a7534253
private theorem box11439_10_gram92_checked : box11439_10_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram91_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram92_run (by decide +kernel)

private def box11439_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram91_right.bind (run row11439Orientation.signs 7 0x215442a3a2532130321021505130))).map Grid.toRows)
private def box11439_10_gram93_run0 : Option (Grid 12) := box11439_10_gram93_run0Rows.map Grid.ofRows
private theorem box11439_10_gram93_run0_eq : (box11439_10_gram91_right.bind (run row11439Orientation.signs 7 0x215442a3a2532130321021505130)) = box11439_10_gram93_run0 := by decide +kernel

private theorem box11439_10_gram93_run : box11439_10_gram91_right.bind (run row11439Orientation.signs 7 0x215442a3a2532130321021505130) = box11439_10_gram93_run0 :=
  box11439_10_gram93_run0_eq

def box11439_10_gram93 : Tree 12 := .close 7 0x215442a3a2532130321021505130
private theorem box11439_10_gram93_checked : box11439_10_gram93.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram91_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram93_run (by decide +kernel)

def box11439_10_gram91 : Tree 12 := .split 3 0x321021505130 3 5 (-47336463770566) box11439_10_gram92 box11439_10_gram93
private theorem box11439_10_gram91_checked : box11439_10_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram89_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram91_run box11439_10_gram91_left_eq box11439_10_gram91_right_eq box11439_10_gram92_checked box11439_10_gram93_checked

def box11439_10_gram89 : Tree 12 := .split 0 0x0 0 5 (68964585593736) box11439_10_gram90 box11439_10_gram91
private theorem box11439_10_gram89_checked : box11439_10_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram79_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram89_run box11439_10_gram89_left_eq box11439_10_gram89_right_eq box11439_10_gram90_checked box11439_10_gram91_checked

def box11439_10_gram79 : Tree 12 := .split 0 0x0 3 10 (-70267208676881) box11439_10_gram80 box11439_10_gram89
private theorem box11439_10_gram79_checked : box11439_10_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram69_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram79_run box11439_10_gram79_left_eq box11439_10_gram79_right_eq box11439_10_gram80_checked box11439_10_gram89_checked

def box11439_10_gram69 : Tree 12 := .split 0 0x0 3 5 (-70267208676881) box11439_10_gram70 box11439_10_gram79
private theorem box11439_10_gram69_checked : box11439_10_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram69_run box11439_10_gram69_left_eq box11439_10_gram69_right_eq box11439_10_gram70_checked box11439_10_gram79_checked

private theorem box11439_10_gram94_run : box11439_10_gram68_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram68_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram68_right

private def box11439_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram68_right 0 0 3 5 (-70267208676881) false).map Grid.toRows)
private def box11439_10_gram94_left : Option (Grid 12) := box11439_10_gram94_leftRows.map Grid.ofRows
private theorem box11439_10_gram94_left_eq : splitChild? row11439Orientation.signs box11439_10_gram68_right 0 0 3 5 (-70267208676881) false = box11439_10_gram94_left := by decide +kernel

private def box11439_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram68_right 0 0 3 5 (-70267208676881) true).map Grid.toRows)
private def box11439_10_gram94_right : Option (Grid 12) := box11439_10_gram94_rightRows.map Grid.ofRows
private theorem box11439_10_gram94_right_eq : splitChild? row11439Orientation.signs box11439_10_gram68_right 0 0 3 5 (-70267208676881) true = box11439_10_gram94_right := by decide +kernel

private def box11439_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram94_left.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_10_gram95_run0 : Option (Grid 12) := box11439_10_gram95_run0Rows.map Grid.ofRows
private theorem box11439_10_gram95_run0_eq : (box11439_10_gram94_left.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_10_gram95_run0 := by decide +kernel

private theorem box11439_10_gram95_run : box11439_10_gram94_left.bind (run row11439Orientation.signs 2 0x30414053) = box11439_10_gram95_run0 :=
  box11439_10_gram95_run0_eq

def box11439_10_gram95 : Tree 12 := .close 2 0x30414053
private theorem box11439_10_gram95_checked : box11439_10_gram95.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram94_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram95_run (by decide +kernel)

private def box11439_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram94_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_10_gram96_run0 : Option (Grid 12) := box11439_10_gram96_run0Rows.map Grid.ofRows
private theorem box11439_10_gram96_run0_eq : (box11439_10_gram94_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_10_gram96_run0 := by decide +kernel

private theorem box11439_10_gram96_run : box11439_10_gram94_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_10_gram96_run0 :=
  box11439_10_gram96_run0_eq

private def box11439_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram96_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box11439_10_gram96_left : Option (Grid 12) := box11439_10_gram96_leftRows.map Grid.ofRows
private theorem box11439_10_gram96_left_eq : splitChild? row11439Orientation.signs box11439_10_gram96_run0 0 0 3 10 (-70267208676881) false = box11439_10_gram96_left := by decide +kernel

private def box11439_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram96_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box11439_10_gram96_right : Option (Grid 12) := box11439_10_gram96_rightRows.map Grid.ofRows
private theorem box11439_10_gram96_right_eq : splitChild? row11439Orientation.signs box11439_10_gram96_run0 0 0 3 10 (-70267208676881) true = box11439_10_gram96_right := by decide +kernel

private theorem box11439_10_gram97_run : box11439_10_gram96_left.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram96_left :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram96_left

private def box11439_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram96_left 0 0 0 5 (158082319052708) false).map Grid.toRows)
private def box11439_10_gram97_left : Option (Grid 12) := box11439_10_gram97_leftRows.map Grid.ofRows
private theorem box11439_10_gram97_left_eq : splitChild? row11439Orientation.signs box11439_10_gram96_left 0 0 0 5 (158082319052708) false = box11439_10_gram97_left := by decide +kernel

private def box11439_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram96_left 0 0 0 5 (158082319052708) true).map Grid.toRows)
private def box11439_10_gram97_right : Option (Grid 12) := box11439_10_gram97_rightRows.map Grid.ofRows
private theorem box11439_10_gram97_right_eq : splitChild? row11439Orientation.signs box11439_10_gram96_left 0 0 0 5 (158082319052708) true = box11439_10_gram97_right := by decide +kernel

private def box11439_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram97_left.bind (run row11439Orientation.signs 2 0x40314350))).map Grid.toRows)
private def box11439_10_gram98_run0 : Option (Grid 12) := box11439_10_gram98_run0Rows.map Grid.ofRows
private theorem box11439_10_gram98_run0_eq : (box11439_10_gram97_left.bind (run row11439Orientation.signs 2 0x40314350)) = box11439_10_gram98_run0 := by decide +kernel

private theorem box11439_10_gram98_run : box11439_10_gram97_left.bind (run row11439Orientation.signs 2 0x40314350) = box11439_10_gram98_run0 :=
  box11439_10_gram98_run0_eq

private def box11439_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram98_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box11439_10_gram98_left : Option (Grid 12) := box11439_10_gram98_leftRows.map Grid.ofRows
private theorem box11439_10_gram98_left_eq : splitChild? row11439Orientation.signs box11439_10_gram98_run0 0 0 3 5 (-47336463770566) false = box11439_10_gram98_left := by decide +kernel

private def box11439_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram98_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box11439_10_gram98_right : Option (Grid 12) := box11439_10_gram98_rightRows.map Grid.ofRows
private theorem box11439_10_gram98_right_eq : splitChild? row11439Orientation.signs box11439_10_gram98_run0 0 0 3 5 (-47336463770566) true = box11439_10_gram98_right := by decide +kernel

private def box11439_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram98_left.bind (run row11439Orientation.signs 18 0x432032a54253a243403142503240431032a5a24340313270425043107053405340314350))).map Grid.toRows)
private def box11439_10_gram99_run0 : Option (Grid 12) := box11439_10_gram99_run0Rows.map Grid.ofRows
private theorem box11439_10_gram99_run0_eq : (box11439_10_gram98_left.bind (run row11439Orientation.signs 18 0x432032a54253a243403142503240431032a5a24340313270425043107053405340314350)) = box11439_10_gram99_run0 := by decide +kernel

private theorem box11439_10_gram99_run : box11439_10_gram98_left.bind (run row11439Orientation.signs 18 0x432032a54253a243403142503240431032a5a24340313270425043107053405340314350) = box11439_10_gram99_run0 :=
  box11439_10_gram99_run0_eq

def box11439_10_gram99 : Tree 12 := .close 18 0x432032a54253a243403142503240431032a5a24340313270425043107053405340314350
private theorem box11439_10_gram99_checked : box11439_10_gram99.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram99_run (by decide +kernel)

private def box11439_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram98_right.bind (run row11439Orientation.signs 18 0x425040314350403143504031435040314350403132704350a27676a5a753705340314350))).map Grid.toRows)
private def box11439_10_gram100_run0 : Option (Grid 12) := box11439_10_gram100_run0Rows.map Grid.ofRows
private theorem box11439_10_gram100_run0_eq : (box11439_10_gram98_right.bind (run row11439Orientation.signs 18 0x425040314350403143504031435040314350403132704350a27676a5a753705340314350)) = box11439_10_gram100_run0 := by decide +kernel

private theorem box11439_10_gram100_run : box11439_10_gram98_right.bind (run row11439Orientation.signs 18 0x425040314350403143504031435040314350403132704350a27676a5a753705340314350) = box11439_10_gram100_run0 :=
  box11439_10_gram100_run0_eq

private def box11439_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram100_run0 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box11439_10_gram100_left : Option (Grid 12) := box11439_10_gram100_leftRows.map Grid.ofRows
private theorem box11439_10_gram100_left_eq : splitChild? row11439Orientation.signs box11439_10_gram100_run0 0 0 3 10 (-93197953583197) false = box11439_10_gram100_left := by decide +kernel

private def box11439_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram100_run0 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box11439_10_gram100_right : Option (Grid 12) := box11439_10_gram100_rightRows.map Grid.ofRows
private theorem box11439_10_gram100_right_eq : splitChild? row11439Orientation.signs box11439_10_gram100_run0 0 0 3 10 (-93197953583197) true = box11439_10_gram100_right := by decide +kernel

private def box11439_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram100_left.bind (run row11439Orientation.signs 8 0xa35232412130432032a5a27676a5a753))).map Grid.toRows)
private def box11439_10_gram101_run0 : Option (Grid 12) := box11439_10_gram101_run0Rows.map Grid.ofRows
private theorem box11439_10_gram101_run0_eq : (box11439_10_gram100_left.bind (run row11439Orientation.signs 8 0xa35232412130432032a5a27676a5a753)) = box11439_10_gram101_run0 := by decide +kernel

private theorem box11439_10_gram101_run : box11439_10_gram100_left.bind (run row11439Orientation.signs 8 0xa35232412130432032a5a27676a5a753) = box11439_10_gram101_run0 :=
  box11439_10_gram101_run0_eq

def box11439_10_gram101 : Tree 12 := .close 8 0xa35232412130432032a5a27676a5a753
private theorem box11439_10_gram101_checked : box11439_10_gram101.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram100_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram101_run (by decide +kernel)

private def box11439_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram100_right.bind (run row11439Orientation.signs 14 0x32414321213032a5a27332412130432032a54253a27676a532a5a753))).map Grid.toRows)
private def box11439_10_gram102_run0 : Option (Grid 12) := box11439_10_gram102_run0Rows.map Grid.ofRows
private theorem box11439_10_gram102_run0_eq : (box11439_10_gram100_right.bind (run row11439Orientation.signs 14 0x32414321213032a5a27332412130432032a54253a27676a532a5a753)) = box11439_10_gram102_run0 := by decide +kernel

private theorem box11439_10_gram102_run : box11439_10_gram100_right.bind (run row11439Orientation.signs 14 0x32414321213032a5a27332412130432032a54253a27676a532a5a753) = box11439_10_gram102_run0 :=
  box11439_10_gram102_run0_eq

def box11439_10_gram102 : Tree 12 := .close 14 0x32414321213032a5a27332412130432032a54253a27676a532a5a753
private theorem box11439_10_gram102_checked : box11439_10_gram102.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram100_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram102_run (by decide +kernel)

def box11439_10_gram100 : Tree 12 := .split 18 0x425040314350403143504031435040314350403132704350a27676a5a753705340314350 3 10 (-93197953583197) box11439_10_gram101 box11439_10_gram102
private theorem box11439_10_gram100_checked : box11439_10_gram100.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram98_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram100_run box11439_10_gram100_left_eq box11439_10_gram100_right_eq box11439_10_gram101_checked box11439_10_gram102_checked

def box11439_10_gram98 : Tree 12 := .split 2 0x40314350 3 5 (-47336463770566) box11439_10_gram99 box11439_10_gram100
private theorem box11439_10_gram98_checked : box11439_10_gram98.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram97_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram98_run box11439_10_gram98_left_eq box11439_10_gram98_right_eq box11439_10_gram99_checked box11439_10_gram100_checked

private def box11439_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram97_right.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_10_gram103_run0 : Option (Grid 12) := box11439_10_gram103_run0Rows.map Grid.ofRows
private theorem box11439_10_gram103_run0_eq : (box11439_10_gram97_right.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_10_gram103_run0 := by decide +kernel

private theorem box11439_10_gram103_run : box11439_10_gram97_right.bind (run row11439Orientation.signs 2 0x30414053) = box11439_10_gram103_run0 :=
  box11439_10_gram103_run0_eq

def box11439_10_gram103 : Tree 12 := .close 2 0x30414053
private theorem box11439_10_gram103_checked : box11439_10_gram103.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram97_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram103_run (by decide +kernel)

def box11439_10_gram97 : Tree 12 := .split 0 0x0 0 5 (158082319052708) box11439_10_gram98 box11439_10_gram103
private theorem box11439_10_gram97_checked : box11439_10_gram97.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram96_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram97_run box11439_10_gram97_left_eq box11439_10_gram97_right_eq box11439_10_gram98_checked box11439_10_gram103_checked

private theorem box11439_10_gram104_run : box11439_10_gram96_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram96_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram96_right

private def box11439_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram96_right 0 0 0 5 (158082319052708) false).map Grid.toRows)
private def box11439_10_gram104_left : Option (Grid 12) := box11439_10_gram104_leftRows.map Grid.ofRows
private theorem box11439_10_gram104_left_eq : splitChild? row11439Orientation.signs box11439_10_gram96_right 0 0 0 5 (158082319052708) false = box11439_10_gram104_left := by decide +kernel

private def box11439_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram96_right 0 0 0 5 (158082319052708) true).map Grid.toRows)
private def box11439_10_gram104_right : Option (Grid 12) := box11439_10_gram104_rightRows.map Grid.ofRows
private theorem box11439_10_gram104_right_eq : splitChild? row11439Orientation.signs box11439_10_gram96_right 0 0 0 5 (158082319052708) true = box11439_10_gram104_right := by decide +kernel

private def box11439_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram104_left.bind (run row11439Orientation.signs 4 0x4031435040314350))).map Grid.toRows)
private def box11439_10_gram105_run0 : Option (Grid 12) := box11439_10_gram105_run0Rows.map Grid.ofRows
private theorem box11439_10_gram105_run0_eq : (box11439_10_gram104_left.bind (run row11439Orientation.signs 4 0x4031435040314350)) = box11439_10_gram105_run0 := by decide +kernel

private theorem box11439_10_gram105_run : box11439_10_gram104_left.bind (run row11439Orientation.signs 4 0x4031435040314350) = box11439_10_gram105_run0 :=
  box11439_10_gram105_run0_eq

private def box11439_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram105_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box11439_10_gram105_left : Option (Grid 12) := box11439_10_gram105_leftRows.map Grid.ofRows
private theorem box11439_10_gram105_left_eq : splitChild? row11439Orientation.signs box11439_10_gram105_run0 0 0 3 5 (-47336463770566) false = box11439_10_gram105_left := by decide +kernel

private def box11439_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram105_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box11439_10_gram105_right : Option (Grid 12) := box11439_10_gram105_rightRows.map Grid.ofRows
private theorem box11439_10_gram105_right_eq : splitChild? row11439Orientation.signs box11439_10_gram105_run0 0 0 3 5 (-47336463770566) true = box11439_10_gram105_right := by decide +kernel

private def box11439_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram105_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350))).map Grid.toRows)
private def box11439_10_gram106_run0 : Option (Grid 12) := box11439_10_gram106_run0Rows.map Grid.ofRows
private theorem box11439_10_gram106_run0_eq : (box11439_10_gram105_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350)) = box11439_10_gram106_run0 := by decide +kernel

private theorem box11439_10_gram106_run : box11439_10_gram105_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350) = box11439_10_gram106_run0 :=
  box11439_10_gram106_run0_eq

def box11439_10_gram106 : Tree 12 := .close 12 0xa432324142502130431032a5a275a7534253405340314350
private theorem box11439_10_gram106_checked : box11439_10_gram106.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram106_run (by decide +kernel)

private def box11439_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram105_right.bind (run row11439Orientation.signs 9 0x425040314350403132704350705340314350))).map Grid.toRows)
private def box11439_10_gram107_run0 : Option (Grid 12) := box11439_10_gram107_run0Rows.map Grid.ofRows
private theorem box11439_10_gram107_run0_eq : (box11439_10_gram105_right.bind (run row11439Orientation.signs 9 0x425040314350403132704350705340314350)) = box11439_10_gram107_run0 := by decide +kernel

private theorem box11439_10_gram107_run : box11439_10_gram105_right.bind (run row11439Orientation.signs 9 0x425040314350403132704350705340314350) = box11439_10_gram107_run0 :=
  box11439_10_gram107_run0_eq

private def box11439_10_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram107_run0 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box11439_10_gram107_left : Option (Grid 12) := box11439_10_gram107_leftRows.map Grid.ofRows
private theorem box11439_10_gram107_left_eq : splitChild? row11439Orientation.signs box11439_10_gram107_run0 0 0 3 10 (-47336463770566) false = box11439_10_gram107_left := by decide +kernel

private def box11439_10_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram107_run0 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box11439_10_gram107_right : Option (Grid 12) := box11439_10_gram107_rightRows.map Grid.ofRows
private theorem box11439_10_gram107_right_eq : splitChild? row11439Orientation.signs box11439_10_gram107_run0 0 0 3 10 (-47336463770566) true = box11439_10_gram107_right := by decide +kernel

private def box11439_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram107_left.bind (run row11439Orientation.signs 7 0x51834031817043a587a385a3a753))).map Grid.toRows)
private def box11439_10_gram108_run0 : Option (Grid 12) := box11439_10_gram108_run0Rows.map Grid.ofRows
private theorem box11439_10_gram108_run0_eq : (box11439_10_gram107_left.bind (run row11439Orientation.signs 7 0x51834031817043a587a385a3a753)) = box11439_10_gram108_run0 := by decide +kernel

private theorem box11439_10_gram108_run : box11439_10_gram107_left.bind (run row11439Orientation.signs 7 0x51834031817043a587a385a3a753) = box11439_10_gram108_run0 :=
  box11439_10_gram108_run0_eq

private def box11439_10_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram108_run0 0 0 0 5 (135802885687965) false).map Grid.toRows)
private def box11439_10_gram108_left : Option (Grid 12) := box11439_10_gram108_leftRows.map Grid.ofRows
private theorem box11439_10_gram108_left_eq : splitChild? row11439Orientation.signs box11439_10_gram108_run0 0 0 0 5 (135802885687965) false = box11439_10_gram108_left := by decide +kernel

private def box11439_10_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram108_run0 0 0 0 5 (135802885687965) true).map Grid.toRows)
private def box11439_10_gram108_right : Option (Grid 12) := box11439_10_gram108_rightRows.map Grid.ofRows
private theorem box11439_10_gram108_right_eq : splitChild? row11439Orientation.signs box11439_10_gram108_run0 0 0 0 5 (135802885687965) true = box11439_10_gram108_right := by decide +kernel

private def box11439_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram108_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130))).map Grid.toRows)
private def box11439_10_gram109_run0 : Option (Grid 12) := box11439_10_gram109_run0Rows.map Grid.ofRows
private theorem box11439_10_gram109_run0_eq : (box11439_10_gram108_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130)) = box11439_10_gram109_run0 := by decide +kernel

private theorem box11439_10_gram109_run : box11439_10_gram108_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130) = box11439_10_gram109_run0 :=
  box11439_10_gram109_run0_eq

def box11439_10_gram109 : Tree 12 := .close 6 0xa253a2433250321021505130
private theorem box11439_10_gram109_checked : box11439_10_gram109.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram108_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram109_run (by decide +kernel)

private def box11439_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram108_right.bind (run row11439Orientation.signs 11 0x304143214021213032a5a24332414350425021505130))).map Grid.toRows)
private def box11439_10_gram110_run0 : Option (Grid 12) := box11439_10_gram110_run0Rows.map Grid.ofRows
private theorem box11439_10_gram110_run0_eq : (box11439_10_gram108_right.bind (run row11439Orientation.signs 11 0x304143214021213032a5a24332414350425021505130)) = box11439_10_gram110_run0 := by decide +kernel

private theorem box11439_10_gram110_run : box11439_10_gram108_right.bind (run row11439Orientation.signs 11 0x304143214021213032a5a24332414350425021505130) = box11439_10_gram110_run0 :=
  box11439_10_gram110_run0_eq

def box11439_10_gram110 : Tree 12 := .close 11 0x304143214021213032a5a24332414350425021505130
private theorem box11439_10_gram110_checked : box11439_10_gram110.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram108_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram110_run (by decide +kernel)

def box11439_10_gram108 : Tree 12 := .split 7 0x51834031817043a587a385a3a753 0 5 (135802885687965) box11439_10_gram109 box11439_10_gram110
private theorem box11439_10_gram108_checked : box11439_10_gram108.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram107_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram108_run box11439_10_gram108_left_eq box11439_10_gram108_right_eq box11439_10_gram109_checked box11439_10_gram110_checked

private def box11439_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram107_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5))).map Grid.toRows)
private def box11439_10_gram111_run0 : Option (Grid 12) := box11439_10_gram111_run0Rows.map Grid.ofRows
private theorem box11439_10_gram111_run0_eq : (box11439_10_gram107_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5)) = box11439_10_gram111_run0 := by decide +kernel

private theorem box11439_10_gram111_run : box11439_10_gram107_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5) = box11439_10_gram111_run0 :=
  box11439_10_gram111_run0_eq

def box11439_10_gram111 : Tree 12 := .close 5 0x3241213032a5a24343a5
private theorem box11439_10_gram111_checked : box11439_10_gram111.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram107_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram111_run (by decide +kernel)

def box11439_10_gram107 : Tree 12 := .split 9 0x425040314350403132704350705340314350 3 10 (-47336463770566) box11439_10_gram108 box11439_10_gram111
private theorem box11439_10_gram107_checked : box11439_10_gram107.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram105_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram107_run box11439_10_gram107_left_eq box11439_10_gram107_right_eq box11439_10_gram108_checked box11439_10_gram111_checked

def box11439_10_gram105 : Tree 12 := .split 4 0x4031435040314350 3 5 (-47336463770566) box11439_10_gram106 box11439_10_gram107
private theorem box11439_10_gram105_checked : box11439_10_gram105.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram104_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram105_run box11439_10_gram105_left_eq box11439_10_gram105_right_eq box11439_10_gram106_checked box11439_10_gram107_checked

private def box11439_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram104_right.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_10_gram112_run0 : Option (Grid 12) := box11439_10_gram112_run0Rows.map Grid.ofRows
private theorem box11439_10_gram112_run0_eq : (box11439_10_gram104_right.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_10_gram112_run0 := by decide +kernel

private theorem box11439_10_gram112_run : box11439_10_gram104_right.bind (run row11439Orientation.signs 2 0x30414053) = box11439_10_gram112_run0 :=
  box11439_10_gram112_run0_eq

def box11439_10_gram112 : Tree 12 := .close 2 0x30414053
private theorem box11439_10_gram112_checked : box11439_10_gram112.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram104_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram112_run (by decide +kernel)

def box11439_10_gram104 : Tree 12 := .split 0 0x0 0 5 (158082319052708) box11439_10_gram105 box11439_10_gram112
private theorem box11439_10_gram104_checked : box11439_10_gram104.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram96_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram104_run box11439_10_gram104_left_eq box11439_10_gram104_right_eq box11439_10_gram105_checked box11439_10_gram112_checked

def box11439_10_gram96 : Tree 12 := .split 2 0x32707053 3 10 (-70267208676881) box11439_10_gram97 box11439_10_gram104
private theorem box11439_10_gram96_checked : box11439_10_gram96.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram94_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram96_run box11439_10_gram96_left_eq box11439_10_gram96_right_eq box11439_10_gram97_checked box11439_10_gram104_checked

def box11439_10_gram94 : Tree 12 := .split 0 0x0 3 5 (-70267208676881) box11439_10_gram95 box11439_10_gram96
private theorem box11439_10_gram94_checked : box11439_10_gram94.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram68_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram94_run box11439_10_gram94_left_eq box11439_10_gram94_right_eq box11439_10_gram95_checked box11439_10_gram96_checked

def box11439_10_gram68 : Tree 12 := .split 0 0x0 0 5 (113523452323222) box11439_10_gram69 box11439_10_gram94
theorem box11439_10_gram68_checked : box11439_10_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram68_run box11439_10_gram68_left_eq box11439_10_gram68_right_eq box11439_10_gram69_checked box11439_10_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
