module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.Bounds

/-! # Gram checks for row 11439 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_7_gram72_run : box11439_7_gram12_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram12_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram12_right

private def box11439_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram12_right 0 0 0 5 (113188284582429) false).map Grid.toRows)
private def box11439_7_gram72_left : Option (Grid 12) := box11439_7_gram72_leftRows.map Grid.ofRows
private theorem box11439_7_gram72_left_eq : splitChild? row11439Orientation.signs box11439_7_gram12_right 0 0 0 5 (113188284582429) false = box11439_7_gram72_left := by decide +kernel

private def box11439_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram12_right 0 0 0 5 (113188284582429) true).map Grid.toRows)
private def box11439_7_gram72_right : Option (Grid 12) := box11439_7_gram72_rightRows.map Grid.ofRows
private theorem box11439_7_gram72_right_eq : splitChild? row11439Orientation.signs box11439_7_gram12_right 0 0 0 5 (113188284582429) true = box11439_7_gram72_right := by decide +kernel

private theorem box11439_7_gram73_run : box11439_7_gram72_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram72_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram72_left

private def box11439_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram72_left 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box11439_7_gram73_left : Option (Grid 12) := box11439_7_gram73_leftRows.map Grid.ofRows
private theorem box11439_7_gram73_left_eq : splitChild? row11439Orientation.signs box11439_7_gram72_left 0 0 3 5 (-67545793703079) false = box11439_7_gram73_left := by decide +kernel

private def box11439_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram72_left 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box11439_7_gram73_right : Option (Grid 12) := box11439_7_gram73_rightRows.map Grid.ofRows
private theorem box11439_7_gram73_right_eq : splitChild? row11439Orientation.signs box11439_7_gram72_left 0 0 3 5 (-67545793703079) true = box11439_7_gram73_right := by decide +kernel

private theorem box11439_7_gram74_run : box11439_7_gram73_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram73_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram73_left

private def box11439_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram73_left 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box11439_7_gram74_left : Option (Grid 12) := box11439_7_gram74_leftRows.map Grid.ofRows
private theorem box11439_7_gram74_left_eq : splitChild? row11439Orientation.signs box11439_7_gram73_left 0 0 3 10 (-67545793703079) false = box11439_7_gram74_left := by decide +kernel

private def box11439_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram73_left 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box11439_7_gram74_right : Option (Grid 12) := box11439_7_gram74_rightRows.map Grid.ofRows
private theorem box11439_7_gram74_right_eq : splitChild? row11439Orientation.signs box11439_7_gram73_left 0 0 3 10 (-67545793703079) true = box11439_7_gram74_right := by decide +kernel

private def box11439_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram74_left.bind (run row11439Orientation.signs 2 0x85a3a753))).map Grid.toRows)
private def box11439_7_gram75_run0 : Option (Grid 12) := box11439_7_gram75_run0Rows.map Grid.ofRows
private theorem box11439_7_gram75_run0_eq : (box11439_7_gram74_left.bind (run row11439Orientation.signs 2 0x85a3a753)) = box11439_7_gram75_run0 := by decide +kernel

private theorem box11439_7_gram75_run : box11439_7_gram74_left.bind (run row11439Orientation.signs 2 0x85a3a753) = box11439_7_gram75_run0 :=
  box11439_7_gram75_run0_eq

private def box11439_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram75_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11439_7_gram75_left : Option (Grid 12) := box11439_7_gram75_leftRows.map Grid.ofRows
private theorem box11439_7_gram75_left_eq : splitChild? row11439Orientation.signs box11439_7_gram75_run0 0 0 0 5 (67167443027604) false = box11439_7_gram75_left := by decide +kernel

private def box11439_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram75_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11439_7_gram75_right : Option (Grid 12) := box11439_7_gram75_rightRows.map Grid.ofRows
private theorem box11439_7_gram75_right_eq : splitChild? row11439Orientation.signs box11439_7_gram75_run0 0 0 0 5 (67167443027604) true = box11439_7_gram75_right := by decide +kernel

private def box11439_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram75_left.bind (run row11439Orientation.signs 28 0xa183a372a172a73272a1a231a721213032a5a183a273a172a152a2718150213051203210a152a27121303210a154a1838150215051305120))).map Grid.toRows)
private def box11439_7_gram76_run0 : Option (Grid 12) := box11439_7_gram76_run0Rows.map Grid.ofRows
private theorem box11439_7_gram76_run0_eq : (box11439_7_gram75_left.bind (run row11439Orientation.signs 28 0xa183a372a172a73272a1a231a721213032a5a183a273a172a152a2718150213051203210a152a27121303210a154a1838150215051305120)) = box11439_7_gram76_run0 := by decide +kernel

private theorem box11439_7_gram76_run : box11439_7_gram75_left.bind (run row11439Orientation.signs 28 0xa183a372a172a73272a1a231a721213032a5a183a273a172a152a2718150213051203210a152a27121303210a154a1838150215051305120) = box11439_7_gram76_run0 :=
  box11439_7_gram76_run0_eq

def box11439_7_gram76 : Tree 12 := .close 28 0xa183a372a172a73272a1a231a721213032a5a183a273a172a152a2718150213051203210a152a27121303210a154a1838150215051305120
private theorem box11439_7_gram76_checked : box11439_7_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram75_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram76_run (by decide +kernel)

private theorem box11439_7_gram77_run : box11439_7_gram75_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram75_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram75_right

private def box11439_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram75_right 0 0 3 5 (-90745389818229) false).map Grid.toRows)
private def box11439_7_gram77_left : Option (Grid 12) := box11439_7_gram77_leftRows.map Grid.ofRows
private theorem box11439_7_gram77_left_eq : splitChild? row11439Orientation.signs box11439_7_gram75_right 0 0 3 5 (-90745389818229) false = box11439_7_gram77_left := by decide +kernel

private def box11439_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram75_right 0 0 3 5 (-90745389818229) true).map Grid.toRows)
private def box11439_7_gram77_right : Option (Grid 12) := box11439_7_gram77_rightRows.map Grid.ofRows
private theorem box11439_7_gram77_right_eq : splitChild? row11439Orientation.signs box11439_7_gram75_right 0 0 3 5 (-90745389818229) true = box11439_7_gram77_right := by decide +kernel

private def box11439_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram77_left.bind (run row11439Orientation.signs 22 0x107371a2a172a1527032a2713241a7212130321021a743a532a5a275a154a18370838173a753875342535130))).map Grid.toRows)
private def box11439_7_gram78_run0 : Option (Grid 12) := box11439_7_gram78_run0Rows.map Grid.ofRows
private theorem box11439_7_gram78_run0_eq : (box11439_7_gram77_left.bind (run row11439Orientation.signs 22 0x107371a2a172a1527032a2713241a7212130321021a743a532a5a275a154a18370838173a753875342535130)) = box11439_7_gram78_run0 := by decide +kernel

private theorem box11439_7_gram78_run : box11439_7_gram77_left.bind (run row11439Orientation.signs 22 0x107371a2a172a1527032a2713241a7212130321021a743a532a5a275a154a18370838173a753875342535130) = box11439_7_gram78_run0 :=
  box11439_7_gram78_run0_eq

def box11439_7_gram78 : Tree 12 := .close 22 0x107371a2a172a1527032a2713241a7212130321021a743a532a5a275a154a18370838173a753875342535130
private theorem box11439_7_gram78_checked : box11439_7_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram77_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram78_run (by decide +kernel)

private def box11439_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram77_right.bind (run row11439Orientation.signs 32 0x872187a081a0a170817082307230a130213082a532a570a5a1837083a073a052a27187a085a0a780a1808170213070a5a1837083a0738073875385a0a780327081707083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053))).map Grid.toRows)
private def box11439_7_gram79_run0 : Option (Grid 12) := box11439_7_gram79_run0Rows.map Grid.ofRows
private theorem box11439_7_gram79_run0_eq : (box11439_7_gram77_right.bind (run row11439Orientation.signs 32 0x872187a081a0a170817082307230a130213082a532a570a5a1837083a073a052a27187a085a0a780a1808170213070a5a1837083a0738073875385a0a780327081707083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053)) = box11439_7_gram79_run0 := by decide +kernel

private def box11439_7_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram79_run0.bind (run row11439Orientation.signs 20 0x872187a081a0a170817082307230a130213082a532a570a5a1837083a073a052a27187a085a0a780))).map Grid.toRows)
private def box11439_7_gram79_run32 : Option (Grid 12) := box11439_7_gram79_run32Rows.map Grid.ofRows
private theorem box11439_7_gram79_run32_eq : (box11439_7_gram79_run0.bind (run row11439Orientation.signs 20 0x872187a081a0a170817082307230a130213082a532a570a5a1837083a073a052a27187a085a0a780)) = box11439_7_gram79_run32 := by decide +kernel

private theorem box11439_7_gram79_run : box11439_7_gram77_right.bind (run row11439Orientation.signs 52 0x872187a081a0a170817082307230a130213082a532a570a5a1837083a073a052a27187a085a0a780a1808170213070a5a1837083a0738073875385a0a780327081707083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053) = box11439_7_gram79_run32 :=
  run_from_eq row11439Orientation.signs 32 20 0x872187a081a0a170817082307230a130213082a532a570a5a1837083a073a052a27187a085a0a780a1808170213070a5a1837083a0738073875385a0a780327081707083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053 box11439_7_gram79_run0_eq (box11439_7_gram79_run32_eq)

def box11439_7_gram79 : Tree 12 := .close 52 0x872187a081a0a170817082307230a130213082a532a570a5a1837083a073a052a27187a085a0a780a1808170213070a5a1837083a0738073875385a0a780327081707083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053
private theorem box11439_7_gram79_checked : box11439_7_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram79_run (by decide +kernel)

def box11439_7_gram77 : Tree 12 := .split 0 0x0 3 5 (-90745389818229) box11439_7_gram78 box11439_7_gram79
private theorem box11439_7_gram77_checked : box11439_7_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram75_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram77_run box11439_7_gram77_left_eq box11439_7_gram77_right_eq box11439_7_gram78_checked box11439_7_gram79_checked

def box11439_7_gram75 : Tree 12 := .split 2 0x85a3a753 0 5 (67167443027604) box11439_7_gram76 box11439_7_gram77
private theorem box11439_7_gram75_checked : box11439_7_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram74_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram75_run box11439_7_gram75_left_eq box11439_7_gram75_right_eq box11439_7_gram76_checked box11439_7_gram77_checked

private def box11439_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram74_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753))).map Grid.toRows)
private def box11439_7_gram80_run0 : Option (Grid 12) := box11439_7_gram80_run0Rows.map Grid.ofRows
private theorem box11439_7_gram80_run0_eq : (box11439_7_gram74_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753)) = box11439_7_gram80_run0 := by decide +kernel

private theorem box11439_7_gram80_run : box11439_7_gram74_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753) = box11439_7_gram80_run0 :=
  box11439_7_gram80_run0_eq

private def box11439_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram80_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11439_7_gram80_left : Option (Grid 12) := box11439_7_gram80_leftRows.map Grid.ofRows
private theorem box11439_7_gram80_left_eq : splitChild? row11439Orientation.signs box11439_7_gram80_run0 0 0 0 5 (67167443027604) false = box11439_7_gram80_left := by decide +kernel

private def box11439_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram80_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11439_7_gram80_right : Option (Grid 12) := box11439_7_gram80_rightRows.map Grid.ofRows
private theorem box11439_7_gram80_right_eq : splitChild? row11439Orientation.signs box11439_7_gram80_run0 0 0 0 5 (67167443027604) true = box11439_7_gram80_right := by decide +kernel

private def box11439_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram80_left.bind (run row11439Orientation.signs 5 0x312032a5a27332102150))).map Grid.toRows)
private def box11439_7_gram81_run0 : Option (Grid 12) := box11439_7_gram81_run0Rows.map Grid.ofRows
private theorem box11439_7_gram81_run0_eq : (box11439_7_gram80_left.bind (run row11439Orientation.signs 5 0x312032a5a27332102150)) = box11439_7_gram81_run0 := by decide +kernel

private theorem box11439_7_gram81_run : box11439_7_gram80_left.bind (run row11439Orientation.signs 5 0x312032a5a27332102150) = box11439_7_gram81_run0 :=
  box11439_7_gram81_run0_eq

def box11439_7_gram81 : Tree 12 := .close 5 0x312032a5a27332102150
private theorem box11439_7_gram81_checked : box11439_7_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram80_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram81_run (by decide +kernel)

private def box11439_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram80_right.bind (run row11439Orientation.signs 2 0x40a3a052))).map Grid.toRows)
private def box11439_7_gram82_run0 : Option (Grid 12) := box11439_7_gram82_run0Rows.map Grid.ofRows
private theorem box11439_7_gram82_run0_eq : (box11439_7_gram80_right.bind (run row11439Orientation.signs 2 0x40a3a052)) = box11439_7_gram82_run0 := by decide +kernel

private theorem box11439_7_gram82_run : box11439_7_gram80_right.bind (run row11439Orientation.signs 2 0x40a3a052) = box11439_7_gram82_run0 :=
  box11439_7_gram82_run0_eq

def box11439_7_gram82 : Tree 12 := .close 2 0x40a3a052
private theorem box11439_7_gram82_checked : box11439_7_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram80_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram82_run (by decide +kernel)

def box11439_7_gram80 : Tree 12 := .split 6 0xa043403143a5a275a083a753 0 5 (67167443027604) box11439_7_gram81 box11439_7_gram82
private theorem box11439_7_gram80_checked : box11439_7_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram74_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram80_run box11439_7_gram80_left_eq box11439_7_gram80_right_eq box11439_7_gram81_checked box11439_7_gram82_checked

def box11439_7_gram74 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box11439_7_gram75 box11439_7_gram80
private theorem box11439_7_gram74_checked : box11439_7_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram74_run box11439_7_gram74_left_eq box11439_7_gram74_right_eq box11439_7_gram75_checked box11439_7_gram80_checked

private theorem box11439_7_gram83_run : box11439_7_gram73_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram73_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram73_right

private def box11439_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram73_right 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box11439_7_gram83_left : Option (Grid 12) := box11439_7_gram83_leftRows.map Grid.ofRows
private theorem box11439_7_gram83_left_eq : splitChild? row11439Orientation.signs box11439_7_gram73_right 0 0 3 10 (-67545793703079) false = box11439_7_gram83_left := by decide +kernel

private def box11439_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram73_right 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box11439_7_gram83_right : Option (Grid 12) := box11439_7_gram83_rightRows.map Grid.ofRows
private theorem box11439_7_gram83_right_eq : splitChild? row11439Orientation.signs box11439_7_gram73_right 0 0 3 10 (-67545793703079) true = box11439_7_gram83_right := by decide +kernel

private theorem box11439_7_gram84_run : box11439_7_gram83_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram83_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram83_left

private def box11439_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram83_left 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11439_7_gram84_left : Option (Grid 12) := box11439_7_gram84_leftRows.map Grid.ofRows
private theorem box11439_7_gram84_left_eq : splitChild? row11439Orientation.signs box11439_7_gram83_left 0 0 0 5 (67167443027604) false = box11439_7_gram84_left := by decide +kernel

private def box11439_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram83_left 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11439_7_gram84_right : Option (Grid 12) := box11439_7_gram84_rightRows.map Grid.ofRows
private theorem box11439_7_gram84_right_eq : splitChild? row11439Orientation.signs box11439_7_gram83_left 0 0 0 5 (67167443027604) true = box11439_7_gram84_right := by decide +kernel

private def box11439_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram84_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_7_gram85_run0 : Option (Grid 12) := box11439_7_gram85_run0Rows.map Grid.ofRows
private theorem box11439_7_gram85_run0_eq : (box11439_7_gram84_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_7_gram85_run0 := by decide +kernel

private theorem box11439_7_gram85_run : box11439_7_gram84_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_7_gram85_run0 :=
  box11439_7_gram85_run0_eq

def box11439_7_gram85 : Tree 12 := .close 3 0x312021505130
private theorem box11439_7_gram85_checked : box11439_7_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram84_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram85_run (by decide +kernel)

private def box11439_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram84_right.bind (run row11439Orientation.signs 11 0x32102130321021303210213032102130321021505130))).map Grid.toRows)
private def box11439_7_gram86_run0 : Option (Grid 12) := box11439_7_gram86_run0Rows.map Grid.ofRows
private theorem box11439_7_gram86_run0_eq : (box11439_7_gram84_right.bind (run row11439Orientation.signs 11 0x32102130321021303210213032102130321021505130)) = box11439_7_gram86_run0 := by decide +kernel

private theorem box11439_7_gram86_run : box11439_7_gram84_right.bind (run row11439Orientation.signs 11 0x32102130321021303210213032102130321021505130) = box11439_7_gram86_run0 :=
  box11439_7_gram86_run0_eq

private def box11439_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram86_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box11439_7_gram86_left : Option (Grid 12) := box11439_7_gram86_leftRows.map Grid.ofRows
private theorem box11439_7_gram86_left_eq : splitChild? row11439Orientation.signs box11439_7_gram86_run0 0 0 3 5 (-44346197587930) false = box11439_7_gram86_left := by decide +kernel

private def box11439_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram86_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box11439_7_gram86_right : Option (Grid 12) := box11439_7_gram86_rightRows.map Grid.ofRows
private theorem box11439_7_gram86_right_eq : splitChild? row11439Orientation.signs box11439_7_gram86_run0 0 0 3 5 (-44346197587930) true = box11439_7_gram86_right := by decide +kernel

private def box11439_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram86_left.bind (run row11439Orientation.signs 15 0xa352a2713241213043103210a1834253a15251324021213032a5a273a753))).map Grid.toRows)
private def box11439_7_gram87_run0 : Option (Grid 12) := box11439_7_gram87_run0Rows.map Grid.ofRows
private theorem box11439_7_gram87_run0_eq : (box11439_7_gram86_left.bind (run row11439Orientation.signs 15 0xa352a2713241213043103210a1834253a15251324021213032a5a273a753)) = box11439_7_gram87_run0 := by decide +kernel

private theorem box11439_7_gram87_run : box11439_7_gram86_left.bind (run row11439Orientation.signs 15 0xa352a2713241213043103210a1834253a15251324021213032a5a273a753) = box11439_7_gram87_run0 :=
  box11439_7_gram87_run0_eq

def box11439_7_gram87 : Tree 12 := .close 15 0xa352a2713241213043103210a1834253a15251324021213032a5a273a753
private theorem box11439_7_gram87_checked : box11439_7_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram86_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram87_run (by decide +kernel)

private def box11439_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram86_right.bind (run row11439Orientation.signs 8 0x321032a5a27321303210a75321505130))).map Grid.toRows)
private def box11439_7_gram88_run0 : Option (Grid 12) := box11439_7_gram88_run0Rows.map Grid.ofRows
private theorem box11439_7_gram88_run0_eq : (box11439_7_gram86_right.bind (run row11439Orientation.signs 8 0x321032a5a27321303210a75321505130)) = box11439_7_gram88_run0 := by decide +kernel

private theorem box11439_7_gram88_run : box11439_7_gram86_right.bind (run row11439Orientation.signs 8 0x321032a5a27321303210a75321505130) = box11439_7_gram88_run0 :=
  box11439_7_gram88_run0_eq

def box11439_7_gram88 : Tree 12 := .close 8 0x321032a5a27321303210a75321505130
private theorem box11439_7_gram88_checked : box11439_7_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram86_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram88_run (by decide +kernel)

def box11439_7_gram86 : Tree 12 := .split 11 0x32102130321021303210213032102130321021505130 3 5 (-44346197587930) box11439_7_gram87 box11439_7_gram88
private theorem box11439_7_gram86_checked : box11439_7_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram84_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram86_run box11439_7_gram86_left_eq box11439_7_gram86_right_eq box11439_7_gram87_checked box11439_7_gram88_checked

def box11439_7_gram84 : Tree 12 := .split 0 0x0 0 5 (67167443027604) box11439_7_gram85 box11439_7_gram86
private theorem box11439_7_gram84_checked : box11439_7_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram83_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram84_run box11439_7_gram84_left_eq box11439_7_gram84_right_eq box11439_7_gram85_checked box11439_7_gram86_checked

private def box11439_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram83_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_7_gram89_run0 : Option (Grid 12) := box11439_7_gram89_run0Rows.map Grid.ofRows
private theorem box11439_7_gram89_run0_eq : (box11439_7_gram83_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_7_gram89_run0 := by decide +kernel

private theorem box11439_7_gram89_run : box11439_7_gram83_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_7_gram89_run0 :=
  box11439_7_gram89_run0_eq

private def box11439_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram89_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11439_7_gram89_left : Option (Grid 12) := box11439_7_gram89_leftRows.map Grid.ofRows
private theorem box11439_7_gram89_left_eq : splitChild? row11439Orientation.signs box11439_7_gram89_run0 0 0 0 5 (67167443027604) false = box11439_7_gram89_left := by decide +kernel

private def box11439_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram89_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11439_7_gram89_right : Option (Grid 12) := box11439_7_gram89_rightRows.map Grid.ofRows
private theorem box11439_7_gram89_right_eq : splitChild? row11439Orientation.signs box11439_7_gram89_run0 0 0 0 5 (67167443027604) true = box11439_7_gram89_right := by decide +kernel

private def box11439_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram89_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_7_gram90_run0 : Option (Grid 12) := box11439_7_gram90_run0Rows.map Grid.ofRows
private theorem box11439_7_gram90_run0_eq : (box11439_7_gram89_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_7_gram90_run0 := by decide +kernel

private theorem box11439_7_gram90_run : box11439_7_gram89_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_7_gram90_run0 :=
  box11439_7_gram90_run0_eq

def box11439_7_gram90 : Tree 12 := .close 3 0x312021505130
private theorem box11439_7_gram90_checked : box11439_7_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram89_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram90_run (by decide +kernel)

private def box11439_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram89_right.bind (run row11439Orientation.signs 6 0x512032102130321021505130))).map Grid.toRows)
private def box11439_7_gram91_run0 : Option (Grid 12) := box11439_7_gram91_run0Rows.map Grid.ofRows
private theorem box11439_7_gram91_run0_eq : (box11439_7_gram89_right.bind (run row11439Orientation.signs 6 0x512032102130321021505130)) = box11439_7_gram91_run0 := by decide +kernel

private theorem box11439_7_gram91_run : box11439_7_gram89_right.bind (run row11439Orientation.signs 6 0x512032102130321021505130) = box11439_7_gram91_run0 :=
  box11439_7_gram91_run0_eq

private def box11439_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram91_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box11439_7_gram91_left : Option (Grid 12) := box11439_7_gram91_leftRows.map Grid.ofRows
private theorem box11439_7_gram91_left_eq : splitChild? row11439Orientation.signs box11439_7_gram91_run0 0 0 3 5 (-44346197587930) false = box11439_7_gram91_left := by decide +kernel

private def box11439_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram91_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box11439_7_gram91_right : Option (Grid 12) := box11439_7_gram91_rightRows.map Grid.ofRows
private theorem box11439_7_gram91_right_eq : splitChild? row11439Orientation.signs box11439_7_gram91_run0 0 0 3 5 (-44346197587930) true = box11439_7_gram91_right := by decide +kernel

private def box11439_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram91_left.bind (run row11439Orientation.signs 4 0x312032a5a273a753))).map Grid.toRows)
private def box11439_7_gram92_run0 : Option (Grid 12) := box11439_7_gram92_run0Rows.map Grid.ofRows
private theorem box11439_7_gram92_run0_eq : (box11439_7_gram91_left.bind (run row11439Orientation.signs 4 0x312032a5a273a753)) = box11439_7_gram92_run0 := by decide +kernel

private theorem box11439_7_gram92_run : box11439_7_gram91_left.bind (run row11439Orientation.signs 4 0x312032a5a273a753) = box11439_7_gram92_run0 :=
  box11439_7_gram92_run0_eq

def box11439_7_gram92 : Tree 12 := .close 4 0x312032a5a273a753
private theorem box11439_7_gram92_checked : box11439_7_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram91_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram92_run (by decide +kernel)

private def box11439_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram91_right.bind (run row11439Orientation.signs 15 0xa053a043a05243215021425021304320321032a5a273a753405121505130))).map Grid.toRows)
private def box11439_7_gram93_run0 : Option (Grid 12) := box11439_7_gram93_run0Rows.map Grid.ofRows
private theorem box11439_7_gram93_run0_eq : (box11439_7_gram91_right.bind (run row11439Orientation.signs 15 0xa053a043a05243215021425021304320321032a5a273a753405121505130)) = box11439_7_gram93_run0 := by decide +kernel

private theorem box11439_7_gram93_run : box11439_7_gram91_right.bind (run row11439Orientation.signs 15 0xa053a043a05243215021425021304320321032a5a273a753405121505130) = box11439_7_gram93_run0 :=
  box11439_7_gram93_run0_eq

def box11439_7_gram93 : Tree 12 := .close 15 0xa053a043a05243215021425021304320321032a5a273a753405121505130
private theorem box11439_7_gram93_checked : box11439_7_gram93.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram91_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram93_run (by decide +kernel)

def box11439_7_gram91 : Tree 12 := .split 6 0x512032102130321021505130 3 5 (-44346197587930) box11439_7_gram92 box11439_7_gram93
private theorem box11439_7_gram91_checked : box11439_7_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram89_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram91_run box11439_7_gram91_left_eq box11439_7_gram91_right_eq box11439_7_gram92_checked box11439_7_gram93_checked

def box11439_7_gram89 : Tree 12 := .split 1 0xa083 0 5 (67167443027604) box11439_7_gram90 box11439_7_gram91
private theorem box11439_7_gram89_checked : box11439_7_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram83_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram89_run box11439_7_gram89_left_eq box11439_7_gram89_right_eq box11439_7_gram90_checked box11439_7_gram91_checked

def box11439_7_gram83 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box11439_7_gram84 box11439_7_gram89
private theorem box11439_7_gram83_checked : box11439_7_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram73_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram83_run box11439_7_gram83_left_eq box11439_7_gram83_right_eq box11439_7_gram84_checked box11439_7_gram89_checked

def box11439_7_gram73 : Tree 12 := .split 0 0x0 3 5 (-67545793703079) box11439_7_gram74 box11439_7_gram83
private theorem box11439_7_gram73_checked : box11439_7_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram72_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram73_run box11439_7_gram73_left_eq box11439_7_gram73_right_eq box11439_7_gram74_checked box11439_7_gram83_checked

private theorem box11439_7_gram94_run : box11439_7_gram72_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram72_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram72_right

private def box11439_7_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram72_right 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box11439_7_gram94_left : Option (Grid 12) := box11439_7_gram94_leftRows.map Grid.ofRows
private theorem box11439_7_gram94_left_eq : splitChild? row11439Orientation.signs box11439_7_gram72_right 0 0 3 5 (-67545793703079) false = box11439_7_gram94_left := by decide +kernel

private def box11439_7_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram72_right 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box11439_7_gram94_right : Option (Grid 12) := box11439_7_gram94_rightRows.map Grid.ofRows
private theorem box11439_7_gram94_right_eq : splitChild? row11439Orientation.signs box11439_7_gram72_right 0 0 3 5 (-67545793703079) true = box11439_7_gram94_right := by decide +kernel

private def box11439_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram94_left.bind (run row11439Orientation.signs 19 0x20a5a243a0435043a052a34240314250534032404310a243504340314310a053405340314350))).map Grid.toRows)
private def box11439_7_gram95_run0 : Option (Grid 12) := box11439_7_gram95_run0Rows.map Grid.ofRows
private theorem box11439_7_gram95_run0_eq : (box11439_7_gram94_left.bind (run row11439Orientation.signs 19 0x20a5a243a0435043a052a34240314250534032404310a243504340314310a053405340314350)) = box11439_7_gram95_run0 := by decide +kernel

private theorem box11439_7_gram95_run : box11439_7_gram94_left.bind (run row11439Orientation.signs 19 0x20a5a243a0435043a052a34240314250534032404310a243504340314310a053405340314350) = box11439_7_gram95_run0 :=
  box11439_7_gram95_run0_eq

def box11439_7_gram95 : Tree 12 := .close 19 0x20a5a243a0435043a052a34240314250534032404310a243504340314310a053405340314350
private theorem box11439_7_gram95_checked : box11439_7_gram95.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram94_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram95_run (by decide +kernel)

private theorem box11439_7_gram96_run : box11439_7_gram94_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram94_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram94_right

private def box11439_7_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram94_right 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box11439_7_gram96_left : Option (Grid 12) := box11439_7_gram96_leftRows.map Grid.ofRows
private theorem box11439_7_gram96_left_eq : splitChild? row11439Orientation.signs box11439_7_gram94_right 0 0 3 10 (-67545793703079) false = box11439_7_gram96_left := by decide +kernel

private def box11439_7_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram94_right 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box11439_7_gram96_right : Option (Grid 12) := box11439_7_gram96_rightRows.map Grid.ofRows
private theorem box11439_7_gram96_right_eq : splitChild? row11439Orientation.signs box11439_7_gram94_right 0 0 3 10 (-67545793703079) true = box11439_7_gram96_right := by decide +kernel

private theorem box11439_7_gram97_run : box11439_7_gram96_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram96_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram96_left

private def box11439_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram96_left 0 0 0 5 (159209126137253) false).map Grid.toRows)
private def box11439_7_gram97_left : Option (Grid 12) := box11439_7_gram97_leftRows.map Grid.ofRows
private theorem box11439_7_gram97_left_eq : splitChild? row11439Orientation.signs box11439_7_gram96_left 0 0 0 5 (159209126137253) false = box11439_7_gram97_left := by decide +kernel

private def box11439_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram96_left 0 0 0 5 (159209126137253) true).map Grid.toRows)
private def box11439_7_gram97_right : Option (Grid 12) := box11439_7_gram97_rightRows.map Grid.ofRows
private theorem box11439_7_gram97_right_eq : splitChild? row11439Orientation.signs box11439_7_gram96_left 0 0 0 5 (159209126137253) true = box11439_7_gram97_right := by decide +kernel

private def box11439_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram97_left.bind (run row11439Orientation.signs 10 0x4031435040314350403143504031435040314350))).map Grid.toRows)
private def box11439_7_gram98_run0 : Option (Grid 12) := box11439_7_gram98_run0Rows.map Grid.ofRows
private theorem box11439_7_gram98_run0_eq : (box11439_7_gram97_left.bind (run row11439Orientation.signs 10 0x4031435040314350403143504031435040314350)) = box11439_7_gram98_run0 := by decide +kernel

private theorem box11439_7_gram98_run : box11439_7_gram97_left.bind (run row11439Orientation.signs 10 0x4031435040314350403143504031435040314350) = box11439_7_gram98_run0 :=
  box11439_7_gram98_run0_eq

private def box11439_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram98_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box11439_7_gram98_left : Option (Grid 12) := box11439_7_gram98_leftRows.map Grid.ofRows
private theorem box11439_7_gram98_left_eq : splitChild? row11439Orientation.signs box11439_7_gram98_run0 0 0 3 5 (-44346197587930) false = box11439_7_gram98_left := by decide +kernel

private def box11439_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram98_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box11439_7_gram98_right : Option (Grid 12) := box11439_7_gram98_rightRows.map Grid.ofRows
private theorem box11439_7_gram98_right_eq : splitChild? row11439Orientation.signs box11439_7_gram98_run0 0 0 3 5 (-44346197587930) true = box11439_7_gram98_right := by decide +kernel

private def box11439_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram98_left.bind (run row11439Orientation.signs 23 0x402142302130432032a54253a2433241403142502130431032a5a243403132704250431042537053405340314350))).map Grid.toRows)
private def box11439_7_gram99_run0 : Option (Grid 12) := box11439_7_gram99_run0Rows.map Grid.ofRows
private theorem box11439_7_gram99_run0_eq : (box11439_7_gram98_left.bind (run row11439Orientation.signs 23 0x402142302130432032a54253a2433241403142502130431032a5a243403132704250431042537053405340314350)) = box11439_7_gram99_run0 := by decide +kernel

private theorem box11439_7_gram99_run : box11439_7_gram98_left.bind (run row11439Orientation.signs 23 0x402142302130432032a54253a2433241403142502130431032a5a243403132704250431042537053405340314350) = box11439_7_gram99_run0 :=
  box11439_7_gram99_run0_eq

def box11439_7_gram99 : Tree 12 := .close 23 0x402142302130432032a54253a2433241403142502130431032a5a243403132704250431042537053405340314350
private theorem box11439_7_gram99_checked : box11439_7_gram99.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram98_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram99_run (by decide +kernel)

private def box11439_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram98_right.bind (run row11439Orientation.signs 3 0x327070534250))).map Grid.toRows)
private def box11439_7_gram100_run0 : Option (Grid 12) := box11439_7_gram100_run0Rows.map Grid.ofRows
private theorem box11439_7_gram100_run0_eq : (box11439_7_gram98_right.bind (run row11439Orientation.signs 3 0x327070534250)) = box11439_7_gram100_run0 := by decide +kernel

private theorem box11439_7_gram100_run : box11439_7_gram98_right.bind (run row11439Orientation.signs 3 0x327070534250) = box11439_7_gram100_run0 :=
  box11439_7_gram100_run0_eq

private def box11439_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram100_run0 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box11439_7_gram100_left : Option (Grid 12) := box11439_7_gram100_leftRows.map Grid.ofRows
private theorem box11439_7_gram100_left_eq : splitChild? row11439Orientation.signs box11439_7_gram100_run0 0 0 3 10 (-90745389818229) false = box11439_7_gram100_left := by decide +kernel

private def box11439_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram100_run0 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box11439_7_gram100_right : Option (Grid 12) := box11439_7_gram100_rightRows.map Grid.ofRows
private theorem box11439_7_gram100_right_eq : splitChild? row11439Orientation.signs box11439_7_gram100_run0 0 0 3 10 (-90745389818229) true = box11439_7_gram100_right := by decide +kernel

private def box11439_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram100_left.bind (run row11439Orientation.signs 18 0xa352a2713241213043104253a152513232414021213032a5a1838170a27676a587a3a753))).map Grid.toRows)
private def box11439_7_gram101_run0 : Option (Grid 12) := box11439_7_gram101_run0Rows.map Grid.ofRows
private theorem box11439_7_gram101_run0_eq : (box11439_7_gram100_left.bind (run row11439Orientation.signs 18 0xa352a2713241213043104253a152513232414021213032a5a1838170a27676a587a3a753)) = box11439_7_gram101_run0 := by decide +kernel

private theorem box11439_7_gram101_run : box11439_7_gram100_left.bind (run row11439Orientation.signs 18 0xa352a2713241213043104253a152513232414021213032a5a1838170a27676a587a3a753) = box11439_7_gram101_run0 :=
  box11439_7_gram101_run0_eq

def box11439_7_gram101 : Tree 12 := .close 18 0xa352a2713241213043104253a152513232414021213032a5a1838170a27676a587a3a753
private theorem box11439_7_gram101_checked : box11439_7_gram101.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram100_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram101_run (by decide +kernel)

private theorem box11439_7_gram102_run : box11439_7_gram100_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram100_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram100_right

private def box11439_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram100_right 0 0 0 5 (136198705359841) false).map Grid.toRows)
private def box11439_7_gram102_left : Option (Grid 12) := box11439_7_gram102_leftRows.map Grid.ofRows
private theorem box11439_7_gram102_left_eq : splitChild? row11439Orientation.signs box11439_7_gram100_right 0 0 0 5 (136198705359841) false = box11439_7_gram102_left := by decide +kernel

private def box11439_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram100_right 0 0 0 5 (136198705359841) true).map Grid.toRows)
private def box11439_7_gram102_right : Option (Grid 12) := box11439_7_gram102_rightRows.map Grid.ofRows
private theorem box11439_7_gram102_right_eq : splitChild? row11439Orientation.signs box11439_7_gram100_right 0 0 0 5 (136198705359841) true = box11439_7_gram102_right := by decide +kernel

private def box11439_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram102_left.bind (run row11439Orientation.signs 8 0xa253a243435042503250321021505130))).map Grid.toRows)
private def box11439_7_gram103_run0 : Option (Grid 12) := box11439_7_gram103_run0Rows.map Grid.ofRows
private theorem box11439_7_gram103_run0_eq : (box11439_7_gram102_left.bind (run row11439Orientation.signs 8 0xa253a243435042503250321021505130)) = box11439_7_gram103_run0 := by decide +kernel

private theorem box11439_7_gram103_run : box11439_7_gram102_left.bind (run row11439Orientation.signs 8 0xa253a243435042503250321021505130) = box11439_7_gram103_run0 :=
  box11439_7_gram103_run0_eq

def box11439_7_gram103 : Tree 12 := .close 8 0xa253a243435042503250321021505130
private theorem box11439_7_gram103_checked : box11439_7_gram103.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram102_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram103_run (by decide +kernel)

private def box11439_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram102_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350))).map Grid.toRows)
private def box11439_7_gram104_run0 : Option (Grid 12) := box11439_7_gram104_run0Rows.map Grid.ofRows
private theorem box11439_7_gram104_run0_eq : (box11439_7_gram102_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350)) = box11439_7_gram104_run0 := by decide +kernel

private theorem box11439_7_gram104_run : box11439_7_gram102_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350) = box11439_7_gram104_run0 :=
  box11439_7_gram104_run0_eq

def box11439_7_gram104 : Tree 12 := .close 9 0x432032a5a243403142504310405340314350
private theorem box11439_7_gram104_checked : box11439_7_gram104.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram102_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram104_run (by decide +kernel)

def box11439_7_gram102 : Tree 12 := .split 0 0x0 0 5 (136198705359841) box11439_7_gram103 box11439_7_gram104
private theorem box11439_7_gram102_checked : box11439_7_gram102.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram100_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram102_run box11439_7_gram102_left_eq box11439_7_gram102_right_eq box11439_7_gram103_checked box11439_7_gram104_checked

def box11439_7_gram100 : Tree 12 := .split 3 0x327070534250 3 10 (-90745389818229) box11439_7_gram101 box11439_7_gram102
private theorem box11439_7_gram100_checked : box11439_7_gram100.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram98_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram100_run box11439_7_gram100_left_eq box11439_7_gram100_right_eq box11439_7_gram101_checked box11439_7_gram102_checked

def box11439_7_gram98 : Tree 12 := .split 10 0x4031435040314350403143504031435040314350 3 5 (-44346197587930) box11439_7_gram99 box11439_7_gram100
private theorem box11439_7_gram98_checked : box11439_7_gram98.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram97_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram98_run box11439_7_gram98_left_eq box11439_7_gram98_right_eq box11439_7_gram99_checked box11439_7_gram100_checked

private def box11439_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram97_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350))).map Grid.toRows)
private def box11439_7_gram105_run0 : Option (Grid 12) := box11439_7_gram105_run0Rows.map Grid.ofRows
private theorem box11439_7_gram105_run0_eq : (box11439_7_gram97_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350)) = box11439_7_gram105_run0 := by decide +kernel

private theorem box11439_7_gram105_run : box11439_7_gram97_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350) = box11439_7_gram105_run0 :=
  box11439_7_gram105_run0_eq

def box11439_7_gram105 : Tree 12 := .close 9 0x432032a5a243403142504310405340314350
private theorem box11439_7_gram105_checked : box11439_7_gram105.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram97_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram105_run (by decide +kernel)

def box11439_7_gram97 : Tree 12 := .split 0 0x0 0 5 (159209126137253) box11439_7_gram98 box11439_7_gram105
private theorem box11439_7_gram97_checked : box11439_7_gram97.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram96_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram97_run box11439_7_gram97_left_eq box11439_7_gram97_right_eq box11439_7_gram98_checked box11439_7_gram105_checked

private def box11439_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram96_right.bind (run row11439Orientation.signs 2 0x403143a5))).map Grid.toRows)
private def box11439_7_gram106_run0 : Option (Grid 12) := box11439_7_gram106_run0Rows.map Grid.ofRows
private theorem box11439_7_gram106_run0_eq : (box11439_7_gram96_right.bind (run row11439Orientation.signs 2 0x403143a5)) = box11439_7_gram106_run0 := by decide +kernel

private theorem box11439_7_gram106_run : box11439_7_gram96_right.bind (run row11439Orientation.signs 2 0x403143a5) = box11439_7_gram106_run0 :=
  box11439_7_gram106_run0_eq

private def box11439_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram106_run0 0 0 0 5 (159209126137253) false).map Grid.toRows)
private def box11439_7_gram106_left : Option (Grid 12) := box11439_7_gram106_leftRows.map Grid.ofRows
private theorem box11439_7_gram106_left_eq : splitChild? row11439Orientation.signs box11439_7_gram106_run0 0 0 0 5 (159209126137253) false = box11439_7_gram106_left := by decide +kernel

private def box11439_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram106_run0 0 0 0 5 (159209126137253) true).map Grid.toRows)
private def box11439_7_gram106_right : Option (Grid 12) := box11439_7_gram106_rightRows.map Grid.ofRows
private theorem box11439_7_gram106_right_eq : splitChild? row11439Orientation.signs box11439_7_gram106_run0 0 0 0 5 (159209126137253) true = box11439_7_gram106_right := by decide +kernel

private def box11439_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram106_left.bind (run row11439Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11439_7_gram107_run0 : Option (Grid 12) := box11439_7_gram107_run0Rows.map Grid.ofRows
private theorem box11439_7_gram107_run0_eq : (box11439_7_gram106_left.bind (run row11439Orientation.signs 1 0x4250)) = box11439_7_gram107_run0 := by decide +kernel

private theorem box11439_7_gram107_run : box11439_7_gram106_left.bind (run row11439Orientation.signs 1 0x4250) = box11439_7_gram107_run0 :=
  box11439_7_gram107_run0_eq

private def box11439_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram107_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box11439_7_gram107_left : Option (Grid 12) := box11439_7_gram107_leftRows.map Grid.ofRows
private theorem box11439_7_gram107_left_eq : splitChild? row11439Orientation.signs box11439_7_gram107_run0 0 0 3 5 (-44346197587930) false = box11439_7_gram107_left := by decide +kernel

private def box11439_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram107_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box11439_7_gram107_right : Option (Grid 12) := box11439_7_gram107_rightRows.map Grid.ofRows
private theorem box11439_7_gram107_right_eq : splitChild? row11439Orientation.signs box11439_7_gram107_run0 0 0 3 5 (-44346197587930) true = box11439_7_gram107_right := by decide +kernel

private def box11439_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram107_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350))).map Grid.toRows)
private def box11439_7_gram108_run0 : Option (Grid 12) := box11439_7_gram108_run0Rows.map Grid.ofRows
private theorem box11439_7_gram108_run0_eq : (box11439_7_gram107_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350)) = box11439_7_gram108_run0 := by decide +kernel

private theorem box11439_7_gram108_run : box11439_7_gram107_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350) = box11439_7_gram108_run0 :=
  box11439_7_gram108_run0_eq

def box11439_7_gram108 : Tree 12 := .close 12 0xa432324142502130431032a5a275a7534253405340314350
private theorem box11439_7_gram108_checked : box11439_7_gram108.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram107_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram108_run (by decide +kernel)

private def box11439_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram107_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_7_gram109_run0 : Option (Grid 12) := box11439_7_gram109_run0Rows.map Grid.ofRows
private theorem box11439_7_gram109_run0_eq : (box11439_7_gram107_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_7_gram109_run0 := by decide +kernel

private theorem box11439_7_gram109_run : box11439_7_gram107_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_7_gram109_run0 :=
  box11439_7_gram109_run0_eq

private def box11439_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram109_run0 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box11439_7_gram109_left : Option (Grid 12) := box11439_7_gram109_leftRows.map Grid.ofRows
private theorem box11439_7_gram109_left_eq : splitChild? row11439Orientation.signs box11439_7_gram109_run0 0 0 3 10 (-44346197587930) false = box11439_7_gram109_left := by decide +kernel

private def box11439_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram109_run0 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box11439_7_gram109_right : Option (Grid 12) := box11439_7_gram109_rightRows.map Grid.ofRows
private theorem box11439_7_gram109_right_eq : splitChild? row11439Orientation.signs box11439_7_gram109_run0 0 0 3 10 (-44346197587930) true = box11439_7_gram109_right := by decide +kernel

private theorem box11439_7_gram110_run : box11439_7_gram109_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram109_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram109_left

private def box11439_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram109_left 0 0 0 5 (136198705359841) false).map Grid.toRows)
private def box11439_7_gram110_left : Option (Grid 12) := box11439_7_gram110_leftRows.map Grid.ofRows
private theorem box11439_7_gram110_left_eq : splitChild? row11439Orientation.signs box11439_7_gram109_left 0 0 0 5 (136198705359841) false = box11439_7_gram110_left := by decide +kernel

private def box11439_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram109_left 0 0 0 5 (136198705359841) true).map Grid.toRows)
private def box11439_7_gram110_right : Option (Grid 12) := box11439_7_gram110_rightRows.map Grid.ofRows
private theorem box11439_7_gram110_right_eq : splitChild? row11439Orientation.signs box11439_7_gram109_left 0 0 0 5 (136198705359841) true = box11439_7_gram110_right := by decide +kernel

private def box11439_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram110_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130))).map Grid.toRows)
private def box11439_7_gram111_run0 : Option (Grid 12) := box11439_7_gram111_run0Rows.map Grid.ofRows
private theorem box11439_7_gram111_run0_eq : (box11439_7_gram110_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130)) = box11439_7_gram111_run0 := by decide +kernel

private theorem box11439_7_gram111_run : box11439_7_gram110_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130) = box11439_7_gram111_run0 :=
  box11439_7_gram111_run0_eq

def box11439_7_gram111 : Tree 12 := .close 6 0xa253a2433250321021505130
private theorem box11439_7_gram111_checked : box11439_7_gram111.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram111_run (by decide +kernel)

private def box11439_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram110_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250))).map Grid.toRows)
private def box11439_7_gram112_run0 : Option (Grid 12) := box11439_7_gram112_run0Rows.map Grid.ofRows
private theorem box11439_7_gram112_run0_eq : (box11439_7_gram110_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250)) = box11439_7_gram112_run0 := by decide +kernel

private theorem box11439_7_gram112_run : box11439_7_gram110_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250) = box11439_7_gram112_run0 :=
  box11439_7_gram112_run0_eq

def box11439_7_gram112 : Tree 12 := .close 6 0x3241213032a5a24343504250
private theorem box11439_7_gram112_checked : box11439_7_gram112.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram112_run (by decide +kernel)

def box11439_7_gram110 : Tree 12 := .split 0 0x0 0 5 (136198705359841) box11439_7_gram111 box11439_7_gram112
private theorem box11439_7_gram110_checked : box11439_7_gram110.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram109_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram110_run box11439_7_gram110_left_eq box11439_7_gram110_right_eq box11439_7_gram111_checked box11439_7_gram112_checked

private def box11439_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram109_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5))).map Grid.toRows)
private def box11439_7_gram113_run0 : Option (Grid 12) := box11439_7_gram113_run0Rows.map Grid.ofRows
private theorem box11439_7_gram113_run0_eq : (box11439_7_gram109_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5)) = box11439_7_gram113_run0 := by decide +kernel

private theorem box11439_7_gram113_run : box11439_7_gram109_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5) = box11439_7_gram113_run0 :=
  box11439_7_gram113_run0_eq

def box11439_7_gram113 : Tree 12 := .close 5 0x3241213032a5a24343a5
private theorem box11439_7_gram113_checked : box11439_7_gram113.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram109_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram113_run (by decide +kernel)

def box11439_7_gram109 : Tree 12 := .split 2 0x32707053 3 10 (-44346197587930) box11439_7_gram110 box11439_7_gram113
private theorem box11439_7_gram109_checked : box11439_7_gram109.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram107_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram109_run box11439_7_gram109_left_eq box11439_7_gram109_right_eq box11439_7_gram110_checked box11439_7_gram113_checked

def box11439_7_gram107 : Tree 12 := .split 1 0x4250 3 5 (-44346197587930) box11439_7_gram108 box11439_7_gram109
private theorem box11439_7_gram107_checked : box11439_7_gram107.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram106_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram107_run box11439_7_gram107_left_eq box11439_7_gram107_right_eq box11439_7_gram108_checked box11439_7_gram109_checked

private def box11439_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram106_right.bind (run row11439Orientation.signs 9 0xa43232412170425043104053705240314350))).map Grid.toRows)
private def box11439_7_gram114_run0 : Option (Grid 12) := box11439_7_gram114_run0Rows.map Grid.ofRows
private theorem box11439_7_gram114_run0_eq : (box11439_7_gram106_right.bind (run row11439Orientation.signs 9 0xa43232412170425043104053705240314350)) = box11439_7_gram114_run0 := by decide +kernel

private theorem box11439_7_gram114_run : box11439_7_gram106_right.bind (run row11439Orientation.signs 9 0xa43232412170425043104053705240314350) = box11439_7_gram114_run0 :=
  box11439_7_gram114_run0_eq

def box11439_7_gram114 : Tree 12 := .close 9 0xa43232412170425043104053705240314350
private theorem box11439_7_gram114_checked : box11439_7_gram114.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram106_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram114_run (by decide +kernel)

def box11439_7_gram106 : Tree 12 := .split 2 0x403143a5 0 5 (159209126137253) box11439_7_gram107 box11439_7_gram114
private theorem box11439_7_gram106_checked : box11439_7_gram106.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram96_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram106_run box11439_7_gram106_left_eq box11439_7_gram106_right_eq box11439_7_gram107_checked box11439_7_gram114_checked

def box11439_7_gram96 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box11439_7_gram97 box11439_7_gram106
private theorem box11439_7_gram96_checked : box11439_7_gram96.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram94_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram96_run box11439_7_gram96_left_eq box11439_7_gram96_right_eq box11439_7_gram97_checked box11439_7_gram106_checked

def box11439_7_gram94 : Tree 12 := .split 0 0x0 3 5 (-67545793703079) box11439_7_gram95 box11439_7_gram96
private theorem box11439_7_gram94_checked : box11439_7_gram94.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram94_run box11439_7_gram94_left_eq box11439_7_gram94_right_eq box11439_7_gram95_checked box11439_7_gram96_checked

def box11439_7_gram72 : Tree 12 := .split 0 0x0 0 5 (113188284582429) box11439_7_gram73 box11439_7_gram94
theorem box11439_7_gram72_checked : box11439_7_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram72_run box11439_7_gram72_left_eq box11439_7_gram72_right_eq box11439_7_gram73_checked box11439_7_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
