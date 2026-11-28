module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box07.Bounds

/-! # Gram checks for row 26397 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_7_gram22_run : box26397_7_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram0_right

private def box26397_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram0_right 0 0 2 4 (-107478743878980) false).map Grid.toRows)
private def box26397_7_gram22_left : Option (Grid 12) := box26397_7_gram22_leftRows.map Grid.ofRows
private theorem box26397_7_gram22_left_eq : splitChild? row26397Orientation.signs box26397_7_gram0_right 0 0 2 4 (-107478743878980) false = box26397_7_gram22_left := by decide +kernel

private def box26397_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram0_right 0 0 2 4 (-107478743878980) true).map Grid.toRows)
private def box26397_7_gram22_right : Option (Grid 12) := box26397_7_gram22_rightRows.map Grid.ofRows
private theorem box26397_7_gram22_right_eq : splitChild? row26397Orientation.signs box26397_7_gram0_right 0 0 2 4 (-107478743878980) true = box26397_7_gram22_right := by decide +kernel

private def box26397_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram22_left.bind (run row26397Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26397_7_gram23_run0 : Option (Grid 12) := box26397_7_gram23_run0Rows.map Grid.ofRows
private theorem box26397_7_gram23_run0_eq : (box26397_7_gram22_left.bind (run row26397Orientation.signs 1 0x2140)) = box26397_7_gram23_run0 := by decide +kernel

private theorem box26397_7_gram23_run : box26397_7_gram22_left.bind (run row26397Orientation.signs 1 0x2140) = box26397_7_gram23_run0 :=
  box26397_7_gram23_run0_eq

private def box26397_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram23_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box26397_7_gram23_left : Option (Grid 12) := box26397_7_gram23_leftRows.map Grid.ofRows
private theorem box26397_7_gram23_left_eq : splitChild? row26397Orientation.signs box26397_7_gram23_run0 0 0 4 7 (-67545793703079) false = box26397_7_gram23_left := by decide +kernel

private def box26397_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram23_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box26397_7_gram23_right : Option (Grid 12) := box26397_7_gram23_rightRows.map Grid.ofRows
private theorem box26397_7_gram23_right_eq : splitChild? row26397Orientation.signs box26397_7_gram23_run0 0 0 4 7 (-67545793703079) true = box26397_7_gram23_right := by decide +kernel

private theorem box26397_7_gram24_run : box26397_7_gram23_left.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram23_left :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram23_left

private def box26397_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram23_left 0 0 2 4 (-143759248153122) false).map Grid.toRows)
private def box26397_7_gram24_left : Option (Grid 12) := box26397_7_gram24_leftRows.map Grid.ofRows
private theorem box26397_7_gram24_left_eq : splitChild? row26397Orientation.signs box26397_7_gram23_left 0 0 2 4 (-143759248153122) false = box26397_7_gram24_left := by decide +kernel

private def box26397_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram23_left 0 0 2 4 (-143759248153122) true).map Grid.toRows)
private def box26397_7_gram24_right : Option (Grid 12) := box26397_7_gram24_rightRows.map Grid.ofRows
private theorem box26397_7_gram24_right_eq : splitChild? row26397Orientation.signs box26397_7_gram23_left 0 0 2 4 (-143759248153122) true = box26397_7_gram24_right := by decide +kernel

private def box26397_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram24_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_7_gram25_run0 : Option (Grid 12) := box26397_7_gram25_run0Rows.map Grid.ofRows
private theorem box26397_7_gram25_run0_eq : (box26397_7_gram24_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_7_gram25_run0 := by decide +kernel

private theorem box26397_7_gram25_run : box26397_7_gram24_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_7_gram25_run0 :=
  box26397_7_gram25_run0_eq

def box26397_7_gram25 : Tree 12 := .close 1 0x4120
private theorem box26397_7_gram25_checked : box26397_7_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram25_run (by decide +kernel)

private theorem box26397_7_gram26_run : box26397_7_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram24_right

private def box26397_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram24_right 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box26397_7_gram26_left : Option (Grid 12) := box26397_7_gram26_leftRows.map Grid.ofRows
private theorem box26397_7_gram26_left_eq : splitChild? row26397Orientation.signs box26397_7_gram24_right 0 0 4 7 (-90745389818229) false = box26397_7_gram26_left := by decide +kernel

private def box26397_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram24_right 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box26397_7_gram26_right : Option (Grid 12) := box26397_7_gram26_rightRows.map Grid.ofRows
private theorem box26397_7_gram26_right_eq : splitChild? row26397Orientation.signs box26397_7_gram24_right 0 0 4 7 (-90745389818229) true = box26397_7_gram26_right := by decide +kernel

private def box26397_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram26_left.bind (run row26397Orientation.signs 13 0xb1657094916490646340a497a29763946094a784967492747642))).map Grid.toRows)
private def box26397_7_gram27_run0 : Option (Grid 12) := box26397_7_gram27_run0Rows.map Grid.ofRows
private theorem box26397_7_gram27_run0_eq : (box26397_7_gram26_left.bind (run row26397Orientation.signs 13 0xb1657094916490646340a497a29763946094a784967492747642)) = box26397_7_gram27_run0 := by decide +kernel

private theorem box26397_7_gram27_run : box26397_7_gram26_left.bind (run row26397Orientation.signs 13 0xb1657094916490646340a497a29763946094a784967492747642) = box26397_7_gram27_run0 :=
  box26397_7_gram27_run0_eq

private def box26397_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram27_run0 0 0 2 4 (-125618996016051) false).map Grid.toRows)
private def box26397_7_gram27_left : Option (Grid 12) := box26397_7_gram27_leftRows.map Grid.ofRows
private theorem box26397_7_gram27_left_eq : splitChild? row26397Orientation.signs box26397_7_gram27_run0 0 0 2 4 (-125618996016051) false = box26397_7_gram27_left := by decide +kernel

private def box26397_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram27_run0 0 0 2 4 (-125618996016051) true).map Grid.toRows)
private def box26397_7_gram27_right : Option (Grid 12) := box26397_7_gram27_rightRows.map Grid.ofRows
private theorem box26397_7_gram27_right_eq : splitChild? row26397Orientation.signs box26397_7_gram27_run0 0 0 2 4 (-125618996016051) true = box26397_7_gram27_right := by decide +kernel

private def box26397_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram27_left.bind (run row26397Orientation.signs 32 0x7031732171b621b661b5b1a5ba74b2746593a732a132a4906340b476b17660947364a293a253a04290427132b471639471949674927473647164a293529376429132924032402140))).map Grid.toRows)
private def box26397_7_gram28_run0 : Option (Grid 12) := box26397_7_gram28_run0Rows.map Grid.ofRows
private theorem box26397_7_gram28_run0_eq : (box26397_7_gram27_left.bind (run row26397Orientation.signs 32 0x7031732171b621b661b5b1a5ba74b2746593a732a132a4906340b476b17660947364a293a253a04290427132b471639471949674927473647164a293529376429132924032402140)) = box26397_7_gram28_run0 := by decide +kernel

private def box26397_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram28_run0.bind (run row26397Orientation.signs 4 0x7031732171b621b6))).map Grid.toRows)
private def box26397_7_gram28_run32 : Option (Grid 12) := box26397_7_gram28_run32Rows.map Grid.ofRows
private theorem box26397_7_gram28_run32_eq : (box26397_7_gram28_run0.bind (run row26397Orientation.signs 4 0x7031732171b621b6)) = box26397_7_gram28_run32 := by decide +kernel

private theorem box26397_7_gram28_run : box26397_7_gram27_left.bind (run row26397Orientation.signs 36 0x7031732171b621b661b5b1a5ba74b2746593a732a132a4906340b476b17660947364a293a253a04290427132b471639471949674927473647164a293529376429132924032402140) = box26397_7_gram28_run32 :=
  run_from_eq row26397Orientation.signs 32 4 0x7031732171b621b661b5b1a5ba74b2746593a732a132a4906340b476b17660947364a293a253a04290427132b471639471949674927473647164a293529376429132924032402140 box26397_7_gram28_run0_eq (box26397_7_gram28_run32_eq)

def box26397_7_gram28 : Tree 12 := .close 36 0x7031732171b621b661b5b1a5ba74b2746593a732a132a4906340b476b17660947364a293a253a04290427132b471639471949674927473647164a293529376429132924032402140
private theorem box26397_7_gram28_checked : box26397_7_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram28_run (by decide +kernel)

private def box26397_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram27_right.bind (run row26397Orientation.signs 32 0xb176b1a5b794a13276b1b95132407140ba97b176a1b5b9a5b1a53264a132716063406140ba97b9a5ba74b974b964a25360429532a4909140b4769074a29352936072a0427042a432b4713210719421947094a293904291327132712032102194927473647642))).map Grid.toRows)
private def box26397_7_gram29_run0 : Option (Grid 12) := box26397_7_gram29_run0Rows.map Grid.ofRows
private theorem box26397_7_gram29_run0_eq : (box26397_7_gram27_right.bind (run row26397Orientation.signs 32 0xb176b1a5b794a13276b1b95132407140ba97b176a1b5b9a5b1a53264a132716063406140ba97b9a5ba74b974b964a25360429532a4909140b4769074a29352936072a0427042a432b4713210719421947094a293904291327132712032102194927473647642)) = box26397_7_gram29_run0 := by decide +kernel

private def box26397_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram29_run0.bind (run row26397Orientation.signs 19 0xb176b1a5b794a13276b1b95132407140ba97b176a1b5b9a5b1a53264a132716063406140ba97))).map Grid.toRows)
private def box26397_7_gram29_run32 : Option (Grid 12) := box26397_7_gram29_run32Rows.map Grid.ofRows
private theorem box26397_7_gram29_run32_eq : (box26397_7_gram29_run0.bind (run row26397Orientation.signs 19 0xb176b1a5b794a13276b1b95132407140ba97b176a1b5b9a5b1a53264a132716063406140ba97)) = box26397_7_gram29_run32 := by decide +kernel

private theorem box26397_7_gram29_run : box26397_7_gram27_right.bind (run row26397Orientation.signs 51 0xb176b1a5b794a13276b1b95132407140ba97b176a1b5b9a5b1a53264a132716063406140ba97b9a5ba74b974b964a25360429532a4909140b4769074a29352936072a0427042a432b4713210719421947094a293904291327132712032102194927473647642) = box26397_7_gram29_run32 :=
  run_from_eq row26397Orientation.signs 32 19 0xb176b1a5b794a13276b1b95132407140ba97b176a1b5b9a5b1a53264a132716063406140ba97b9a5ba74b974b964a25360429532a4909140b4769074a29352936072a0427042a432b4713210719421947094a293904291327132712032102194927473647642 box26397_7_gram29_run0_eq (box26397_7_gram29_run32_eq)

def box26397_7_gram29 : Tree 12 := .close 51 0xb176b1a5b794a13276b1b95132407140ba97b176a1b5b9a5b1a53264a132716063406140ba97b9a5ba74b974b964a25360429532a4909140b4769074a29352936072a0427042a432b4713210719421947094a293904291327132712032102194927473647642
private theorem box26397_7_gram29_checked : box26397_7_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram29_run (by decide +kernel)

def box26397_7_gram27 : Tree 12 := .split 13 0xb1657094916490646340a497a29763946094a784967492747642 2 4 (-125618996016051) box26397_7_gram28 box26397_7_gram29
private theorem box26397_7_gram27_checked : box26397_7_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram27_run box26397_7_gram27_left_eq box26397_7_gram27_right_eq box26397_7_gram28_checked box26397_7_gram29_checked

private def box26397_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram26_right.bind (run row26397Orientation.signs 3 0x906496747642))).map Grid.toRows)
private def box26397_7_gram30_run0 : Option (Grid 12) := box26397_7_gram30_run0Rows.map Grid.ofRows
private theorem box26397_7_gram30_run0_eq : (box26397_7_gram26_right.bind (run row26397Orientation.signs 3 0x906496747642)) = box26397_7_gram30_run0 := by decide +kernel

private theorem box26397_7_gram30_run : box26397_7_gram26_right.bind (run row26397Orientation.signs 3 0x906496747642) = box26397_7_gram30_run0 :=
  box26397_7_gram30_run0_eq

private def box26397_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram30_run0 0 0 2 4 (-125618996016051) false).map Grid.toRows)
private def box26397_7_gram30_left : Option (Grid 12) := box26397_7_gram30_leftRows.map Grid.ofRows
private theorem box26397_7_gram30_left_eq : splitChild? row26397Orientation.signs box26397_7_gram30_run0 0 0 2 4 (-125618996016051) false = box26397_7_gram30_left := by decide +kernel

private def box26397_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram30_run0 0 0 2 4 (-125618996016051) true).map Grid.toRows)
private def box26397_7_gram30_right : Option (Grid 12) := box26397_7_gram30_rightRows.map Grid.ofRows
private theorem box26397_7_gram30_right_eq : splitChild? row26397Orientation.signs box26397_7_gram30_run0 0 0 2 4 (-125618996016051) true = box26397_7_gram30_right := by decide +kernel

private def box26397_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram30_left.bind (run row26397Orientation.signs 20 0x61b5b17661b5b17661b5b17671327130719473646593913263406394609496747642704232402140))).map Grid.toRows)
private def box26397_7_gram31_run0 : Option (Grid 12) := box26397_7_gram31_run0Rows.map Grid.ofRows
private theorem box26397_7_gram31_run0_eq : (box26397_7_gram30_left.bind (run row26397Orientation.signs 20 0x61b5b17661b5b17661b5b17671327130719473646593913263406394609496747642704232402140)) = box26397_7_gram31_run0 := by decide +kernel

private theorem box26397_7_gram31_run : box26397_7_gram30_left.bind (run row26397Orientation.signs 20 0x61b5b17661b5b17661b5b17671327130719473646593913263406394609496747642704232402140) = box26397_7_gram31_run0 :=
  box26397_7_gram31_run0_eq

def box26397_7_gram31 : Tree 12 := .close 20 0x61b5b17661b5b17661b5b17671327130719473646593913263406394609496747642704232402140
private theorem box26397_7_gram31_checked : box26397_7_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram31_run (by decide +kernel)

private def box26397_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram30_right.bind (run row26397Orientation.signs 22 0xb964b476b4717130b1657094907265b1b1657194709473649164659390726340709663946094967492747642))).map Grid.toRows)
private def box26397_7_gram32_run0 : Option (Grid 12) := box26397_7_gram32_run0Rows.map Grid.ofRows
private theorem box26397_7_gram32_run0_eq : (box26397_7_gram30_right.bind (run row26397Orientation.signs 22 0xb964b476b4717130b1657094907265b1b1657194709473649164659390726340709663946094967492747642)) = box26397_7_gram32_run0 := by decide +kernel

private theorem box26397_7_gram32_run : box26397_7_gram30_right.bind (run row26397Orientation.signs 22 0xb964b476b4717130b1657094907265b1b1657194709473649164659390726340709663946094967492747642) = box26397_7_gram32_run0 :=
  box26397_7_gram32_run0_eq

private def box26397_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram32_run0 0 0 4 7 (-79145591760654) false).map Grid.toRows)
private def box26397_7_gram32_left : Option (Grid 12) := box26397_7_gram32_leftRows.map Grid.ofRows
private theorem box26397_7_gram32_left_eq : splitChild? row26397Orientation.signs box26397_7_gram32_run0 0 0 4 7 (-79145591760654) false = box26397_7_gram32_left := by decide +kernel

private def box26397_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram32_run0 0 0 4 7 (-79145591760654) true).map Grid.toRows)
private def box26397_7_gram32_right : Option (Grid 12) := box26397_7_gram32_rightRows.map Grid.ofRows
private theorem box26397_7_gram32_right_eq : splitChild? row26397Orientation.signs box26397_7_gram32_run0 0 0 4 7 (-79145591760654) true = box26397_7_gram32_right := by decide +kernel

private def box26397_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram32_left.bind (run row26397Orientation.signs 20 0x61b5b1946593b95195416340b14091409130b0749074b04360929072b387b4769674927473647642))).map Grid.toRows)
private def box26397_7_gram33_run0 : Option (Grid 12) := box26397_7_gram33_run0Rows.map Grid.ofRows
private theorem box26397_7_gram33_run0_eq : (box26397_7_gram32_left.bind (run row26397Orientation.signs 20 0x61b5b1946593b95195416340b14091409130b0749074b04360929072b387b4769674927473647642)) = box26397_7_gram33_run0 := by decide +kernel

private theorem box26397_7_gram33_run : box26397_7_gram32_left.bind (run row26397Orientation.signs 20 0x61b5b1946593b95195416340b14091409130b0749074b04360929072b387b4769674927473647642) = box26397_7_gram33_run0 :=
  box26397_7_gram33_run0_eq

def box26397_7_gram33 : Tree 12 := .close 20 0x61b5b1946593b95195416340b14091409130b0749074b04360929072b387b4769674927473647642
private theorem box26397_7_gram33_checked : box26397_7_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram33_run (by decide +kernel)

private def box26397_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram32_right.bind (run row26397Orientation.signs 19 0x61b5b1946593b9519541b14091409130b1769074b04390727130b47696749274b07473647642))).map Grid.toRows)
private def box26397_7_gram34_run0 : Option (Grid 12) := box26397_7_gram34_run0Rows.map Grid.ofRows
private theorem box26397_7_gram34_run0_eq : (box26397_7_gram32_right.bind (run row26397Orientation.signs 19 0x61b5b1946593b9519541b14091409130b1769074b04390727130b47696749274b07473647642)) = box26397_7_gram34_run0 := by decide +kernel

private theorem box26397_7_gram34_run : box26397_7_gram32_right.bind (run row26397Orientation.signs 19 0x61b5b1946593b9519541b14091409130b1769074b04390727130b47696749274b07473647642) = box26397_7_gram34_run0 :=
  box26397_7_gram34_run0_eq

def box26397_7_gram34 : Tree 12 := .close 19 0x61b5b1946593b9519541b14091409130b1769074b04390727130b47696749274b07473647642
private theorem box26397_7_gram34_checked : box26397_7_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram34_run (by decide +kernel)

def box26397_7_gram32 : Tree 12 := .split 22 0xb964b476b4717130b1657094907265b1b1657194709473649164659390726340709663946094967492747642 4 7 (-79145591760654) box26397_7_gram33 box26397_7_gram34
private theorem box26397_7_gram32_checked : box26397_7_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram32_run box26397_7_gram32_left_eq box26397_7_gram32_right_eq box26397_7_gram33_checked box26397_7_gram34_checked

def box26397_7_gram30 : Tree 12 := .split 3 0x906496747642 2 4 (-125618996016051) box26397_7_gram31 box26397_7_gram32
private theorem box26397_7_gram30_checked : box26397_7_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram30_run box26397_7_gram30_left_eq box26397_7_gram30_right_eq box26397_7_gram31_checked box26397_7_gram32_checked

def box26397_7_gram26 : Tree 12 := .split 0 0x0 4 7 (-90745389818229) box26397_7_gram27 box26397_7_gram30
private theorem box26397_7_gram26_checked : box26397_7_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram26_run box26397_7_gram26_left_eq box26397_7_gram26_right_eq box26397_7_gram27_checked box26397_7_gram30_checked

def box26397_7_gram24 : Tree 12 := .split 0 0x0 2 4 (-143759248153122) box26397_7_gram25 box26397_7_gram26
private theorem box26397_7_gram24_checked : box26397_7_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram24_run box26397_7_gram24_left_eq box26397_7_gram24_right_eq box26397_7_gram25_checked box26397_7_gram26_checked

private theorem box26397_7_gram35_run : box26397_7_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram23_right

private def box26397_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram23_right 0 0 2 4 (-143759248153122) false).map Grid.toRows)
private def box26397_7_gram35_left : Option (Grid 12) := box26397_7_gram35_leftRows.map Grid.ofRows
private theorem box26397_7_gram35_left_eq : splitChild? row26397Orientation.signs box26397_7_gram23_right 0 0 2 4 (-143759248153122) false = box26397_7_gram35_left := by decide +kernel

private def box26397_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram23_right 0 0 2 4 (-143759248153122) true).map Grid.toRows)
private def box26397_7_gram35_right : Option (Grid 12) := box26397_7_gram35_rightRows.map Grid.ofRows
private theorem box26397_7_gram35_right_eq : splitChild? row26397Orientation.signs box26397_7_gram23_right 0 0 2 4 (-143759248153122) true = box26397_7_gram35_right := by decide +kernel

private def box26397_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram35_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_7_gram36_run0 : Option (Grid 12) := box26397_7_gram36_run0Rows.map Grid.ofRows
private theorem box26397_7_gram36_run0_eq : (box26397_7_gram35_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_7_gram36_run0 := by decide +kernel

private theorem box26397_7_gram36_run : box26397_7_gram35_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_7_gram36_run0 :=
  box26397_7_gram36_run0_eq

def box26397_7_gram36 : Tree 12 := .close 1 0x4120
private theorem box26397_7_gram36_checked : box26397_7_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram36_run (by decide +kernel)

private theorem box26397_7_gram37_run : box26397_7_gram35_right.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram35_right :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram35_right

private def box26397_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram35_right 0 0 4 7 (-44346197587930) false).map Grid.toRows)
private def box26397_7_gram37_left : Option (Grid 12) := box26397_7_gram37_leftRows.map Grid.ofRows
private theorem box26397_7_gram37_left_eq : splitChild? row26397Orientation.signs box26397_7_gram35_right 0 0 4 7 (-44346197587930) false = box26397_7_gram37_left := by decide +kernel

private def box26397_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram35_right 0 0 4 7 (-44346197587930) true).map Grid.toRows)
private def box26397_7_gram37_right : Option (Grid 12) := box26397_7_gram37_rightRows.map Grid.ofRows
private theorem box26397_7_gram37_right_eq : splitChild? row26397Orientation.signs box26397_7_gram35_right 0 0 4 7 (-44346197587930) true = box26397_7_gram37_right := by decide +kernel

private theorem box26397_7_gram38_run : box26397_7_gram37_left.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram37_left :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram37_left

private def box26397_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram37_left 0 0 2 4 (-125618996016051) false).map Grid.toRows)
private def box26397_7_gram38_left : Option (Grid 12) := box26397_7_gram38_leftRows.map Grid.ofRows
private theorem box26397_7_gram38_left_eq : splitChild? row26397Orientation.signs box26397_7_gram37_left 0 0 2 4 (-125618996016051) false = box26397_7_gram38_left := by decide +kernel

private def box26397_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram37_left 0 0 2 4 (-125618996016051) true).map Grid.toRows)
private def box26397_7_gram38_right : Option (Grid 12) := box26397_7_gram38_rightRows.map Grid.ofRows
private theorem box26397_7_gram38_right_eq : splitChild? row26397Orientation.signs box26397_7_gram37_left 0 0 2 4 (-125618996016051) true = box26397_7_gram38_right := by decide +kernel

private def box26397_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram38_left.bind (run row26397Orientation.signs 14 0xa132a297a7b3b340b074b9647364a293b043b4769674927476423240))).map Grid.toRows)
private def box26397_7_gram39_run0 : Option (Grid 12) := box26397_7_gram39_run0Rows.map Grid.ofRows
private theorem box26397_7_gram39_run0_eq : (box26397_7_gram38_left.bind (run row26397Orientation.signs 14 0xa132a297a7b3b340b074b9647364a293b043b4769674927476423240)) = box26397_7_gram39_run0 := by decide +kernel

private theorem box26397_7_gram39_run : box26397_7_gram38_left.bind (run row26397Orientation.signs 14 0xa132a297a7b3b340b074b9647364a293b043b4769674927476423240) = box26397_7_gram39_run0 :=
  box26397_7_gram39_run0_eq

private def box26397_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram39_run0 0 0 4 7 (-55945995645505) false).map Grid.toRows)
private def box26397_7_gram39_left : Option (Grid 12) := box26397_7_gram39_leftRows.map Grid.ofRows
private theorem box26397_7_gram39_left_eq : splitChild? row26397Orientation.signs box26397_7_gram39_run0 0 0 4 7 (-55945995645505) false = box26397_7_gram39_left := by decide +kernel

private def box26397_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram39_run0 0 0 4 7 (-55945995645505) true).map Grid.toRows)
private def box26397_7_gram39_right : Option (Grid 12) := box26397_7_gram39_rightRows.map Grid.ofRows
private theorem box26397_7_gram39_right_eq : splitChild? row26397Orientation.signs box26397_7_gram39_run0 0 0 4 7 (-55945995645505) true = box26397_7_gram39_right := by decide +kernel

private def box26397_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram39_left.bind (run row26397Orientation.signs 10 0x61b565936340b140b476639460949674b0746074))).map Grid.toRows)
private def box26397_7_gram40_run0 : Option (Grid 12) := box26397_7_gram40_run0Rows.map Grid.ofRows
private theorem box26397_7_gram40_run0_eq : (box26397_7_gram39_left.bind (run row26397Orientation.signs 10 0x61b565936340b140b476639460949674b0746074)) = box26397_7_gram40_run0 := by decide +kernel

private theorem box26397_7_gram40_run : box26397_7_gram39_left.bind (run row26397Orientation.signs 10 0x61b565936340b140b476639460949674b0746074) = box26397_7_gram40_run0 :=
  box26397_7_gram40_run0_eq

def box26397_7_gram40 : Tree 12 := .close 10 0x61b565936340b140b476639460949674b0746074
private theorem box26397_7_gram40_checked : box26397_7_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram40_run (by decide +kernel)

private def box26397_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram39_right.bind (run row26397Orientation.signs 11 0xb9a3ba93ba53ba81b340b140b476b395b974b0747642))).map Grid.toRows)
private def box26397_7_gram41_run0 : Option (Grid 12) := box26397_7_gram41_run0Rows.map Grid.ofRows
private theorem box26397_7_gram41_run0_eq : (box26397_7_gram39_right.bind (run row26397Orientation.signs 11 0xb9a3ba93ba53ba81b340b140b476b395b974b0747642)) = box26397_7_gram41_run0 := by decide +kernel

private theorem box26397_7_gram41_run : box26397_7_gram39_right.bind (run row26397Orientation.signs 11 0xb9a3ba93ba53ba81b340b140b476b395b974b0747642) = box26397_7_gram41_run0 :=
  box26397_7_gram41_run0_eq

def box26397_7_gram41 : Tree 12 := .close 11 0xb9a3ba93ba53ba81b340b140b476b395b974b0747642
private theorem box26397_7_gram41_checked : box26397_7_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram41_run (by decide +kernel)

def box26397_7_gram39 : Tree 12 := .split 14 0xa132a297a7b3b340b074b9647364a293b043b4769674927476423240 4 7 (-55945995645505) box26397_7_gram40 box26397_7_gram41
private theorem box26397_7_gram39_checked : box26397_7_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram39_run box26397_7_gram39_left_eq box26397_7_gram39_right_eq box26397_7_gram40_checked box26397_7_gram41_checked

private def box26397_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram38_right.bind (run row26397Orientation.signs 6 0x70b4b964b043b47696747642))).map Grid.toRows)
private def box26397_7_gram42_run0 : Option (Grid 12) := box26397_7_gram42_run0Rows.map Grid.ofRows
private theorem box26397_7_gram42_run0_eq : (box26397_7_gram38_right.bind (run row26397Orientation.signs 6 0x70b4b964b043b47696747642)) = box26397_7_gram42_run0 := by decide +kernel

private theorem box26397_7_gram42_run : box26397_7_gram38_right.bind (run row26397Orientation.signs 6 0x70b4b964b043b47696747642) = box26397_7_gram42_run0 :=
  box26397_7_gram42_run0_eq

private def box26397_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram42_run0 0 0 4 7 (-55945995645505) false).map Grid.toRows)
private def box26397_7_gram42_left : Option (Grid 12) := box26397_7_gram42_leftRows.map Grid.ofRows
private theorem box26397_7_gram42_left_eq : splitChild? row26397Orientation.signs box26397_7_gram42_run0 0 0 4 7 (-55945995645505) false = box26397_7_gram42_left := by decide +kernel

private def box26397_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram42_run0 0 0 4 7 (-55945995645505) true).map Grid.toRows)
private def box26397_7_gram42_right : Option (Grid 12) := box26397_7_gram42_rightRows.map Grid.ofRows
private theorem box26397_7_gram42_right_eq : splitChild? row26397Orientation.signs box26397_7_gram42_run0 0 0 4 7 (-55945995645505) true = box26397_7_gram42_right := by decide +kernel

private def box26397_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram42_left.bind (run row26397Orientation.signs 26 0x61b5b194b9a3ba936593ba73b951b340b1409140913090747364b04390726340b476b16563946094b97496749274b07460747642))).map Grid.toRows)
private def box26397_7_gram43_run0 : Option (Grid 12) := box26397_7_gram43_run0Rows.map Grid.ofRows
private theorem box26397_7_gram43_run0_eq : (box26397_7_gram42_left.bind (run row26397Orientation.signs 26 0x61b5b194b9a3ba936593ba73b951b340b1409140913090747364b04390726340b476b16563946094b97496749274b07460747642)) = box26397_7_gram43_run0 := by decide +kernel

private theorem box26397_7_gram43_run : box26397_7_gram42_left.bind (run row26397Orientation.signs 26 0x61b5b194b9a3ba936593ba73b951b340b1409140913090747364b04390726340b476b16563946094b97496749274b07460747642) = box26397_7_gram43_run0 :=
  box26397_7_gram43_run0_eq

def box26397_7_gram43 : Tree 12 := .close 26 0x61b5b194b9a3ba936593ba73b951b340b1409140913090747364b04390726340b476b16563946094b97496749274b07460747642
private theorem box26397_7_gram43_checked : box26397_7_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram43_run (by decide +kernel)

private def box26397_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram42_right.bind (run row26397Orientation.signs 28 0xb165b174659365b16341b1407140713061b5b16570b4b07473646593b04365b16340b140b476b395b16563946094b9749674b07460747642))).map Grid.toRows)
private def box26397_7_gram44_run0 : Option (Grid 12) := box26397_7_gram44_run0Rows.map Grid.ofRows
private theorem box26397_7_gram44_run0_eq : (box26397_7_gram42_right.bind (run row26397Orientation.signs 28 0xb165b174659365b16341b1407140713061b5b16570b4b07473646593b04365b16340b140b476b395b16563946094b9749674b07460747642)) = box26397_7_gram44_run0 := by decide +kernel

private theorem box26397_7_gram44_run : box26397_7_gram42_right.bind (run row26397Orientation.signs 28 0xb165b174659365b16341b1407140713061b5b16570b4b07473646593b04365b16340b140b476b395b16563946094b9749674b07460747642) = box26397_7_gram44_run0 :=
  box26397_7_gram44_run0_eq

def box26397_7_gram44 : Tree 12 := .close 28 0xb165b174659365b16341b1407140713061b5b16570b4b07473646593b04365b16340b140b476b395b16563946094b9749674b07460747642
private theorem box26397_7_gram44_checked : box26397_7_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram44_run (by decide +kernel)

def box26397_7_gram42 : Tree 12 := .split 6 0x70b4b964b043b47696747642 4 7 (-55945995645505) box26397_7_gram43 box26397_7_gram44
private theorem box26397_7_gram42_checked : box26397_7_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram42_run box26397_7_gram42_left_eq box26397_7_gram42_right_eq box26397_7_gram43_checked box26397_7_gram44_checked

def box26397_7_gram38 : Tree 12 := .split 0 0x0 2 4 (-125618996016051) box26397_7_gram39 box26397_7_gram42
private theorem box26397_7_gram38_checked : box26397_7_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram38_run box26397_7_gram38_left_eq box26397_7_gram38_right_eq box26397_7_gram39_checked box26397_7_gram42_checked

private def box26397_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram37_right.bind (run row26397Orientation.signs 4 0xb043b47692747642))).map Grid.toRows)
private def box26397_7_gram45_run0 : Option (Grid 12) := box26397_7_gram45_run0Rows.map Grid.ofRows
private theorem box26397_7_gram45_run0_eq : (box26397_7_gram37_right.bind (run row26397Orientation.signs 4 0xb043b47692747642)) = box26397_7_gram45_run0 := by decide +kernel

private theorem box26397_7_gram45_run : box26397_7_gram37_right.bind (run row26397Orientation.signs 4 0xb043b47692747642) = box26397_7_gram45_run0 :=
  box26397_7_gram45_run0_eq

private def box26397_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram45_run0 0 0 2 4 (-125618996016051) false).map Grid.toRows)
private def box26397_7_gram45_left : Option (Grid 12) := box26397_7_gram45_leftRows.map Grid.ofRows
private theorem box26397_7_gram45_left_eq : splitChild? row26397Orientation.signs box26397_7_gram45_run0 0 0 2 4 (-125618996016051) false = box26397_7_gram45_left := by decide +kernel

private def box26397_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram45_run0 0 0 2 4 (-125618996016051) true).map Grid.toRows)
private def box26397_7_gram45_right : Option (Grid 12) := box26397_7_gram45_rightRows.map Grid.ofRows
private theorem box26397_7_gram45_right_eq : splitChild? row26397Orientation.signs box26397_7_gram45_run0 0 0 2 4 (-125618996016051) true = box26397_7_gram45_right := by decide +kernel

private def box26397_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram45_left.bind (run row26397Orientation.signs 32 0x21a8a297a1b5a7b3ba937382813282a132a18271a231a32171baa297a1b5b9a5b1a5a7b3ba93ba83ba53a132b940b340b140a29782b4b974b074a793a293b043907273407120b47692747364764271427042632132402140))).map Grid.toRows)
private def box26397_7_gram46_run0 : Option (Grid 12) := box26397_7_gram46_run0Rows.map Grid.ofRows
private theorem box26397_7_gram46_run0_eq : (box26397_7_gram45_left.bind (run row26397Orientation.signs 32 0x21a8a297a1b5a7b3ba937382813282a132a18271a231a32171baa297a1b5b9a5b1a5a7b3ba93ba83ba53a132b940b340b140a29782b4b974b074a793a293b043907273407120b47692747364764271427042632132402140)) = box26397_7_gram46_run0 := by decide +kernel

private def box26397_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram46_run0.bind (run row26397Orientation.signs 12 0x21a8a297a1b5a7b3ba937382813282a132a18271a231a321))).map Grid.toRows)
private def box26397_7_gram46_run32 : Option (Grid 12) := box26397_7_gram46_run32Rows.map Grid.ofRows
private theorem box26397_7_gram46_run32_eq : (box26397_7_gram46_run0.bind (run row26397Orientation.signs 12 0x21a8a297a1b5a7b3ba937382813282a132a18271a231a321)) = box26397_7_gram46_run32 := by decide +kernel

private theorem box26397_7_gram46_run : box26397_7_gram45_left.bind (run row26397Orientation.signs 44 0x21a8a297a1b5a7b3ba937382813282a132a18271a231a32171baa297a1b5b9a5b1a5a7b3ba93ba83ba53a132b940b340b140a29782b4b974b074a793a293b043907273407120b47692747364764271427042632132402140) = box26397_7_gram46_run32 :=
  run_from_eq row26397Orientation.signs 32 12 0x21a8a297a1b5a7b3ba937382813282a132a18271a231a32171baa297a1b5b9a5b1a5a7b3ba93ba83ba53a132b940b340b140a29782b4b974b074a793a293b043907273407120b47692747364764271427042632132402140 box26397_7_gram46_run0_eq (box26397_7_gram46_run32_eq)

def box26397_7_gram46 : Tree 12 := .close 44 0x21a8a297a1b5a7b3ba937382813282a132a18271a231a32171baa297a1b5b9a5b1a5a7b3ba93ba83ba53a132b940b340b140a29782b4b974b074a793a293b043907273407120b47692747364764271427042632132402140
private theorem box26397_7_gram46_checked : box26397_7_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram46_run (by decide +kernel)

private def box26397_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram45_right.bind (run row26397Orientation.signs 13 0xba93ba83ba53b953b940b340b476b074b9649072964276427042))).map Grid.toRows)
private def box26397_7_gram47_run0 : Option (Grid 12) := box26397_7_gram47_run0Rows.map Grid.ofRows
private theorem box26397_7_gram47_run0_eq : (box26397_7_gram45_right.bind (run row26397Orientation.signs 13 0xba93ba83ba53b953b940b340b476b074b9649072964276427042)) = box26397_7_gram47_run0 := by decide +kernel

private theorem box26397_7_gram47_run : box26397_7_gram45_right.bind (run row26397Orientation.signs 13 0xba93ba83ba53b953b940b340b476b074b9649072964276427042) = box26397_7_gram47_run0 :=
  box26397_7_gram47_run0_eq

def box26397_7_gram47 : Tree 12 := .close 13 0xba93ba83ba53b953b940b340b476b074b9649072964276427042
private theorem box26397_7_gram47_checked : box26397_7_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram47_run (by decide +kernel)

def box26397_7_gram45 : Tree 12 := .split 4 0xb043b47692747642 2 4 (-125618996016051) box26397_7_gram46 box26397_7_gram47
private theorem box26397_7_gram45_checked : box26397_7_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram45_run box26397_7_gram45_left_eq box26397_7_gram45_right_eq box26397_7_gram46_checked box26397_7_gram47_checked

def box26397_7_gram37 : Tree 12 := .split 0 0x0 4 7 (-44346197587930) box26397_7_gram38 box26397_7_gram45
private theorem box26397_7_gram37_checked : box26397_7_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram37_run box26397_7_gram37_left_eq box26397_7_gram37_right_eq box26397_7_gram38_checked box26397_7_gram45_checked

def box26397_7_gram35 : Tree 12 := .split 0 0x0 2 4 (-143759248153122) box26397_7_gram36 box26397_7_gram37
private theorem box26397_7_gram35_checked : box26397_7_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram35_run box26397_7_gram35_left_eq box26397_7_gram35_right_eq box26397_7_gram36_checked box26397_7_gram37_checked

def box26397_7_gram23 : Tree 12 := .split 1 0x2140 4 7 (-67545793703079) box26397_7_gram24 box26397_7_gram35
private theorem box26397_7_gram23_checked : box26397_7_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram23_run box26397_7_gram23_left_eq box26397_7_gram23_right_eq box26397_7_gram24_checked box26397_7_gram35_checked

private theorem box26397_7_gram48_run : box26397_7_gram22_right.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram22_right :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram22_right

private def box26397_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram22_right 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box26397_7_gram48_left : Option (Grid 12) := box26397_7_gram48_leftRows.map Grid.ofRows
private theorem box26397_7_gram48_left_eq : splitChild? row26397Orientation.signs box26397_7_gram22_right 0 0 4 7 (-67545793703079) false = box26397_7_gram48_left := by decide +kernel

private def box26397_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram22_right 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box26397_7_gram48_right : Option (Grid 12) := box26397_7_gram48_rightRows.map Grid.ofRows
private theorem box26397_7_gram48_right_eq : splitChild? row26397Orientation.signs box26397_7_gram22_right 0 0 4 7 (-67545793703079) true = box26397_7_gram48_right := by decide +kernel

private theorem box26397_7_gram49_run : box26397_7_gram48_left.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram48_left :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram48_left

private def box26397_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram48_left 0 0 2 4 (-64312672675880) false).map Grid.toRows)
private def box26397_7_gram49_left : Option (Grid 12) := box26397_7_gram49_leftRows.map Grid.ofRows
private theorem box26397_7_gram49_left_eq : splitChild? row26397Orientation.signs box26397_7_gram48_left 0 0 2 4 (-64312672675880) false = box26397_7_gram49_left := by decide +kernel

private def box26397_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram48_left 0 0 2 4 (-64312672675880) true).map Grid.toRows)
private def box26397_7_gram49_right : Option (Grid 12) := box26397_7_gram49_rightRows.map Grid.ofRows
private theorem box26397_7_gram49_right_eq : splitChild? row26397Orientation.signs box26397_7_gram48_left 0 0 2 4 (-64312672675880) true = box26397_7_gram49_right := by decide +kernel

private theorem box26397_7_gram50_run : box26397_7_gram49_left.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram49_left :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram49_left

private def box26397_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram49_left 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box26397_7_gram50_left : Option (Grid 12) := box26397_7_gram50_leftRows.map Grid.ofRows
private theorem box26397_7_gram50_left_eq : splitChild? row26397Orientation.signs box26397_7_gram49_left 0 0 4 7 (-90745389818229) false = box26397_7_gram50_left := by decide +kernel

private def box26397_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram49_left 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box26397_7_gram50_right : Option (Grid 12) := box26397_7_gram50_rightRows.map Grid.ofRows
private theorem box26397_7_gram50_right_eq : splitChild? row26397Orientation.signs box26397_7_gram49_left 0 0 4 7 (-90745389818229) true = box26397_7_gram50_right := by decide +kernel

private def box26397_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram50_left.bind (run row26397Orientation.signs 10 0x916490645293216052946094a784967492747642))).map Grid.toRows)
private def box26397_7_gram51_run0 : Option (Grid 12) := box26397_7_gram51_run0Rows.map Grid.ofRows
private theorem box26397_7_gram51_run0_eq : (box26397_7_gram50_left.bind (run row26397Orientation.signs 10 0x916490645293216052946094a784967492747642)) = box26397_7_gram51_run0 := by decide +kernel

private theorem box26397_7_gram51_run : box26397_7_gram50_left.bind (run row26397Orientation.signs 10 0x916490645293216052946094a784967492747642) = box26397_7_gram51_run0 :=
  box26397_7_gram51_run0_eq

private def box26397_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram51_run0 0 0 2 4 (-85895708277430) false).map Grid.toRows)
private def box26397_7_gram51_left : Option (Grid 12) := box26397_7_gram51_leftRows.map Grid.ofRows
private theorem box26397_7_gram51_left_eq : splitChild? row26397Orientation.signs box26397_7_gram51_run0 0 0 2 4 (-85895708277430) false = box26397_7_gram51_left := by decide +kernel

private def box26397_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram51_run0 0 0 2 4 (-85895708277430) true).map Grid.toRows)
private def box26397_7_gram51_right : Option (Grid 12) := box26397_7_gram51_rightRows.map Grid.ofRows
private theorem box26397_7_gram51_right_eq : splitChild? row26397Orientation.signs box26397_7_gram51_run0 0 0 2 4 (-85895708277430) true = box26397_7_gram51_right := by decide +kernel

private def box26397_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram51_left.bind (run row26397Orientation.signs 32 0xb096b076b9a5b095ba74b97495a3a793764290426042a7329532b051423153215021b960964021303210b476b9a59074736492a3a2935293ba73a253b962904260429532b471734063403240714021407130742073203210a49721949274b07473649164a293529360727042b26132907420321063942194709496749274706276429042))).map Grid.toRows)
private def box26397_7_gram52_run0 : Option (Grid 12) := box26397_7_gram52_run0Rows.map Grid.ofRows
private theorem box26397_7_gram52_run0_eq : (box26397_7_gram51_left.bind (run row26397Orientation.signs 32 0xb096b076b9a5b095ba74b97495a3a793764290426042a7329532b051423153215021b960964021303210b476b9a59074736492a3a2935293ba73a253b962904260429532b471734063403240714021407130742073203210a49721949274b07473649164a293529360727042b26132907420321063942194709496749274706276429042)) = box26397_7_gram52_run0 := by decide +kernel

private def box26397_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram52_run0.bind (run row26397Orientation.signs 32 0xb096b076b9a5b095ba74b97495a3a793764290426042a7329532b051423153215021b960964021303210b476b9a59074736492a3a2935293ba73a253b962904260429532))).map Grid.toRows)
private def box26397_7_gram52_run32 : Option (Grid 12) := box26397_7_gram52_run32Rows.map Grid.ofRows
private theorem box26397_7_gram52_run32_eq : (box26397_7_gram52_run0.bind (run row26397Orientation.signs 32 0xb096b076b9a5b095ba74b97495a3a793764290426042a7329532b051423153215021b960964021303210b476b9a59074736492a3a2935293ba73a253b962904260429532)) = box26397_7_gram52_run32 := by decide +kernel

private def box26397_7_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram52_run32.bind (run row26397Orientation.signs 2 0xb096b076))).map Grid.toRows)
private def box26397_7_gram52_run64 : Option (Grid 12) := box26397_7_gram52_run64Rows.map Grid.ofRows
private theorem box26397_7_gram52_run64_eq : (box26397_7_gram52_run32.bind (run row26397Orientation.signs 2 0xb096b076)) = box26397_7_gram52_run64 := by decide +kernel

private theorem box26397_7_gram52_run : box26397_7_gram51_left.bind (run row26397Orientation.signs 66 0xb096b076b9a5b095ba74b97495a3a793764290426042a7329532b051423153215021b960964021303210b476b9a59074736492a3a2935293ba73a253b962904260429532b471734063403240714021407130742073203210a49721949274b07473649164a293529360727042b26132907420321063942194709496749274706276429042) = box26397_7_gram52_run64 :=
  run_from_eq row26397Orientation.signs 32 34 0xb096b076b9a5b095ba74b97495a3a793764290426042a7329532b051423153215021b960964021303210b476b9a59074736492a3a2935293ba73a253b962904260429532b471734063403240714021407130742073203210a49721949274b07473649164a293529360727042b26132907420321063942194709496749274706276429042 box26397_7_gram52_run0_eq (run_from_eq row26397Orientation.signs 32 2 0xb096b076b9a5b095ba74b97495a3a793764290426042a7329532b051423153215021b960964021303210b476b9a59074736492a3a2935293ba73a253b962904260429532 box26397_7_gram52_run32_eq (box26397_7_gram52_run64_eq))

def box26397_7_gram52 : Tree 12 := .close 66 0xb096b076b9a5b095ba74b97495a3a793764290426042a7329532b051423153215021b960964021303210b476b9a59074736492a3a2935293ba73a253b962904260429532b471734063403240714021407130742073203210a49721949274b07473649164a293529360727042b26132907420321063942194709496749274706276429042
private theorem box26397_7_gram52_checked : box26397_7_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram52_run (by decide +kernel)

private def box26397_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram51_right.bind (run row26397Orientation.signs 30 0x10b6b096b076b9a59674907495a3ba736072b96276429342734270429532b26142313240214021307420321021947094967492747064609276429042))).map Grid.toRows)
private def box26397_7_gram53_run0 : Option (Grid 12) := box26397_7_gram53_run0Rows.map Grid.ofRows
private theorem box26397_7_gram53_run0_eq : (box26397_7_gram51_right.bind (run row26397Orientation.signs 30 0x10b6b096b076b9a59674907495a3ba736072b96276429342734270429532b26142313240214021307420321021947094967492747064609276429042)) = box26397_7_gram53_run0 := by decide +kernel

private theorem box26397_7_gram53_run : box26397_7_gram51_right.bind (run row26397Orientation.signs 30 0x10b6b096b076b9a59674907495a3ba736072b96276429342734270429532b26142313240214021307420321021947094967492747064609276429042) = box26397_7_gram53_run0 :=
  box26397_7_gram53_run0_eq

def box26397_7_gram53 : Tree 12 := .close 30 0x10b6b096b076b9a59674907495a3ba736072b96276429342734270429532b26142313240214021307420321021947094967492747064609276429042
private theorem box26397_7_gram53_checked : box26397_7_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram53_run (by decide +kernel)

def box26397_7_gram51 : Tree 12 := .split 10 0x916490645293216052946094a784967492747642 2 4 (-85895708277430) box26397_7_gram52 box26397_7_gram53
private theorem box26397_7_gram51_checked : box26397_7_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram51_run box26397_7_gram51_left_eq box26397_7_gram51_right_eq box26397_7_gram52_checked box26397_7_gram53_checked

private def box26397_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram50_right.bind (run row26397Orientation.signs 4 0x6094967492747642))).map Grid.toRows)
private def box26397_7_gram54_run0 : Option (Grid 12) := box26397_7_gram54_run0Rows.map Grid.ofRows
private theorem box26397_7_gram54_run0_eq : (box26397_7_gram50_right.bind (run row26397Orientation.signs 4 0x6094967492747642)) = box26397_7_gram54_run0 := by decide +kernel

private theorem box26397_7_gram54_run : box26397_7_gram50_right.bind (run row26397Orientation.signs 4 0x6094967492747642) = box26397_7_gram54_run0 :=
  box26397_7_gram54_run0_eq

private def box26397_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram54_run0 0 0 2 4 (-85895708277430) false).map Grid.toRows)
private def box26397_7_gram54_left : Option (Grid 12) := box26397_7_gram54_leftRows.map Grid.ofRows
private theorem box26397_7_gram54_left_eq : splitChild? row26397Orientation.signs box26397_7_gram54_run0 0 0 2 4 (-85895708277430) false = box26397_7_gram54_left := by decide +kernel

private def box26397_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram54_run0 0 0 2 4 (-85895708277430) true).map Grid.toRows)
private def box26397_7_gram54_right : Option (Grid 12) := box26397_7_gram54_rightRows.map Grid.ofRows
private theorem box26397_7_gram54_right_eq : splitChild? row26397Orientation.signs box26397_7_gram54_run0 0 0 2 4 (-85895708277430) true = box26397_7_gram54_right := by decide +kernel

private def box26397_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram54_left.bind (run row26397Orientation.signs 6 0x742070646092904292747642))).map Grid.toRows)
private def box26397_7_gram55_run0 : Option (Grid 12) := box26397_7_gram55_run0Rows.map Grid.ofRows
private theorem box26397_7_gram55_run0_eq : (box26397_7_gram54_left.bind (run row26397Orientation.signs 6 0x742070646092904292747642)) = box26397_7_gram55_run0 := by decide +kernel

private theorem box26397_7_gram55_run : box26397_7_gram54_left.bind (run row26397Orientation.signs 6 0x742070646092904292747642) = box26397_7_gram55_run0 :=
  box26397_7_gram55_run0_eq

def box26397_7_gram55 : Tree 12 := .close 6 0x742070646092904292747642
private theorem box26397_7_gram55_checked : box26397_7_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram55_run (by decide +kernel)

private def box26397_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram54_right.bind (run row26397Orientation.signs 4 0x9072706290427042))).map Grid.toRows)
private def box26397_7_gram56_run0 : Option (Grid 12) := box26397_7_gram56_run0Rows.map Grid.ofRows
private theorem box26397_7_gram56_run0_eq : (box26397_7_gram54_right.bind (run row26397Orientation.signs 4 0x9072706290427042)) = box26397_7_gram56_run0 := by decide +kernel

private theorem box26397_7_gram56_run : box26397_7_gram54_right.bind (run row26397Orientation.signs 4 0x9072706290427042) = box26397_7_gram56_run0 :=
  box26397_7_gram56_run0_eq

def box26397_7_gram56 : Tree 12 := .close 4 0x9072706290427042
private theorem box26397_7_gram56_checked : box26397_7_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram56_run (by decide +kernel)

def box26397_7_gram54 : Tree 12 := .split 4 0x6094967492747642 2 4 (-85895708277430) box26397_7_gram55 box26397_7_gram56
private theorem box26397_7_gram54_checked : box26397_7_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram54_run box26397_7_gram54_left_eq box26397_7_gram54_right_eq box26397_7_gram55_checked box26397_7_gram56_checked

def box26397_7_gram50 : Tree 12 := .split 0 0x0 4 7 (-90745389818229) box26397_7_gram51 box26397_7_gram54
private theorem box26397_7_gram50_checked : box26397_7_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram50_run box26397_7_gram50_left_eq box26397_7_gram50_right_eq box26397_7_gram51_checked box26397_7_gram54_checked

private def box26397_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram49_right.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_7_gram57_run0 : Option (Grid 12) := box26397_7_gram57_run0Rows.map Grid.ofRows
private theorem box26397_7_gram57_run0_eq : (box26397_7_gram49_right.bind (run row26397Orientation.signs 1 0x9274)) = box26397_7_gram57_run0 := by decide +kernel

private theorem box26397_7_gram57_run : box26397_7_gram49_right.bind (run row26397Orientation.signs 1 0x9274) = box26397_7_gram57_run0 :=
  box26397_7_gram57_run0_eq

private def box26397_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram57_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box26397_7_gram57_left : Option (Grid 12) := box26397_7_gram57_leftRows.map Grid.ofRows
private theorem box26397_7_gram57_left_eq : splitChild? row26397Orientation.signs box26397_7_gram57_run0 0 0 4 7 (-90745389818229) false = box26397_7_gram57_left := by decide +kernel

private def box26397_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram57_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box26397_7_gram57_right : Option (Grid 12) := box26397_7_gram57_rightRows.map Grid.ofRows
private theorem box26397_7_gram57_right_eq : splitChild? row26397Orientation.signs box26397_7_gram57_run0 0 0 4 7 (-90745389818229) true = box26397_7_gram57_right := by decide +kernel

private def box26397_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram57_left.bind (run row26397Orientation.signs 13 0x2140213042102194913232902160914090629042967492747642))).map Grid.toRows)
private def box26397_7_gram58_run0 : Option (Grid 12) := box26397_7_gram58_run0Rows.map Grid.ofRows
private theorem box26397_7_gram58_run0_eq : (box26397_7_gram57_left.bind (run row26397Orientation.signs 13 0x2140213042102194913232902160914090629042967492747642)) = box26397_7_gram58_run0 := by decide +kernel

private theorem box26397_7_gram58_run : box26397_7_gram57_left.bind (run row26397Orientation.signs 13 0x2140213042102194913232902160914090629042967492747642) = box26397_7_gram58_run0 :=
  box26397_7_gram58_run0_eq

def box26397_7_gram58 : Tree 12 := .close 13 0x2140213042102194913232902160914090629042967492747642
private theorem box26397_7_gram58_checked : box26397_7_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram58_run (by decide +kernel)

private def box26397_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram57_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_7_gram59_run0 : Option (Grid 12) := box26397_7_gram59_run0Rows.map Grid.ofRows
private theorem box26397_7_gram59_run0_eq : (box26397_7_gram57_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_7_gram59_run0 := by decide +kernel

private theorem box26397_7_gram59_run : box26397_7_gram57_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_7_gram59_run0 :=
  box26397_7_gram59_run0_eq

def box26397_7_gram59 : Tree 12 := .close 3 0x907490727042
private theorem box26397_7_gram59_checked : box26397_7_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram59_run (by decide +kernel)

def box26397_7_gram57 : Tree 12 := .split 1 0x9274 4 7 (-90745389818229) box26397_7_gram58 box26397_7_gram59
private theorem box26397_7_gram57_checked : box26397_7_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram57_run box26397_7_gram57_left_eq box26397_7_gram57_right_eq box26397_7_gram58_checked box26397_7_gram59_checked

def box26397_7_gram49 : Tree 12 := .split 0 0x0 2 4 (-64312672675880) box26397_7_gram50 box26397_7_gram57
private theorem box26397_7_gram49_checked : box26397_7_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram49_run box26397_7_gram49_left_eq box26397_7_gram49_right_eq box26397_7_gram50_checked box26397_7_gram57_checked

private theorem box26397_7_gram60_run : box26397_7_gram48_right.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram48_right :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram48_right

private def box26397_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram48_right 0 0 2 4 (-64312672675880) false).map Grid.toRows)
private def box26397_7_gram60_left : Option (Grid 12) := box26397_7_gram60_leftRows.map Grid.ofRows
private theorem box26397_7_gram60_left_eq : splitChild? row26397Orientation.signs box26397_7_gram48_right 0 0 2 4 (-64312672675880) false = box26397_7_gram60_left := by decide +kernel

private def box26397_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram48_right 0 0 2 4 (-64312672675880) true).map Grid.toRows)
private def box26397_7_gram60_right : Option (Grid 12) := box26397_7_gram60_rightRows.map Grid.ofRows
private theorem box26397_7_gram60_right_eq : splitChild? row26397Orientation.signs box26397_7_gram48_right 0 0 2 4 (-64312672675880) true = box26397_7_gram60_right := by decide +kernel

private theorem box26397_7_gram61_run : box26397_7_gram60_left.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram60_left :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram60_left

private def box26397_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram60_left 0 0 4 7 (-44346197587930) false).map Grid.toRows)
private def box26397_7_gram61_left : Option (Grid 12) := box26397_7_gram61_leftRows.map Grid.ofRows
private theorem box26397_7_gram61_left_eq : splitChild? row26397Orientation.signs box26397_7_gram60_left 0 0 4 7 (-44346197587930) false = box26397_7_gram61_left := by decide +kernel

private def box26397_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram60_left 0 0 4 7 (-44346197587930) true).map Grid.toRows)
private def box26397_7_gram61_right : Option (Grid 12) := box26397_7_gram61_rightRows.map Grid.ofRows
private theorem box26397_7_gram61_right_eq : splitChild? row26397Orientation.signs box26397_7_gram60_left 0 0 4 7 (-44346197587930) true = box26397_7_gram61_right := by decide +kernel

private def box26397_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram61_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_7_gram62_run0 : Option (Grid 12) := box26397_7_gram62_run0Rows.map Grid.ofRows
private theorem box26397_7_gram62_run0_eq : (box26397_7_gram61_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_7_gram62_run0 := by decide +kernel

private theorem box26397_7_gram62_run : box26397_7_gram61_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_7_gram62_run0 :=
  box26397_7_gram62_run0_eq

private def box26397_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram62_run0 0 0 2 4 (-85895708277430) false).map Grid.toRows)
private def box26397_7_gram62_left : Option (Grid 12) := box26397_7_gram62_leftRows.map Grid.ofRows
private theorem box26397_7_gram62_left_eq : splitChild? row26397Orientation.signs box26397_7_gram62_run0 0 0 2 4 (-85895708277430) false = box26397_7_gram62_left := by decide +kernel

private def box26397_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram62_run0 0 0 2 4 (-85895708277430) true).map Grid.toRows)
private def box26397_7_gram62_right : Option (Grid 12) := box26397_7_gram62_rightRows.map Grid.ofRows
private theorem box26397_7_gram62_right_eq : splitChild? row26397Orientation.signs box26397_7_gram62_run0 0 0 2 4 (-85895708277430) true = box26397_7_gram62_right := by decide +kernel

private def box26397_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram62_left.bind (run row26397Orientation.signs 4 0x7094907490727042))).map Grid.toRows)
private def box26397_7_gram63_run0 : Option (Grid 12) := box26397_7_gram63_run0Rows.map Grid.ofRows
private theorem box26397_7_gram63_run0_eq : (box26397_7_gram62_left.bind (run row26397Orientation.signs 4 0x7094907490727042)) = box26397_7_gram63_run0 := by decide +kernel

private theorem box26397_7_gram63_run : box26397_7_gram62_left.bind (run row26397Orientation.signs 4 0x7094907490727042) = box26397_7_gram63_run0 :=
  box26397_7_gram63_run0_eq

def box26397_7_gram63 : Tree 12 := .close 4 0x7094907490727042
private theorem box26397_7_gram63_checked : box26397_7_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram63_run (by decide +kernel)

private def box26397_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram62_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_7_gram64_run0 : Option (Grid 12) := box26397_7_gram64_run0Rows.map Grid.ofRows
private theorem box26397_7_gram64_run0_eq : (box26397_7_gram62_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_7_gram64_run0 := by decide +kernel

private theorem box26397_7_gram64_run : box26397_7_gram62_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_7_gram64_run0 :=
  box26397_7_gram64_run0_eq

def box26397_7_gram64 : Tree 12 := .close 3 0x907490727042
private theorem box26397_7_gram64_checked : box26397_7_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram64_run (by decide +kernel)

def box26397_7_gram62 : Tree 12 := .split 1 0x9274 2 4 (-85895708277430) box26397_7_gram63 box26397_7_gram64
private theorem box26397_7_gram62_checked : box26397_7_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram62_run box26397_7_gram62_left_eq box26397_7_gram62_right_eq box26397_7_gram63_checked box26397_7_gram64_checked

private def box26397_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram61_right.bind (run row26397Orientation.signs 9 0x21747140712075a9a7932160607476427042))).map Grid.toRows)
private def box26397_7_gram65_run0 : Option (Grid 12) := box26397_7_gram65_run0Rows.map Grid.ofRows
private theorem box26397_7_gram65_run0_eq : (box26397_7_gram61_right.bind (run row26397Orientation.signs 9 0x21747140712075a9a7932160607476427042)) = box26397_7_gram65_run0 := by decide +kernel

private theorem box26397_7_gram65_run : box26397_7_gram61_right.bind (run row26397Orientation.signs 9 0x21747140712075a9a7932160607476427042) = box26397_7_gram65_run0 :=
  box26397_7_gram65_run0_eq

private def box26397_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram65_run0 0 0 2 4 (-85895708277430) false).map Grid.toRows)
private def box26397_7_gram65_left : Option (Grid 12) := box26397_7_gram65_leftRows.map Grid.ofRows
private theorem box26397_7_gram65_left_eq : splitChild? row26397Orientation.signs box26397_7_gram65_run0 0 0 2 4 (-85895708277430) false = box26397_7_gram65_left := by decide +kernel

private def box26397_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram65_run0 0 0 2 4 (-85895708277430) true).map Grid.toRows)
private def box26397_7_gram65_right : Option (Grid 12) := box26397_7_gram65_rightRows.map Grid.ofRows
private theorem box26397_7_gram65_right_eq : splitChild? row26397Orientation.signs box26397_7_gram65_run0 0 0 2 4 (-85895708277430) true = box26397_7_gram65_right := by decide +kernel

private def box26397_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram65_left.bind (run row26397Orientation.signs 19 0xb35454b3b47154717531b3407340714071b8b187b476b176b0766174b0747642714270426042))).map Grid.toRows)
private def box26397_7_gram66_run0 : Option (Grid 12) := box26397_7_gram66_run0Rows.map Grid.ofRows
private theorem box26397_7_gram66_run0_eq : (box26397_7_gram65_left.bind (run row26397Orientation.signs 19 0xb35454b3b47154717531b3407340714071b8b187b476b176b0766174b0747642714270426042)) = box26397_7_gram66_run0 := by decide +kernel

private theorem box26397_7_gram66_run : box26397_7_gram65_left.bind (run row26397Orientation.signs 19 0xb35454b3b47154717531b3407340714071b8b187b476b176b0766174b0747642714270426042) = box26397_7_gram66_run0 :=
  box26397_7_gram66_run0_eq

def box26397_7_gram66 : Tree 12 := .close 19 0xb35454b3b47154717531b3407340714071b8b187b476b176b0766174b0747642714270426042
private theorem box26397_7_gram66_checked : box26397_7_gram66.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram66_run (by decide +kernel)

private def box26397_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram65_right.bind (run row26397Orientation.signs 3 0x312032412140))).map Grid.toRows)
private def box26397_7_gram67_run0 : Option (Grid 12) := box26397_7_gram67_run0Rows.map Grid.ofRows
private theorem box26397_7_gram67_run0_eq : (box26397_7_gram65_right.bind (run row26397Orientation.signs 3 0x312032412140)) = box26397_7_gram67_run0 := by decide +kernel

private theorem box26397_7_gram67_run : box26397_7_gram65_right.bind (run row26397Orientation.signs 3 0x312032412140) = box26397_7_gram67_run0 :=
  box26397_7_gram67_run0_eq

def box26397_7_gram67 : Tree 12 := .close 3 0x312032412140
private theorem box26397_7_gram67_checked : box26397_7_gram67.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram67_run (by decide +kernel)

def box26397_7_gram65 : Tree 12 := .split 9 0x21747140712075a9a7932160607476427042 2 4 (-85895708277430) box26397_7_gram66 box26397_7_gram67
private theorem box26397_7_gram65_checked : box26397_7_gram65.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram61_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram65_run box26397_7_gram65_left_eq box26397_7_gram65_right_eq box26397_7_gram66_checked box26397_7_gram67_checked

def box26397_7_gram61 : Tree 12 := .split 0 0x0 4 7 (-44346197587930) box26397_7_gram62 box26397_7_gram65
private theorem box26397_7_gram61_checked : box26397_7_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram61_run box26397_7_gram61_left_eq box26397_7_gram61_right_eq box26397_7_gram62_checked box26397_7_gram65_checked

private def box26397_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram60_right.bind (run row26397Orientation.signs 13 0x4032423132402140423032102174327073407140713073207042))).map Grid.toRows)
private def box26397_7_gram68_run0 : Option (Grid 12) := box26397_7_gram68_run0Rows.map Grid.ofRows
private theorem box26397_7_gram68_run0_eq : (box26397_7_gram60_right.bind (run row26397Orientation.signs 13 0x4032423132402140423032102174327073407140713073207042)) = box26397_7_gram68_run0 := by decide +kernel

private theorem box26397_7_gram68_run : box26397_7_gram60_right.bind (run row26397Orientation.signs 13 0x4032423132402140423032102174327073407140713073207042) = box26397_7_gram68_run0 :=
  box26397_7_gram68_run0_eq

def box26397_7_gram68 : Tree 12 := .close 13 0x4032423132402140423032102174327073407140713073207042
private theorem box26397_7_gram68_checked : box26397_7_gram68.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram68_run (by decide +kernel)

def box26397_7_gram60 : Tree 12 := .split 0 0x0 2 4 (-64312672675880) box26397_7_gram61 box26397_7_gram68
private theorem box26397_7_gram60_checked : box26397_7_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram48_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram60_run box26397_7_gram60_left_eq box26397_7_gram60_right_eq box26397_7_gram61_checked box26397_7_gram68_checked

def box26397_7_gram48 : Tree 12 := .split 0 0x0 4 7 (-67545793703079) box26397_7_gram49 box26397_7_gram60
private theorem box26397_7_gram48_checked : box26397_7_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram48_run box26397_7_gram48_left_eq box26397_7_gram48_right_eq box26397_7_gram49_checked box26397_7_gram60_checked

def box26397_7_gram22 : Tree 12 := .split 0 0x0 2 4 (-107478743878980) box26397_7_gram23 box26397_7_gram48
theorem box26397_7_gram22_checked : box26397_7_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram22_run box26397_7_gram22_left_eq box26397_7_gram22_right_eq box26397_7_gram23_checked box26397_7_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
