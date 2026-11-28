module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

/-! # Gram checks for row 26397 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_15_gram64_run : box26397_15_gram63_left.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram63_left :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram63_left

private def box26397_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram63_left 0 0 2 4 (-120012369432295) false).map Grid.toRows)
private def box26397_15_gram64_left : Option (Grid 12) := box26397_15_gram64_leftRows.map Grid.ofRows
private theorem box26397_15_gram64_left_eq : splitChild? row26397Orientation.signs box26397_15_gram63_left 0 0 2 4 (-120012369432295) false = box26397_15_gram64_left := by decide +kernel

private def box26397_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram63_left 0 0 2 4 (-120012369432295) true).map Grid.toRows)
private def box26397_15_gram64_right : Option (Grid 12) := box26397_15_gram64_rightRows.map Grid.ofRows
private theorem box26397_15_gram64_right_eq : splitChild? row26397Orientation.signs box26397_15_gram63_left 0 0 2 4 (-120012369432295) true = box26397_15_gram64_right := by decide +kernel

private def box26397_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram64_left.bind (run row26397Orientation.signs 9 0xb964b4769674b46276427042632132402140))).map Grid.toRows)
private def box26397_15_gram65_run0 : Option (Grid 12) := box26397_15_gram65_run0Rows.map Grid.ofRows
private theorem box26397_15_gram65_run0_eq : (box26397_15_gram64_left.bind (run row26397Orientation.signs 9 0xb964b4769674b46276427042632132402140)) = box26397_15_gram65_run0 := by decide +kernel

private theorem box26397_15_gram65_run : box26397_15_gram64_left.bind (run row26397Orientation.signs 9 0xb964b4769674b46276427042632132402140) = box26397_15_gram65_run0 :=
  box26397_15_gram65_run0_eq

private def box26397_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram65_run0 0 0 4 7 (-63593088021572) false).map Grid.toRows)
private def box26397_15_gram65_left : Option (Grid 12) := box26397_15_gram65_leftRows.map Grid.ofRows
private theorem box26397_15_gram65_left_eq : splitChild? row26397Orientation.signs box26397_15_gram65_run0 0 0 4 7 (-63593088021572) false = box26397_15_gram65_left := by decide +kernel

private def box26397_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram65_run0 0 0 4 7 (-63593088021572) true).map Grid.toRows)
private def box26397_15_gram65_right : Option (Grid 12) := box26397_15_gram65_rightRows.map Grid.ofRows
private theorem box26397_15_gram65_right_eq : splitChild? row26397Orientation.signs box26397_15_gram65_run0 0 0 4 7 (-63593088021572) true = box26397_15_gram65_right := by decide +kernel

private def box26397_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram65_left.bind (run row26397Orientation.signs 13 0x71327194907473649042a4329132a2976394a784967492747642))).map Grid.toRows)
private def box26397_15_gram66_run0 : Option (Grid 12) := box26397_15_gram66_run0Rows.map Grid.ofRows
private theorem box26397_15_gram66_run0_eq : (box26397_15_gram65_left.bind (run row26397Orientation.signs 13 0x71327194907473649042a4329132a2976394a784967492747642)) = box26397_15_gram66_run0 := by decide +kernel

private theorem box26397_15_gram66_run : box26397_15_gram65_left.bind (run row26397Orientation.signs 13 0x71327194907473649042a4329132a2976394a784967492747642) = box26397_15_gram66_run0 :=
  box26397_15_gram66_run0_eq

private def box26397_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram66_run0 0 0 2 4 (-127561983268375) false).map Grid.toRows)
private def box26397_15_gram66_left : Option (Grid 12) := box26397_15_gram66_leftRows.map Grid.ofRows
private theorem box26397_15_gram66_left_eq : splitChild? row26397Orientation.signs box26397_15_gram66_run0 0 0 2 4 (-127561983268375) false = box26397_15_gram66_left := by decide +kernel

private def box26397_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram66_run0 0 0 2 4 (-127561983268375) true).map Grid.toRows)
private def box26397_15_gram66_right : Option (Grid 12) := box26397_15_gram66_rightRows.map Grid.ofRows
private theorem box26397_15_gram66_right_eq : splitChild? row26397Orientation.signs box26397_15_gram66_run0 0 0 2 4 (-127561983268375) true = box26397_15_gram66_right := by decide +kernel

private def box26397_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram66_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_15_gram67_run0 : Option (Grid 12) := box26397_15_gram67_run0Rows.map Grid.ofRows
private theorem box26397_15_gram67_run0_eq : (box26397_15_gram66_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_15_gram67_run0 := by decide +kernel

private theorem box26397_15_gram67_run : box26397_15_gram66_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_15_gram67_run0 :=
  box26397_15_gram67_run0_eq

def box26397_15_gram67 : Tree 12 := .close 1 0x4120
private theorem box26397_15_gram67_checked : box26397_15_gram67.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram67_run (by decide +kernel)

private def box26397_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram66_right.bind (run row26397Orientation.signs 32 0x21a8a1b5b174ba428132a2b18271b261ba21a4907140a297a1b5b1a571b470b4a042a132a2b1a761b261b041a041a490ba97a297a1b5b1a5a1328132a761a6b8ba97a2978297a1b5a793a0428671b9a898b7ba97a297b176ba74b9749874b27461747364a793a293b043a4906340714084b7b476927473647642a04270426042))).map Grid.toRows)
private def box26397_15_gram68_run0 : Option (Grid 12) := box26397_15_gram68_run0Rows.map Grid.ofRows
private theorem box26397_15_gram68_run0_eq : (box26397_15_gram66_right.bind (run row26397Orientation.signs 32 0x21a8a1b5b174ba428132a2b18271b261ba21a4907140a297a1b5b1a571b470b4a042a132a2b1a761b261b041a041a490ba97a297a1b5b1a5a1328132a761a6b8ba97a2978297a1b5a793a0428671b9a898b7ba97a297b176ba74b9749874b27461747364a793a293b043a4906340714084b7b476927473647642a04270426042)) = box26397_15_gram68_run0 := by decide +kernel

private def box26397_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram68_run0.bind (run row26397Orientation.signs 32 0x21a8a1b5b174ba428132a2b18271b261ba21a4907140a297a1b5b1a571b470b4a042a132a2b1a761b261b041a041a490ba97a297a1b5b1a5a1328132a761a6b8))).map Grid.toRows)
private def box26397_15_gram68_run32 : Option (Grid 12) := box26397_15_gram68_run32Rows.map Grid.ofRows
private theorem box26397_15_gram68_run32_eq : (box26397_15_gram68_run0.bind (run row26397Orientation.signs 32 0x21a8a1b5b174ba428132a2b18271b261ba21a4907140a297a1b5b1a571b470b4a042a132a2b1a761b261b041a041a490ba97a297a1b5b1a5a1328132a761a6b8)) = box26397_15_gram68_run32 := by decide +kernel

private theorem box26397_15_gram68_run : box26397_15_gram66_right.bind (run row26397Orientation.signs 64 0x21a8a1b5b174ba428132a2b18271b261ba21a4907140a297a1b5b1a571b470b4a042a132a2b1a761b261b041a041a490ba97a297a1b5b1a5a1328132a761a6b8ba97a2978297a1b5a793a0428671b9a898b7ba97a297b176ba74b9749874b27461747364a793a293b043a4906340714084b7b476927473647642a04270426042) = box26397_15_gram68_run32 :=
  run_from_eq row26397Orientation.signs 32 32 0x21a8a1b5b174ba428132a2b18271b261ba21a4907140a297a1b5b1a571b470b4a042a132a2b1a761b261b041a041a490ba97a297a1b5b1a5a1328132a761a6b8ba97a2978297a1b5a793a0428671b9a898b7ba97a297b176ba74b9749874b27461747364a793a293b043a4906340714084b7b476927473647642a04270426042 box26397_15_gram68_run0_eq (box26397_15_gram68_run32_eq)

def box26397_15_gram68 : Tree 12 := .close 64 0x21a8a1b5b174ba428132a2b18271b261ba21a4907140a297a1b5b1a571b470b4a042a132a2b1a761b261b041a041a490ba97a297a1b5b1a5a1328132a761a6b8ba97a2978297a1b5a793a0428671b9a898b7ba97a297b176ba74b9749874b27461747364a793a293b043a4906340714084b7b476927473647642a04270426042
private theorem box26397_15_gram68_checked : box26397_15_gram68.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram68_run (by decide +kernel)

def box26397_15_gram66 : Tree 12 := .split 13 0x71327194907473649042a4329132a2976394a784967492747642 2 4 (-127561983268375) box26397_15_gram67 box26397_15_gram68
private theorem box26397_15_gram66_checked : box26397_15_gram66.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram66_run box26397_15_gram66_left_eq box26397_15_gram66_right_eq box26397_15_gram67_checked box26397_15_gram68_checked

private def box26397_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram65_right.bind (run row26397Orientation.signs 6 0xa7937340b976967473647642))).map Grid.toRows)
private def box26397_15_gram69_run0 : Option (Grid 12) := box26397_15_gram69_run0Rows.map Grid.ofRows
private theorem box26397_15_gram69_run0_eq : (box26397_15_gram65_right.bind (run row26397Orientation.signs 6 0xa7937340b976967473647642)) = box26397_15_gram69_run0 := by decide +kernel

private theorem box26397_15_gram69_run : box26397_15_gram65_right.bind (run row26397Orientation.signs 6 0xa7937340b976967473647642) = box26397_15_gram69_run0 :=
  box26397_15_gram69_run0_eq

private def box26397_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram69_run0 0 0 2 4 (-127561983268375) false).map Grid.toRows)
private def box26397_15_gram69_left : Option (Grid 12) := box26397_15_gram69_leftRows.map Grid.ofRows
private theorem box26397_15_gram69_left_eq : splitChild? row26397Orientation.signs box26397_15_gram69_run0 0 0 2 4 (-127561983268375) false = box26397_15_gram69_left := by decide +kernel

private def box26397_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram69_run0 0 0 2 4 (-127561983268375) true).map Grid.toRows)
private def box26397_15_gram69_right : Option (Grid 12) := box26397_15_gram69_rightRows.map Grid.ofRows
private theorem box26397_15_gram69_right_eq : splitChild? row26397Orientation.signs box26397_15_gram69_run0 0 0 2 4 (-127561983268375) true = box26397_15_gram69_right := by decide +kernel

private def box26397_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram69_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_15_gram70_run0 : Option (Grid 12) := box26397_15_gram70_run0Rows.map Grid.ofRows
private theorem box26397_15_gram70_run0_eq : (box26397_15_gram69_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_15_gram70_run0 := by decide +kernel

private theorem box26397_15_gram70_run : box26397_15_gram69_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_15_gram70_run0 :=
  box26397_15_gram70_run0_eq

def box26397_15_gram70 : Tree 12 := .close 1 0x4120
private theorem box26397_15_gram70_checked : box26397_15_gram70.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram70_run (by decide +kernel)

private def box26397_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram69_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5ba42a2b1a761b261ba51a490a297a1b5b1a5a042a1328132a761a6b8ba97a2978297a1b5b1746174a79386717140713098b7ba97ba74b974b27490747364a793a2939072a43273406340a297b4766394967492747642704260423240))).map Grid.toRows)
private def box26397_15_gram71_run0 : Option (Grid 12) := box26397_15_gram71_run0Rows.map Grid.ofRows
private theorem box26397_15_gram71_run0_eq : (box26397_15_gram69_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5ba42a2b1a761b261ba51a490a297a1b5b1a5a042a1328132a761a6b8ba97a2978297a1b5b1746174a79386717140713098b7ba97ba74b974b27490747364a793a2939072a43273406340a297b4766394967492747642704260423240)) = box26397_15_gram71_run0 := by decide +kernel

private def box26397_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram71_run0.bind (run row26397Orientation.signs 17 0x21a8a297a1b5ba42a2b1a761b261ba51a490a297a1b5b1a5a042a1328132a761a6b8))).map Grid.toRows)
private def box26397_15_gram71_run32 : Option (Grid 12) := box26397_15_gram71_run32Rows.map Grid.ofRows
private theorem box26397_15_gram71_run32_eq : (box26397_15_gram71_run0.bind (run row26397Orientation.signs 17 0x21a8a297a1b5ba42a2b1a761b261ba51a490a297a1b5b1a5a042a1328132a761a6b8)) = box26397_15_gram71_run32 := by decide +kernel

private theorem box26397_15_gram71_run : box26397_15_gram69_right.bind (run row26397Orientation.signs 49 0x21a8a297a1b5ba42a2b1a761b261ba51a490a297a1b5b1a5a042a1328132a761a6b8ba97a2978297a1b5b1746174a79386717140713098b7ba97ba74b974b27490747364a793a2939072a43273406340a297b4766394967492747642704260423240) = box26397_15_gram71_run32 :=
  run_from_eq row26397Orientation.signs 32 17 0x21a8a297a1b5ba42a2b1a761b261ba51a490a297a1b5b1a5a042a1328132a761a6b8ba97a2978297a1b5b1746174a79386717140713098b7ba97ba74b974b27490747364a793a2939072a43273406340a297b4766394967492747642704260423240 box26397_15_gram71_run0_eq (box26397_15_gram71_run32_eq)

def box26397_15_gram71 : Tree 12 := .close 49 0x21a8a297a1b5ba42a2b1a761b261ba51a490a297a1b5b1a5a042a1328132a761a6b8ba97a2978297a1b5b1746174a79386717140713098b7ba97ba74b974b27490747364a793a2939072a43273406340a297b4766394967492747642704260423240
private theorem box26397_15_gram71_checked : box26397_15_gram71.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram71_run (by decide +kernel)

def box26397_15_gram69 : Tree 12 := .split 6 0xa7937340b976967473647642 2 4 (-127561983268375) box26397_15_gram70 box26397_15_gram71
private theorem box26397_15_gram69_checked : box26397_15_gram69.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram69_run box26397_15_gram69_left_eq box26397_15_gram69_right_eq box26397_15_gram70_checked box26397_15_gram71_checked

def box26397_15_gram65 : Tree 12 := .split 9 0xb964b4769674b46276427042632132402140 4 7 (-63593088021572) box26397_15_gram66 box26397_15_gram69
private theorem box26397_15_gram65_checked : box26397_15_gram65.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram65_run box26397_15_gram65_left_eq box26397_15_gram65_right_eq box26397_15_gram66_checked box26397_15_gram69_checked

private theorem box26397_15_gram72_run : box26397_15_gram64_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram64_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram64_right

private def box26397_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram64_right 0 0 4 7 (-63593088021572) false).map Grid.toRows)
private def box26397_15_gram72_left : Option (Grid 12) := box26397_15_gram72_leftRows.map Grid.ofRows
private theorem box26397_15_gram72_left_eq : splitChild? row26397Orientation.signs box26397_15_gram64_right 0 0 4 7 (-63593088021572) false = box26397_15_gram72_left := by decide +kernel

private def box26397_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram64_right 0 0 4 7 (-63593088021572) true).map Grid.toRows)
private def box26397_15_gram72_right : Option (Grid 12) := box26397_15_gram72_rightRows.map Grid.ofRows
private theorem box26397_15_gram72_right_eq : splitChild? row26397Orientation.signs box26397_15_gram64_right 0 0 4 7 (-63593088021572) true = box26397_15_gram72_right := by decide +kernel

private def box26397_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram72_left.bind (run row26397Orientation.signs 4 0xb964b47696747642))).map Grid.toRows)
private def box26397_15_gram73_run0 : Option (Grid 12) := box26397_15_gram73_run0Rows.map Grid.ofRows
private theorem box26397_15_gram73_run0_eq : (box26397_15_gram72_left.bind (run row26397Orientation.signs 4 0xb964b47696747642)) = box26397_15_gram73_run0 := by decide +kernel

private theorem box26397_15_gram73_run : box26397_15_gram72_left.bind (run row26397Orientation.signs 4 0xb964b47696747642) = box26397_15_gram73_run0 :=
  box26397_15_gram73_run0_eq

private def box26397_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram73_run0 0 0 2 4 (-112462755596215) false).map Grid.toRows)
private def box26397_15_gram73_left : Option (Grid 12) := box26397_15_gram73_leftRows.map Grid.ofRows
private theorem box26397_15_gram73_left_eq : splitChild? row26397Orientation.signs box26397_15_gram73_run0 0 0 2 4 (-112462755596215) false = box26397_15_gram73_left := by decide +kernel

private def box26397_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram73_run0 0 0 2 4 (-112462755596215) true).map Grid.toRows)
private def box26397_15_gram73_right : Option (Grid 12) := box26397_15_gram73_rightRows.map Grid.ofRows
private theorem box26397_15_gram73_right_eq : splitChild? row26397Orientation.signs box26397_15_gram73_run0 0 0 2 4 (-112462755596215) true = box26397_15_gram73_right := by decide +kernel

private def box26397_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram73_left.bind (run row26397Orientation.signs 14 0xa432a297a79373649072634063949674927476427042604232402140))).map Grid.toRows)
private def box26397_15_gram74_run0 : Option (Grid 12) := box26397_15_gram74_run0Rows.map Grid.ofRows
private theorem box26397_15_gram74_run0_eq : (box26397_15_gram73_left.bind (run row26397Orientation.signs 14 0xa432a297a79373649072634063949674927476427042604232402140)) = box26397_15_gram74_run0 := by decide +kernel

private theorem box26397_15_gram74_run : box26397_15_gram73_left.bind (run row26397Orientation.signs 14 0xa432a297a79373649072634063949674927476427042604232402140) = box26397_15_gram74_run0 :=
  box26397_15_gram74_run0_eq

private def box26397_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram74_run0 0 0 4 7 (-69212540699567) false).map Grid.toRows)
private def box26397_15_gram74_left : Option (Grid 12) := box26397_15_gram74_leftRows.map Grid.ofRows
private theorem box26397_15_gram74_left_eq : splitChild? row26397Orientation.signs box26397_15_gram74_run0 0 0 4 7 (-69212540699567) false = box26397_15_gram74_left := by decide +kernel

private def box26397_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram74_run0 0 0 4 7 (-69212540699567) true).map Grid.toRows)
private def box26397_15_gram74_right : Option (Grid 12) := box26397_15_gram74_rightRows.map Grid.ofRows
private theorem box26397_15_gram74_right_eq : splitChild? row26397Orientation.signs box26397_15_gram74_run0 0 0 4 7 (-69212540699567) true = box26397_15_gram74_right := by decide +kernel

private def box26397_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram74_left.bind (run row26397Orientation.signs 32 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8ba97a297a1b52194b17491746174a79386717041714071b4719473647092904163409140b1a560949174a132904171b421949174b1a571b4a1b5b1a56174a132ba97a2978297a1b57194b174a7939140b9a898b7ba97a6977194ba74b97498747364a793a293904163409140913084b7b4766394609496749274907473647642))).map Grid.toRows)
private def box26397_15_gram75_run0 : Option (Grid 12) := box26397_15_gram75_run0Rows.map Grid.ofRows
private theorem box26397_15_gram75_run0_eq : (box26397_15_gram74_left.bind (run row26397Orientation.signs 32 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8ba97a297a1b52194b17491746174a79386717041714071b4719473647092904163409140b1a560949174a132904171b421949174b1a571b4a1b5b1a56174a132ba97a2978297a1b57194b174a7939140b9a898b7ba97a6977194ba74b97498747364a793a293904163409140913084b7b4766394609496749274907473647642)) = box26397_15_gram75_run0 := by decide +kernel

private def box26397_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram75_run0.bind (run row26397Orientation.signs 32 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8ba97a297a1b52194b17491746174a79386717041714071b4719473647092904163409140b1a560949174a132904171b421949174b1a571b4a1b5b1a56174a132))).map Grid.toRows)
private def box26397_15_gram75_run32 : Option (Grid 12) := box26397_15_gram75_run32Rows.map Grid.ofRows
private theorem box26397_15_gram75_run32_eq : (box26397_15_gram75_run0.bind (run row26397Orientation.signs 32 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8ba97a297a1b52194b17491746174a79386717041714071b4719473647092904163409140b1a560949174a132904171b421949174b1a571b4a1b5b1a56174a132)) = box26397_15_gram75_run32 := by decide +kernel

private def box26397_15_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram75_run32.bind (run row26397Orientation.signs 30 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8))).map Grid.toRows)
private def box26397_15_gram75_run64 : Option (Grid 12) := box26397_15_gram75_run64Rows.map Grid.ofRows
private theorem box26397_15_gram75_run64_eq : (box26397_15_gram75_run32.bind (run row26397Orientation.signs 30 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8)) = box26397_15_gram75_run64 := by decide +kernel

private theorem box26397_15_gram75_run : box26397_15_gram74_left.bind (run row26397Orientation.signs 94 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8ba97a297a1b52194b17491746174a79386717041714071b4719473647092904163409140b1a560949174a132904171b421949174b1a571b4a1b5b1a56174a132ba97a2978297a1b57194b174a7939140b9a898b7ba97a6977194ba74b97498747364a793a293904163409140913084b7b4766394609496749274907473647642) = box26397_15_gram75_run64 :=
  run_from_eq row26397Orientation.signs 32 62 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8ba97a297a1b52194b17491746174a79386717041714071b4719473647092904163409140b1a560949174a132904171b421949174b1a571b4a1b5b1a56174a132ba97a2978297a1b57194b174a7939140b9a898b7ba97a6977194ba74b97498747364a793a293904163409140913084b7b4766394609496749274907473647642 box26397_15_gram75_run0_eq (run_from_eq row26397Orientation.signs 32 30 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8ba97a297a1b52194b17491746174a79386717041714071b4719473647092904163409140b1a560949174a132904171b421949174b1a571b4a1b5b1a56174a132 box26397_15_gram75_run32_eq (box26397_15_gram75_run64_eq))

def box26397_15_gram75 : Tree 12 := .close 94 0xba74a764a783b4a2a492a382a6b1a2b1b2a1ba61b761b261ba51a321a6b873a8a697a297b176a1b5b1a5b1746174a1328671a761a261a3217140a6b8ba97a297a1b52194b17491746174a79386717041714071b4719473647092904163409140b1a560949174a132904171b421949174b1a571b4a1b5b1a56174a132ba97a2978297a1b57194b174a7939140b9a898b7ba97a6977194ba74b97498747364a793a293904163409140913084b7b4766394609496749274907473647642
private theorem box26397_15_gram75_checked : box26397_15_gram75.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram75_run (by decide +kernel)

private def box26397_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram74_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5b174ba42a471a761b261a261a4907140a6b8a297a1b5b17461748671a761904170417140a6b8a1b571b47194b17491746174867170419140b1a571b471946194904191409174a042ba97b1a571b4a793ba978297a1b5b1a5a1327132b9a898b7ba97a697a2977194b9749874b2747364a793a293913084b7b4766394ba7496749274907473647642))).map Grid.toRows)
private def box26397_15_gram76_run0 : Option (Grid 12) := box26397_15_gram76_run0Rows.map Grid.ofRows
private theorem box26397_15_gram76_run0_eq : (box26397_15_gram74_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5b174ba42a471a761b261a261a4907140a6b8a297a1b5b17461748671a761904170417140a6b8a1b571b47194b17491746174867170419140b1a571b471946194904191409174a042ba97b1a571b4a793ba978297a1b5b1a5a1327132b9a898b7ba97a697a2977194b9749874b2747364a793a293913084b7b4766394ba7496749274907473647642)) = box26397_15_gram76_run0 := by decide +kernel

private def box26397_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram76_run0.bind (run row26397Orientation.signs 32 0x21a8a297a1b5b174ba42a471a761b261a261a4907140a6b8a297a1b5b17461748671a761904170417140a6b8a1b571b47194b17491746174867170419140b1a571b471946194904191409174a042))).map Grid.toRows)
private def box26397_15_gram76_run32 : Option (Grid 12) := box26397_15_gram76_run32Rows.map Grid.ofRows
private theorem box26397_15_gram76_run32_eq : (box26397_15_gram76_run0.bind (run row26397Orientation.signs 32 0x21a8a297a1b5b174ba42a471a761b261a261a4907140a6b8a297a1b5b17461748671a761904170417140a6b8a1b571b47194b17491746174867170419140b1a571b471946194904191409174a042)) = box26397_15_gram76_run32 := by decide +kernel

private def box26397_15_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram76_run32.bind (run row26397Orientation.signs 7 0x21a8a297a1b5b174ba42a471a761))).map Grid.toRows)
private def box26397_15_gram76_run64 : Option (Grid 12) := box26397_15_gram76_run64Rows.map Grid.ofRows
private theorem box26397_15_gram76_run64_eq : (box26397_15_gram76_run32.bind (run row26397Orientation.signs 7 0x21a8a297a1b5b174ba42a471a761)) = box26397_15_gram76_run64 := by decide +kernel

private theorem box26397_15_gram76_run : box26397_15_gram74_right.bind (run row26397Orientation.signs 71 0x21a8a297a1b5b174ba42a471a761b261a261a4907140a6b8a297a1b5b17461748671a761904170417140a6b8a1b571b47194b17491746174867170419140b1a571b471946194904191409174a042ba97b1a571b4a793ba978297a1b5b1a5a1327132b9a898b7ba97a697a2977194b9749874b2747364a793a293913084b7b4766394ba7496749274907473647642) = box26397_15_gram76_run64 :=
  run_from_eq row26397Orientation.signs 32 39 0x21a8a297a1b5b174ba42a471a761b261a261a4907140a6b8a297a1b5b17461748671a761904170417140a6b8a1b571b47194b17491746174867170419140b1a571b471946194904191409174a042ba97b1a571b4a793ba978297a1b5b1a5a1327132b9a898b7ba97a697a2977194b9749874b2747364a793a293913084b7b4766394ba7496749274907473647642 box26397_15_gram76_run0_eq (run_from_eq row26397Orientation.signs 32 7 0x21a8a297a1b5b174ba42a471a761b261a261a4907140a6b8a297a1b5b17461748671a761904170417140a6b8a1b571b47194b17491746174867170419140b1a571b471946194904191409174a042 box26397_15_gram76_run32_eq (box26397_15_gram76_run64_eq))

def box26397_15_gram76 : Tree 12 := .close 71 0x21a8a297a1b5b174ba42a471a761b261a261a4907140a6b8a297a1b5b17461748671a761904170417140a6b8a1b571b47194b17491746174867170419140b1a571b471946194904191409174a042ba97b1a571b4a793ba978297a1b5b1a5a1327132b9a898b7ba97a697a2977194b9749874b2747364a793a293913084b7b4766394ba7496749274907473647642
private theorem box26397_15_gram76_checked : box26397_15_gram76.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram76_run (by decide +kernel)

def box26397_15_gram74 : Tree 12 := .split 14 0xa432a297a79373649072634063949674927476427042604232402140 4 7 (-69212540699567) box26397_15_gram75 box26397_15_gram76
private theorem box26397_15_gram74_checked : box26397_15_gram74.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram74_run box26397_15_gram74_left_eq box26397_15_gram74_right_eq box26397_15_gram75_checked box26397_15_gram76_checked

private def box26397_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram73_right.bind (run row26397Orientation.signs 8 0x90726340639460949674927476427042))).map Grid.toRows)
private def box26397_15_gram77_run0 : Option (Grid 12) := box26397_15_gram77_run0Rows.map Grid.ofRows
private theorem box26397_15_gram77_run0_eq : (box26397_15_gram73_right.bind (run row26397Orientation.signs 8 0x90726340639460949674927476427042)) = box26397_15_gram77_run0 := by decide +kernel

private theorem box26397_15_gram77_run : box26397_15_gram73_right.bind (run row26397Orientation.signs 8 0x90726340639460949674927476427042) = box26397_15_gram77_run0 :=
  box26397_15_gram77_run0_eq

private def box26397_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram77_run0 0 0 4 7 (-69212540699567) false).map Grid.toRows)
private def box26397_15_gram77_left : Option (Grid 12) := box26397_15_gram77_leftRows.map Grid.ofRows
private theorem box26397_15_gram77_left_eq : splitChild? row26397Orientation.signs box26397_15_gram77_run0 0 0 4 7 (-69212540699567) false = box26397_15_gram77_left := by decide +kernel

private def box26397_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram77_run0 0 0 4 7 (-69212540699567) true).map Grid.toRows)
private def box26397_15_gram77_right : Option (Grid 12) := box26397_15_gram77_rightRows.map Grid.ofRows
private theorem box26397_15_gram77_right_eq : splitChild? row26397Orientation.signs box26397_15_gram77_run0 0 0 4 7 (-69212540699567) true = box26397_15_gram77_right := by decide +kernel

private def box26397_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram77_left.bind (run row26397Orientation.signs 32 0xb095b09495a3a38250b195a18271a261b061b951a690b9609640934032409140714061402140a6b8a1b5b1a52194ba74b1746174b074907495a3a793a293a19370426042a1328671a4903290934073409140714061407130a2977094a793a0936092a0429042a43290419130a29790747364a793a2939072b476639470949674927473647642))).map Grid.toRows)
private def box26397_15_gram78_run0 : Option (Grid 12) := box26397_15_gram78_run0Rows.map Grid.ofRows
private theorem box26397_15_gram78_run0_eq : (box26397_15_gram77_left.bind (run row26397Orientation.signs 32 0xb095b09495a3a38250b195a18271a261b061b951a690b9609640934032409140714061402140a6b8a1b5b1a52194ba74b1746174b074907495a3a793a293a19370426042a1328671a4903290934073409140714061407130a2977094a793a0936092a0429042a43290419130a29790747364a793a2939072b476639470949674927473647642)) = box26397_15_gram78_run0 := by decide +kernel

private def box26397_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram78_run0.bind (run row26397Orientation.signs 32 0xb095b09495a3a38250b195a18271a261b061b951a690b9609640934032409140714061402140a6b8a1b5b1a52194ba74b1746174b074907495a3a793a293a19370426042a132))).map Grid.toRows)
private def box26397_15_gram78_run32 : Option (Grid 12) := box26397_15_gram78_run32Rows.map Grid.ofRows
private theorem box26397_15_gram78_run32_eq : (box26397_15_gram78_run0.bind (run row26397Orientation.signs 32 0xb095b09495a3a38250b195a18271a261b061b951a690b9609640934032409140714061402140a6b8a1b5b1a52194ba74b1746174b074907495a3a793a293a19370426042a132)) = box26397_15_gram78_run32 := by decide +kernel

private def box26397_15_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram78_run32.bind (run row26397Orientation.signs 3 0xb095b09495a3))).map Grid.toRows)
private def box26397_15_gram78_run64 : Option (Grid 12) := box26397_15_gram78_run64Rows.map Grid.ofRows
private theorem box26397_15_gram78_run64_eq : (box26397_15_gram78_run32.bind (run row26397Orientation.signs 3 0xb095b09495a3)) = box26397_15_gram78_run64 := by decide +kernel

private theorem box26397_15_gram78_run : box26397_15_gram77_left.bind (run row26397Orientation.signs 67 0xb095b09495a3a38250b195a18271a261b061b951a690b9609640934032409140714061402140a6b8a1b5b1a52194ba74b1746174b074907495a3a793a293a19370426042a1328671a4903290934073409140714061407130a2977094a793a0936092a0429042a43290419130a29790747364a793a2939072b476639470949674927473647642) = box26397_15_gram78_run64 :=
  run_from_eq row26397Orientation.signs 32 35 0xb095b09495a3a38250b195a18271a261b061b951a690b9609640934032409140714061402140a6b8a1b5b1a52194ba74b1746174b074907495a3a793a293a19370426042a1328671a4903290934073409140714061407130a2977094a793a0936092a0429042a43290419130a29790747364a793a2939072b476639470949674927473647642 box26397_15_gram78_run0_eq (run_from_eq row26397Orientation.signs 32 3 0xb095b09495a3a38250b195a18271a261b061b951a690b9609640934032409140714061402140a6b8a1b5b1a52194ba74b1746174b074907495a3a793a293a19370426042a132 box26397_15_gram78_run32_eq (box26397_15_gram78_run64_eq))

def box26397_15_gram78 : Tree 12 := .close 67 0xb095b09495a3a38250b195a18271a261b061b951a690b9609640934032409140714061402140a6b8a1b5b1a52194ba74b1746174b074907495a3a793a293a19370426042a1328671a4903290934073409140714061407130a2977094a793a0936092a0429042a43290419130a29790747364a793a2939072b476639470949674927473647642
private theorem box26397_15_gram78_checked : box26397_15_gram78.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram78_run (by decide +kernel)

private def box26397_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram77_right.bind (run row26397Orientation.signs 14 0xba42a432a2979074a793a2939072b476b276b2749274736476427042))).map Grid.toRows)
private def box26397_15_gram79_run0 : Option (Grid 12) := box26397_15_gram79_run0Rows.map Grid.ofRows
private theorem box26397_15_gram79_run0_eq : (box26397_15_gram77_right.bind (run row26397Orientation.signs 14 0xba42a432a2979074a793a2939072b476b276b2749274736476427042)) = box26397_15_gram79_run0 := by decide +kernel

private theorem box26397_15_gram79_run : box26397_15_gram77_right.bind (run row26397Orientation.signs 14 0xba42a432a2979074a793a2939072b476b276b2749274736476427042) = box26397_15_gram79_run0 :=
  box26397_15_gram79_run0_eq

private def box26397_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram79_run0 0 0 2 4 (-108687948678175) false).map Grid.toRows)
private def box26397_15_gram79_left : Option (Grid 12) := box26397_15_gram79_leftRows.map Grid.ofRows
private theorem box26397_15_gram79_left_eq : splitChild? row26397Orientation.signs box26397_15_gram79_run0 0 0 2 4 (-108687948678175) false = box26397_15_gram79_left := by decide +kernel

private def box26397_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram79_run0 0 0 2 4 (-108687948678175) true).map Grid.toRows)
private def box26397_15_gram79_right : Option (Grid 12) := box26397_15_gram79_rightRows.map Grid.ofRows
private theorem box26397_15_gram79_right_eq : splitChild? row26397Orientation.signs box26397_15_gram79_run0 0 0 2 4 (-108687948678175) true = box26397_15_gram79_right := by decide +kernel

private def box26397_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram79_left.bind (run row26397Orientation.signs 28 0x72407094904290419130917471b4b1a5a132ba97a297a1b5a793b9a898b7ba97b97498747364a29384b7b476639496749274764232402140))).map Grid.toRows)
private def box26397_15_gram80_run0 : Option (Grid 12) := box26397_15_gram80_run0Rows.map Grid.ofRows
private theorem box26397_15_gram80_run0_eq : (box26397_15_gram79_left.bind (run row26397Orientation.signs 28 0x72407094904290419130917471b4b1a5a132ba97a297a1b5a793b9a898b7ba97b97498747364a29384b7b476639496749274764232402140)) = box26397_15_gram80_run0 := by decide +kernel

private theorem box26397_15_gram80_run : box26397_15_gram79_left.bind (run row26397Orientation.signs 28 0x72407094904290419130917471b4b1a5a132ba97a297a1b5a793b9a898b7ba97b97498747364a29384b7b476639496749274764232402140) = box26397_15_gram80_run0 :=
  box26397_15_gram80_run0_eq

def box26397_15_gram80 : Tree 12 := .close 28 0x72407094904290419130917471b4b1a5a132ba97a297a1b5a793b9a898b7ba97b97498747364a29384b7b476639496749274764232402140
private theorem box26397_15_gram80_checked : box26397_15_gram80.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram80_run (by decide +kernel)

private def box26397_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram79_right.bind (run row26397Orientation.signs 2 0x90747042))).map Grid.toRows)
private def box26397_15_gram81_run0 : Option (Grid 12) := box26397_15_gram81_run0Rows.map Grid.ofRows
private theorem box26397_15_gram81_run0_eq : (box26397_15_gram79_right.bind (run row26397Orientation.signs 2 0x90747042)) = box26397_15_gram81_run0 := by decide +kernel

private theorem box26397_15_gram81_run : box26397_15_gram79_right.bind (run row26397Orientation.signs 2 0x90747042) = box26397_15_gram81_run0 :=
  box26397_15_gram81_run0_eq

def box26397_15_gram81 : Tree 12 := .close 2 0x90747042
private theorem box26397_15_gram81_checked : box26397_15_gram81.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram81_run (by decide +kernel)

def box26397_15_gram79 : Tree 12 := .split 14 0xba42a432a2979074a793a2939072b476b276b2749274736476427042 2 4 (-108687948678175) box26397_15_gram80 box26397_15_gram81
private theorem box26397_15_gram79_checked : box26397_15_gram79.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram79_run box26397_15_gram79_left_eq box26397_15_gram79_right_eq box26397_15_gram80_checked box26397_15_gram81_checked

def box26397_15_gram77 : Tree 12 := .split 8 0x90726340639460949674927476427042 4 7 (-69212540699567) box26397_15_gram78 box26397_15_gram79
private theorem box26397_15_gram77_checked : box26397_15_gram77.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram77_run box26397_15_gram77_left_eq box26397_15_gram77_right_eq box26397_15_gram78_checked box26397_15_gram79_checked

def box26397_15_gram73 : Tree 12 := .split 4 0xb964b47696747642 2 4 (-112462755596215) box26397_15_gram74 box26397_15_gram77
private theorem box26397_15_gram73_checked : box26397_15_gram73.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram73_run box26397_15_gram73_left_eq box26397_15_gram73_right_eq box26397_15_gram74_checked box26397_15_gram77_checked

private def box26397_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram72_right.bind (run row26397Orientation.signs 4 0xb964b47696747642))).map Grid.toRows)
private def box26397_15_gram82_run0 : Option (Grid 12) := box26397_15_gram82_run0Rows.map Grid.ofRows
private theorem box26397_15_gram82_run0_eq : (box26397_15_gram72_right.bind (run row26397Orientation.signs 4 0xb964b47696747642)) = box26397_15_gram82_run0 := by decide +kernel

private theorem box26397_15_gram82_run : box26397_15_gram72_right.bind (run row26397Orientation.signs 4 0xb964b47696747642) = box26397_15_gram82_run0 :=
  box26397_15_gram82_run0_eq

private def box26397_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram82_run0 0 0 2 4 (-112462755596215) false).map Grid.toRows)
private def box26397_15_gram82_left : Option (Grid 12) := box26397_15_gram82_leftRows.map Grid.ofRows
private theorem box26397_15_gram82_left_eq : splitChild? row26397Orientation.signs box26397_15_gram82_run0 0 0 2 4 (-112462755596215) false = box26397_15_gram82_left := by decide +kernel

private def box26397_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram82_run0 0 0 2 4 (-112462755596215) true).map Grid.toRows)
private def box26397_15_gram82_right : Option (Grid 12) := box26397_15_gram82_rightRows.map Grid.ofRows
private theorem box26397_15_gram82_right_eq : splitChild? row26397Orientation.signs box26397_15_gram82_run0 0 0 2 4 (-112462755596215) true = box26397_15_gram82_right := by decide +kernel

private def box26397_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram82_left.bind (run row26397Orientation.signs 16 0xba81a132a297a7937364a2936340b97663949674927476427042604232402140))).map Grid.toRows)
private def box26397_15_gram83_run0 : Option (Grid 12) := box26397_15_gram83_run0Rows.map Grid.ofRows
private theorem box26397_15_gram83_run0_eq : (box26397_15_gram82_left.bind (run row26397Orientation.signs 16 0xba81a132a297a7937364a2936340b97663949674927476427042604232402140)) = box26397_15_gram83_run0 := by decide +kernel

private theorem box26397_15_gram83_run : box26397_15_gram82_left.bind (run row26397Orientation.signs 16 0xba81a132a297a7937364a2936340b97663949674927476427042604232402140) = box26397_15_gram83_run0 :=
  box26397_15_gram83_run0_eq

private def box26397_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram83_run0 0 0 4 7 (-57973635343577) false).map Grid.toRows)
private def box26397_15_gram83_left : Option (Grid 12) := box26397_15_gram83_leftRows.map Grid.ofRows
private theorem box26397_15_gram83_left_eq : splitChild? row26397Orientation.signs box26397_15_gram83_run0 0 0 4 7 (-57973635343577) false = box26397_15_gram83_left := by decide +kernel

private def box26397_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram83_run0 0 0 4 7 (-57973635343577) true).map Grid.toRows)
private def box26397_15_gram83_right : Option (Grid 12) := box26397_15_gram83_rightRows.map Grid.ofRows
private theorem box26397_15_gram83_right_eq : splitChild? row26397Orientation.signs box26397_15_gram83_run0 0 0 4 7 (-57973635343577) true = box26397_15_gram83_right := by decide +kernel

private def box26397_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram83_left.bind (run row26397Orientation.signs 32 0x21a8a297a1b5ba42a471a761b261a261a4907140a6b8a1b5b1746174a042867170417140719461947092904191409041917471b4b1a5a132ba97a697a2978297a793b9a898b7ba97b974987490747364a2939072a4329132634084b7b47663949674b274927460747642))).map Grid.toRows)
private def box26397_15_gram84_run0 : Option (Grid 12) := box26397_15_gram84_run0Rows.map Grid.ofRows
private theorem box26397_15_gram84_run0_eq : (box26397_15_gram83_left.bind (run row26397Orientation.signs 32 0x21a8a297a1b5ba42a471a761b261a261a4907140a6b8a1b5b1746174a042867170417140719461947092904191409041917471b4b1a5a132ba97a697a2978297a793b9a898b7ba97b974987490747364a2939072a4329132634084b7b47663949674b274927460747642)) = box26397_15_gram84_run0 := by decide +kernel

private def box26397_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram84_run0.bind (run row26397Orientation.signs 21 0x21a8a297a1b5ba42a471a761b261a261a4907140a6b8a1b5b1746174a042867170417140719461947092))).map Grid.toRows)
private def box26397_15_gram84_run32 : Option (Grid 12) := box26397_15_gram84_run32Rows.map Grid.ofRows
private theorem box26397_15_gram84_run32_eq : (box26397_15_gram84_run0.bind (run row26397Orientation.signs 21 0x21a8a297a1b5ba42a471a761b261a261a4907140a6b8a1b5b1746174a042867170417140719461947092)) = box26397_15_gram84_run32 := by decide +kernel

private theorem box26397_15_gram84_run : box26397_15_gram83_left.bind (run row26397Orientation.signs 53 0x21a8a297a1b5ba42a471a761b261a261a4907140a6b8a1b5b1746174a042867170417140719461947092904191409041917471b4b1a5a132ba97a697a2978297a793b9a898b7ba97b974987490747364a2939072a4329132634084b7b47663949674b274927460747642) = box26397_15_gram84_run32 :=
  run_from_eq row26397Orientation.signs 32 21 0x21a8a297a1b5ba42a471a761b261a261a4907140a6b8a1b5b1746174a042867170417140719461947092904191409041917471b4b1a5a132ba97a697a2978297a793b9a898b7ba97b974987490747364a2939072a4329132634084b7b47663949674b274927460747642 box26397_15_gram84_run0_eq (box26397_15_gram84_run32_eq)

def box26397_15_gram84 : Tree 12 := .close 53 0x21a8a297a1b5ba42a471a761b261a261a4907140a6b8a1b5b1746174a042867170417140719461947092904191409041917471b4b1a5a132ba97a697a2978297a793b9a898b7ba97b974987490747364a2939072a4329132634084b7b47663949674b274927460747642
private theorem box26397_15_gram84_checked : box26397_15_gram84.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram84_run (by decide +kernel)

private def box26397_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram83_right.bind (run row26397Orientation.signs 32 0x712071a821a8a297a1b5b174ba42a761b261a261ba51a4907140a6b8a1b5b17461748671a0417041a4907140719461949041914091309041917471b4a1b5b1a5a042a432a132ba97a2978297a793b140913098b7b974b274b07490747364a293b04390726340b476639496749274607476427042))).map Grid.toRows)
private def box26397_15_gram85_run0 : Option (Grid 12) := box26397_15_gram85_run0Rows.map Grid.ofRows
private theorem box26397_15_gram85_run0_eq : (box26397_15_gram83_right.bind (run row26397Orientation.signs 32 0x712071a821a8a297a1b5b174ba42a761b261a261ba51a4907140a6b8a1b5b17461748671a0417041a4907140719461949041914091309041917471b4a1b5b1a5a042a432a132ba97a2978297a793b140913098b7b974b274b07490747364a293b04390726340b476639496749274607476427042)) = box26397_15_gram85_run0 := by decide +kernel

private def box26397_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram85_run0.bind (run row26397Orientation.signs 26 0x712071a821a8a297a1b5b174ba42a761b261a261ba51a4907140a6b8a1b5b17461748671a0417041a49071407194619490419140))).map Grid.toRows)
private def box26397_15_gram85_run32 : Option (Grid 12) := box26397_15_gram85_run32Rows.map Grid.ofRows
private theorem box26397_15_gram85_run32_eq : (box26397_15_gram85_run0.bind (run row26397Orientation.signs 26 0x712071a821a8a297a1b5b174ba42a761b261a261ba51a4907140a6b8a1b5b17461748671a0417041a49071407194619490419140)) = box26397_15_gram85_run32 := by decide +kernel

private theorem box26397_15_gram85_run : box26397_15_gram83_right.bind (run row26397Orientation.signs 58 0x712071a821a8a297a1b5b174ba42a761b261a261ba51a4907140a6b8a1b5b17461748671a0417041a4907140719461949041914091309041917471b4a1b5b1a5a042a432a132ba97a2978297a793b140913098b7b974b274b07490747364a293b04390726340b476639496749274607476427042) = box26397_15_gram85_run32 :=
  run_from_eq row26397Orientation.signs 32 26 0x712071a821a8a297a1b5b174ba42a761b261a261ba51a4907140a6b8a1b5b17461748671a0417041a4907140719461949041914091309041917471b4a1b5b1a5a042a432a132ba97a2978297a793b140913098b7b974b274b07490747364a293b04390726340b476639496749274607476427042 box26397_15_gram85_run0_eq (box26397_15_gram85_run32_eq)

def box26397_15_gram85 : Tree 12 := .close 58 0x712071a821a8a297a1b5b174ba42a761b261a261ba51a4907140a6b8a1b5b17461748671a0417041a4907140719461949041914091309041917471b4a1b5b1a5a042a432a132ba97a2978297a793b140913098b7b974b274b07490747364a293b04390726340b476639496749274607476427042
private theorem box26397_15_gram85_checked : box26397_15_gram85.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram85_run (by decide +kernel)

def box26397_15_gram83 : Tree 12 := .split 16 0xba81a132a297a7937364a2936340b97663949674927476427042604232402140 4 7 (-57973635343577) box26397_15_gram84 box26397_15_gram85
private theorem box26397_15_gram83_checked : box26397_15_gram83.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram83_run box26397_15_gram83_left_eq box26397_15_gram83_right_eq box26397_15_gram84_checked box26397_15_gram85_checked

private def box26397_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram82_right.bind (run row26397Orientation.signs 4 0x804384b7b4767642))).map Grid.toRows)
private def box26397_15_gram86_run0 : Option (Grid 12) := box26397_15_gram86_run0Rows.map Grid.ofRows
private theorem box26397_15_gram86_run0_eq : (box26397_15_gram82_right.bind (run row26397Orientation.signs 4 0x804384b7b4767642)) = box26397_15_gram86_run0 := by decide +kernel

private theorem box26397_15_gram86_run : box26397_15_gram82_right.bind (run row26397Orientation.signs 4 0x804384b7b4767642) = box26397_15_gram86_run0 :=
  box26397_15_gram86_run0_eq

private def box26397_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram86_run0 0 0 4 7 (-57973635343577) false).map Grid.toRows)
private def box26397_15_gram86_left : Option (Grid 12) := box26397_15_gram86_leftRows.map Grid.ofRows
private theorem box26397_15_gram86_left_eq : splitChild? row26397Orientation.signs box26397_15_gram86_run0 0 0 4 7 (-57973635343577) false = box26397_15_gram86_left := by decide +kernel

private def box26397_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram86_run0 0 0 4 7 (-57973635343577) true).map Grid.toRows)
private def box26397_15_gram86_right : Option (Grid 12) := box26397_15_gram86_rightRows.map Grid.ofRows
private theorem box26397_15_gram86_right_eq : splitChild? row26397Orientation.signs box26397_15_gram86_run0 0 0 4 7 (-57973635343577) true = box26397_15_gram86_right := by decide +kernel

private def box26397_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram86_left.bind (run row26397Orientation.signs 2 0xb4769274))).map Grid.toRows)
private def box26397_15_gram87_run0 : Option (Grid 12) := box26397_15_gram87_run0Rows.map Grid.ofRows
private theorem box26397_15_gram87_run0_eq : (box26397_15_gram86_left.bind (run row26397Orientation.signs 2 0xb4769274)) = box26397_15_gram87_run0 := by decide +kernel

private theorem box26397_15_gram87_run : box26397_15_gram86_left.bind (run row26397Orientation.signs 2 0xb4769274) = box26397_15_gram87_run0 :=
  box26397_15_gram87_run0_eq

private def box26397_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram87_run0 0 0 2 4 (-108687948678175) false).map Grid.toRows)
private def box26397_15_gram87_left : Option (Grid 12) := box26397_15_gram87_leftRows.map Grid.ofRows
private theorem box26397_15_gram87_left_eq : splitChild? row26397Orientation.signs box26397_15_gram87_run0 0 0 2 4 (-108687948678175) false = box26397_15_gram87_left := by decide +kernel

private def box26397_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram87_run0 0 0 2 4 (-108687948678175) true).map Grid.toRows)
private def box26397_15_gram87_right : Option (Grid 12) := box26397_15_gram87_rightRows.map Grid.ofRows
private theorem box26397_15_gram87_right_eq : splitChild? row26397Orientation.signs box26397_15_gram87_run0 0 0 2 4 (-108687948678175) true = box26397_15_gram87_right := by decide +kernel

private def box26397_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram87_left.bind (run row26397Orientation.signs 3 0x10b8b0747042))).map Grid.toRows)
private def box26397_15_gram88_run0 : Option (Grid 12) := box26397_15_gram88_run0Rows.map Grid.ofRows
private theorem box26397_15_gram88_run0_eq : (box26397_15_gram87_left.bind (run row26397Orientation.signs 3 0x10b8b0747042)) = box26397_15_gram88_run0 := by decide +kernel

private theorem box26397_15_gram88_run : box26397_15_gram87_left.bind (run row26397Orientation.signs 3 0x10b8b0747042) = box26397_15_gram88_run0 :=
  box26397_15_gram88_run0_eq

def box26397_15_gram88 : Tree 12 := .close 3 0x10b8b0747042
private theorem box26397_15_gram88_checked : box26397_15_gram88.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram88_run (by decide +kernel)

private def box26397_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram87_right.bind (run row26397Orientation.signs 4 0x4097709490727042))).map Grid.toRows)
private def box26397_15_gram89_run0 : Option (Grid 12) := box26397_15_gram89_run0Rows.map Grid.ofRows
private theorem box26397_15_gram89_run0_eq : (box26397_15_gram87_right.bind (run row26397Orientation.signs 4 0x4097709490727042)) = box26397_15_gram89_run0 := by decide +kernel

private theorem box26397_15_gram89_run : box26397_15_gram87_right.bind (run row26397Orientation.signs 4 0x4097709490727042) = box26397_15_gram89_run0 :=
  box26397_15_gram89_run0_eq

def box26397_15_gram89 : Tree 12 := .close 4 0x4097709490727042
private theorem box26397_15_gram89_checked : box26397_15_gram89.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram89_run (by decide +kernel)

def box26397_15_gram87 : Tree 12 := .split 2 0xb4769274 2 4 (-108687948678175) box26397_15_gram88 box26397_15_gram89
private theorem box26397_15_gram87_checked : box26397_15_gram87.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram87_run box26397_15_gram87_left_eq box26397_15_gram87_right_eq box26397_15_gram88_checked box26397_15_gram89_checked

private def box26397_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram86_right.bind (run row26397Orientation.signs 3 0x70b8b0747042))).map Grid.toRows)
private def box26397_15_gram90_run0 : Option (Grid 12) := box26397_15_gram90_run0Rows.map Grid.ofRows
private theorem box26397_15_gram90_run0_eq : (box26397_15_gram86_right.bind (run row26397Orientation.signs 3 0x70b8b0747042)) = box26397_15_gram90_run0 := by decide +kernel

private theorem box26397_15_gram90_run : box26397_15_gram86_right.bind (run row26397Orientation.signs 3 0x70b8b0747042) = box26397_15_gram90_run0 :=
  box26397_15_gram90_run0_eq

def box26397_15_gram90 : Tree 12 := .close 3 0x70b8b0747042
private theorem box26397_15_gram90_checked : box26397_15_gram90.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram90_run (by decide +kernel)

def box26397_15_gram86 : Tree 12 := .split 4 0x804384b7b4767642 4 7 (-57973635343577) box26397_15_gram87 box26397_15_gram90
private theorem box26397_15_gram86_checked : box26397_15_gram86.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram86_run box26397_15_gram86_left_eq box26397_15_gram86_right_eq box26397_15_gram87_checked box26397_15_gram90_checked

def box26397_15_gram82 : Tree 12 := .split 4 0xb964b47696747642 2 4 (-112462755596215) box26397_15_gram83 box26397_15_gram86
private theorem box26397_15_gram82_checked : box26397_15_gram82.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram82_run box26397_15_gram82_left_eq box26397_15_gram82_right_eq box26397_15_gram83_checked box26397_15_gram86_checked

def box26397_15_gram72 : Tree 12 := .split 0 0x0 4 7 (-63593088021572) box26397_15_gram73 box26397_15_gram82
private theorem box26397_15_gram72_checked : box26397_15_gram72.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram72_run box26397_15_gram72_left_eq box26397_15_gram72_right_eq box26397_15_gram73_checked box26397_15_gram82_checked

def box26397_15_gram64 : Tree 12 := .split 0 0x0 2 4 (-120012369432295) box26397_15_gram65 box26397_15_gram72
theorem box26397_15_gram64_checked : box26397_15_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram64_run box26397_15_gram64_left_eq box26397_15_gram64_right_eq box26397_15_gram65_checked box26397_15_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
