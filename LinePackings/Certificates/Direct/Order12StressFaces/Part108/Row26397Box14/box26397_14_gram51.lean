module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.Bounds

/-! # Gram checks for row 26397 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_14_gram51_run : box26397_14_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram23_right

private def box26397_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram23_right 0 0 2 4 (-136230447010894) false).map Grid.toRows)
private def box26397_14_gram51_left : Option (Grid 12) := box26397_14_gram51_leftRows.map Grid.ofRows
private theorem box26397_14_gram51_left_eq : splitChild? row26397Orientation.signs box26397_14_gram23_right 0 0 2 4 (-136230447010894) false = box26397_14_gram51_left := by decide +kernel

private def box26397_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram23_right 0 0 2 4 (-136230447010894) true).map Grid.toRows)
private def box26397_14_gram51_right : Option (Grid 12) := box26397_14_gram51_rightRows.map Grid.ofRows
private theorem box26397_14_gram51_right_eq : splitChild? row26397Orientation.signs box26397_14_gram23_right 0 0 2 4 (-136230447010894) true = box26397_14_gram51_right := by decide +kernel

private def box26397_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram51_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_14_gram52_run0 : Option (Grid 12) := box26397_14_gram52_run0Rows.map Grid.ofRows
private theorem box26397_14_gram52_run0_eq : (box26397_14_gram51_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_14_gram52_run0 := by decide +kernel

private theorem box26397_14_gram52_run : box26397_14_gram51_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_14_gram52_run0 :=
  box26397_14_gram52_run0_eq

def box26397_14_gram52 : Tree 12 := .close 1 0x4120
private theorem box26397_14_gram52_checked : box26397_14_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram52_run (by decide +kernel)

private theorem box26397_14_gram53_run : box26397_14_gram51_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram51_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram51_right

private def box26397_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram51_right 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box26397_14_gram53_left : Option (Grid 12) := box26397_14_gram53_leftRows.map Grid.ofRows
private theorem box26397_14_gram53_left_eq : splitChild? row26397Orientation.signs box26397_14_gram51_right 0 0 4 7 (-51347244694185) false = box26397_14_gram53_left := by decide +kernel

private def box26397_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram51_right 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box26397_14_gram53_right : Option (Grid 12) := box26397_14_gram53_rightRows.map Grid.ofRows
private theorem box26397_14_gram53_right_eq : splitChild? row26397Orientation.signs box26397_14_gram51_right 0 0 4 7 (-51347244694185) true = box26397_14_gram53_right := by decide +kernel

private theorem box26397_14_gram54_run : box26397_14_gram53_left.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram53_left :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram53_left

private def box26397_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram53_left 0 0 2 4 (-120745120905452) false).map Grid.toRows)
private def box26397_14_gram54_left : Option (Grid 12) := box26397_14_gram54_leftRows.map Grid.ofRows
private theorem box26397_14_gram54_left_eq : splitChild? row26397Orientation.signs box26397_14_gram53_left 0 0 2 4 (-120745120905452) false = box26397_14_gram54_left := by decide +kernel

private def box26397_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram53_left 0 0 2 4 (-120745120905452) true).map Grid.toRows)
private def box26397_14_gram54_right : Option (Grid 12) := box26397_14_gram54_rightRows.map Grid.ofRows
private theorem box26397_14_gram54_right_eq : splitChild? row26397Orientation.signs box26397_14_gram53_left 0 0 2 4 (-120745120905452) true = box26397_14_gram54_right := by decide +kernel

private def box26397_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram54_left.bind (run row26397Orientation.signs 7 0xb964b47663949674764270423240))).map Grid.toRows)
private def box26397_14_gram55_run0 : Option (Grid 12) := box26397_14_gram55_run0Rows.map Grid.ofRows
private theorem box26397_14_gram55_run0_eq : (box26397_14_gram54_left.bind (run row26397Orientation.signs 7 0xb964b47663949674764270423240)) = box26397_14_gram55_run0 := by decide +kernel

private theorem box26397_14_gram55_run : box26397_14_gram54_left.bind (run row26397Orientation.signs 7 0xb964b47663949674764270423240) = box26397_14_gram55_run0 :=
  box26397_14_gram55_run0_eq

private def box26397_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram55_run0 0 0 4 7 (-62631685911922) false).map Grid.toRows)
private def box26397_14_gram55_left : Option (Grid 12) := box26397_14_gram55_leftRows.map Grid.ofRows
private theorem box26397_14_gram55_left_eq : splitChild? row26397Orientation.signs box26397_14_gram55_run0 0 0 4 7 (-62631685911922) false = box26397_14_gram55_left := by decide +kernel

private def box26397_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram55_run0 0 0 4 7 (-62631685911922) true).map Grid.toRows)
private def box26397_14_gram55_right : Option (Grid 12) := box26397_14_gram55_rightRows.map Grid.ofRows
private theorem box26397_14_gram55_right_eq : splitChild? row26397Orientation.signs box26397_14_gram55_run0 0 0 4 7 (-62631685911922) true = box26397_14_gram55_right := by decide +kernel

private def box26397_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram55_left.bind (run row26397Orientation.signs 22 0xb9a8ba74a490a042a432a2978297a79398b7b9749874907473649072713084b7b47663949674927473647642))).map Grid.toRows)
private def box26397_14_gram56_run0 : Option (Grid 12) := box26397_14_gram56_run0Rows.map Grid.ofRows
private theorem box26397_14_gram56_run0_eq : (box26397_14_gram55_left.bind (run row26397Orientation.signs 22 0xb9a8ba74a490a042a432a2978297a79398b7b9749874907473649072713084b7b47663949674927473647642)) = box26397_14_gram56_run0 := by decide +kernel

private theorem box26397_14_gram56_run : box26397_14_gram55_left.bind (run row26397Orientation.signs 22 0xb9a8ba74a490a042a432a2978297a79398b7b9749874907473649072713084b7b47663949674927473647642) = box26397_14_gram56_run0 :=
  box26397_14_gram56_run0_eq

private def box26397_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram56_run0 0 0 2 4 (-128487783958173) false).map Grid.toRows)
private def box26397_14_gram56_left : Option (Grid 12) := box26397_14_gram56_leftRows.map Grid.ofRows
private theorem box26397_14_gram56_left_eq : splitChild? row26397Orientation.signs box26397_14_gram56_run0 0 0 2 4 (-128487783958173) false = box26397_14_gram56_left := by decide +kernel

private def box26397_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram56_run0 0 0 2 4 (-128487783958173) true).map Grid.toRows)
private def box26397_14_gram56_right : Option (Grid 12) := box26397_14_gram56_rightRows.map Grid.ofRows
private theorem box26397_14_gram56_right_eq : splitChild? row26397Orientation.signs box26397_14_gram56_run0 0 0 2 4 (-128487783958173) true = box26397_14_gram56_right := by decide +kernel

private def box26397_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram56_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_14_gram57_run0 : Option (Grid 12) := box26397_14_gram57_run0Rows.map Grid.ofRows
private theorem box26397_14_gram57_run0_eq : (box26397_14_gram56_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_14_gram57_run0 := by decide +kernel

private theorem box26397_14_gram57_run : box26397_14_gram56_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_14_gram57_run0 :=
  box26397_14_gram57_run0_eq

def box26397_14_gram57 : Tree 12 := .close 1 0x4120
private theorem box26397_14_gram57_checked : box26397_14_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram57_run (by decide +kernel)

private def box26397_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram56_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5ba428132a2b1a761b261ba51a490ba97a2978297a1b5b1a5ba93b342a042a132a761a041a490a6b8b9a898b7ba97a297b176a1b5ba74b9749874b274b1746174a793a293a042a1328671a490714084b7a297b476927461747364a2937642a04270428132713232402140))).map Grid.toRows)
private def box26397_14_gram58_run0 : Option (Grid 12) := box26397_14_gram58_run0Rows.map Grid.ofRows
private theorem box26397_14_gram58_run0_eq : (box26397_14_gram56_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5ba428132a2b1a761b261ba51a490ba97a2978297a1b5b1a5ba93b342a042a132a761a041a490a6b8b9a898b7ba97a297b176a1b5ba74b9749874b274b1746174a793a293a042a1328671a490714084b7a297b476927461747364a2937642a04270428132713232402140)) = box26397_14_gram58_run0 := by decide +kernel

private def box26397_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram58_run0.bind (run row26397Orientation.signs 24 0x21a8a297a1b5ba428132a2b1a761b261ba51a490ba97a2978297a1b5b1a5ba93b342a042a132a761a041a490a6b8b9a8))).map Grid.toRows)
private def box26397_14_gram58_run32 : Option (Grid 12) := box26397_14_gram58_run32Rows.map Grid.ofRows
private theorem box26397_14_gram58_run32_eq : (box26397_14_gram58_run0.bind (run row26397Orientation.signs 24 0x21a8a297a1b5ba428132a2b1a761b261ba51a490ba97a2978297a1b5b1a5ba93b342a042a132a761a041a490a6b8b9a8)) = box26397_14_gram58_run32 := by decide +kernel

private theorem box26397_14_gram58_run : box26397_14_gram56_right.bind (run row26397Orientation.signs 56 0x21a8a297a1b5ba428132a2b1a761b261ba51a490ba97a2978297a1b5b1a5ba93b342a042a132a761a041a490a6b8b9a898b7ba97a297b176a1b5ba74b9749874b274b1746174a793a293a042a1328671a490714084b7a297b476927461747364a2937642a04270428132713232402140) = box26397_14_gram58_run32 :=
  run_from_eq row26397Orientation.signs 32 24 0x21a8a297a1b5ba428132a2b1a761b261ba51a490ba97a2978297a1b5b1a5ba93b342a042a132a761a041a490a6b8b9a898b7ba97a297b176a1b5ba74b9749874b274b1746174a793a293a042a1328671a490714084b7a297b476927461747364a2937642a04270428132713232402140 box26397_14_gram58_run0_eq (box26397_14_gram58_run32_eq)

def box26397_14_gram58 : Tree 12 := .close 56 0x21a8a297a1b5ba428132a2b1a761b261ba51a490ba97a2978297a1b5b1a5ba93b342a042a132a761a041a490a6b8b9a898b7ba97a297b176a1b5ba74b9749874b274b1746174a793a293a042a1328671a490714084b7a297b476927461747364a2937642a04270428132713232402140
private theorem box26397_14_gram58_checked : box26397_14_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram58_run (by decide +kernel)

def box26397_14_gram56 : Tree 12 := .split 22 0xb9a8ba74a490a042a432a2978297a79398b7b9749874907473649072713084b7b47663949674927473647642 2 4 (-128487783958173) box26397_14_gram57 box26397_14_gram58
private theorem box26397_14_gram56_checked : box26397_14_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram56_run box26397_14_gram56_left_eq box26397_14_gram56_right_eq box26397_14_gram57_checked box26397_14_gram58_checked

private def box26397_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram55_right.bind (run row26397Orientation.signs 11 0x98b7b974a7937340b976b47696749274736476427042))).map Grid.toRows)
private def box26397_14_gram59_run0 : Option (Grid 12) := box26397_14_gram59_run0Rows.map Grid.ofRows
private theorem box26397_14_gram59_run0_eq : (box26397_14_gram55_right.bind (run row26397Orientation.signs 11 0x98b7b974a7937340b976b47696749274736476427042)) = box26397_14_gram59_run0 := by decide +kernel

private theorem box26397_14_gram59_run : box26397_14_gram55_right.bind (run row26397Orientation.signs 11 0x98b7b974a7937340b976b47696749274736476427042) = box26397_14_gram59_run0 :=
  box26397_14_gram59_run0_eq

private def box26397_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram59_run0 0 0 2 4 (-128487783958173) false).map Grid.toRows)
private def box26397_14_gram59_left : Option (Grid 12) := box26397_14_gram59_leftRows.map Grid.ofRows
private theorem box26397_14_gram59_left_eq : splitChild? row26397Orientation.signs box26397_14_gram59_run0 0 0 2 4 (-128487783958173) false = box26397_14_gram59_left := by decide +kernel

private def box26397_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram59_run0 0 0 2 4 (-128487783958173) true).map Grid.toRows)
private def box26397_14_gram59_right : Option (Grid 12) := box26397_14_gram59_rightRows.map Grid.ofRows
private theorem box26397_14_gram59_right_eq : splitChild? row26397Orientation.signs box26397_14_gram59_run0 0 0 2 4 (-128487783958173) true = box26397_14_gram59_right := by decide +kernel

private def box26397_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram59_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_14_gram60_run0 : Option (Grid 12) := box26397_14_gram60_run0Rows.map Grid.ofRows
private theorem box26397_14_gram60_run0_eq : (box26397_14_gram59_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_14_gram60_run0 := by decide +kernel

private theorem box26397_14_gram60_run : box26397_14_gram59_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_14_gram60_run0 :=
  box26397_14_gram60_run0_eq

def box26397_14_gram60 : Tree 12 := .close 1 0x4120
private theorem box26397_14_gram60_checked : box26397_14_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram60_run (by decide +kernel)

private def box26397_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram59_right.bind (run row26397Orientation.signs 32 0xb964b9a3b4a2b3a2a492a382ba42b342a432a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a6b8ba97a297a1b5b1746174a793ba818671b14071407130b974b0747364a293b043a13281326340a2978297b476639496749274a293764271427042604232402140))).map Grid.toRows)
private def box26397_14_gram61_run0 : Option (Grid 12) := box26397_14_gram61_run0Rows.map Grid.ofRows
private theorem box26397_14_gram61_run0_eq : (box26397_14_gram59_right.bind (run row26397Orientation.signs 32 0xb964b9a3b4a2b3a2a492a382ba42b342a432a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a6b8ba97a297a1b5b1746174a793ba818671b14071407130b974b0747364a293b043a13281326340a2978297b476639496749274a293764271427042604232402140)) = box26397_14_gram61_run0 := by decide +kernel

private def box26397_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram61_run0.bind (run row26397Orientation.signs 23 0xb964b9a3b4a2b3a2a492a382ba42b342a432a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a6b8))).map Grid.toRows)
private def box26397_14_gram61_run32 : Option (Grid 12) := box26397_14_gram61_run32Rows.map Grid.ofRows
private theorem box26397_14_gram61_run32_eq : (box26397_14_gram61_run0.bind (run row26397Orientation.signs 23 0xb964b9a3b4a2b3a2a492a382ba42b342a432a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a6b8)) = box26397_14_gram61_run32 := by decide +kernel

private theorem box26397_14_gram61_run : box26397_14_gram59_right.bind (run row26397Orientation.signs 55 0xb964b9a3b4a2b3a2a492a382ba42b342a432a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a6b8ba97a297a1b5b1746174a793ba818671b14071407130b974b0747364a293b043a13281326340a2978297b476639496749274a293764271427042604232402140) = box26397_14_gram61_run32 :=
  run_from_eq row26397Orientation.signs 32 23 0xb964b9a3b4a2b3a2a492a382ba42b342a432a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a6b8ba97a297a1b5b1746174a793ba818671b14071407130b974b0747364a293b043a13281326340a2978297b476639496749274a293764271427042604232402140 box26397_14_gram61_run0_eq (box26397_14_gram61_run32_eq)

def box26397_14_gram61 : Tree 12 := .close 55 0xb964b9a3b4a2b3a2a492a382ba42b342a432a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a6b8ba97a297a1b5b1746174a793ba818671b14071407130b974b0747364a293b043a13281326340a2978297b476639496749274a293764271427042604232402140
private theorem box26397_14_gram61_checked : box26397_14_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram61_run (by decide +kernel)

def box26397_14_gram59 : Tree 12 := .split 11 0x98b7b974a7937340b976b47696749274736476427042 2 4 (-128487783958173) box26397_14_gram60 box26397_14_gram61
private theorem box26397_14_gram59_checked : box26397_14_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram59_run box26397_14_gram59_left_eq box26397_14_gram59_right_eq box26397_14_gram60_checked box26397_14_gram61_checked

def box26397_14_gram55 : Tree 12 := .split 7 0xb964b47663949674764270423240 4 7 (-62631685911922) box26397_14_gram56 box26397_14_gram59
private theorem box26397_14_gram55_checked : box26397_14_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram55_run box26397_14_gram55_left_eq box26397_14_gram55_right_eq box26397_14_gram56_checked box26397_14_gram59_checked

private theorem box26397_14_gram62_run : box26397_14_gram54_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram54_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram54_right

private def box26397_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram54_right 0 0 4 7 (-62631685911922) false).map Grid.toRows)
private def box26397_14_gram62_left : Option (Grid 12) := box26397_14_gram62_leftRows.map Grid.ofRows
private theorem box26397_14_gram62_left_eq : splitChild? row26397Orientation.signs box26397_14_gram54_right 0 0 4 7 (-62631685911922) false = box26397_14_gram62_left := by decide +kernel

private def box26397_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram54_right 0 0 4 7 (-62631685911922) true).map Grid.toRows)
private def box26397_14_gram62_right : Option (Grid 12) := box26397_14_gram62_rightRows.map Grid.ofRows
private theorem box26397_14_gram62_right_eq : splitChild? row26397Orientation.signs box26397_14_gram54_right 0 0 4 7 (-62631685911922) true = box26397_14_gram62_right := by decide +kernel

private def box26397_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram62_left.bind (run row26397Orientation.signs 4 0xb964b47696747642))).map Grid.toRows)
private def box26397_14_gram63_run0 : Option (Grid 12) := box26397_14_gram63_run0Rows.map Grid.ofRows
private theorem box26397_14_gram63_run0_eq : (box26397_14_gram62_left.bind (run row26397Orientation.signs 4 0xb964b47696747642)) = box26397_14_gram63_run0 := by decide +kernel

private theorem box26397_14_gram63_run : box26397_14_gram62_left.bind (run row26397Orientation.signs 4 0xb964b47696747642) = box26397_14_gram63_run0 :=
  box26397_14_gram63_run0_eq

private def box26397_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram63_run0 0 0 2 4 (-113002457852731) false).map Grid.toRows)
private def box26397_14_gram63_left : Option (Grid 12) := box26397_14_gram63_leftRows.map Grid.ofRows
private theorem box26397_14_gram63_left_eq : splitChild? row26397Orientation.signs box26397_14_gram63_run0 0 0 2 4 (-113002457852731) false = box26397_14_gram63_left := by decide +kernel

private def box26397_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram63_run0 0 0 2 4 (-113002457852731) true).map Grid.toRows)
private def box26397_14_gram63_right : Option (Grid 12) := box26397_14_gram63_rightRows.map Grid.ofRows
private theorem box26397_14_gram63_right_eq : splitChild? row26397Orientation.signs box26397_14_gram63_run0 0 0 2 4 (-113002457852731) true = box26397_14_gram63_right := by decide +kernel

private def box26397_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram63_left.bind (run row26397Orientation.signs 16 0xa432a297a79373649072634084b7b47663946094967492747642704232402140))).map Grid.toRows)
private def box26397_14_gram64_run0 : Option (Grid 12) := box26397_14_gram64_run0Rows.map Grid.ofRows
private theorem box26397_14_gram64_run0_eq : (box26397_14_gram63_left.bind (run row26397Orientation.signs 16 0xa432a297a79373649072634084b7b47663946094967492747642704232402140)) = box26397_14_gram64_run0 := by decide +kernel

private theorem box26397_14_gram64_run : box26397_14_gram63_left.bind (run row26397Orientation.signs 16 0xa432a297a79373649072634084b7b47663946094967492747642704232402140) = box26397_14_gram64_run0 :=
  box26397_14_gram64_run0_eq

private def box26397_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram64_run0 0 0 4 7 (-68273906520791) false).map Grid.toRows)
private def box26397_14_gram64_left : Option (Grid 12) := box26397_14_gram64_leftRows.map Grid.ofRows
private theorem box26397_14_gram64_left_eq : splitChild? row26397Orientation.signs box26397_14_gram64_run0 0 0 4 7 (-68273906520791) false = box26397_14_gram64_left := by decide +kernel

private def box26397_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram64_run0 0 0 4 7 (-68273906520791) true).map Grid.toRows)
private def box26397_14_gram64_right : Option (Grid 12) := box26397_14_gram64_rightRows.map Grid.ofRows
private theorem box26397_14_gram64_right_eq : splitChild? row26397Orientation.signs box26397_14_gram64_run0 0 0 4 7 (-68273906520791) true = box26397_14_gram64_right := by decide +kernel

private def box26397_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram64_left.bind (run row26397Orientation.signs 32 0x90b5956365b150b1b951b041b9406340b14060b7b1a570b4a132a2b1b261b041a1b5b1a5b043a132ba97a297a1b5b1746174a793b9a898b7ba977194b974b0747364a293634091409130b9a898b7b47663946094ba74b97498749674b274927490747642))).map Grid.toRows)
private def box26397_14_gram65_run0 : Option (Grid 12) := box26397_14_gram65_run0Rows.map Grid.ofRows
private theorem box26397_14_gram65_run0_eq : (box26397_14_gram64_left.bind (run row26397Orientation.signs 32 0x90b5956365b150b1b951b041b9406340b14060b7b1a570b4a132a2b1b261b041a1b5b1a5b043a132ba97a297a1b5b1746174a793b9a898b7ba977194b974b0747364a293634091409130b9a898b7b47663946094ba74b97498749674b274927490747642)) = box26397_14_gram65_run0 := by decide +kernel

private def box26397_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram65_run0.bind (run row26397Orientation.signs 18 0x90b5956365b150b1b951b041b9406340b14060b7b1a570b4a132a2b1b261b041a1b5b1a5))).map Grid.toRows)
private def box26397_14_gram65_run32 : Option (Grid 12) := box26397_14_gram65_run32Rows.map Grid.ofRows
private theorem box26397_14_gram65_run32_eq : (box26397_14_gram65_run0.bind (run row26397Orientation.signs 18 0x90b5956365b150b1b951b041b9406340b14060b7b1a570b4a132a2b1b261b041a1b5b1a5)) = box26397_14_gram65_run32 := by decide +kernel

private theorem box26397_14_gram65_run : box26397_14_gram64_left.bind (run row26397Orientation.signs 50 0x90b5956365b150b1b951b041b9406340b14060b7b1a570b4a132a2b1b261b041a1b5b1a5b043a132ba97a297a1b5b1746174a793b9a898b7ba977194b974b0747364a293634091409130b9a898b7b47663946094ba74b97498749674b274927490747642) = box26397_14_gram65_run32 :=
  run_from_eq row26397Orientation.signs 32 18 0x90b5956365b150b1b951b041b9406340b14060b7b1a570b4a132a2b1b261b041a1b5b1a5b043a132ba97a297a1b5b1746174a793b9a898b7ba977194b974b0747364a293634091409130b9a898b7b47663946094ba74b97498749674b274927490747642 box26397_14_gram65_run0_eq (box26397_14_gram65_run32_eq)

def box26397_14_gram65 : Tree 12 := .close 50 0x90b5956365b150b1b951b041b9406340b14060b7b1a570b4a132a2b1b261b041a1b5b1a5b043a132ba97a297a1b5b1746174a793b9a898b7ba977194b974b0747364a293634091409130b9a898b7b47663946094ba74b97498749674b274927490747642
private theorem box26397_14_gram65_checked : box26397_14_gram65.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram65_run (by decide +kernel)

private def box26397_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram64_right.bind (run row26397Orientation.signs 32 0x90b550b1b951b041b940b140b1a5b041ba97b1a5b174a793a132b9a898b7ba97a297a1b57194b974b0747364a793a293b04391409130b9a898b7ba97b4766394ba74b974987496749274907473647642))).map Grid.toRows)
private def box26397_14_gram66_run0 : Option (Grid 12) := box26397_14_gram66_run0Rows.map Grid.ofRows
private theorem box26397_14_gram66_run0_eq : (box26397_14_gram64_right.bind (run row26397Orientation.signs 32 0x90b550b1b951b041b940b140b1a5b041ba97b1a5b174a793a132b9a898b7ba97a297a1b57194b974b0747364a793a293b04391409130b9a898b7ba97b4766394ba74b974987496749274907473647642)) = box26397_14_gram66_run0 := by decide +kernel

private def box26397_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram66_run0.bind (run row26397Orientation.signs 8 0x90b550b1b951b041b940b140b1a5b041))).map Grid.toRows)
private def box26397_14_gram66_run32 : Option (Grid 12) := box26397_14_gram66_run32Rows.map Grid.ofRows
private theorem box26397_14_gram66_run32_eq : (box26397_14_gram66_run0.bind (run row26397Orientation.signs 8 0x90b550b1b951b041b940b140b1a5b041)) = box26397_14_gram66_run32 := by decide +kernel

private theorem box26397_14_gram66_run : box26397_14_gram64_right.bind (run row26397Orientation.signs 40 0x90b550b1b951b041b940b140b1a5b041ba97b1a5b174a793a132b9a898b7ba97a297a1b57194b974b0747364a793a293b04391409130b9a898b7ba97b4766394ba74b974987496749274907473647642) = box26397_14_gram66_run32 :=
  run_from_eq row26397Orientation.signs 32 8 0x90b550b1b951b041b940b140b1a5b041ba97b1a5b174a793a132b9a898b7ba97a297a1b57194b974b0747364a793a293b04391409130b9a898b7ba97b4766394ba74b974987496749274907473647642 box26397_14_gram66_run0_eq (box26397_14_gram66_run32_eq)

def box26397_14_gram66 : Tree 12 := .close 40 0x90b550b1b951b041b940b140b1a5b041ba97b1a5b174a793a132b9a898b7ba97a297a1b57194b974b0747364a793a293b04391409130b9a898b7ba97b4766394ba74b974987496749274907473647642
private theorem box26397_14_gram66_checked : box26397_14_gram66.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram66_run (by decide +kernel)

def box26397_14_gram64 : Tree 12 := .split 16 0xa432a297a79373649072634084b7b47663946094967492747642704232402140 4 7 (-68273906520791) box26397_14_gram65 box26397_14_gram66
private theorem box26397_14_gram64_checked : box26397_14_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram64_run box26397_14_gram64_left_eq box26397_14_gram64_right_eq box26397_14_gram65_checked box26397_14_gram66_checked

private def box26397_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram63_right.bind (run row26397Orientation.signs 1 0x7042))).map Grid.toRows)
private def box26397_14_gram67_run0 : Option (Grid 12) := box26397_14_gram67_run0Rows.map Grid.ofRows
private theorem box26397_14_gram67_run0_eq : (box26397_14_gram63_right.bind (run row26397Orientation.signs 1 0x7042)) = box26397_14_gram67_run0 := by decide +kernel

private theorem box26397_14_gram67_run : box26397_14_gram63_right.bind (run row26397Orientation.signs 1 0x7042) = box26397_14_gram67_run0 :=
  box26397_14_gram67_run0_eq

private def box26397_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram67_run0 0 0 4 7 (-68273906520791) false).map Grid.toRows)
private def box26397_14_gram67_left : Option (Grid 12) := box26397_14_gram67_leftRows.map Grid.ofRows
private theorem box26397_14_gram67_left_eq : splitChild? row26397Orientation.signs box26397_14_gram67_run0 0 0 4 7 (-68273906520791) false = box26397_14_gram67_left := by decide +kernel

private def box26397_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram67_run0 0 0 4 7 (-68273906520791) true).map Grid.toRows)
private def box26397_14_gram67_right : Option (Grid 12) := box26397_14_gram67_rightRows.map Grid.ofRows
private theorem box26397_14_gram67_right_eq : splitChild? row26397Orientation.signs box26397_14_gram67_run0 0 0 4 7 (-68273906520791) true = box26397_14_gram67_right := by decide +kernel

private def box26397_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram67_left.bind (run row26397Orientation.signs 4 0x7240709490429274))).map Grid.toRows)
private def box26397_14_gram68_run0 : Option (Grid 12) := box26397_14_gram68_run0Rows.map Grid.ofRows
private theorem box26397_14_gram68_run0_eq : (box26397_14_gram67_left.bind (run row26397Orientation.signs 4 0x7240709490429274)) = box26397_14_gram68_run0 := by decide +kernel

private theorem box26397_14_gram68_run : box26397_14_gram67_left.bind (run row26397Orientation.signs 4 0x7240709490429274) = box26397_14_gram68_run0 :=
  box26397_14_gram68_run0_eq

def box26397_14_gram68 : Tree 12 := .close 4 0x7240709490429274
private theorem box26397_14_gram68_checked : box26397_14_gram68.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram68_run (by decide +kernel)

private def box26397_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram67_right.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_14_gram69_run0 : Option (Grid 12) := box26397_14_gram69_run0Rows.map Grid.ofRows
private theorem box26397_14_gram69_run0_eq : (box26397_14_gram67_right.bind (run row26397Orientation.signs 1 0x9274)) = box26397_14_gram69_run0 := by decide +kernel

private theorem box26397_14_gram69_run : box26397_14_gram67_right.bind (run row26397Orientation.signs 1 0x9274) = box26397_14_gram69_run0 :=
  box26397_14_gram69_run0_eq

private def box26397_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram69_run0 0 0 2 4 (-109131126326370) false).map Grid.toRows)
private def box26397_14_gram69_left : Option (Grid 12) := box26397_14_gram69_leftRows.map Grid.ofRows
private theorem box26397_14_gram69_left_eq : splitChild? row26397Orientation.signs box26397_14_gram69_run0 0 0 2 4 (-109131126326370) false = box26397_14_gram69_left := by decide +kernel

private def box26397_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram69_run0 0 0 2 4 (-109131126326370) true).map Grid.toRows)
private def box26397_14_gram69_right : Option (Grid 12) := box26397_14_gram69_rightRows.map Grid.ofRows
private theorem box26397_14_gram69_right_eq : splitChild? row26397Orientation.signs box26397_14_gram69_run0 0 0 2 4 (-109131126326370) true = box26397_14_gram69_right := by decide +kernel

private def box26397_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram69_left.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_14_gram70_run0 : Option (Grid 12) := box26397_14_gram70_run0Rows.map Grid.ofRows
private theorem box26397_14_gram70_run0_eq : (box26397_14_gram69_left.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_14_gram70_run0 := by decide +kernel

private theorem box26397_14_gram70_run : box26397_14_gram69_left.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_14_gram70_run0 :=
  box26397_14_gram70_run0_eq

def box26397_14_gram70 : Tree 12 := .close 3 0x907490727042
private theorem box26397_14_gram70_checked : box26397_14_gram70.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram70_run (by decide +kernel)

private def box26397_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram69_right.bind (run row26397Orientation.signs 3 0x907290427042))).map Grid.toRows)
private def box26397_14_gram71_run0 : Option (Grid 12) := box26397_14_gram71_run0Rows.map Grid.ofRows
private theorem box26397_14_gram71_run0_eq : (box26397_14_gram69_right.bind (run row26397Orientation.signs 3 0x907290427042)) = box26397_14_gram71_run0 := by decide +kernel

private theorem box26397_14_gram71_run : box26397_14_gram69_right.bind (run row26397Orientation.signs 3 0x907290427042) = box26397_14_gram71_run0 :=
  box26397_14_gram71_run0_eq

def box26397_14_gram71 : Tree 12 := .close 3 0x907290427042
private theorem box26397_14_gram71_checked : box26397_14_gram71.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram71_run (by decide +kernel)

def box26397_14_gram69 : Tree 12 := .split 1 0x9274 2 4 (-109131126326370) box26397_14_gram70 box26397_14_gram71
private theorem box26397_14_gram69_checked : box26397_14_gram69.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram69_run box26397_14_gram69_left_eq box26397_14_gram69_right_eq box26397_14_gram70_checked box26397_14_gram71_checked

def box26397_14_gram67 : Tree 12 := .split 1 0x7042 4 7 (-68273906520791) box26397_14_gram68 box26397_14_gram69
private theorem box26397_14_gram67_checked : box26397_14_gram67.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram67_run box26397_14_gram67_left_eq box26397_14_gram67_right_eq box26397_14_gram68_checked box26397_14_gram69_checked

def box26397_14_gram63 : Tree 12 := .split 4 0xb964b47696747642 2 4 (-113002457852731) box26397_14_gram64 box26397_14_gram67
private theorem box26397_14_gram63_checked : box26397_14_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram63_run box26397_14_gram63_left_eq box26397_14_gram63_right_eq box26397_14_gram64_checked box26397_14_gram67_checked

private def box26397_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram62_right.bind (run row26397Orientation.signs 13 0x75a9a793b976b9647364b0438043634084b7b476639496747642))).map Grid.toRows)
private def box26397_14_gram72_run0 : Option (Grid 12) := box26397_14_gram72_run0Rows.map Grid.ofRows
private theorem box26397_14_gram72_run0_eq : (box26397_14_gram62_right.bind (run row26397Orientation.signs 13 0x75a9a793b976b9647364b0438043634084b7b476639496747642)) = box26397_14_gram72_run0 := by decide +kernel

private theorem box26397_14_gram72_run : box26397_14_gram62_right.bind (run row26397Orientation.signs 13 0x75a9a793b976b9647364b0438043634084b7b476639496747642) = box26397_14_gram72_run0 :=
  box26397_14_gram72_run0_eq

private def box26397_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram72_run0 0 0 2 4 (-113002457852731) false).map Grid.toRows)
private def box26397_14_gram72_left : Option (Grid 12) := box26397_14_gram72_leftRows.map Grid.ofRows
private theorem box26397_14_gram72_left_eq : splitChild? row26397Orientation.signs box26397_14_gram72_run0 0 0 2 4 (-113002457852731) false = box26397_14_gram72_left := by decide +kernel

private def box26397_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram72_run0 0 0 2 4 (-113002457852731) true).map Grid.toRows)
private def box26397_14_gram72_right : Option (Grid 12) := box26397_14_gram72_rightRows.map Grid.ofRows
private theorem box26397_14_gram72_right_eq : splitChild? row26397Orientation.signs box26397_14_gram72_run0 0 0 2 4 (-113002457852731) true = box26397_14_gram72_right := by decide +kernel

private def box26397_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram72_left.bind (run row26397Orientation.signs 21 0xba81a793a132b140a297b0747364a293b04390726340b476639496749274607476427042604232402140))).map Grid.toRows)
private def box26397_14_gram73_run0 : Option (Grid 12) := box26397_14_gram73_run0Rows.map Grid.ofRows
private theorem box26397_14_gram73_run0_eq : (box26397_14_gram72_left.bind (run row26397Orientation.signs 21 0xba81a793a132b140a297b0747364a293b04390726340b476639496749274607476427042604232402140)) = box26397_14_gram73_run0 := by decide +kernel

private theorem box26397_14_gram73_run : box26397_14_gram72_left.bind (run row26397Orientation.signs 21 0xba81a793a132b140a297b0747364a293b04390726340b476639496749274607476427042604232402140) = box26397_14_gram73_run0 :=
  box26397_14_gram73_run0_eq

private def box26397_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram73_run0 0 0 4 7 (-56989465303054) false).map Grid.toRows)
private def box26397_14_gram73_left : Option (Grid 12) := box26397_14_gram73_leftRows.map Grid.ofRows
private theorem box26397_14_gram73_left_eq : splitChild? row26397Orientation.signs box26397_14_gram73_run0 0 0 4 7 (-56989465303054) false = box26397_14_gram73_left := by decide +kernel

private def box26397_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram73_run0 0 0 4 7 (-56989465303054) true).map Grid.toRows)
private def box26397_14_gram73_right : Option (Grid 12) := box26397_14_gram73_rightRows.map Grid.ofRows
private theorem box26397_14_gram73_right_eq : splitChild? row26397Orientation.signs box26397_14_gram73_run0 0 0 4 7 (-56989465303054) true = box26397_14_gram73_right := by decide +kernel

private def box26397_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram73_left.bind (run row26397Orientation.signs 32 0xb095b09450b1b951b940b14091409174b0419041b1a571b49174b043a132b3419130ba97a297a1b5b1a571b4ba93a793a132b340b9a898b7a297b1a5b9749874b0747364ba93a793a293b043a132b34084b7ba97a297b4766394b97496749274907473647642))).map Grid.toRows)
private def box26397_14_gram74_run0 : Option (Grid 12) := box26397_14_gram74_run0Rows.map Grid.ofRows
private theorem box26397_14_gram74_run0_eq : (box26397_14_gram73_left.bind (run row26397Orientation.signs 32 0xb095b09450b1b951b940b14091409174b0419041b1a571b49174b043a132b3419130ba97a297a1b5b1a571b4ba93a793a132b340b9a898b7a297b1a5b9749874b0747364ba93a793a293b043a132b34084b7ba97a297b4766394b97496749274907473647642)) = box26397_14_gram74_run0 := by decide +kernel

private def box26397_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram74_run0.bind (run row26397Orientation.signs 19 0xb095b09450b1b951b940b14091409174b0419041b1a571b49174b043a132b3419130ba97a297))).map Grid.toRows)
private def box26397_14_gram74_run32 : Option (Grid 12) := box26397_14_gram74_run32Rows.map Grid.ofRows
private theorem box26397_14_gram74_run32_eq : (box26397_14_gram74_run0.bind (run row26397Orientation.signs 19 0xb095b09450b1b951b940b14091409174b0419041b1a571b49174b043a132b3419130ba97a297)) = box26397_14_gram74_run32 := by decide +kernel

private theorem box26397_14_gram74_run : box26397_14_gram73_left.bind (run row26397Orientation.signs 51 0xb095b09450b1b951b940b14091409174b0419041b1a571b49174b043a132b3419130ba97a297a1b5b1a571b4ba93a793a132b340b9a898b7a297b1a5b9749874b0747364ba93a793a293b043a132b34084b7ba97a297b4766394b97496749274907473647642) = box26397_14_gram74_run32 :=
  run_from_eq row26397Orientation.signs 32 19 0xb095b09450b1b951b940b14091409174b0419041b1a571b49174b043a132b3419130ba97a297a1b5b1a571b4ba93a793a132b340b9a898b7a297b1a5b9749874b0747364ba93a793a293b043a132b34084b7ba97a297b4766394b97496749274907473647642 box26397_14_gram74_run0_eq (box26397_14_gram74_run32_eq)

def box26397_14_gram74 : Tree 12 := .close 51 0xb095b09450b1b951b940b14091409174b0419041b1a571b49174b043a132b3419130ba97a297a1b5b1a571b4ba93a793a132b340b9a898b7a297b1a5b9749874b0747364ba93a793a293b043a132b34084b7ba97a297b4766394b97496749274907473647642
private theorem box26397_14_gram74_checked : box26397_14_gram74.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram74_run (by decide +kernel)

private def box26397_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram73_right.bind (run row26397Orientation.signs 32 0x90b5b9a550b1ba51b041b940b140a1b5b1a5ba93a132b341b041a297b1a5ba93a793a132b340b140a297b974b0747364a793a293ba97b4766394b974967492749074736476427042))).map Grid.toRows)
private def box26397_14_gram75_run0 : Option (Grid 12) := box26397_14_gram75_run0Rows.map Grid.ofRows
private theorem box26397_14_gram75_run0_eq : (box26397_14_gram73_right.bind (run row26397Orientation.signs 32 0x90b5b9a550b1ba51b041b940b140a1b5b1a5ba93a132b341b041a297b1a5ba93a793a132b340b140a297b974b0747364a793a293ba97b4766394b974967492749074736476427042)) = box26397_14_gram75_run0 := by decide +kernel

private def box26397_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram75_run0.bind (run row26397Orientation.signs 4 0x90b5b9a550b1ba51))).map Grid.toRows)
private def box26397_14_gram75_run32 : Option (Grid 12) := box26397_14_gram75_run32Rows.map Grid.ofRows
private theorem box26397_14_gram75_run32_eq : (box26397_14_gram75_run0.bind (run row26397Orientation.signs 4 0x90b5b9a550b1ba51)) = box26397_14_gram75_run32 := by decide +kernel

private theorem box26397_14_gram75_run : box26397_14_gram73_right.bind (run row26397Orientation.signs 36 0x90b5b9a550b1ba51b041b940b140a1b5b1a5ba93a132b341b041a297b1a5ba93a793a132b340b140a297b974b0747364a793a293ba97b4766394b974967492749074736476427042) = box26397_14_gram75_run32 :=
  run_from_eq row26397Orientation.signs 32 4 0x90b5b9a550b1ba51b041b940b140a1b5b1a5ba93a132b341b041a297b1a5ba93a793a132b340b140a297b974b0747364a793a293ba97b4766394b974967492749074736476427042 box26397_14_gram75_run0_eq (box26397_14_gram75_run32_eq)

def box26397_14_gram75 : Tree 12 := .close 36 0x90b5b9a550b1ba51b041b940b140a1b5b1a5ba93a132b341b041a297b1a5ba93a793a132b340b140a297b974b0747364a793a293ba97b4766394b974967492749074736476427042
private theorem box26397_14_gram75_checked : box26397_14_gram75.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram75_run (by decide +kernel)

def box26397_14_gram73 : Tree 12 := .split 21 0xba81a793a132b140a297b0747364a293b04390726340b476639496749274607476427042604232402140 4 7 (-56989465303054) box26397_14_gram74 box26397_14_gram75
private theorem box26397_14_gram73_checked : box26397_14_gram73.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram73_run box26397_14_gram73_left_eq box26397_14_gram73_right_eq box26397_14_gram74_checked box26397_14_gram75_checked

private def box26397_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram72_right.bind (run row26397Orientation.signs 12 0xb7517531b7407340b1407140713070b8b476b07476427042))).map Grid.toRows)
private def box26397_14_gram76_run0 : Option (Grid 12) := box26397_14_gram76_run0Rows.map Grid.ofRows
private theorem box26397_14_gram76_run0_eq : (box26397_14_gram72_right.bind (run row26397Orientation.signs 12 0xb7517531b7407340b1407140713070b8b476b07476427042)) = box26397_14_gram76_run0 := by decide +kernel

private theorem box26397_14_gram76_run : box26397_14_gram72_right.bind (run row26397Orientation.signs 12 0xb7517531b7407340b1407140713070b8b476b07476427042) = box26397_14_gram76_run0 :=
  box26397_14_gram76_run0_eq

def box26397_14_gram76 : Tree 12 := .close 12 0xb7517531b7407340b1407140713070b8b476b07476427042
private theorem box26397_14_gram76_checked : box26397_14_gram76.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram76_run (by decide +kernel)

def box26397_14_gram72 : Tree 12 := .split 13 0x75a9a793b976b9647364b0438043634084b7b476639496747642 2 4 (-113002457852731) box26397_14_gram73 box26397_14_gram76
private theorem box26397_14_gram72_checked : box26397_14_gram72.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram72_run box26397_14_gram72_left_eq box26397_14_gram72_right_eq box26397_14_gram73_checked box26397_14_gram76_checked

def box26397_14_gram62 : Tree 12 := .split 0 0x0 4 7 (-62631685911922) box26397_14_gram63 box26397_14_gram72
private theorem box26397_14_gram62_checked : box26397_14_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram62_run box26397_14_gram62_left_eq box26397_14_gram62_right_eq box26397_14_gram63_checked box26397_14_gram72_checked

def box26397_14_gram54 : Tree 12 := .split 0 0x0 2 4 (-120745120905452) box26397_14_gram55 box26397_14_gram62
private theorem box26397_14_gram54_checked : box26397_14_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram54_run box26397_14_gram54_left_eq box26397_14_gram54_right_eq box26397_14_gram55_checked box26397_14_gram62_checked

private theorem box26397_14_gram77_run : box26397_14_gram53_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram53_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram53_right

private def box26397_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram53_right 0 0 2 4 (-120745120905452) false).map Grid.toRows)
private def box26397_14_gram77_left : Option (Grid 12) := box26397_14_gram77_leftRows.map Grid.ofRows
private theorem box26397_14_gram77_left_eq : splitChild? row26397Orientation.signs box26397_14_gram53_right 0 0 2 4 (-120745120905452) false = box26397_14_gram77_left := by decide +kernel

private def box26397_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram53_right 0 0 2 4 (-120745120905452) true).map Grid.toRows)
private def box26397_14_gram77_right : Option (Grid 12) := box26397_14_gram77_rightRows.map Grid.ofRows
private theorem box26397_14_gram77_right_eq : splitChild? row26397Orientation.signs box26397_14_gram53_right 0 0 2 4 (-120745120905452) true = box26397_14_gram77_right := by decide +kernel

private def box26397_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram77_left.bind (run row26397Orientation.signs 10 0xa793a29373409274736476427042632132402140))).map Grid.toRows)
private def box26397_14_gram78_run0 : Option (Grid 12) := box26397_14_gram78_run0Rows.map Grid.ofRows
private theorem box26397_14_gram78_run0_eq : (box26397_14_gram77_left.bind (run row26397Orientation.signs 10 0xa793a29373409274736476427042632132402140)) = box26397_14_gram78_run0 := by decide +kernel

private theorem box26397_14_gram78_run : box26397_14_gram77_left.bind (run row26397Orientation.signs 10 0xa793a29373409274736476427042632132402140) = box26397_14_gram78_run0 :=
  box26397_14_gram78_run0_eq

private def box26397_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram78_run0 0 0 4 7 (-40062803476448) false).map Grid.toRows)
private def box26397_14_gram78_left : Option (Grid 12) := box26397_14_gram78_leftRows.map Grid.ofRows
private theorem box26397_14_gram78_left_eq : splitChild? row26397Orientation.signs box26397_14_gram78_run0 0 0 4 7 (-40062803476448) false = box26397_14_gram78_left := by decide +kernel

private def box26397_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram78_run0 0 0 4 7 (-40062803476448) true).map Grid.toRows)
private def box26397_14_gram78_right : Option (Grid 12) := box26397_14_gram78_rightRows.map Grid.ofRows
private theorem box26397_14_gram78_right_eq : splitChild? row26397Orientation.signs box26397_14_gram78_run0 0 0 4 7 (-40062803476448) true = box26397_14_gram78_right := by decide +kernel

private def box26397_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram78_left.bind (run row26397Orientation.signs 32 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132ba81a761ba51a6b8a297a1b5b1a5a132ba81a761ba51a6b8ba97a297a1b5b1a5a132a761a6b8ba97a297a761a6b8a1b5ba93ba818671b340b976b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642))).map Grid.toRows)
private def box26397_14_gram79_run0 : Option (Grid 12) := box26397_14_gram79_run0Rows.map Grid.ofRows
private theorem box26397_14_gram79_run0_eq : (box26397_14_gram78_left.bind (run row26397Orientation.signs 32 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132ba81a761ba51a6b8a297a1b5b1a5a132ba81a761ba51a6b8ba97a297a1b5b1a5a132a761a6b8ba97a297a761a6b8a1b5ba93ba818671b340b976b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642)) = box26397_14_gram79_run0 := by decide +kernel

private def box26397_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram79_run0.bind (run row26397Orientation.signs 32 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132ba81a761ba51a6b8a297a1b5b1a5a132ba81a761ba51a6b8ba97a297))).map Grid.toRows)
private def box26397_14_gram79_run32 : Option (Grid 12) := box26397_14_gram79_run32Rows.map Grid.ofRows
private theorem box26397_14_gram79_run32_eq : (box26397_14_gram79_run0.bind (run row26397Orientation.signs 32 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132ba81a761ba51a6b8a297a1b5b1a5a132ba81a761ba51a6b8ba97a297)) = box26397_14_gram79_run32 := by decide +kernel

private def box26397_14_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram79_run32.bind (run row26397Orientation.signs 31 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5))).map Grid.toRows)
private def box26397_14_gram79_run64 : Option (Grid 12) := box26397_14_gram79_run64Rows.map Grid.ofRows
private theorem box26397_14_gram79_run64_eq : (box26397_14_gram79_run32.bind (run row26397Orientation.signs 31 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5)) = box26397_14_gram79_run64 := by decide +kernel

private theorem box26397_14_gram79_run : box26397_14_gram78_left.bind (run row26397Orientation.signs 95 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132ba81a761ba51a6b8a297a1b5b1a5a132ba81a761ba51a6b8ba97a297a1b5b1a5a132a761a6b8ba97a297a761a6b8a1b5ba93ba818671b340b976b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642) = box26397_14_gram79_run64 :=
  run_from_eq row26397Orientation.signs 32 63 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132ba81a761ba51a6b8a297a1b5b1a5a132ba81a761ba51a6b8ba97a297a1b5b1a5a132a761a6b8ba97a297a761a6b8a1b5ba93ba818671b340b976b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642 box26397_14_gram79_run0_eq (run_from_eq row26397Orientation.signs 32 31 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132ba81a761ba51a6b8a297a1b5b1a5a132ba81a761ba51a6b8ba97a297 box26397_14_gram79_run32_eq (box26397_14_gram79_run64_eq))

def box26397_14_gram79 : Tree 12 := .close 95 0xb7a1ba71b761ba5171b6a1b5b1a5ba74b174a132a2b1a761b261ba51a6b8b7a8ba97a497a297a1b5b1a5ba74a132a761a261ba51a6b8ba97a497a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132a761ba51a6b8ba97a297a1b5b1a5a132ba81a761ba51a6b8a297a1b5b1a5a132ba81a761ba51a6b8ba97a297a1b5b1a5a132a761a6b8ba97a297a761a6b8a1b5ba93ba818671b340b976b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642
private theorem box26397_14_gram79_checked : box26397_14_gram79.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram78_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram79_run (by decide +kernel)

private def box26397_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram78_right.bind (run row26397Orientation.signs 32 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51a6b8b7a871a8a297a1b521b5b1a552a3a13265b1a2b1ba61a761b2615261ba51a621a321a6b8a297b1a5a1328671a761ba51a621a6b8a297a1b5b1a5813265b1ba8186718271a761ba51a6b8a1b5b1a5a1328132ba8186718271a297b274b1746174a793a293a13281328271734071407130a297b4769274a793764270427340))).map Grid.toRows)
private def box26397_14_gram80_run0 : Option (Grid 12) := box26397_14_gram80_run0Rows.map Grid.ofRows
private theorem box26397_14_gram80_run0_eq : (box26397_14_gram78_right.bind (run row26397Orientation.signs 32 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51a6b8b7a871a8a297a1b521b5b1a552a3a13265b1a2b1ba61a761b2615261ba51a621a321a6b8a297b1a5a1328671a761ba51a621a6b8a297a1b5b1a5813265b1ba8186718271a761ba51a6b8a1b5b1a5a1328132ba8186718271a297b274b1746174a793a293a13281328271734071407130a297b4769274a793764270427340)) = box26397_14_gram80_run0 := by decide +kernel

private def box26397_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram80_run0.bind (run row26397Orientation.signs 32 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51a6b8b7a871a8a297a1b521b5b1a552a3a13265b1a2b1ba61a761b2615261ba51a621a321a6b8a297b1a5a1328671a761ba51a621a6b8a297a1b5b1a5813265b1))).map Grid.toRows)
private def box26397_14_gram80_run32 : Option (Grid 12) := box26397_14_gram80_run32Rows.map Grid.ofRows
private theorem box26397_14_gram80_run32_eq : (box26397_14_gram80_run0.bind (run row26397Orientation.signs 32 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51a6b8b7a871a8a297a1b521b5b1a552a3a13265b1a2b1ba61a761b2615261ba51a621a321a6b8a297b1a5a1328671a761ba51a621a6b8a297a1b5b1a5813265b1)) = box26397_14_gram80_run32 := by decide +kernel

private def box26397_14_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram80_run32.bind (run row26397Orientation.signs 12 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51))).map Grid.toRows)
private def box26397_14_gram80_run64 : Option (Grid 12) := box26397_14_gram80_run64Rows.map Grid.ofRows
private theorem box26397_14_gram80_run64_eq : (box26397_14_gram80_run32.bind (run row26397Orientation.signs 12 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51)) = box26397_14_gram80_run64 := by decide +kernel

private theorem box26397_14_gram80_run : box26397_14_gram78_right.bind (run row26397Orientation.signs 76 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51a6b8b7a871a8a297a1b521b5b1a552a3a13265b1a2b1ba61a761b2615261ba51a621a321a6b8a297b1a5a1328671a761ba51a621a6b8a297a1b5b1a5813265b1ba8186718271a761ba51a6b8a1b5b1a5a1328132ba8186718271a297b274b1746174a793a293a13281328271734071407130a297b4769274a793764270427340) = box26397_14_gram80_run64 :=
  run_from_eq row26397Orientation.signs 32 44 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51a6b8b7a871a8a297a1b521b5b1a552a3a13265b1a2b1ba61a761b2615261ba51a621a321a6b8a297b1a5a1328671a761ba51a621a6b8a297a1b5b1a5813265b1ba8186718271a761ba51a6b8a1b5b1a5a1328132ba8186718271a297b274b1746174a793a293a13281328271734071407130a297b4769274a793764270427340 box26397_14_gram80_run0_eq (run_from_eq row26397Orientation.signs 32 12 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51a6b8b7a871a8a297a1b521b5b1a552a3a13265b1a2b1ba61a761b2615261ba51a621a321a6b8a297b1a5a1328671a761ba51a621a6b8a297a1b5b1a5813265b1 box26397_14_gram80_run32_eq (box26397_14_gram80_run64_eq))

def box26397_14_gram80 : Tree 12 := .close 76 0xa162a152a6b1a2b152b1b2a1ba71b761a761b2615261ba51a6b8b7a871a8a297a1b521b5b1a552a3a13265b1a2b1ba61a761b2615261ba51a621a321a6b8a297b1a5a1328671a761ba51a621a6b8a297a1b5b1a5813265b1ba8186718271a761ba51a6b8a1b5b1a5a1328132ba8186718271a297b274b1746174a793a293a13281328271734071407130a297b4769274a793764270427340
private theorem box26397_14_gram80_checked : box26397_14_gram80.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram80_run (by decide +kernel)

def box26397_14_gram78 : Tree 12 := .split 10 0xa793a29373409274736476427042632132402140 4 7 (-40062803476448) box26397_14_gram79 box26397_14_gram80
private theorem box26397_14_gram78_checked : box26397_14_gram78.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram78_run box26397_14_gram78_left_eq box26397_14_gram78_right_eq box26397_14_gram79_checked box26397_14_gram80_checked

private theorem box26397_14_gram81_run : box26397_14_gram77_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram77_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram77_right

private def box26397_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram77_right 0 0 4 7 (-40062803476448) false).map Grid.toRows)
private def box26397_14_gram81_left : Option (Grid 12) := box26397_14_gram81_leftRows.map Grid.ofRows
private theorem box26397_14_gram81_left_eq : splitChild? row26397Orientation.signs box26397_14_gram77_right 0 0 4 7 (-40062803476448) false = box26397_14_gram81_left := by decide +kernel

private def box26397_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram77_right 0 0 4 7 (-40062803476448) true).map Grid.toRows)
private def box26397_14_gram81_right : Option (Grid 12) := box26397_14_gram81_rightRows.map Grid.ofRows
private theorem box26397_14_gram81_right_eq : splitChild? row26397Orientation.signs box26397_14_gram77_right 0 0 4 7 (-40062803476448) true = box26397_14_gram81_right := by decide +kernel

private def box26397_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram81_left.bind (run row26397Orientation.signs 6 0xb074b964b043b47696747642))).map Grid.toRows)
private def box26397_14_gram82_run0 : Option (Grid 12) := box26397_14_gram82_run0Rows.map Grid.ofRows
private theorem box26397_14_gram82_run0_eq : (box26397_14_gram81_left.bind (run row26397Orientation.signs 6 0xb074b964b043b47696747642)) = box26397_14_gram82_run0 := by decide +kernel

private theorem box26397_14_gram82_run : box26397_14_gram81_left.bind (run row26397Orientation.signs 6 0xb074b964b043b47696747642) = box26397_14_gram82_run0 :=
  box26397_14_gram82_run0_eq

private def box26397_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram82_run0 0 0 2 4 (-113002457852731) false).map Grid.toRows)
private def box26397_14_gram82_left : Option (Grid 12) := box26397_14_gram82_leftRows.map Grid.ofRows
private theorem box26397_14_gram82_left_eq : splitChild? row26397Orientation.signs box26397_14_gram82_run0 0 0 2 4 (-113002457852731) false = box26397_14_gram82_left := by decide +kernel

private def box26397_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram82_run0 0 0 2 4 (-113002457852731) true).map Grid.toRows)
private def box26397_14_gram82_right : Option (Grid 12) := box26397_14_gram82_rightRows.map Grid.ofRows
private theorem box26397_14_gram82_right_eq : splitChild? row26397Orientation.signs box26397_14_gram82_run0 0 0 2 4 (-113002457852731) true = box26397_14_gram82_right := by decide +kernel

private def box26397_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram82_left.bind (run row26397Orientation.signs 19 0xa793ba977364a79373b463b4b974a293ba81b3406340b976b476967492746074764232402140))).map Grid.toRows)
private def box26397_14_gram83_run0 : Option (Grid 12) := box26397_14_gram83_run0Rows.map Grid.ofRows
private theorem box26397_14_gram83_run0_eq : (box26397_14_gram82_left.bind (run row26397Orientation.signs 19 0xa793ba977364a79373b463b4b974a293ba81b3406340b976b476967492746074764232402140)) = box26397_14_gram83_run0 := by decide +kernel

private theorem box26397_14_gram83_run : box26397_14_gram82_left.bind (run row26397Orientation.signs 19 0xa793ba977364a79373b463b4b974a293ba81b3406340b976b476967492746074764232402140) = box26397_14_gram83_run0 :=
  box26397_14_gram83_run0_eq

private def box26397_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram83_run0 0 0 4 7 (-45705024085317) false).map Grid.toRows)
private def box26397_14_gram83_left : Option (Grid 12) := box26397_14_gram83_leftRows.map Grid.ofRows
private theorem box26397_14_gram83_left_eq : splitChild? row26397Orientation.signs box26397_14_gram83_run0 0 0 4 7 (-45705024085317) false = box26397_14_gram83_left := by decide +kernel

private def box26397_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram83_run0 0 0 4 7 (-45705024085317) true).map Grid.toRows)
private def box26397_14_gram83_right : Option (Grid 12) := box26397_14_gram83_rightRows.map Grid.ofRows
private theorem box26397_14_gram83_right_eq : splitChild? row26397Orientation.signs box26397_14_gram83_run0 0 0 4 7 (-45705024085317) true = box26397_14_gram83_right := by decide +kernel

private def box26397_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram83_left.bind (run row26397Orientation.signs 32 0x21a8a2978297a1b59874b174ba93a7b18471ba51b341b340b14071407130a1b5b1a570b4ba93b041b340b14098b7b1a5b974b074ba93b043a132b340a297b476b9749274b0747642))).map Grid.toRows)
private def box26397_14_gram84_run0 : Option (Grid 12) := box26397_14_gram84_run0Rows.map Grid.ofRows
private theorem box26397_14_gram84_run0_eq : (box26397_14_gram83_left.bind (run row26397Orientation.signs 32 0x21a8a2978297a1b59874b174ba93a7b18471ba51b341b340b14071407130a1b5b1a570b4ba93b041b340b14098b7b1a5b974b074ba93b043a132b340a297b476b9749274b0747642)) = box26397_14_gram84_run0 := by decide +kernel

private def box26397_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram84_run0.bind (run row26397Orientation.signs 4 0x21a8a2978297a1b5))).map Grid.toRows)
private def box26397_14_gram84_run32 : Option (Grid 12) := box26397_14_gram84_run32Rows.map Grid.ofRows
private theorem box26397_14_gram84_run32_eq : (box26397_14_gram84_run0.bind (run row26397Orientation.signs 4 0x21a8a2978297a1b5)) = box26397_14_gram84_run32 := by decide +kernel

private theorem box26397_14_gram84_run : box26397_14_gram83_left.bind (run row26397Orientation.signs 36 0x21a8a2978297a1b59874b174ba93a7b18471ba51b341b340b14071407130a1b5b1a570b4ba93b041b340b14098b7b1a5b974b074ba93b043a132b340a297b476b9749274b0747642) = box26397_14_gram84_run32 :=
  run_from_eq row26397Orientation.signs 32 4 0x21a8a2978297a1b59874b174ba93a7b18471ba51b341b340b14071407130a1b5b1a570b4ba93b041b340b14098b7b1a5b974b074ba93b043a132b340a297b476b9749274b0747642 box26397_14_gram84_run0_eq (box26397_14_gram84_run32_eq)

def box26397_14_gram84 : Tree 12 := .close 36 0x21a8a2978297a1b59874b174ba93a7b18471ba51b341b340b14071407130a1b5b1a570b4ba93b041b340b14098b7b1a5b974b074ba93b043a132b340a297b476b9749274b0747642
private theorem box26397_14_gram84_checked : box26397_14_gram84.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram84_run (by decide +kernel)

private def box26397_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram83_right.bind (run row26397Orientation.signs 32 0x742171a821a8a297a1b5b174ba93a7b1ba51b340b14071407130b1a570b4a132b041a297b1a5a793a132a2978297a1b57364ba93a793b340b14098b773b463b4b974b074a293b043b3406340b4769274b07460747642))).map Grid.toRows)
private def box26397_14_gram85_run0 : Option (Grid 12) := box26397_14_gram85_run0Rows.map Grid.ofRows
private theorem box26397_14_gram85_run0_eq : (box26397_14_gram83_right.bind (run row26397Orientation.signs 32 0x742171a821a8a297a1b5b174ba93a7b1ba51b340b14071407130b1a570b4a132b041a297b1a5a793a132a2978297a1b57364ba93a793b340b14098b773b463b4b974b074a293b043b3406340b4769274b07460747642)) = box26397_14_gram85_run0 := by decide +kernel

private def box26397_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram85_run0.bind (run row26397Orientation.signs 11 0x742171a821a8a297a1b5b174ba93a7b1ba51b340b140))).map Grid.toRows)
private def box26397_14_gram85_run32 : Option (Grid 12) := box26397_14_gram85_run32Rows.map Grid.ofRows
private theorem box26397_14_gram85_run32_eq : (box26397_14_gram85_run0.bind (run row26397Orientation.signs 11 0x742171a821a8a297a1b5b174ba93a7b1ba51b340b140)) = box26397_14_gram85_run32 := by decide +kernel

private theorem box26397_14_gram85_run : box26397_14_gram83_right.bind (run row26397Orientation.signs 43 0x742171a821a8a297a1b5b174ba93a7b1ba51b340b14071407130b1a570b4a132b041a297b1a5a793a132a2978297a1b57364ba93a793b340b14098b773b463b4b974b074a293b043b3406340b4769274b07460747642) = box26397_14_gram85_run32 :=
  run_from_eq row26397Orientation.signs 32 11 0x742171a821a8a297a1b5b174ba93a7b1ba51b340b14071407130b1a570b4a132b041a297b1a5a793a132a2978297a1b57364ba93a793b340b14098b773b463b4b974b074a293b043b3406340b4769274b07460747642 box26397_14_gram85_run0_eq (box26397_14_gram85_run32_eq)

def box26397_14_gram85 : Tree 12 := .close 43 0x742171a821a8a297a1b5b174ba93a7b1ba51b340b14071407130b1a570b4a132b041a297b1a5a793a132a2978297a1b57364ba93a793b340b14098b773b463b4b974b074a293b043b3406340b4769274b07460747642
private theorem box26397_14_gram85_checked : box26397_14_gram85.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram85_run (by decide +kernel)

def box26397_14_gram83 : Tree 12 := .split 19 0xa793ba977364a79373b463b4b974a293ba81b3406340b976b476967492746074764232402140 4 7 (-45705024085317) box26397_14_gram84 box26397_14_gram85
private theorem box26397_14_gram83_checked : box26397_14_gram83.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram83_run box26397_14_gram83_left_eq box26397_14_gram83_right_eq box26397_14_gram84_checked box26397_14_gram85_checked

private def box26397_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram82_right.bind (run row26397Orientation.signs 8 0xb781b14071407120b476b07476427042))).map Grid.toRows)
private def box26397_14_gram86_run0 : Option (Grid 12) := box26397_14_gram86_run0Rows.map Grid.ofRows
private theorem box26397_14_gram86_run0_eq : (box26397_14_gram82_right.bind (run row26397Orientation.signs 8 0xb781b14071407120b476b07476427042)) = box26397_14_gram86_run0 := by decide +kernel

private theorem box26397_14_gram86_run : box26397_14_gram82_right.bind (run row26397Orientation.signs 8 0xb781b14071407120b476b07476427042) = box26397_14_gram86_run0 :=
  box26397_14_gram86_run0_eq

def box26397_14_gram86 : Tree 12 := .close 8 0xb781b14071407120b476b07476427042
private theorem box26397_14_gram86_checked : box26397_14_gram86.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram86_run (by decide +kernel)

def box26397_14_gram82 : Tree 12 := .split 6 0xb074b964b043b47696747642 2 4 (-113002457852731) box26397_14_gram83 box26397_14_gram86
private theorem box26397_14_gram82_checked : box26397_14_gram82.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram81_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram82_run box26397_14_gram82_left_eq box26397_14_gram82_right_eq box26397_14_gram83_checked box26397_14_gram86_checked

private def box26397_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram81_right.bind (run row26397Orientation.signs 3 0xb043b4767642))).map Grid.toRows)
private def box26397_14_gram87_run0 : Option (Grid 12) := box26397_14_gram87_run0Rows.map Grid.ofRows
private theorem box26397_14_gram87_run0_eq : (box26397_14_gram81_right.bind (run row26397Orientation.signs 3 0xb043b4767642)) = box26397_14_gram87_run0 := by decide +kernel

private theorem box26397_14_gram87_run : box26397_14_gram81_right.bind (run row26397Orientation.signs 3 0xb043b4767642) = box26397_14_gram87_run0 :=
  box26397_14_gram87_run0_eq

private def box26397_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram87_run0 0 0 2 4 (-113002457852731) false).map Grid.toRows)
private def box26397_14_gram87_left : Option (Grid 12) := box26397_14_gram87_leftRows.map Grid.ofRows
private theorem box26397_14_gram87_left_eq : splitChild? row26397Orientation.signs box26397_14_gram87_run0 0 0 2 4 (-113002457852731) false = box26397_14_gram87_left := by decide +kernel

private def box26397_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram87_run0 0 0 2 4 (-113002457852731) true).map Grid.toRows)
private def box26397_14_gram87_right : Option (Grid 12) := box26397_14_gram87_rightRows.map Grid.ofRows
private theorem box26397_14_gram87_right_eq : splitChild? row26397Orientation.signs box26397_14_gram87_run0 0 0 2 4 (-113002457852731) true = box26397_14_gram87_right := by decide +kernel

private def box26397_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram87_left.bind (run row26397Orientation.signs 18 0xa176a1b5b1746174a6b3ba83ba53b340634071407130a697b4769674b074607476427042))).map Grid.toRows)
private def box26397_14_gram88_run0 : Option (Grid 12) := box26397_14_gram88_run0Rows.map Grid.ofRows
private theorem box26397_14_gram88_run0_eq : (box26397_14_gram87_left.bind (run row26397Orientation.signs 18 0xa176a1b5b1746174a6b3ba83ba53b340634071407130a697b4769674b074607476427042)) = box26397_14_gram88_run0 := by decide +kernel

private theorem box26397_14_gram88_run : box26397_14_gram87_left.bind (run row26397Orientation.signs 18 0xa176a1b5b1746174a6b3ba83ba53b340634071407130a697b4769674b074607476427042) = box26397_14_gram88_run0 :=
  box26397_14_gram88_run0_eq

def box26397_14_gram88 : Tree 12 := .close 18 0xa176a1b5b1746174a6b3ba83ba53b340634071407130a697b4769674b074607476427042
private theorem box26397_14_gram88_checked : box26397_14_gram88.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram87_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram88_run (by decide +kernel)

private def box26397_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram87_right.bind (run row26397Orientation.signs 12 0xb7a3ba53b781b3407340b14071407130b476b07476427042))).map Grid.toRows)
private def box26397_14_gram89_run0 : Option (Grid 12) := box26397_14_gram89_run0Rows.map Grid.ofRows
private theorem box26397_14_gram89_run0_eq : (box26397_14_gram87_right.bind (run row26397Orientation.signs 12 0xb7a3ba53b781b3407340b14071407130b476b07476427042)) = box26397_14_gram89_run0 := by decide +kernel

private theorem box26397_14_gram89_run : box26397_14_gram87_right.bind (run row26397Orientation.signs 12 0xb7a3ba53b781b3407340b14071407130b476b07476427042) = box26397_14_gram89_run0 :=
  box26397_14_gram89_run0_eq

def box26397_14_gram89 : Tree 12 := .close 12 0xb7a3ba53b781b3407340b14071407130b476b07476427042
private theorem box26397_14_gram89_checked : box26397_14_gram89.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram89_run (by decide +kernel)

def box26397_14_gram87 : Tree 12 := .split 3 0xb043b4767642 2 4 (-113002457852731) box26397_14_gram88 box26397_14_gram89
private theorem box26397_14_gram87_checked : box26397_14_gram87.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram81_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram87_run box26397_14_gram87_left_eq box26397_14_gram87_right_eq box26397_14_gram88_checked box26397_14_gram89_checked

def box26397_14_gram81 : Tree 12 := .split 0 0x0 4 7 (-40062803476448) box26397_14_gram82 box26397_14_gram87
private theorem box26397_14_gram81_checked : box26397_14_gram81.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram81_run box26397_14_gram81_left_eq box26397_14_gram81_right_eq box26397_14_gram82_checked box26397_14_gram87_checked

def box26397_14_gram77 : Tree 12 := .split 0 0x0 2 4 (-120745120905452) box26397_14_gram78 box26397_14_gram81
private theorem box26397_14_gram77_checked : box26397_14_gram77.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram77_run box26397_14_gram77_left_eq box26397_14_gram77_right_eq box26397_14_gram78_checked box26397_14_gram81_checked

def box26397_14_gram53 : Tree 12 := .split 0 0x0 4 7 (-51347244694185) box26397_14_gram54 box26397_14_gram77
private theorem box26397_14_gram53_checked : box26397_14_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram53_run box26397_14_gram53_left_eq box26397_14_gram53_right_eq box26397_14_gram54_checked box26397_14_gram77_checked

def box26397_14_gram51 : Tree 12 := .split 0 0x0 2 4 (-136230447010894) box26397_14_gram52 box26397_14_gram53
theorem box26397_14_gram51_checked : box26397_14_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram51_run box26397_14_gram51_left_eq box26397_14_gram51_right_eq box26397_14_gram52_checked box26397_14_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
