module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram825_run : box17503_2_gram824_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram824_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram824_left

private def box17503_2_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram824_left 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram825_left : Option (Grid 11) := box17503_2_gram825_leftRows.map Grid.ofRows
private theorem box17503_2_gram825_left_eq : splitChild? row17503Orientation.signs box17503_2_gram824_left 0 0 8 10 (-66392500394355) false = box17503_2_gram825_left := by decide +kernel

private def box17503_2_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram824_left 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram825_right : Option (Grid 11) := box17503_2_gram825_rightRows.map Grid.ofRows
private theorem box17503_2_gram825_right_eq : splitChild? row17503Orientation.signs box17503_2_gram824_left 0 0 8 10 (-66392500394355) true = box17503_2_gram825_right := by decide +kernel

private theorem box17503_2_gram826_run : box17503_2_gram825_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram825_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram825_left

private def box17503_2_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram825_left 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram826_left : Option (Grid 11) := box17503_2_gram826_leftRows.map Grid.ofRows
private theorem box17503_2_gram826_left_eq : splitChild? row17503Orientation.signs box17503_2_gram825_left 0 0 1 8 (120579426961502) false = box17503_2_gram826_left := by decide +kernel

private def box17503_2_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram825_left 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram826_right : Option (Grid 11) := box17503_2_gram826_rightRows.map Grid.ofRows
private theorem box17503_2_gram826_right_eq : splitChild? row17503Orientation.signs box17503_2_gram825_left 0 0 1 8 (120579426961502) true = box17503_2_gram826_right := by decide +kernel

private def box17503_2_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram826_left.bind (run row17503Orientation.signs 3 0x51a4a0818031))).map Grid.toRows)
private def box17503_2_gram827_run0 : Option (Grid 11) := box17503_2_gram827_run0Rows.map Grid.ofRows
private theorem box17503_2_gram827_run0_eq : (box17503_2_gram826_left.bind (run row17503Orientation.signs 3 0x51a4a0818031)) = box17503_2_gram827_run0 := by decide +kernel

private theorem box17503_2_gram827_run : box17503_2_gram826_left.bind (run row17503Orientation.signs 3 0x51a4a0818031) = box17503_2_gram827_run0 :=
  box17503_2_gram827_run0_eq

private def box17503_2_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram827_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram827_left : Option (Grid 11) := box17503_2_gram827_leftRows.map Grid.ofRows
private theorem box17503_2_gram827_left_eq : splitChild? row17503Orientation.signs box17503_2_gram827_run0 0 0 1 10 (156772880508141) false = box17503_2_gram827_left := by decide +kernel

private def box17503_2_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram827_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram827_right : Option (Grid 11) := box17503_2_gram827_rightRows.map Grid.ofRows
private theorem box17503_2_gram827_right_eq : splitChild? row17503Orientation.signs box17503_2_gram827_run0 0 0 1 10 (156772880508141) true = box17503_2_gram827_right := by decide +kernel

private def box17503_2_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram827_left.bind (run row17503Orientation.signs 3 0x904140a1a081))).map Grid.toRows)
private def box17503_2_gram828_run0 : Option (Grid 11) := box17503_2_gram828_run0Rows.map Grid.ofRows
private theorem box17503_2_gram828_run0_eq : (box17503_2_gram827_left.bind (run row17503Orientation.signs 3 0x904140a1a081)) = box17503_2_gram828_run0 := by decide +kernel

private theorem box17503_2_gram828_run : box17503_2_gram827_left.bind (run row17503Orientation.signs 3 0x904140a1a081) = box17503_2_gram828_run0 :=
  box17503_2_gram828_run0_eq

private def box17503_2_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram828_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram828_left : Option (Grid 11) := box17503_2_gram828_leftRows.map Grid.ofRows
private theorem box17503_2_gram828_left_eq : splitChild? row17503Orientation.signs box17503_2_gram828_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram828_left := by decide +kernel

private def box17503_2_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram828_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram828_right : Option (Grid 11) := box17503_2_gram828_rightRows.map Grid.ofRows
private theorem box17503_2_gram828_right_eq : splitChild? row17503Orientation.signs box17503_2_gram828_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram828_right := by decide +kernel

private def box17503_2_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram828_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a2859184954354a19381438184a082a0a25053a851a850a8a381))).map Grid.toRows)
private def box17503_2_gram829_run0 : Option (Grid 11) := box17503_2_gram829_run0Rows.map Grid.ofRows
private theorem box17503_2_gram829_run0_eq : (box17503_2_gram828_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a2859184954354a19381438184a082a0a25053a851a850a8a381)) = box17503_2_gram829_run0 := by decide +kernel

private def box17503_2_gram829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram829_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a2859184954354a19381))).map Grid.toRows)
private def box17503_2_gram829_run8 : Option (Grid 11) := box17503_2_gram829_run8Rows.map Grid.ofRows
private theorem box17503_2_gram829_run8_eq : (box17503_2_gram829_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a2859184954354a19381)) = box17503_2_gram829_run8 := by decide +kernel

private def box17503_2_gram829_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram829_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_2_gram829_run16 : Option (Grid 11) := box17503_2_gram829_run16Rows.map Grid.ofRows
private theorem box17503_2_gram829_run16_eq : (box17503_2_gram829_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_2_gram829_run16 := by decide +kernel

private theorem box17503_2_gram829_run : box17503_2_gram828_left.bind (run row17503Orientation.signs 18 0x8094905292a1a98121a0a2859184954354a19381438184a082a0a25053a851a850a8a381) = box17503_2_gram829_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905292a1a98121a0a2859184954354a19381438184a082a0a25053a851a850a8a381 box17503_2_gram829_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1a98121a0a2859184954354a19381 box17503_2_gram829_run8_eq (box17503_2_gram829_run16_eq))

def box17503_2_gram829 : Tree 11 := .close 18 0x8094905292a1a98121a0a2859184954354a19381438184a082a0a25053a851a850a8a381
private theorem box17503_2_gram829_checked : box17503_2_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram828_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram829_run (by decide +kernel)

private def box17503_2_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram828_right.bind (run row17503Orientation.signs 8 0x905292a1a981908121a0a28591849084954354a19381438184a082a0a25053a851a850a8918440a1a381a08184a0))).map Grid.toRows)
private def box17503_2_gram830_run0 : Option (Grid 11) := box17503_2_gram830_run0Rows.map Grid.ofRows
private theorem box17503_2_gram830_run0_eq : (box17503_2_gram828_right.bind (run row17503Orientation.signs 8 0x905292a1a981908121a0a28591849084954354a19381438184a082a0a25053a851a850a8918440a1a381a08184a0)) = box17503_2_gram830_run0 := by decide +kernel

private def box17503_2_gram830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram830_run0.bind (run row17503Orientation.signs 8 0x905292a1a981908121a0a28591849084954354a19381438184a082a0a250))).map Grid.toRows)
private def box17503_2_gram830_run8 : Option (Grid 11) := box17503_2_gram830_run8Rows.map Grid.ofRows
private theorem box17503_2_gram830_run8_eq : (box17503_2_gram830_run0.bind (run row17503Orientation.signs 8 0x905292a1a981908121a0a28591849084954354a19381438184a082a0a250)) = box17503_2_gram830_run8 := by decide +kernel

private def box17503_2_gram830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram830_run8.bind (run row17503Orientation.signs 7 0x905292a1a981908121a0a2859184))).map Grid.toRows)
private def box17503_2_gram830_run16 : Option (Grid 11) := box17503_2_gram830_run16Rows.map Grid.ofRows
private theorem box17503_2_gram830_run16_eq : (box17503_2_gram830_run8.bind (run row17503Orientation.signs 7 0x905292a1a981908121a0a2859184)) = box17503_2_gram830_run16 := by decide +kernel

private theorem box17503_2_gram830_run : box17503_2_gram828_right.bind (run row17503Orientation.signs 23 0x905292a1a981908121a0a28591849084954354a19381438184a082a0a25053a851a850a8918440a1a381a08184a0) = box17503_2_gram830_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a1a981908121a0a28591849084954354a19381438184a082a0a25053a851a850a8918440a1a381a08184a0 box17503_2_gram830_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a981908121a0a28591849084954354a19381438184a082a0a250 box17503_2_gram830_run8_eq (box17503_2_gram830_run16_eq))

def box17503_2_gram830 : Tree 11 := .close 23 0x905292a1a981908121a0a28591849084954354a19381438184a082a0a25053a851a850a8918440a1a381a08184a0
private theorem box17503_2_gram830_checked : box17503_2_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram828_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram830_run (by decide +kernel)

def box17503_2_gram828 : Tree 11 := .split 3 0x904140a1a081 8 10 (-79303983267753) box17503_2_gram829 box17503_2_gram830
private theorem box17503_2_gram828_checked : box17503_2_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram827_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram828_run box17503_2_gram828_left_eq box17503_2_gram828_right_eq box17503_2_gram829_checked box17503_2_gram830_checked

private def box17503_2_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram827_right.bind (run row17503Orientation.signs 8 0x9381642053a891a442a1a98142a021a0a28591a482a0a285605254a1a98182a0a250a31051a850a891a451a484a154a140a1a041))).map Grid.toRows)
private def box17503_2_gram831_run0 : Option (Grid 11) := box17503_2_gram831_run0Rows.map Grid.ofRows
private theorem box17503_2_gram831_run0_eq : (box17503_2_gram827_right.bind (run row17503Orientation.signs 8 0x9381642053a891a442a1a98142a021a0a28591a482a0a285605254a1a98182a0a250a31051a850a891a451a484a154a140a1a041)) = box17503_2_gram831_run0 := by decide +kernel

private def box17503_2_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram831_run0.bind (run row17503Orientation.signs 8 0x9381642053a891a442a1a98142a021a0a28591a482a0a285605254a1a98182a0a250a310))).map Grid.toRows)
private def box17503_2_gram831_run8 : Option (Grid 11) := box17503_2_gram831_run8Rows.map Grid.ofRows
private theorem box17503_2_gram831_run8_eq : (box17503_2_gram831_run0.bind (run row17503Orientation.signs 8 0x9381642053a891a442a1a98142a021a0a28591a482a0a285605254a1a98182a0a250a310)) = box17503_2_gram831_run8 := by decide +kernel

private def box17503_2_gram831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram831_run8.bind (run row17503Orientation.signs 8 0x9381642053a891a442a1a98142a021a0a28591a4))).map Grid.toRows)
private def box17503_2_gram831_run16 : Option (Grid 11) := box17503_2_gram831_run16Rows.map Grid.ofRows
private theorem box17503_2_gram831_run16_eq : (box17503_2_gram831_run8.bind (run row17503Orientation.signs 8 0x9381642053a891a442a1a98142a021a0a28591a4)) = box17503_2_gram831_run16 := by decide +kernel

private def box17503_2_gram831_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram831_run16.bind (run row17503Orientation.signs 2 0x93816420))).map Grid.toRows)
private def box17503_2_gram831_run24 : Option (Grid 11) := box17503_2_gram831_run24Rows.map Grid.ofRows
private theorem box17503_2_gram831_run24_eq : (box17503_2_gram831_run16.bind (run row17503Orientation.signs 2 0x93816420)) = box17503_2_gram831_run24 := by decide +kernel

private theorem box17503_2_gram831_run : box17503_2_gram827_right.bind (run row17503Orientation.signs 26 0x9381642053a891a442a1a98142a021a0a28591a482a0a285605254a1a98182a0a250a31051a850a891a451a484a154a140a1a041) = box17503_2_gram831_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9381642053a891a442a1a98142a021a0a28591a482a0a285605254a1a98182a0a250a31051a850a891a451a484a154a140a1a041 box17503_2_gram831_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9381642053a891a442a1a98142a021a0a28591a482a0a285605254a1a98182a0a250a310 box17503_2_gram831_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9381642053a891a442a1a98142a021a0a28591a4 box17503_2_gram831_run16_eq (box17503_2_gram831_run24_eq)))

private def box17503_2_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram831_run24 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram831_left : Option (Grid 11) := box17503_2_gram831_leftRows.map Grid.ofRows
private theorem box17503_2_gram831_left_eq : splitChild? row17503Orientation.signs box17503_2_gram831_run24 0 0 8 10 (-79303983267753) false = box17503_2_gram831_left := by decide +kernel

private def box17503_2_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram831_run24 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram831_right : Option (Grid 11) := box17503_2_gram831_rightRows.map Grid.ofRows
private theorem box17503_2_gram831_right_eq : splitChild? row17503Orientation.signs box17503_2_gram831_run24 0 0 8 10 (-79303983267753) true = box17503_2_gram831_right := by decide +kernel

private def box17503_2_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram831_left.bind (run row17503Orientation.signs 8 0xa194918393a2a932a321a9803210a28521a4908442a19381904121a0429682a5a285928591849543438184a0))).map Grid.toRows)
private def box17503_2_gram832_run0 : Option (Grid 11) := box17503_2_gram832_run0Rows.map Grid.ofRows
private theorem box17503_2_gram832_run0_eq : (box17503_2_gram831_left.bind (run row17503Orientation.signs 8 0xa194918393a2a932a321a9803210a28521a4908442a19381904121a0429682a5a285928591849543438184a0)) = box17503_2_gram832_run0 := by decide +kernel

private def box17503_2_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram832_run0.bind (run row17503Orientation.signs 8 0xa194918393a2a932a321a9803210a28521a4908442a19381904121a0))).map Grid.toRows)
private def box17503_2_gram832_run8 : Option (Grid 11) := box17503_2_gram832_run8Rows.map Grid.ofRows
private theorem box17503_2_gram832_run8_eq : (box17503_2_gram832_run0.bind (run row17503Orientation.signs 8 0xa194918393a2a932a321a9803210a28521a4908442a19381904121a0)) = box17503_2_gram832_run8 := by decide +kernel

private def box17503_2_gram832_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram832_run8.bind (run row17503Orientation.signs 6 0xa194918393a2a932a321a980))).map Grid.toRows)
private def box17503_2_gram832_run16 : Option (Grid 11) := box17503_2_gram832_run16Rows.map Grid.ofRows
private theorem box17503_2_gram832_run16_eq : (box17503_2_gram832_run8.bind (run row17503Orientation.signs 6 0xa194918393a2a932a321a980)) = box17503_2_gram832_run16 := by decide +kernel

private theorem box17503_2_gram832_run : box17503_2_gram831_left.bind (run row17503Orientation.signs 22 0xa194918393a2a932a321a9803210a28521a4908442a19381904121a0429682a5a285928591849543438184a0) = box17503_2_gram832_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa194918393a2a932a321a9803210a28521a4908442a19381904121a0429682a5a285928591849543438184a0 box17503_2_gram832_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa194918393a2a932a321a9803210a28521a4908442a19381904121a0 box17503_2_gram832_run8_eq (box17503_2_gram832_run16_eq))

def box17503_2_gram832 : Tree 11 := .close 22 0xa194918393a2a932a321a9803210a28521a4908442a19381904121a0429682a5a285928591849543438184a0
private theorem box17503_2_gram832_checked : box17503_2_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram831_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram832_run (by decide +kernel)

private def box17503_2_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram831_right.bind (run row17503Orientation.signs 8 0x8430841043104098905292a1a981904184a021a0a2859184954384a140a14381a08184a082a0))).map Grid.toRows)
private def box17503_2_gram833_run0 : Option (Grid 11) := box17503_2_gram833_run0Rows.map Grid.ofRows
private theorem box17503_2_gram833_run0_eq : (box17503_2_gram831_right.bind (run row17503Orientation.signs 8 0x8430841043104098905292a1a981904184a021a0a2859184954384a140a14381a08184a082a0)) = box17503_2_gram833_run0 := by decide +kernel

private def box17503_2_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram833_run0.bind (run row17503Orientation.signs 8 0x8430841043104098905292a1a981904184a021a0a285))).map Grid.toRows)
private def box17503_2_gram833_run8 : Option (Grid 11) := box17503_2_gram833_run8Rows.map Grid.ofRows
private theorem box17503_2_gram833_run8_eq : (box17503_2_gram833_run0.bind (run row17503Orientation.signs 8 0x8430841043104098905292a1a981904184a021a0a285)) = box17503_2_gram833_run8 := by decide +kernel

private def box17503_2_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram833_run8.bind (run row17503Orientation.signs 3 0x843084104310))).map Grid.toRows)
private def box17503_2_gram833_run16 : Option (Grid 11) := box17503_2_gram833_run16Rows.map Grid.ofRows
private theorem box17503_2_gram833_run16_eq : (box17503_2_gram833_run8.bind (run row17503Orientation.signs 3 0x843084104310)) = box17503_2_gram833_run16 := by decide +kernel

private theorem box17503_2_gram833_run : box17503_2_gram831_right.bind (run row17503Orientation.signs 19 0x8430841043104098905292a1a981904184a021a0a2859184954384a140a14381a08184a082a0) = box17503_2_gram833_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8430841043104098905292a1a981904184a021a0a2859184954384a140a14381a08184a082a0 box17503_2_gram833_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8430841043104098905292a1a981904184a021a0a285 box17503_2_gram833_run8_eq (box17503_2_gram833_run16_eq))

def box17503_2_gram833 : Tree 11 := .close 19 0x8430841043104098905292a1a981904184a021a0a2859184954384a140a14381a08184a082a0
private theorem box17503_2_gram833_checked : box17503_2_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram831_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram833_run (by decide +kernel)

def box17503_2_gram831 : Tree 11 := .split 26 0x9381642053a891a442a1a98142a021a0a28591a482a0a285605254a1a98182a0a250a31051a850a891a451a484a154a140a1a041 8 10 (-79303983267753) box17503_2_gram832 box17503_2_gram833
private theorem box17503_2_gram831_checked : box17503_2_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram827_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram831_run box17503_2_gram831_left_eq box17503_2_gram831_right_eq box17503_2_gram832_checked box17503_2_gram833_checked

def box17503_2_gram827 : Tree 11 := .split 3 0x51a4a0818031 1 10 (156772880508141) box17503_2_gram828 box17503_2_gram831
private theorem box17503_2_gram827_checked : box17503_2_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram826_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram827_run box17503_2_gram827_left_eq box17503_2_gram827_right_eq box17503_2_gram828_checked box17503_2_gram831_checked

private def box17503_2_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram826_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram834_run0 : Option (Grid 11) := box17503_2_gram834_run0Rows.map Grid.ofRows
private theorem box17503_2_gram834_run0_eq : (box17503_2_gram826_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram834_run0 := by decide +kernel

private theorem box17503_2_gram834_run : box17503_2_gram826_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram834_run0 :=
  box17503_2_gram834_run0_eq

private def box17503_2_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram834_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram834_left : Option (Grid 11) := box17503_2_gram834_leftRows.map Grid.ofRows
private theorem box17503_2_gram834_left_eq : splitChild? row17503Orientation.signs box17503_2_gram834_run0 0 0 1 10 (156772880508141) false = box17503_2_gram834_left := by decide +kernel

private def box17503_2_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram834_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram834_right : Option (Grid 11) := box17503_2_gram834_rightRows.map Grid.ofRows
private theorem box17503_2_gram834_right_eq : splitChild? row17503Orientation.signs box17503_2_gram834_run0 0 0 1 10 (156772880508141) true = box17503_2_gram834_right := by decide +kernel

private def box17503_2_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram834_left.bind (run row17503Orientation.signs 8 0x9381903191a4a981938191a4a981438191a451a484a1a371))).map Grid.toRows)
private def box17503_2_gram835_run0 : Option (Grid 11) := box17503_2_gram835_run0Rows.map Grid.ofRows
private theorem box17503_2_gram835_run0_eq : (box17503_2_gram834_left.bind (run row17503Orientation.signs 8 0x9381903191a4a981938191a4a981438191a451a484a1a371)) = box17503_2_gram835_run0 := by decide +kernel

private def box17503_2_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram835_run0.bind (run row17503Orientation.signs 4 0x9381903191a4a981))).map Grid.toRows)
private def box17503_2_gram835_run8 : Option (Grid 11) := box17503_2_gram835_run8Rows.map Grid.ofRows
private theorem box17503_2_gram835_run8_eq : (box17503_2_gram835_run0.bind (run row17503Orientation.signs 4 0x9381903191a4a981)) = box17503_2_gram835_run8 := by decide +kernel

private theorem box17503_2_gram835_run : box17503_2_gram834_left.bind (run row17503Orientation.signs 12 0x9381903191a4a981938191a4a981438191a451a484a1a371) = box17503_2_gram835_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9381903191a4a981938191a4a981438191a451a484a1a371 box17503_2_gram835_run0_eq (box17503_2_gram835_run8_eq)

private def box17503_2_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram835_run8 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram835_left : Option (Grid 11) := box17503_2_gram835_leftRows.map Grid.ofRows
private theorem box17503_2_gram835_left_eq : splitChild? row17503Orientation.signs box17503_2_gram835_run8 0 0 8 10 (-79303983267753) false = box17503_2_gram835_left := by decide +kernel

private def box17503_2_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram835_run8 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram835_right : Option (Grid 11) := box17503_2_gram835_rightRows.map Grid.ofRows
private theorem box17503_2_gram835_right_eq : splitChild? row17503Orientation.signs box17503_2_gram835_run8 0 0 8 10 (-79303983267753) true = box17503_2_gram835_right := by decide +kernel

private def box17503_2_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram835_left.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a25153a851a850a891a484a1a981a381a081))).map Grid.toRows)
private def box17503_2_gram836_run0 : Option (Grid 11) := box17503_2_gram836_run0Rows.map Grid.ofRows
private theorem box17503_2_gram836_run0_eq : (box17503_2_gram835_left.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a25153a851a850a891a484a1a981a381a081)) = box17503_2_gram836_run0 := by decide +kernel

private def box17503_2_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram836_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a251))).map Grid.toRows)
private def box17503_2_gram836_run8 : Option (Grid 11) := box17503_2_gram836_run8Rows.map Grid.ofRows
private theorem box17503_2_gram836_run8_eq : (box17503_2_gram836_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a251)) = box17503_2_gram836_run8 := by decide +kernel

private def box17503_2_gram836_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram836_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8))).map Grid.toRows)
private def box17503_2_gram836_run16 : Option (Grid 11) := box17503_2_gram836_run16Rows.map Grid.ofRows
private theorem box17503_2_gram836_run16_eq : (box17503_2_gram836_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8)) = box17503_2_gram836_run16 := by decide +kernel

private def box17503_2_gram836_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram836_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8))).map Grid.toRows)
private def box17503_2_gram836_run24 : Option (Grid 11) := box17503_2_gram836_run24Rows.map Grid.ofRows
private theorem box17503_2_gram836_run24_eq : (box17503_2_gram836_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8)) = box17503_2_gram836_run24 := by decide +kernel

private def box17503_2_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram836_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8))).map Grid.toRows)
private def box17503_2_gram836_run32 : Option (Grid 11) := box17503_2_gram836_run32Rows.map Grid.ofRows
private theorem box17503_2_gram836_run32_eq : (box17503_2_gram836_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8)) = box17503_2_gram836_run32 := by decide +kernel

private def box17503_2_gram836_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram836_run32.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a9819381))).map Grid.toRows)
private def box17503_2_gram836_run40 : Option (Grid 11) := box17503_2_gram836_run40Rows.map Grid.ofRows
private theorem box17503_2_gram836_run40_eq : (box17503_2_gram836_run32.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a9819381)) = box17503_2_gram836_run40 := by decide +kernel

private def box17503_2_gram836_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram836_run40.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1))).map Grid.toRows)
private def box17503_2_gram836_run48 : Option (Grid 11) := box17503_2_gram836_run48Rows.map Grid.ofRows
private theorem box17503_2_gram836_run48_eq : (box17503_2_gram836_run40.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1)) = box17503_2_gram836_run48 := by decide +kernel

private def box17503_2_gram836_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram836_run48.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a0412130512042103210))).map Grid.toRows)
private def box17503_2_gram836_run56 : Option (Grid 11) := box17503_2_gram836_run56Rows.map Grid.ofRows
private theorem box17503_2_gram836_run56_eq : (box17503_2_gram836_run48.bind (run row17503Orientation.signs 8 0x9052504254a192a190a140a1a981a0412130512042103210)) = box17503_2_gram836_run56 := by decide +kernel

private def box17503_2_gram836_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram836_run56.bind (run row17503Orientation.signs 4 0x9052504254a192a1))).map Grid.toRows)
private def box17503_2_gram836_run64 : Option (Grid 11) := box17503_2_gram836_run64Rows.map Grid.ofRows
private theorem box17503_2_gram836_run64_eq : (box17503_2_gram836_run56.bind (run row17503Orientation.signs 4 0x9052504254a192a1)) = box17503_2_gram836_run64 := by decide +kernel

private theorem box17503_2_gram836_run : box17503_2_gram835_left.bind (run row17503Orientation.signs 68 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a25153a851a850a891a484a1a981a381a081) = box17503_2_gram836_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a25153a851a850a891a484a1a981a381a081 box17503_2_gram836_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a251 box17503_2_gram836_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8 box17503_2_gram836_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8 box17503_2_gram836_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8 box17503_2_gram836_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a9819381 box17503_2_gram836_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1 box17503_2_gram836_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x9052504254a192a190a140a1a981a0412130512042103210 box17503_2_gram836_run56_eq (box17503_2_gram836_run64_eq))))))))

def box17503_2_gram836 : Tree 11 := .close 68 0x9052504254a192a190a140a1a981a041213051204210321021a991a84098a98591a49543905292a1a981938191a8a98591a49543a981938191a8a98591a49543a981938121a091a8a985a28591a49543938182a042a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a25153a851a850a891a484a1a981a381a081
private theorem box17503_2_gram836_checked : box17503_2_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram835_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram836_run (by decide +kernel)

private def box17503_2_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram835_right.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a0954354a1a25153a851a850a884a1a081))).map Grid.toRows)
private def box17503_2_gram837_run0 : Option (Grid 11) := box17503_2_gram837_run0Rows.map Grid.ofRows
private theorem box17503_2_gram837_run0_eq : (box17503_2_gram835_right.bind (run row17503Orientation.signs 8 0x9052a285928582a0a28582a0954354a1a25153a851a850a884a1a081)) = box17503_2_gram837_run0 := by decide +kernel

private def box17503_2_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram837_run0.bind (run row17503Orientation.signs 6 0x9052a285928582a0a28582a0))).map Grid.toRows)
private def box17503_2_gram837_run8 : Option (Grid 11) := box17503_2_gram837_run8Rows.map Grid.ofRows
private theorem box17503_2_gram837_run8_eq : (box17503_2_gram837_run0.bind (run row17503Orientation.signs 6 0x9052a285928582a0a28582a0)) = box17503_2_gram837_run8 := by decide +kernel

private theorem box17503_2_gram837_run : box17503_2_gram835_right.bind (run row17503Orientation.signs 14 0x9052a285928582a0a28582a0954354a1a25153a851a850a884a1a081) = box17503_2_gram837_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9052a285928582a0a28582a0954354a1a25153a851a850a884a1a081 box17503_2_gram837_run0_eq (box17503_2_gram837_run8_eq)

private def box17503_2_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram837_run8 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram837_left : Option (Grid 11) := box17503_2_gram837_leftRows.map Grid.ofRows
private theorem box17503_2_gram837_left_eq : splitChild? row17503Orientation.signs box17503_2_gram837_run8 0 0 1 8 (133067410655974) false = box17503_2_gram837_left := by decide +kernel

private def box17503_2_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram837_run8 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram837_right : Option (Grid 11) := box17503_2_gram837_rightRows.map Grid.ofRows
private theorem box17503_2_gram837_right_eq : splitChild? row17503Orientation.signs box17503_2_gram837_run8 0 0 1 8 (133067410655974) true = box17503_2_gram837_right := by decide +kernel

private def box17503_2_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram837_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a981908182a021a0a920928591849084954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_2_gram838_run0 : Option (Grid 11) := box17503_2_gram838_run0Rows.map Grid.ofRows
private theorem box17503_2_gram838_run0_eq : (box17503_2_gram837_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a981908182a021a0a920928591849084954384a140a193814381a0818031)) = box17503_2_gram838_run0 := by decide +kernel

private def box17503_2_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram838_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a981908182a021a0a92092859184))).map Grid.toRows)
private def box17503_2_gram838_run8 : Option (Grid 11) := box17503_2_gram838_run8Rows.map Grid.ofRows
private theorem box17503_2_gram838_run8_eq : (box17503_2_gram838_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a981908182a021a0a92092859184)) = box17503_2_gram838_run8 := by decide +kernel

private def box17503_2_gram838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram838_run8.bind (run row17503Orientation.signs 3 0x509295829052))).map Grid.toRows)
private def box17503_2_gram838_run16 : Option (Grid 11) := box17503_2_gram838_run16Rows.map Grid.ofRows
private theorem box17503_2_gram838_run16_eq : (box17503_2_gram838_run8.bind (run row17503Orientation.signs 3 0x509295829052)) = box17503_2_gram838_run16 := by decide +kernel

private theorem box17503_2_gram838_run : box17503_2_gram837_left.bind (run row17503Orientation.signs 19 0x50929582905292a1a981908182a021a0a920928591849084954384a140a193814381a0818031) = box17503_2_gram838_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x50929582905292a1a981908182a021a0a920928591849084954384a140a193814381a0818031 box17503_2_gram838_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x50929582905292a1a981908182a021a0a92092859184 box17503_2_gram838_run8_eq (box17503_2_gram838_run16_eq))

def box17503_2_gram838 : Tree 11 := .close 19 0x50929582905292a1a981908182a021a0a920928591849084954384a140a193814381a0818031
private theorem box17503_2_gram838_checked : box17503_2_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram837_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram838_run (by decide +kernel)

private def box17503_2_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram837_right.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a981938143819081408121a0a92091a8a985928591849084954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_2_gram839_run0 : Option (Grid 11) := box17503_2_gram839_run0Rows.map Grid.ofRows
private theorem box17503_2_gram839_run0_eq : (box17503_2_gram837_right.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a981938143819081408121a0a92091a8a985928591849084954384a140a193814381a0818031)) = box17503_2_gram839_run0 := by decide +kernel

private def box17503_2_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram839_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a981938143819081408121a0a92091a8a98592859184))).map Grid.toRows)
private def box17503_2_gram839_run8 : Option (Grid 11) := box17503_2_gram839_run8Rows.map Grid.ofRows
private theorem box17503_2_gram839_run8_eq : (box17503_2_gram839_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a981938143819081408121a0a92091a8a98592859184)) = box17503_2_gram839_run8 := by decide +kernel

private def box17503_2_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram839_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a98193814381))).map Grid.toRows)
private def box17503_2_gram839_run16 : Option (Grid 11) := box17503_2_gram839_run16Rows.map Grid.ofRows
private theorem box17503_2_gram839_run16_eq : (box17503_2_gram839_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a092905292a1a98193814381)) = box17503_2_gram839_run16 := by decide +kernel

private def box17503_2_gram839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram839_run16.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_2_gram839_run24 : Option (Grid 11) := box17503_2_gram839_run24Rows.map Grid.ofRows
private theorem box17503_2_gram839_run24_eq : (box17503_2_gram839_run16.bind (run row17503Orientation.signs 1 0x9084)) = box17503_2_gram839_run24 := by decide +kernel

private theorem box17503_2_gram839_run : box17503_2_gram837_right.bind (run row17503Orientation.signs 25 0x9084409390a2a092905292a1a981938143819081408121a0a92091a8a985928591849084954384a140a193814381a0818031) = box17503_2_gram839_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9084409390a2a092905292a1a981938143819081408121a0a92091a8a985928591849084954384a140a193814381a0818031 box17503_2_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9084409390a2a092905292a1a981938143819081408121a0a92091a8a98592859184 box17503_2_gram839_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9084409390a2a092905292a1a98193814381 box17503_2_gram839_run16_eq (box17503_2_gram839_run24_eq)))

def box17503_2_gram839 : Tree 11 := .close 25 0x9084409390a2a092905292a1a981938143819081408121a0a92091a8a985928591849084954384a140a193814381a0818031
private theorem box17503_2_gram839_checked : box17503_2_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram837_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram839_run (by decide +kernel)

def box17503_2_gram837 : Tree 11 := .split 14 0x9052a285928582a0a28582a0954354a1a25153a851a850a884a1a081 1 8 (133067410655974) box17503_2_gram838 box17503_2_gram839
private theorem box17503_2_gram837_checked : box17503_2_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram835_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram837_run box17503_2_gram837_left_eq box17503_2_gram837_right_eq box17503_2_gram838_checked box17503_2_gram839_checked

def box17503_2_gram835 : Tree 11 := .split 12 0x9381903191a4a981938191a4a981438191a451a484a1a371 8 10 (-79303983267753) box17503_2_gram836 box17503_2_gram837
private theorem box17503_2_gram835_checked : box17503_2_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram834_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram835_run box17503_2_gram835_left_eq box17503_2_gram835_right_eq box17503_2_gram836_checked box17503_2_gram837_checked

private def box17503_2_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram834_right.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a98191a451a454a1a98191a451a4))).map Grid.toRows)
private def box17503_2_gram840_run0 : Option (Grid 11) := box17503_2_gram840_run0Rows.map Grid.ofRows
private theorem box17503_2_gram840_run0_eq : (box17503_2_gram834_right.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a98191a451a454a1a98191a451a4)) = box17503_2_gram840_run0 := by decide +kernel

private def box17503_2_gram840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram840_run0.bind (run row17503Orientation.signs 4 0x903191a4a9819381))).map Grid.toRows)
private def box17503_2_gram840_run8 : Option (Grid 11) := box17503_2_gram840_run8Rows.map Grid.ofRows
private theorem box17503_2_gram840_run8_eq : (box17503_2_gram840_run0.bind (run row17503Orientation.signs 4 0x903191a4a9819381)) = box17503_2_gram840_run8 := by decide +kernel

private theorem box17503_2_gram840_run : box17503_2_gram834_right.bind (run row17503Orientation.signs 12 0x903191a4a981938191a4a98191a451a454a1a98191a451a4) = box17503_2_gram840_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x903191a4a981938191a4a98191a451a454a1a98191a451a4 box17503_2_gram840_run0_eq (box17503_2_gram840_run8_eq)

private def box17503_2_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram840_run8 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram840_left : Option (Grid 11) := box17503_2_gram840_leftRows.map Grid.ofRows
private theorem box17503_2_gram840_left_eq : splitChild? row17503Orientation.signs box17503_2_gram840_run8 0 0 8 10 (-79303983267753) false = box17503_2_gram840_left := by decide +kernel

private def box17503_2_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram840_run8 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram840_right : Option (Grid 11) := box17503_2_gram840_rightRows.map Grid.ofRows
private theorem box17503_2_gram840_right_eq : splitChild? row17503Orientation.signs box17503_2_gram840_run8 0 0 8 10 (-79303983267753) true = box17503_2_gram840_right := by decide +kernel

private def box17503_2_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram840_left.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381))).map Grid.toRows)
private def box17503_2_gram841_run0 : Option (Grid 11) := box17503_2_gram841_run0Rows.map Grid.ofRows
private theorem box17503_2_gram841_run0_eq : (box17503_2_gram840_left.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381)) = box17503_2_gram841_run0 := by decide +kernel

private def box17503_2_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram841_run0.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5a98591a49543504354a1a98193814381))).map Grid.toRows)
private def box17503_2_gram841_run8 : Option (Grid 11) := box17503_2_gram841_run8Rows.map Grid.ofRows
private theorem box17503_2_gram841_run8_eq : (box17503_2_gram841_run0.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5a98591a49543504354a1a98193814381)) = box17503_2_gram841_run8 := by decide +kernel

private def box17503_2_gram841_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram841_run8.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5))).map Grid.toRows)
private def box17503_2_gram841_run16 : Option (Grid 11) := box17503_2_gram841_run16Rows.map Grid.ofRows
private theorem box17503_2_gram841_run16_eq : (box17503_2_gram841_run8.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5)) = box17503_2_gram841_run16 := by decide +kernel

private def box17503_2_gram841_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram841_run16.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a495439381))).map Grid.toRows)
private def box17503_2_gram841_run24 : Option (Grid 11) := box17503_2_gram841_run24Rows.map Grid.ofRows
private theorem box17503_2_gram841_run24_eq : (box17503_2_gram841_run16.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a495439381)) = box17503_2_gram841_run24 := by decide +kernel

private def box17503_2_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram841_run24.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a49543))).map Grid.toRows)
private def box17503_2_gram841_run32 : Option (Grid 11) := box17503_2_gram841_run32Rows.map Grid.ofRows
private theorem box17503_2_gram841_run32_eq : (box17503_2_gram841_run24.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a49543)) = box17503_2_gram841_run32 := by decide +kernel

private def box17503_2_gram841_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram841_run32.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a4))).map Grid.toRows)
private def box17503_2_gram841_run40 : Option (Grid 11) := box17503_2_gram841_run40Rows.map Grid.ofRows
private theorem box17503_2_gram841_run40_eq : (box17503_2_gram841_run32.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a4)) = box17503_2_gram841_run40 := by decide +kernel

private def box17503_2_gram841_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram841_run40.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a8))).map Grid.toRows)
private def box17503_2_gram841_run48 : Option (Grid 11) := box17503_2_gram841_run48Rows.map Grid.ofRows
private theorem box17503_2_gram841_run48_eq : (box17503_2_gram841_run40.bind (run row17503Orientation.signs 8 0x9052923190319180931095a891a49052a98193819231903195a8)) = box17503_2_gram841_run48 := by decide +kernel

private def box17503_2_gram841_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram841_run48.bind (run row17503Orientation.signs 5 0x90529231903191809310))).map Grid.toRows)
private def box17503_2_gram841_run56 : Option (Grid 11) := box17503_2_gram841_run56Rows.map Grid.ofRows
private theorem box17503_2_gram841_run56_eq : (box17503_2_gram841_run48.bind (run row17503Orientation.signs 5 0x90529231903191809310)) = box17503_2_gram841_run56 := by decide +kernel

private theorem box17503_2_gram841_run : box17503_2_gram840_left.bind (run row17503Orientation.signs 61 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381) = box17503_2_gram841_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381 box17503_2_gram841_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5a98591a49543504354a1a98193814381 box17503_2_gram841_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5 box17503_2_gram841_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a495439381 box17503_2_gram841_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a49543 box17503_2_gram841_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a4 box17503_2_gram841_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x9052923190319180931095a891a49052a98193819231903195a8 box17503_2_gram841_run48_eq (box17503_2_gram841_run56_eq)))))))

def box17503_2_gram841 : Tree 11 := .close 61 0x9052923190319180931095a891a49052a98193819231903195a891a8a98591a49543a9819381a98591a49543a9819381438191a8a98591a4954384a18491a9819381a98591a49543938191a8a98595439381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381
private theorem box17503_2_gram841_checked : box17503_2_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram840_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram841_run (by decide +kernel)

private def box17503_2_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram840_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_2_gram842_run0 : Option (Grid 11) := box17503_2_gram842_run0Rows.map Grid.ofRows
private theorem box17503_2_gram842_run0_eq : (box17503_2_gram840_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081)) = box17503_2_gram842_run0 := by decide +kernel

private def box17503_2_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram842_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_2_gram842_run8 : Option (Grid 11) := box17503_2_gram842_run8Rows.map Grid.ofRows
private theorem box17503_2_gram842_run8_eq : (box17503_2_gram842_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_2_gram842_run8 := by decide +kernel

private theorem box17503_2_gram842_run : box17503_2_gram840_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081) = box17503_2_gram842_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a054a1a25153a851a884a1a381a081 box17503_2_gram842_run0_eq (box17503_2_gram842_run8_eq)

private def box17503_2_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram842_run8 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram842_left : Option (Grid 11) := box17503_2_gram842_leftRows.map Grid.ofRows
private theorem box17503_2_gram842_left_eq : splitChild? row17503Orientation.signs box17503_2_gram842_run8 0 0 1 8 (133067410655974) false = box17503_2_gram842_left := by decide +kernel

private def box17503_2_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram842_run8 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram842_right : Option (Grid 11) := box17503_2_gram842_rightRows.map Grid.ofRows
private theorem box17503_2_gram842_right_eq : splitChild? row17503Orientation.signs box17503_2_gram842_run8 0 0 1 8 (133067410655974) true = box17503_2_gram842_right := by decide +kernel

private def box17503_2_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram842_left.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a943954354a1438182a093a851a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram843_run0 : Option (Grid 11) := box17503_2_gram843_run0Rows.map Grid.ofRows
private theorem box17503_2_gram843_run0_eq : (box17503_2_gram842_left.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a943954354a1438182a093a851a8a94384a1a981a38193814381a0818031)) = box17503_2_gram843_run0 := by decide +kernel

private def box17503_2_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram843_run0.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a943954354a1438182a093a851a8))).map Grid.toRows)
private def box17503_2_gram843_run8 : Option (Grid 11) := box17503_2_gram843_run8Rows.map Grid.ofRows
private theorem box17503_2_gram843_run8_eq : (box17503_2_gram843_run0.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a943954354a1438182a093a851a8)) = box17503_2_gram843_run8 := by decide +kernel

private def box17503_2_gram843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram843_run8.bind (run row17503Orientation.signs 4 0x82a9a298a985a285))).map Grid.toRows)
private def box17503_2_gram843_run16 : Option (Grid 11) := box17503_2_gram843_run16Rows.map Grid.ofRows
private theorem box17503_2_gram843_run16_eq : (box17503_2_gram843_run8.bind (run row17503Orientation.signs 4 0x82a9a298a985a285)) = box17503_2_gram843_run16 := by decide +kernel

private theorem box17503_2_gram843_run : box17503_2_gram842_left.bind (run row17503Orientation.signs 20 0x82a9a298a985a2859285a943954354a1438182a093a851a8a94384a1a981a38193814381a0818031) = box17503_2_gram843_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82a9a298a985a2859285a943954354a1438182a093a851a8a94384a1a981a38193814381a0818031 box17503_2_gram843_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82a9a298a985a2859285a943954354a1438182a093a851a8 box17503_2_gram843_run8_eq (box17503_2_gram843_run16_eq))

def box17503_2_gram843 : Tree 11 := .close 20 0x82a9a298a985a2859285a943954354a1438182a093a851a8a94384a1a981a38193814381a0818031
private theorem box17503_2_gram843_checked : box17503_2_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram842_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram843_run (by decide +kernel)

private def box17503_2_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram842_right.bind (run row17503Orientation.signs 8 0x40988094905292a14081213032a993a891a850a8a98591a4a943954384a1a981a381938143818031))).map Grid.toRows)
private def box17503_2_gram844_run0 : Option (Grid 11) := box17503_2_gram844_run0Rows.map Grid.ofRows
private theorem box17503_2_gram844_run0_eq : (box17503_2_gram842_right.bind (run row17503Orientation.signs 8 0x40988094905292a14081213032a993a891a850a8a98591a4a943954384a1a981a381938143818031)) = box17503_2_gram844_run0 := by decide +kernel

private def box17503_2_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram844_run0.bind (run row17503Orientation.signs 8 0x40988094905292a14081213032a993a891a850a8a98591a4))).map Grid.toRows)
private def box17503_2_gram844_run8 : Option (Grid 11) := box17503_2_gram844_run8Rows.map Grid.ofRows
private theorem box17503_2_gram844_run8_eq : (box17503_2_gram844_run0.bind (run row17503Orientation.signs 8 0x40988094905292a14081213032a993a891a850a8a98591a4)) = box17503_2_gram844_run8 := by decide +kernel

private def box17503_2_gram844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram844_run8.bind (run row17503Orientation.signs 4 0x40988094905292a1))).map Grid.toRows)
private def box17503_2_gram844_run16 : Option (Grid 11) := box17503_2_gram844_run16Rows.map Grid.ofRows
private theorem box17503_2_gram844_run16_eq : (box17503_2_gram844_run8.bind (run row17503Orientation.signs 4 0x40988094905292a1)) = box17503_2_gram844_run16 := by decide +kernel

private theorem box17503_2_gram844_run : box17503_2_gram842_right.bind (run row17503Orientation.signs 20 0x40988094905292a14081213032a993a891a850a8a98591a4a943954384a1a981a381938143818031) = box17503_2_gram844_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x40988094905292a14081213032a993a891a850a8a98591a4a943954384a1a981a381938143818031 box17503_2_gram844_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094905292a14081213032a993a891a850a8a98591a4 box17503_2_gram844_run8_eq (box17503_2_gram844_run16_eq))

def box17503_2_gram844 : Tree 11 := .close 20 0x40988094905292a14081213032a993a891a850a8a98591a4a943954384a1a981a381938143818031
private theorem box17503_2_gram844_checked : box17503_2_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram842_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram844_run (by decide +kernel)

def box17503_2_gram842 : Tree 11 := .split 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081 1 8 (133067410655974) box17503_2_gram843 box17503_2_gram844
private theorem box17503_2_gram842_checked : box17503_2_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram840_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram842_run box17503_2_gram842_left_eq box17503_2_gram842_right_eq box17503_2_gram843_checked box17503_2_gram844_checked

def box17503_2_gram840 : Tree 11 := .split 12 0x903191a4a981938191a4a98191a451a454a1a98191a451a4 8 10 (-79303983267753) box17503_2_gram841 box17503_2_gram842
private theorem box17503_2_gram840_checked : box17503_2_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram834_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram840_run box17503_2_gram840_left_eq box17503_2_gram840_right_eq box17503_2_gram841_checked box17503_2_gram842_checked

def box17503_2_gram834 : Tree 11 := .split 1 0x8031 1 10 (156772880508141) box17503_2_gram835 box17503_2_gram840
private theorem box17503_2_gram834_checked : box17503_2_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram826_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram834_run box17503_2_gram834_left_eq box17503_2_gram834_right_eq box17503_2_gram835_checked box17503_2_gram840_checked

def box17503_2_gram826 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram827 box17503_2_gram834
private theorem box17503_2_gram826_checked : box17503_2_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram825_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram826_run box17503_2_gram826_left_eq box17503_2_gram826_right_eq box17503_2_gram827_checked box17503_2_gram834_checked

private theorem box17503_2_gram845_run : box17503_2_gram825_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram825_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram825_right

private def box17503_2_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram825_right 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram845_left : Option (Grid 11) := box17503_2_gram845_leftRows.map Grid.ofRows
private theorem box17503_2_gram845_left_eq : splitChild? row17503Orientation.signs box17503_2_gram825_right 0 0 1 8 (120579426961502) false = box17503_2_gram845_left := by decide +kernel

private def box17503_2_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram825_right 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram845_right : Option (Grid 11) := box17503_2_gram845_rightRows.map Grid.ofRows
private theorem box17503_2_gram845_right_eq : splitChild? row17503Orientation.signs box17503_2_gram825_right 0 0 1 8 (120579426961502) true = box17503_2_gram845_right := by decide +kernel

private def box17503_2_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram845_left.bind (run row17503Orientation.signs 6 0x9041918484a140a1a0818031))).map Grid.toRows)
private def box17503_2_gram846_run0 : Option (Grid 11) := box17503_2_gram846_run0Rows.map Grid.ofRows
private theorem box17503_2_gram846_run0_eq : (box17503_2_gram845_left.bind (run row17503Orientation.signs 6 0x9041918484a140a1a0818031)) = box17503_2_gram846_run0 := by decide +kernel

private theorem box17503_2_gram846_run : box17503_2_gram845_left.bind (run row17503Orientation.signs 6 0x9041918484a140a1a0818031) = box17503_2_gram846_run0 :=
  box17503_2_gram846_run0_eq

private def box17503_2_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram846_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram846_left : Option (Grid 11) := box17503_2_gram846_leftRows.map Grid.ofRows
private theorem box17503_2_gram846_left_eq : splitChild? row17503Orientation.signs box17503_2_gram846_run0 0 0 1 10 (156772880508141) false = box17503_2_gram846_left := by decide +kernel

private def box17503_2_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram846_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram846_right : Option (Grid 11) := box17503_2_gram846_rightRows.map Grid.ofRows
private theorem box17503_2_gram846_right_eq : splitChild? row17503Orientation.signs box17503_2_gram846_run0 0 0 1 10 (156772880508141) true = box17503_2_gram846_right := by decide +kernel

private def box17503_2_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram846_left.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0))).map Grid.toRows)
private def box17503_2_gram847_run0 : Option (Grid 11) := box17503_2_gram847_run0Rows.map Grid.ofRows
private theorem box17503_2_gram847_run0_eq : (box17503_2_gram846_left.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0)) = box17503_2_gram847_run0 := by decide +kernel

private def box17503_2_gram847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram847_run0.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a28591849084938184a0))).map Grid.toRows)
private def box17503_2_gram847_run8 : Option (Grid 11) := box17503_2_gram847_run8Rows.map Grid.ofRows
private theorem box17503_2_gram847_run8_eq : (box17503_2_gram847_run0.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a28591849084938184a0)) = box17503_2_gram847_run8 := by decide +kernel

private def box17503_2_gram847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram847_run8.bind (run row17503Orientation.signs 3 0x905290819231))).map Grid.toRows)
private def box17503_2_gram847_run16 : Option (Grid 11) := box17503_2_gram847_run16Rows.map Grid.ofRows
private theorem box17503_2_gram847_run16_eq : (box17503_2_gram847_run8.bind (run row17503Orientation.signs 3 0x905290819231)) = box17503_2_gram847_run16 := by decide +kernel

private theorem box17503_2_gram847_run : box17503_2_gram846_left.bind (run row17503Orientation.signs 19 0x90529081923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0) = box17503_2_gram847_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90529081923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0 box17503_2_gram847_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90529081923132a021a09580a28591849084938184a0 box17503_2_gram847_run8_eq (box17503_2_gram847_run16_eq))

def box17503_2_gram847 : Tree 11 := .close 19 0x90529081923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0
private theorem box17503_2_gram847_checked : box17503_2_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram846_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram847_run (by decide +kernel)

private def box17503_2_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram846_right.bind (run row17503Orientation.signs 8 0x431040989052923132a021a0a2859184954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a341a04184a05480))).map Grid.toRows)
private def box17503_2_gram848_run0 : Option (Grid 11) := box17503_2_gram848_run0Rows.map Grid.ofRows
private theorem box17503_2_gram848_run0_eq : (box17503_2_gram846_right.bind (run row17503Orientation.signs 8 0x431040989052923132a021a0a2859184954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a341a04184a05480)) = box17503_2_gram848_run0 := by decide +kernel

private def box17503_2_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram848_run0.bind (run row17503Orientation.signs 8 0x431040989052923132a021a0a2859184954354a19381438184a082a0a250a310431053a851a8))).map Grid.toRows)
private def box17503_2_gram848_run8 : Option (Grid 11) := box17503_2_gram848_run8Rows.map Grid.ofRows
private theorem box17503_2_gram848_run8_eq : (box17503_2_gram848_run0.bind (run row17503Orientation.signs 8 0x431040989052923132a021a0a2859184954354a19381438184a082a0a250a310431053a851a8)) = box17503_2_gram848_run8 := by decide +kernel

private def box17503_2_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram848_run8.bind (run row17503Orientation.signs 8 0x431040989052923132a021a0a2859184954354a19381))).map Grid.toRows)
private def box17503_2_gram848_run16 : Option (Grid 11) := box17503_2_gram848_run16Rows.map Grid.ofRows
private theorem box17503_2_gram848_run16_eq : (box17503_2_gram848_run8.bind (run row17503Orientation.signs 8 0x431040989052923132a021a0a2859184954354a19381)) = box17503_2_gram848_run16 := by decide +kernel

private def box17503_2_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram848_run16.bind (run row17503Orientation.signs 3 0x431040989052))).map Grid.toRows)
private def box17503_2_gram848_run24 : Option (Grid 11) := box17503_2_gram848_run24Rows.map Grid.ofRows
private theorem box17503_2_gram848_run24_eq : (box17503_2_gram848_run16.bind (run row17503Orientation.signs 3 0x431040989052)) = box17503_2_gram848_run24 := by decide +kernel

private theorem box17503_2_gram848_run : box17503_2_gram846_right.bind (run row17503Orientation.signs 27 0x431040989052923132a021a0a2859184954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a341a04184a05480) = box17503_2_gram848_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x431040989052923132a021a0a2859184954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a341a04184a05480 box17503_2_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x431040989052923132a021a0a2859184954354a19381438184a082a0a250a310431053a851a8 box17503_2_gram848_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x431040989052923132a021a0a2859184954354a19381 box17503_2_gram848_run16_eq (box17503_2_gram848_run24_eq)))

def box17503_2_gram848 : Tree 11 := .close 27 0x431040989052923132a021a0a2859184954354a19381438184a082a0a250a310431053a851a850a851a4918440a1a341a04184a05480
private theorem box17503_2_gram848_checked : box17503_2_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram846_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram848_run (by decide +kernel)

def box17503_2_gram846 : Tree 11 := .split 6 0x9041918484a140a1a0818031 1 10 (156772880508141) box17503_2_gram847 box17503_2_gram848
private theorem box17503_2_gram846_checked : box17503_2_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram845_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram846_run box17503_2_gram846_left_eq box17503_2_gram846_right_eq box17503_2_gram847_checked box17503_2_gram848_checked

private def box17503_2_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram845_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_2_gram849_run0 : Option (Grid 11) := box17503_2_gram849_run0Rows.map Grid.ofRows
private theorem box17503_2_gram849_run0_eq : (box17503_2_gram845_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_2_gram849_run0 := by decide +kernel

private theorem box17503_2_gram849_run : box17503_2_gram845_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_2_gram849_run0 :=
  box17503_2_gram849_run0_eq

private def box17503_2_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram849_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram849_left : Option (Grid 11) := box17503_2_gram849_leftRows.map Grid.ofRows
private theorem box17503_2_gram849_left_eq : splitChild? row17503Orientation.signs box17503_2_gram849_run0 0 0 1 10 (156772880508141) false = box17503_2_gram849_left := by decide +kernel

private def box17503_2_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram849_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram849_right : Option (Grid 11) := box17503_2_gram849_rightRows.map Grid.ofRows
private theorem box17503_2_gram849_right_eq : splitChild? row17503Orientation.signs box17503_2_gram849_run0 0 0 1 10 (156772880508141) true = box17503_2_gram849_right := by decide +kernel

private def box17503_2_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram849_left.bind (run row17503Orientation.signs 8 0x82a042a0a285928582a0a28582a0954354a193814381a251904153a851a851a4918484a140a1a081a371))).map Grid.toRows)
private def box17503_2_gram850_run0 : Option (Grid 11) := box17503_2_gram850_run0Rows.map Grid.ofRows
private theorem box17503_2_gram850_run0_eq : (box17503_2_gram849_left.bind (run row17503Orientation.signs 8 0x82a042a0a285928582a0a28582a0954354a193814381a251904153a851a851a4918484a140a1a081a371)) = box17503_2_gram850_run0 := by decide +kernel

private def box17503_2_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram850_run0.bind (run row17503Orientation.signs 8 0x82a042a0a285928582a0a28582a0954354a193814381a2519041))).map Grid.toRows)
private def box17503_2_gram850_run8 : Option (Grid 11) := box17503_2_gram850_run8Rows.map Grid.ofRows
private theorem box17503_2_gram850_run8_eq : (box17503_2_gram850_run0.bind (run row17503Orientation.signs 8 0x82a042a0a285928582a0a28582a0954354a193814381a2519041)) = box17503_2_gram850_run8 := by decide +kernel

private def box17503_2_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram850_run8.bind (run row17503Orientation.signs 5 0x82a042a0a285928582a0))).map Grid.toRows)
private def box17503_2_gram850_run16 : Option (Grid 11) := box17503_2_gram850_run16Rows.map Grid.ofRows
private theorem box17503_2_gram850_run16_eq : (box17503_2_gram850_run8.bind (run row17503Orientation.signs 5 0x82a042a0a285928582a0)) = box17503_2_gram850_run16 := by decide +kernel

private theorem box17503_2_gram850_run : box17503_2_gram849_left.bind (run row17503Orientation.signs 21 0x82a042a0a285928582a0a28582a0954354a193814381a251904153a851a851a4918484a140a1a081a371) = box17503_2_gram850_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x82a042a0a285928582a0a28582a0954354a193814381a251904153a851a851a4918484a140a1a081a371 box17503_2_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x82a042a0a285928582a0a28582a0954354a193814381a2519041 box17503_2_gram850_run8_eq (box17503_2_gram850_run16_eq))

private def box17503_2_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram850_run16 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram850_left : Option (Grid 11) := box17503_2_gram850_leftRows.map Grid.ofRows
private theorem box17503_2_gram850_left_eq : splitChild? row17503Orientation.signs box17503_2_gram850_run16 0 0 8 10 (-53481017520957) false = box17503_2_gram850_left := by decide +kernel

private def box17503_2_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram850_run16 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram850_right : Option (Grid 11) := box17503_2_gram850_rightRows.map Grid.ofRows
private theorem box17503_2_gram850_right_eq : splitChild? row17503Orientation.signs box17503_2_gram850_run16 0 0 8 10 (-53481017520957) true = box17503_2_gram850_right := by decide +kernel

private def box17503_2_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram850_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a98191a421a49543a98254a192a142a1438121a0a98051a850a84298a2859184908484a1))).map Grid.toRows)
private def box17503_2_gram851_run0 : Option (Grid 11) := box17503_2_gram851_run0Rows.map Grid.ofRows
private theorem box17503_2_gram851_run0_eq : (box17503_2_gram850_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a98191a421a49543a98254a192a142a1438121a0a98051a850a84298a2859184908484a1)) = box17503_2_gram851_run0 := by decide +kernel

private def box17503_2_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram851_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a98191a421a49543a98254a192a142a1438121a0))).map Grid.toRows)
private def box17503_2_gram851_run8 : Option (Grid 11) := box17503_2_gram851_run8Rows.map Grid.ofRows
private theorem box17503_2_gram851_run8_eq : (box17503_2_gram851_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a98191a421a49543a98254a192a142a1438121a0)) = box17503_2_gram851_run8 := by decide +kernel

private def box17503_2_gram851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram851_run8.bind (run row17503Orientation.signs 6 0x40988094905292a1a98191a4))).map Grid.toRows)
private def box17503_2_gram851_run16 : Option (Grid 11) := box17503_2_gram851_run16Rows.map Grid.ofRows
private theorem box17503_2_gram851_run16_eq : (box17503_2_gram851_run8.bind (run row17503Orientation.signs 6 0x40988094905292a1a98191a4)) = box17503_2_gram851_run16 := by decide +kernel

private theorem box17503_2_gram851_run : box17503_2_gram850_left.bind (run row17503Orientation.signs 22 0x40988094905292a1a98191a421a49543a98254a192a142a1438121a0a98051a850a84298a2859184908484a1) = box17503_2_gram851_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x40988094905292a1a98191a421a49543a98254a192a142a1438121a0a98051a850a84298a2859184908484a1 box17503_2_gram851_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x40988094905292a1a98191a421a49543a98254a192a142a1438121a0 box17503_2_gram851_run8_eq (box17503_2_gram851_run16_eq))

def box17503_2_gram851 : Tree 11 := .close 22 0x40988094905292a1a98191a421a49543a98254a192a142a1438121a0a98051a850a84298a2859184908484a1
private theorem box17503_2_gram851_checked : box17503_2_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram850_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram851_run (by decide +kernel)

private def box17503_2_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram850_right.bind (run row17503Orientation.signs 8 0x409880949052504254a192a1a98184a021a0958051a850a8429891a49084a98284a140a1a08182a0))).map Grid.toRows)
private def box17503_2_gram852_run0 : Option (Grid 11) := box17503_2_gram852_run0Rows.map Grid.ofRows
private theorem box17503_2_gram852_run0_eq : (box17503_2_gram850_right.bind (run row17503Orientation.signs 8 0x409880949052504254a192a1a98184a021a0958051a850a8429891a49084a98284a140a1a08182a0)) = box17503_2_gram852_run0 := by decide +kernel

private def box17503_2_gram852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram852_run0.bind (run row17503Orientation.signs 8 0x409880949052504254a192a1a98184a021a0958051a850a8))).map Grid.toRows)
private def box17503_2_gram852_run8 : Option (Grid 11) := box17503_2_gram852_run8Rows.map Grid.ofRows
private theorem box17503_2_gram852_run8_eq : (box17503_2_gram852_run0.bind (run row17503Orientation.signs 8 0x409880949052504254a192a1a98184a021a0958051a850a8)) = box17503_2_gram852_run8 := by decide +kernel

private def box17503_2_gram852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram852_run8.bind (run row17503Orientation.signs 4 0x4098809490525042))).map Grid.toRows)
private def box17503_2_gram852_run16 : Option (Grid 11) := box17503_2_gram852_run16Rows.map Grid.ofRows
private theorem box17503_2_gram852_run16_eq : (box17503_2_gram852_run8.bind (run row17503Orientation.signs 4 0x4098809490525042)) = box17503_2_gram852_run16 := by decide +kernel

private theorem box17503_2_gram852_run : box17503_2_gram850_right.bind (run row17503Orientation.signs 20 0x409880949052504254a192a1a98184a021a0958051a850a8429891a49084a98284a140a1a08182a0) = box17503_2_gram852_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x409880949052504254a192a1a98184a021a0958051a850a8429891a49084a98284a140a1a08182a0 box17503_2_gram852_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x409880949052504254a192a1a98184a021a0958051a850a8 box17503_2_gram852_run8_eq (box17503_2_gram852_run16_eq))

def box17503_2_gram852 : Tree 11 := .close 20 0x409880949052504254a192a1a98184a021a0958051a850a8429891a49084a98284a140a1a08182a0
private theorem box17503_2_gram852_checked : box17503_2_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram850_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram852_run (by decide +kernel)

def box17503_2_gram850 : Tree 11 := .split 21 0x82a042a0a285928582a0a28582a0954354a193814381a251904153a851a851a4918484a140a1a081a371 8 10 (-53481017520957) box17503_2_gram851 box17503_2_gram852
private theorem box17503_2_gram850_checked : box17503_2_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram849_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram850_run box17503_2_gram850_left_eq box17503_2_gram850_right_eq box17503_2_gram851_checked box17503_2_gram852_checked

private def box17503_2_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram849_right.bind (run row17503Orientation.signs 4 0xa25151a851a4a041))).map Grid.toRows)
private def box17503_2_gram853_run0 : Option (Grid 11) := box17503_2_gram853_run0Rows.map Grid.ofRows
private theorem box17503_2_gram853_run0_eq : (box17503_2_gram849_right.bind (run row17503Orientation.signs 4 0xa25151a851a4a041)) = box17503_2_gram853_run0 := by decide +kernel

private theorem box17503_2_gram853_run : box17503_2_gram849_right.bind (run row17503Orientation.signs 4 0xa25151a851a4a041) = box17503_2_gram853_run0 :=
  box17503_2_gram853_run0_eq

private def box17503_2_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram853_run0 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram853_left : Option (Grid 11) := box17503_2_gram853_leftRows.map Grid.ofRows
private theorem box17503_2_gram853_left_eq : splitChild? row17503Orientation.signs box17503_2_gram853_run0 0 0 8 10 (-53481017520957) false = box17503_2_gram853_left := by decide +kernel

private def box17503_2_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram853_run0 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram853_right : Option (Grid 11) := box17503_2_gram853_rightRows.map Grid.ofRows
private theorem box17503_2_gram853_right_eq : splitChild? row17503Orientation.signs box17503_2_gram853_run0 0 0 8 10 (-53481017520957) true = box17503_2_gram853_right := by decide +kernel

private def box17503_2_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram853_left.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543938182a0605254a14381a25153a851a850a891a484a1a381))).map Grid.toRows)
private def box17503_2_gram854_run0 : Option (Grid 11) := box17503_2_gram854_run0Rows.map Grid.ofRows
private theorem box17503_2_gram854_run0_eq : (box17503_2_gram853_left.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543938182a0605254a14381a25153a851a850a891a484a1a381)) = box17503_2_gram854_run0 := by decide +kernel

private def box17503_2_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram854_run0.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543938182a0605254a1))).map Grid.toRows)
private def box17503_2_gram854_run8 : Option (Grid 11) := box17503_2_gram854_run8Rows.map Grid.ofRows
private theorem box17503_2_gram854_run8_eq : (box17503_2_gram854_run0.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543938182a0605254a1)) = box17503_2_gram854_run8 := by decide +kernel

private def box17503_2_gram854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram854_run8.bind (run row17503Orientation.signs 2 0x9062a285))).map Grid.toRows)
private def box17503_2_gram854_run16 : Option (Grid 11) := box17503_2_gram854_run16Rows.map Grid.ofRows
private theorem box17503_2_gram854_run16_eq : (box17503_2_gram854_run8.bind (run row17503Orientation.signs 2 0x9062a285)) = box17503_2_gram854_run16 := by decide +kernel

private theorem box17503_2_gram854_run : box17503_2_gram853_left.bind (run row17503Orientation.signs 18 0x9062a285928582a0a2859543938182a0605254a14381a25153a851a850a891a484a1a381) = box17503_2_gram854_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9062a285928582a0a2859543938182a0605254a14381a25153a851a850a891a484a1a381 box17503_2_gram854_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9062a285928582a0a2859543938182a0605254a1 box17503_2_gram854_run8_eq (box17503_2_gram854_run16_eq))

private def box17503_2_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram854_run16 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram854_left : Option (Grid 11) := box17503_2_gram854_leftRows.map Grid.ofRows
private theorem box17503_2_gram854_left_eq : splitChild? row17503Orientation.signs box17503_2_gram854_run16 0 0 1 8 (133067410655974) false = box17503_2_gram854_left := by decide +kernel

private def box17503_2_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram854_run16 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram854_right : Option (Grid 11) := box17503_2_gram854_rightRows.map Grid.ofRows
private theorem box17503_2_gram854_right_eq : splitChild? row17503Orientation.signs box17503_2_gram854_run16 0 0 1 8 (133067410655974) true = box17503_2_gram854_right := by decide +kernel

private def box17503_2_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram854_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a9209285918490849083954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_2_gram855_run0 : Option (Grid 11) := box17503_2_gram855_run0Rows.map Grid.ofRows
private theorem box17503_2_gram855_run0_eq : (box17503_2_gram854_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a9209285918490849083954384a140a193814381a0818031)) = box17503_2_gram855_run0 := by decide +kernel

private def box17503_2_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram855_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a920928591849084))).map Grid.toRows)
private def box17503_2_gram855_run8 : Option (Grid 11) := box17503_2_gram855_run8Rows.map Grid.ofRows
private theorem box17503_2_gram855_run8_eq : (box17503_2_gram855_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a920928591849084)) = box17503_2_gram855_run8 := by decide +kernel

private def box17503_2_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram855_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_2_gram855_run16 : Option (Grid 11) := box17503_2_gram855_run16Rows.map Grid.ofRows
private theorem box17503_2_gram855_run16_eq : (box17503_2_gram855_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_2_gram855_run16 := by decide +kernel

private theorem box17503_2_gram855_run : box17503_2_gram854_left.bind (run row17503Orientation.signs 17 0x8094905292a1a98121a0a9209285918490849083954384a140a193814381a0818031) = box17503_2_gram855_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a1a98121a0a9209285918490849083954384a140a193814381a0818031 box17503_2_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a1a98121a0a920928591849084 box17503_2_gram855_run8_eq (box17503_2_gram855_run16_eq))

def box17503_2_gram855 : Tree 11 := .close 17 0x8094905292a1a98121a0a9209285918490849083954384a140a193814381a0818031
private theorem box17503_2_gram855_checked : box17503_2_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram854_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram855_run (by decide +kernel)

private def box17503_2_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram854_right.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a891a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram856_run0 : Option (Grid 11) := box17503_2_gram856_run0Rows.map Grid.ofRows
private theorem box17503_2_gram856_run0_eq : (box17503_2_gram854_right.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a053a891a851a8918484a1a381a0818031)) = box17503_2_gram856_run0 := by decide +kernel

private def box17503_2_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram856_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a0))).map Grid.toRows)
private def box17503_2_gram856_run8 : Option (Grid 11) := box17503_2_gram856_run8Rows.map Grid.ofRows
private theorem box17503_2_gram856_run8_eq : (box17503_2_gram856_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a2859285a943954354a1a9819381438182a0)) = box17503_2_gram856_run8 := by decide +kernel

private def box17503_2_gram856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram856_run8.bind (run row17503Orientation.signs 4 0x82a992a8a298a285))).map Grid.toRows)
private def box17503_2_gram856_run16 : Option (Grid 11) := box17503_2_gram856_run16Rows.map Grid.ofRows
private theorem box17503_2_gram856_run16_eq : (box17503_2_gram856_run8.bind (run row17503Orientation.signs 4 0x82a992a8a298a285)) = box17503_2_gram856_run16 := by decide +kernel

private theorem box17503_2_gram856_run : box17503_2_gram854_right.bind (run row17503Orientation.signs 20 0x82a992a8a298a2859285a943954354a1a9819381438182a053a891a851a8918484a1a381a0818031) = box17503_2_gram856_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82a992a8a298a2859285a943954354a1a9819381438182a053a891a851a8918484a1a381a0818031 box17503_2_gram856_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82a992a8a298a2859285a943954354a1a9819381438182a0 box17503_2_gram856_run8_eq (box17503_2_gram856_run16_eq))

def box17503_2_gram856 : Tree 11 := .close 20 0x82a992a8a298a2859285a943954354a1a9819381438182a053a891a851a8918484a1a381a0818031
private theorem box17503_2_gram856_checked : box17503_2_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram854_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram856_run (by decide +kernel)

def box17503_2_gram854 : Tree 11 := .split 18 0x9062a285928582a0a2859543938182a0605254a14381a25153a851a850a891a484a1a381 1 8 (133067410655974) box17503_2_gram855 box17503_2_gram856
private theorem box17503_2_gram854_checked : box17503_2_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram853_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram854_run box17503_2_gram854_left_eq box17503_2_gram854_right_eq box17503_2_gram855_checked box17503_2_gram856_checked

private def box17503_2_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram853_right.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381904182a053a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_2_gram857_run0 : Option (Grid 11) := box17503_2_gram857_run0Rows.map Grid.ofRows
private theorem box17503_2_gram857_run0_eq : (box17503_2_gram853_right.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381904182a053a851a850a8a285918484a140a1a381a08182a0)) = box17503_2_gram857_run0 := by decide +kernel

private def box17503_2_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram857_run0.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381904182a053a851a8))).map Grid.toRows)
private def box17503_2_gram857_run8 : Option (Grid 11) := box17503_2_gram857_run8Rows.map Grid.ofRows
private theorem box17503_2_gram857_run8_eq : (box17503_2_gram857_run0.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381904182a053a851a8)) = box17503_2_gram857_run8 := by decide +kernel

private def box17503_2_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram857_run8.bind (run row17503Orientation.signs 7 0xa840841040989052928582a0a285))).map Grid.toRows)
private def box17503_2_gram857_run16 : Option (Grid 11) := box17503_2_gram857_run16Rows.map Grid.ofRows
private theorem box17503_2_gram857_run16_eq : (box17503_2_gram857_run8.bind (run row17503Orientation.signs 7 0xa840841040989052928582a0a285)) = box17503_2_gram857_run16 := by decide +kernel

private theorem box17503_2_gram857_run : box17503_2_gram853_right.bind (run row17503Orientation.signs 23 0xa840841040989052928582a0a285954354a193814381904182a053a851a850a8a285918484a140a1a381a08182a0) = box17503_2_gram857_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa840841040989052928582a0a285954354a193814381904182a053a851a850a8a285918484a140a1a381a08182a0 box17503_2_gram857_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa840841040989052928582a0a285954354a193814381904182a053a851a8 box17503_2_gram857_run8_eq (box17503_2_gram857_run16_eq))

def box17503_2_gram857 : Tree 11 := .close 23 0xa840841040989052928582a0a285954354a193814381904182a053a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_2_gram857_checked : box17503_2_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram853_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram857_run (by decide +kernel)

def box17503_2_gram853 : Tree 11 := .split 4 0xa25151a851a4a041 8 10 (-53481017520957) box17503_2_gram854 box17503_2_gram857
private theorem box17503_2_gram853_checked : box17503_2_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram849_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram853_run box17503_2_gram853_left_eq box17503_2_gram853_right_eq box17503_2_gram854_checked box17503_2_gram857_checked

def box17503_2_gram849 : Tree 11 := .split 2 0xa0818031 1 10 (156772880508141) box17503_2_gram850 box17503_2_gram853
private theorem box17503_2_gram849_checked : box17503_2_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram845_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram849_run box17503_2_gram849_left_eq box17503_2_gram849_right_eq box17503_2_gram850_checked box17503_2_gram853_checked

def box17503_2_gram845 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram846 box17503_2_gram849
private theorem box17503_2_gram845_checked : box17503_2_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram825_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram845_run box17503_2_gram845_left_eq box17503_2_gram845_right_eq box17503_2_gram846_checked box17503_2_gram849_checked

def box17503_2_gram825 : Tree 11 := .split 0 0x0 8 10 (-66392500394355) box17503_2_gram826 box17503_2_gram845
theorem box17503_2_gram825_checked : box17503_2_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram824_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram825_run box17503_2_gram825_left_eq box17503_2_gram825_right_eq box17503_2_gram826_checked box17503_2_gram845_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
