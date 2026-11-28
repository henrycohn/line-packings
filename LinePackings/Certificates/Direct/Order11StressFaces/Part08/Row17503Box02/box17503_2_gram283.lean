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
private def box17503_2_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram282_left.bind (run row17503Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box17503_2_gram283_run0 : Option (Grid 11) := box17503_2_gram283_run0Rows.map Grid.ofRows
private theorem box17503_2_gram283_run0_eq : (box17503_2_gram282_left.bind (run row17503Orientation.signs 1 0x61a4)) = box17503_2_gram283_run0 := by decide +kernel

private theorem box17503_2_gram283_run : box17503_2_gram282_left.bind (run row17503Orientation.signs 1 0x61a4) = box17503_2_gram283_run0 :=
  box17503_2_gram283_run0_eq

private def box17503_2_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram283_run0 0 0 8 10 (-143861397634744) false).map Grid.toRows)
private def box17503_2_gram283_left : Option (Grid 11) := box17503_2_gram283_leftRows.map Grid.ofRows
private theorem box17503_2_gram283_left_eq : splitChild? row17503Orientation.signs box17503_2_gram283_run0 0 0 8 10 (-143861397634744) false = box17503_2_gram283_left := by decide +kernel

private def box17503_2_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram283_run0 0 0 8 10 (-143861397634744) true).map Grid.toRows)
private def box17503_2_gram283_right : Option (Grid 11) := box17503_2_gram283_rightRows.map Grid.ofRows
private theorem box17503_2_gram283_right_eq : splitChild? row17503Orientation.signs box17503_2_gram283_run0 0 0 8 10 (-143861397634744) true = box17503_2_gram283_right := by decide +kernel

private def box17503_2_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram283_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_2_gram284_run0 : Option (Grid 11) := box17503_2_gram284_run0Rows.map Grid.ofRows
private theorem box17503_2_gram284_run0_eq : (box17503_2_gram283_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a285)) = box17503_2_gram284_run0 := by decide +kernel

private theorem box17503_2_gram284_run : box17503_2_gram283_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a285) = box17503_2_gram284_run0 :=
  box17503_2_gram284_run0_eq

private def box17503_2_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram284_run0 0 0 1 8 (45651524794667) false).map Grid.toRows)
private def box17503_2_gram284_left : Option (Grid 11) := box17503_2_gram284_leftRows.map Grid.ofRows
private theorem box17503_2_gram284_left_eq : splitChild? row17503Orientation.signs box17503_2_gram284_run0 0 0 1 8 (45651524794667) false = box17503_2_gram284_left := by decide +kernel

private def box17503_2_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram284_run0 0 0 1 8 (45651524794667) true).map Grid.toRows)
private def box17503_2_gram284_right : Option (Grid 11) := box17503_2_gram284_rightRows.map Grid.ofRows
private theorem box17503_2_gram284_right_eq : splitChild? row17503Orientation.signs box17503_2_gram284_run0 0 0 1 8 (45651524794667) true = box17503_2_gram284_right := by decide +kernel

private def box17503_2_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram284_left.bind (run row17503Orientation.signs 8 0x40818431431040818671612084a1908187312180))).map Grid.toRows)
private def box17503_2_gram285_run0 : Option (Grid 11) := box17503_2_gram285_run0Rows.map Grid.ofRows
private theorem box17503_2_gram285_run0_eq : (box17503_2_gram284_left.bind (run row17503Orientation.signs 8 0x40818431431040818671612084a1908187312180)) = box17503_2_gram285_run0 := by decide +kernel

private def box17503_2_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram285_run0.bind (run row17503Orientation.signs 2 0x40818431))).map Grid.toRows)
private def box17503_2_gram285_run8 : Option (Grid 11) := box17503_2_gram285_run8Rows.map Grid.ofRows
private theorem box17503_2_gram285_run8_eq : (box17503_2_gram285_run0.bind (run row17503Orientation.signs 2 0x40818431)) = box17503_2_gram285_run8 := by decide +kernel

private theorem box17503_2_gram285_run : box17503_2_gram284_left.bind (run row17503Orientation.signs 10 0x40818431431040818671612084a1908187312180) = box17503_2_gram285_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x40818431431040818671612084a1908187312180 box17503_2_gram285_run0_eq (box17503_2_gram285_run8_eq)

private def box17503_2_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram285_run8 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram285_left : Option (Grid 11) := box17503_2_gram285_leftRows.map Grid.ofRows
private theorem box17503_2_gram285_left_eq : splitChild? row17503Orientation.signs box17503_2_gram285_run8 0 0 1 10 (118038431887946) false = box17503_2_gram285_left := by decide +kernel

private def box17503_2_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram285_run8 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram285_right : Option (Grid 11) := box17503_2_gram285_rightRows.map Grid.ofRows
private theorem box17503_2_gram285_right_eq : splitChild? row17503Orientation.signs box17503_2_gram285_run8 0 0 1 10 (118038431887946) true = box17503_2_gram285_right := by decide +kernel

private def box17503_2_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram285_left.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a04280a24092a44281a081a041a980421060844081a041904184a1408184314310))).map Grid.toRows)
private def box17503_2_gram286_run0 : Option (Grid 11) := box17503_2_gram286_run0Rows.map Grid.ofRows
private theorem box17503_2_gram286_run0_eq : (box17503_2_gram285_left.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a04280a24092a44281a081a041a980421060844081a041904184a1408184314310)) = box17503_2_gram286_run0 := by decide +kernel

private def box17503_2_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram286_run0.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a04280a24092a44281a081a041a9804210))).map Grid.toRows)
private def box17503_2_gram286_run8 : Option (Grid 11) := box17503_2_gram286_run8Rows.map Grid.ofRows
private theorem box17503_2_gram286_run8_eq : (box17503_2_gram286_run0.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a04280a24092a44281a081a041a9804210)) = box17503_2_gram286_run8 := by decide +kernel

private def box17503_2_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram286_run8.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a0))).map Grid.toRows)
private def box17503_2_gram286_run16 : Option (Grid 11) := box17503_2_gram286_run16Rows.map Grid.ofRows
private theorem box17503_2_gram286_run16_eq : (box17503_2_gram286_run8.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a0)) = box17503_2_gram286_run16 := by decide +kernel

private def box17503_2_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram286_run16.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a0))).map Grid.toRows)
private def box17503_2_gram286_run24 : Option (Grid 11) := box17503_2_gram286_run24Rows.map Grid.ofRows
private theorem box17503_2_gram286_run24_eq : (box17503_2_gram286_run16.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a0)) = box17503_2_gram286_run24 := by decide +kernel

private def box17503_2_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram286_run24.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281))).map Grid.toRows)
private def box17503_2_gram286_run32 : Option (Grid 11) := box17503_2_gram286_run32Rows.map Grid.ofRows
private theorem box17503_2_gram286_run32_eq : (box17503_2_gram286_run24.bind (run row17503Orientation.signs 8 0x21766194918491a2648282a172a1a281)) = box17503_2_gram286_run32 := by decide +kernel

private theorem box17503_2_gram286_run : box17503_2_gram285_left.bind (run row17503Orientation.signs 40 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a04280a24092a44281a081a041a980421060844081a041904184a1408184314310) = box17503_2_gram286_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a04280a24092a44281a081a041a980421060844081a041904184a1408184314310 box17503_2_gram286_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a04280a24092a44281a081a041a9804210 box17503_2_gram286_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a0 box17503_2_gram286_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a0 box17503_2_gram286_run24_eq (box17503_2_gram286_run32_eq))))

def box17503_2_gram286 : Tree 11 := .close 40 0x21766194918491a2648282a172a1a281218082406420429682a592a4408184a04280a940a240642082a59062408184a04280a24092a44281a081a041a980421060844081a041904184a1408184314310
private theorem box17503_2_gram286_checked : box17503_2_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram285_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram286_run (by decide +kernel)

private def box17503_2_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram285_right.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1))).map Grid.toRows)
private def box17503_2_gram287_run0 : Option (Grid 11) := box17503_2_gram287_run0Rows.map Grid.ofRows
private theorem box17503_2_gram287_run0_eq : (box17503_2_gram285_right.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1)) = box17503_2_gram287_run0 := by decide +kernel

private theorem box17503_2_gram287_run : box17503_2_gram285_right.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1) = box17503_2_gram287_run0 :=
  box17503_2_gram287_run0_eq

private def box17503_2_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram287_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram287_left : Option (Grid 11) := box17503_2_gram287_leftRows.map Grid.ofRows
private theorem box17503_2_gram287_left_eq : splitChild? row17503Orientation.signs box17503_2_gram287_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram287_left := by decide +kernel

private def box17503_2_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram287_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram287_right : Option (Grid 11) := box17503_2_gram287_rightRows.map Grid.ofRows
private theorem box17503_2_gram287_right_eq : splitChild? row17503Orientation.signs box17503_2_gram287_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram287_right := by decide +kernel

private def box17503_2_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram287_left.bind (run row17503Orientation.signs 8 0x4296648282406420429692a46084408184a0a980428064204081a041904184a04280408184a0))).map Grid.toRows)
private def box17503_2_gram288_run0 : Option (Grid 11) := box17503_2_gram288_run0Rows.map Grid.ofRows
private theorem box17503_2_gram288_run0_eq : (box17503_2_gram287_left.bind (run row17503Orientation.signs 8 0x4296648282406420429692a46084408184a0a980428064204081a041904184a04280408184a0)) = box17503_2_gram288_run0 := by decide +kernel

private def box17503_2_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram288_run0.bind (run row17503Orientation.signs 8 0x4296648282406420429692a46084408184a0a9804280))).map Grid.toRows)
private def box17503_2_gram288_run8 : Option (Grid 11) := box17503_2_gram288_run8Rows.map Grid.ofRows
private theorem box17503_2_gram288_run8_eq : (box17503_2_gram288_run0.bind (run row17503Orientation.signs 8 0x4296648282406420429692a46084408184a0a9804280)) = box17503_2_gram288_run8 := by decide +kernel

private def box17503_2_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram288_run8.bind (run row17503Orientation.signs 3 0x429664828240))).map Grid.toRows)
private def box17503_2_gram288_run16 : Option (Grid 11) := box17503_2_gram288_run16Rows.map Grid.ofRows
private theorem box17503_2_gram288_run16_eq : (box17503_2_gram288_run8.bind (run row17503Orientation.signs 3 0x429664828240)) = box17503_2_gram288_run16 := by decide +kernel

private theorem box17503_2_gram288_run : box17503_2_gram287_left.bind (run row17503Orientation.signs 19 0x4296648282406420429692a46084408184a0a980428064204081a041904184a04280408184a0) = box17503_2_gram288_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4296648282406420429692a46084408184a0a980428064204081a041904184a04280408184a0 box17503_2_gram288_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4296648282406420429692a46084408184a0a9804280 box17503_2_gram288_run8_eq (box17503_2_gram288_run16_eq))

def box17503_2_gram288 : Tree 11 := .close 19 0x4296648282406420429692a46084408184a0a980428064204081a041904184a04280408184a0
private theorem box17503_2_gram288_checked : box17503_2_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram287_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram288_run (by decide +kernel)

private theorem box17503_2_gram289_run : box17503_2_gram287_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram287_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram287_right

private def box17503_2_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram287_right 0 0 1 8 (20675557405722) false).map Grid.toRows)
private def box17503_2_gram289_left : Option (Grid 11) := box17503_2_gram289_leftRows.map Grid.ofRows
private theorem box17503_2_gram289_left_eq : splitChild? row17503Orientation.signs box17503_2_gram287_right 0 0 1 8 (20675557405722) false = box17503_2_gram289_left := by decide +kernel

private def box17503_2_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram287_right 0 0 1 8 (20675557405722) true).map Grid.toRows)
private def box17503_2_gram289_right : Option (Grid 11) := box17503_2_gram289_rightRows.map Grid.ofRows
private theorem box17503_2_gram289_right_eq : splitChild? row17503Orientation.signs box17503_2_gram287_right 0 0 1 8 (20675557405722) true = box17503_2_gram289_right := by decide +kernel

private def box17503_2_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram289_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_2_gram290_run0 : Option (Grid 11) := box17503_2_gram290_run0Rows.map Grid.ofRows
private theorem box17503_2_gram290_run0_eq : (box17503_2_gram289_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_2_gram290_run0 := by decide +kernel

private theorem box17503_2_gram290_run : box17503_2_gram289_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_2_gram290_run0 :=
  box17503_2_gram290_run0_eq

def box17503_2_gram290 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_2_gram290_checked : box17503_2_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram289_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram290_run (by decide +kernel)

private def box17503_2_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram289_right.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a0a24050a850a24281a08180312180))).map Grid.toRows)
private def box17503_2_gram291_run0 : Option (Grid 11) := box17503_2_gram291_run0Rows.map Grid.ofRows
private theorem box17503_2_gram291_run0_eq : (box17503_2_gram289_right.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a0a24050a850a24281a08180312180)) = box17503_2_gram291_run0 := by decide +kernel

private def box17503_2_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram291_run0.bind (run row17503Orientation.signs 4 0x1083805282a1a281))).map Grid.toRows)
private def box17503_2_gram291_run8 : Option (Grid 11) := box17503_2_gram291_run8Rows.map Grid.ofRows
private theorem box17503_2_gram291_run8_eq : (box17503_2_gram291_run0.bind (run row17503Orientation.signs 4 0x1083805282a1a281)) = box17503_2_gram291_run8 := by decide +kernel

private theorem box17503_2_gram291_run : box17503_2_gram289_right.bind (run row17503Orientation.signs 12 0x1083805282a1a28182a0a24050a850a24281a08180312180) = box17503_2_gram291_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x1083805282a1a28182a0a24050a850a24281a08180312180 box17503_2_gram291_run0_eq (box17503_2_gram291_run8_eq)

def box17503_2_gram291 : Tree 11 := .close 12 0x1083805282a1a28182a0a24050a850a24281a08180312180
private theorem box17503_2_gram291_checked : box17503_2_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram289_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram291_run (by decide +kernel)

def box17503_2_gram289 : Tree 11 := .split 0 0x0 1 8 (20675557405722) box17503_2_gram290 box17503_2_gram291
private theorem box17503_2_gram289_checked : box17503_2_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram287_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram289_run box17503_2_gram289_left_eq box17503_2_gram289_right_eq box17503_2_gram290_checked box17503_2_gram291_checked

def box17503_2_gram287 : Tree 11 := .split 5 0x42a1a0414210408184a1 8 10 (-169684363381541) box17503_2_gram288 box17503_2_gram289
private theorem box17503_2_gram287_checked : box17503_2_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram285_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram287_run box17503_2_gram287_left_eq box17503_2_gram287_right_eq box17503_2_gram288_checked box17503_2_gram289_checked

def box17503_2_gram285 : Tree 11 := .split 10 0x40818431431040818671612084a1908187312180 1 10 (118038431887946) box17503_2_gram286 box17503_2_gram287
private theorem box17503_2_gram285_checked : box17503_2_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram284_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram285_run box17503_2_gram285_left_eq box17503_2_gram285_right_eq box17503_2_gram286_checked box17503_2_gram287_checked

private def box17503_2_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram284_right.bind (run row17503Orientation.signs 3 0x321021808031))).map Grid.toRows)
private def box17503_2_gram292_run0 : Option (Grid 11) := box17503_2_gram292_run0Rows.map Grid.ofRows
private theorem box17503_2_gram292_run0_eq : (box17503_2_gram284_right.bind (run row17503Orientation.signs 3 0x321021808031)) = box17503_2_gram292_run0 := by decide +kernel

private theorem box17503_2_gram292_run : box17503_2_gram284_right.bind (run row17503Orientation.signs 3 0x321021808031) = box17503_2_gram292_run0 :=
  box17503_2_gram292_run0_eq

private def box17503_2_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram292_run0 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram292_left : Option (Grid 11) := box17503_2_gram292_leftRows.map Grid.ofRows
private theorem box17503_2_gram292_left_eq : splitChild? row17503Orientation.signs box17503_2_gram292_run0 0 0 1 10 (118038431887946) false = box17503_2_gram292_left := by decide +kernel

private def box17503_2_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram292_run0 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram292_right : Option (Grid 11) := box17503_2_gram292_rightRows.map Grid.ofRows
private theorem box17503_2_gram292_right_eq : splitChild? row17503Orientation.signs box17503_2_gram292_run0 0 0 1 10 (118038431887946) true = box17503_2_gram292_right := by decide +kernel

private def box17503_2_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram292_left.bind (run row17503Orientation.signs 7 0xa98042a1a04190414210408184a1))).map Grid.toRows)
private def box17503_2_gram293_run0 : Option (Grid 11) := box17503_2_gram293_run0Rows.map Grid.ofRows
private theorem box17503_2_gram293_run0_eq : (box17503_2_gram292_left.bind (run row17503Orientation.signs 7 0xa98042a1a04190414210408184a1)) = box17503_2_gram293_run0 := by decide +kernel

private theorem box17503_2_gram293_run : box17503_2_gram292_left.bind (run row17503Orientation.signs 7 0xa98042a1a04190414210408184a1) = box17503_2_gram293_run0 :=
  box17503_2_gram293_run0_eq

private def box17503_2_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram293_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram293_left : Option (Grid 11) := box17503_2_gram293_leftRows.map Grid.ofRows
private theorem box17503_2_gram293_left_eq : splitChild? row17503Orientation.signs box17503_2_gram293_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram293_left := by decide +kernel

private def box17503_2_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram293_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram293_right : Option (Grid 11) := box17503_2_gram293_rightRows.map Grid.ofRows
private theorem box17503_2_gram293_right_eq : splitChild? row17503Orientation.signs box17503_2_gram293_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram293_right := by decide +kernel

private def box17503_2_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram293_left.bind (run row17503Orientation.signs 5 0x84a0a0419041408184a0))).map Grid.toRows)
private def box17503_2_gram294_run0 : Option (Grid 11) := box17503_2_gram294_run0Rows.map Grid.ofRows
private theorem box17503_2_gram294_run0_eq : (box17503_2_gram293_left.bind (run row17503Orientation.signs 5 0x84a0a0419041408184a0)) = box17503_2_gram294_run0 := by decide +kernel

private theorem box17503_2_gram294_run : box17503_2_gram293_left.bind (run row17503Orientation.signs 5 0x84a0a0419041408184a0) = box17503_2_gram294_run0 :=
  box17503_2_gram294_run0_eq

private def box17503_2_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram294_run0 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram294_left : Option (Grid 11) := box17503_2_gram294_leftRows.map Grid.ofRows
private theorem box17503_2_gram294_left_eq : splitChild? row17503Orientation.signs box17503_2_gram294_run0 0 0 1 8 (70627492183612) false = box17503_2_gram294_left := by decide +kernel

private def box17503_2_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram294_run0 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram294_right : Option (Grid 11) := box17503_2_gram294_rightRows.map Grid.ofRows
private theorem box17503_2_gram294_right_eq : splitChild? row17503Orientation.signs box17503_2_gram294_run0 0 0 1 8 (70627492183612) true = box17503_2_gram294_right := by decide +kernel

private def box17503_2_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram294_left.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a497a172818231a980428021806420321071a4918474a174814281a081408180312180))).map Grid.toRows)
private def box17503_2_gram295_run0 : Option (Grid 11) := box17503_2_gram295_run0Rows.map Grid.ofRows
private theorem box17503_2_gram295_run0_eq : (box17503_2_gram294_left.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a497a172818231a980428021806420321071a4918474a174814281a081408180312180)) = box17503_2_gram295_run0 := by decide +kernel

private def box17503_2_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram295_run0.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a497a172818231a980428021806420321071a4))).map Grid.toRows)
private def box17503_2_gram295_run8 : Option (Grid 11) := box17503_2_gram295_run8Rows.map Grid.ofRows
private theorem box17503_2_gram295_run8_eq : (box17503_2_gram295_run0.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a497a172818231a980428021806420321071a4)) = box17503_2_gram295_run8 := by decide +kernel

private def box17503_2_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram295_run8.bind (run row17503Orientation.signs 7 0x84204296927682a5a28592a497a1))).map Grid.toRows)
private def box17503_2_gram295_run16 : Option (Grid 11) := box17503_2_gram295_run16Rows.map Grid.ofRows
private theorem box17503_2_gram295_run16_eq : (box17503_2_gram295_run8.bind (run row17503Orientation.signs 7 0x84204296927682a5a28592a497a1)) = box17503_2_gram295_run16 := by decide +kernel

private theorem box17503_2_gram295_run : box17503_2_gram294_left.bind (run row17503Orientation.signs 23 0x84204296927682a5a28592a497a172818231a980428021806420321071a4918474a174814281a081408180312180) = box17503_2_gram295_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x84204296927682a5a28592a497a172818231a980428021806420321071a4918474a174814281a081408180312180 box17503_2_gram295_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x84204296927682a5a28592a497a172818231a980428021806420321071a4 box17503_2_gram295_run8_eq (box17503_2_gram295_run16_eq))

def box17503_2_gram295 : Tree 11 := .close 23 0x84204296927682a5a28592a497a172818231a980428021806420321071a4918474a174814281a081408180312180
private theorem box17503_2_gram295_checked : box17503_2_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram294_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram295_run (by decide +kernel)

private def box17503_2_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram294_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a18231a980218082a5a28571a4918474a17481a08182318031))).map Grid.toRows)
private def box17503_2_gram296_run0 : Option (Grid 11) := box17503_2_gram296_run0Rows.map Grid.ofRows
private theorem box17503_2_gram296_run0_eq : (box17503_2_gram294_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a18231a980218082a5a28571a4918474a17481a08182318031)) = box17503_2_gram296_run0 := by decide +kernel

private def box17503_2_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram296_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a18231a980218082a5))).map Grid.toRows)
private def box17503_2_gram296_run8 : Option (Grid 11) := box17503_2_gram296_run8Rows.map Grid.ofRows
private theorem box17503_2_gram296_run8_eq : (box17503_2_gram296_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a18231a980218082a5)) = box17503_2_gram296_run8 := by decide +kernel

private def box17503_2_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram296_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_2_gram296_run16 : Option (Grid 11) := box17503_2_gram296_run16Rows.map Grid.ofRows
private theorem box17503_2_gram296_run16_eq : (box17503_2_gram296_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_2_gram296_run16 := by decide +kernel

private theorem box17503_2_gram296_run : box17503_2_gram294_right.bind (run row17503Orientation.signs 21 0x21a7219772969276a285976297a192a172a18231a980218082a5a28571a4918474a17481a08182318031) = box17503_2_gram296_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285976297a192a172a18231a980218082a5a28571a4918474a17481a08182318031 box17503_2_gram296_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285976297a192a172a18231a980218082a5 box17503_2_gram296_run8_eq (box17503_2_gram296_run16_eq))

def box17503_2_gram296 : Tree 11 := .close 21 0x21a7219772969276a285976297a192a172a18231a980218082a5a28571a4918474a17481a08182318031
private theorem box17503_2_gram296_checked : box17503_2_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram294_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram296_run (by decide +kernel)

def box17503_2_gram294 : Tree 11 := .split 5 0x84a0a0419041408184a0 1 8 (70627492183612) box17503_2_gram295 box17503_2_gram296
private theorem box17503_2_gram294_checked : box17503_2_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram293_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram294_run box17503_2_gram294_left_eq box17503_2_gram294_right_eq box17503_2_gram295_checked box17503_2_gram296_checked

private def box17503_2_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram293_right.bind (run row17503Orientation.signs 2 0x92a44280))).map Grid.toRows)
private def box17503_2_gram297_run0 : Option (Grid 11) := box17503_2_gram297_run0Rows.map Grid.ofRows
private theorem box17503_2_gram297_run0_eq : (box17503_2_gram293_right.bind (run row17503Orientation.signs 2 0x92a44280)) = box17503_2_gram297_run0 := by decide +kernel

private theorem box17503_2_gram297_run : box17503_2_gram293_right.bind (run row17503Orientation.signs 2 0x92a44280) = box17503_2_gram297_run0 :=
  box17503_2_gram297_run0_eq

private def box17503_2_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram297_run0 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram297_left : Option (Grid 11) := box17503_2_gram297_leftRows.map Grid.ofRows
private theorem box17503_2_gram297_left_eq : splitChild? row17503Orientation.signs box17503_2_gram297_run0 0 0 1 8 (70627492183612) false = box17503_2_gram297_left := by decide +kernel

private def box17503_2_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram297_run0 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram297_right : Option (Grid 11) := box17503_2_gram297_rightRows.map Grid.ofRows
private theorem box17503_2_gram297_right_eq : splitChild? row17503Orientation.signs box17503_2_gram297_run0 0 0 1 8 (70627492183612) true = box17503_2_gram297_right := by decide +kernel

private def box17503_2_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram297_left.bind (run row17503Orientation.signs 8 0x805282a1a281827150a8a08750a287a1a081708187318031))).map Grid.toRows)
private def box17503_2_gram298_run0 : Option (Grid 11) := box17503_2_gram298_run0Rows.map Grid.ofRows
private theorem box17503_2_gram298_run0_eq : (box17503_2_gram297_left.bind (run row17503Orientation.signs 8 0x805282a1a281827150a8a08750a287a1a081708187318031)) = box17503_2_gram298_run0 := by decide +kernel

private def box17503_2_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram298_run0.bind (run row17503Orientation.signs 4 0x805282a1a2818271))).map Grid.toRows)
private def box17503_2_gram298_run8 : Option (Grid 11) := box17503_2_gram298_run8Rows.map Grid.ofRows
private theorem box17503_2_gram298_run8_eq : (box17503_2_gram298_run0.bind (run row17503Orientation.signs 4 0x805282a1a2818271)) = box17503_2_gram298_run8 := by decide +kernel

private theorem box17503_2_gram298_run : box17503_2_gram297_left.bind (run row17503Orientation.signs 12 0x805282a1a281827150a8a08750a287a1a081708187318031) = box17503_2_gram298_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x805282a1a281827150a8a08750a287a1a081708187318031 box17503_2_gram298_run0_eq (box17503_2_gram298_run8_eq)

def box17503_2_gram298 : Tree 11 := .close 12 0x805282a1a281827150a8a08750a287a1a081708187318031
private theorem box17503_2_gram298_checked : box17503_2_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram297_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram298_run (by decide +kernel)

private def box17503_2_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram297_right.bind (run row17503Orientation.signs 8 0x21a772969276a28572a1928182a0a2802180a285a08182318031))).map Grid.toRows)
private def box17503_2_gram299_run0 : Option (Grid 11) := box17503_2_gram299_run0Rows.map Grid.ofRows
private theorem box17503_2_gram299_run0_eq : (box17503_2_gram297_right.bind (run row17503Orientation.signs 8 0x21a772969276a28572a1928182a0a2802180a285a08182318031)) = box17503_2_gram299_run0 := by decide +kernel

private def box17503_2_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram299_run0.bind (run row17503Orientation.signs 5 0x21a772969276a28572a1))).map Grid.toRows)
private def box17503_2_gram299_run8 : Option (Grid 11) := box17503_2_gram299_run8Rows.map Grid.ofRows
private theorem box17503_2_gram299_run8_eq : (box17503_2_gram299_run0.bind (run row17503Orientation.signs 5 0x21a772969276a28572a1)) = box17503_2_gram299_run8 := by decide +kernel

private theorem box17503_2_gram299_run : box17503_2_gram297_right.bind (run row17503Orientation.signs 13 0x21a772969276a28572a1928182a0a2802180a285a08182318031) = box17503_2_gram299_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a772969276a28572a1928182a0a2802180a285a08182318031 box17503_2_gram299_run0_eq (box17503_2_gram299_run8_eq)

def box17503_2_gram299 : Tree 11 := .close 13 0x21a772969276a28572a1928182a0a2802180a285a08182318031
private theorem box17503_2_gram299_checked : box17503_2_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram297_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram299_run (by decide +kernel)

def box17503_2_gram297 : Tree 11 := .split 2 0x92a44280 1 8 (70627492183612) box17503_2_gram298 box17503_2_gram299
private theorem box17503_2_gram297_checked : box17503_2_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram293_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram297_run box17503_2_gram297_left_eq box17503_2_gram297_right_eq box17503_2_gram298_checked box17503_2_gram299_checked

def box17503_2_gram293 : Tree 11 := .split 7 0xa98042a1a04190414210408184a1 8 10 (-169684363381541) box17503_2_gram294 box17503_2_gram297
private theorem box17503_2_gram293_checked : box17503_2_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram292_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram293_run box17503_2_gram293_left_eq box17503_2_gram293_right_eq box17503_2_gram294_checked box17503_2_gram297_checked

private def box17503_2_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram292_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1))).map Grid.toRows)
private def box17503_2_gram300_run0 : Option (Grid 11) := box17503_2_gram300_run0Rows.map Grid.ofRows
private theorem box17503_2_gram300_run0_eq : (box17503_2_gram292_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1)) = box17503_2_gram300_run0 := by decide +kernel

private theorem box17503_2_gram300_run : box17503_2_gram292_right.bind (run row17503Orientation.signs 5 0x42a14210408191a484a1) = box17503_2_gram300_run0 :=
  box17503_2_gram300_run0_eq

private def box17503_2_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram300_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram300_left : Option (Grid 11) := box17503_2_gram300_leftRows.map Grid.ofRows
private theorem box17503_2_gram300_left_eq : splitChild? row17503Orientation.signs box17503_2_gram300_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram300_left := by decide +kernel

private def box17503_2_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram300_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram300_right : Option (Grid 11) := box17503_2_gram300_rightRows.map Grid.ofRows
private theorem box17503_2_gram300_right_eq : splitChild? row17503Orientation.signs box17503_2_gram300_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram300_right := by decide +kernel

private def box17503_2_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram300_left.bind (run row17503Orientation.signs 3 0xa041904184a1))).map Grid.toRows)
private def box17503_2_gram301_run0 : Option (Grid 11) := box17503_2_gram301_run0Rows.map Grid.ofRows
private theorem box17503_2_gram301_run0_eq : (box17503_2_gram300_left.bind (run row17503Orientation.signs 3 0xa041904184a1)) = box17503_2_gram301_run0 := by decide +kernel

private theorem box17503_2_gram301_run : box17503_2_gram300_left.bind (run row17503Orientation.signs 3 0xa041904184a1) = box17503_2_gram301_run0 :=
  box17503_2_gram301_run0_eq

private def box17503_2_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram301_run0 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram301_left : Option (Grid 11) := box17503_2_gram301_leftRows.map Grid.ofRows
private theorem box17503_2_gram301_left_eq : splitChild? row17503Orientation.signs box17503_2_gram301_run0 0 0 1 8 (70627492183612) false = box17503_2_gram301_left := by decide +kernel

private def box17503_2_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram301_run0 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram301_right : Option (Grid 11) := box17503_2_gram301_rightRows.map Grid.ofRows
private theorem box17503_2_gram301_right_eq : splitChild? row17503Orientation.signs box17503_2_gram301_run0 0 0 1 8 (70627492183612) true = box17503_2_gram301_right := by decide +kernel

private def box17503_2_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram301_left.bind (run row17503Orientation.signs 8 0x64926482829192818671872121808240842064207296429682a5a28592a46194918440818231a980428021806420321084a14281408180312180))).map Grid.toRows)
private def box17503_2_gram302_run0 : Option (Grid 11) := box17503_2_gram302_run0Rows.map Grid.ofRows
private theorem box17503_2_gram302_run0_eq : (box17503_2_gram301_left.bind (run row17503Orientation.signs 8 0x64926482829192818671872121808240842064207296429682a5a28592a46194918440818231a980428021806420321084a14281408180312180)) = box17503_2_gram302_run0 := by decide +kernel

private def box17503_2_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram302_run0.bind (run row17503Orientation.signs 8 0x64926482829192818671872121808240842064207296429682a5a28592a46194918440818231a9804280))).map Grid.toRows)
private def box17503_2_gram302_run8 : Option (Grid 11) := box17503_2_gram302_run8Rows.map Grid.ofRows
private theorem box17503_2_gram302_run8_eq : (box17503_2_gram302_run0.bind (run row17503Orientation.signs 8 0x64926482829192818671872121808240842064207296429682a5a28592a46194918440818231a9804280)) = box17503_2_gram302_run8 := by decide +kernel

private def box17503_2_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram302_run8.bind (run row17503Orientation.signs 8 0x64926482829192818671872121808240842064207296429682a5))).map Grid.toRows)
private def box17503_2_gram302_run16 : Option (Grid 11) := box17503_2_gram302_run16Rows.map Grid.ofRows
private theorem box17503_2_gram302_run16_eq : (box17503_2_gram302_run8.bind (run row17503Orientation.signs 8 0x64926482829192818671872121808240842064207296429682a5)) = box17503_2_gram302_run16 := by decide +kernel

private def box17503_2_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram302_run16.bind (run row17503Orientation.signs 5 0x64926482829192818671))).map Grid.toRows)
private def box17503_2_gram302_run24 : Option (Grid 11) := box17503_2_gram302_run24Rows.map Grid.ofRows
private theorem box17503_2_gram302_run24_eq : (box17503_2_gram302_run16.bind (run row17503Orientation.signs 5 0x64926482829192818671)) = box17503_2_gram302_run24 := by decide +kernel

private theorem box17503_2_gram302_run : box17503_2_gram301_left.bind (run row17503Orientation.signs 29 0x64926482829192818671872121808240842064207296429682a5a28592a46194918440818231a980428021806420321084a14281408180312180) = box17503_2_gram302_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x64926482829192818671872121808240842064207296429682a5a28592a46194918440818231a980428021806420321084a14281408180312180 box17503_2_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x64926482829192818671872121808240842064207296429682a5a28592a46194918440818231a9804280 box17503_2_gram302_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x64926482829192818671872121808240842064207296429682a5 box17503_2_gram302_run16_eq (box17503_2_gram302_run24_eq)))

def box17503_2_gram302 : Tree 11 := .close 29 0x64926482829192818671872121808240842064207296429682a5a28592a46194918440818231a980428021806420321084a14281408180312180
private theorem box17503_2_gram302_checked : box17503_2_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram301_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram302_run (by decide +kernel)

private def box17503_2_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram301_right.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a18231218091a882a5a28584a1a981408182318031))).map Grid.toRows)
private def box17503_2_gram303_run0 : Option (Grid 11) := box17503_2_gram303_run0Rows.map Grid.ofRows
private theorem box17503_2_gram303_run0_eq : (box17503_2_gram301_right.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a18231218091a882a5a28584a1a981408182318031)) = box17503_2_gram303_run0 := by decide +kernel

private def box17503_2_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram303_run0.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a182312180))).map Grid.toRows)
private def box17503_2_gram303_run8 : Option (Grid 11) := box17503_2_gram303_run8Rows.map Grid.ofRows
private theorem box17503_2_gram303_run8_eq : (box17503_2_gram303_run0.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a182312180)) = box17503_2_gram303_run8 := by decide +kernel

private theorem box17503_2_gram303_run : box17503_2_gram301_right.bind (run row17503Orientation.signs 16 0x862082a5a2856084869292a18231218091a882a5a28584a1a981408182318031) = box17503_2_gram303_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x862082a5a2856084869292a18231218091a882a5a28584a1a981408182318031 box17503_2_gram303_run0_eq (box17503_2_gram303_run8_eq)

def box17503_2_gram303 : Tree 11 := .close 16 0x862082a5a2856084869292a18231218091a882a5a28584a1a981408182318031
private theorem box17503_2_gram303_checked : box17503_2_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram301_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram303_run (by decide +kernel)

def box17503_2_gram301 : Tree 11 := .split 3 0xa041904184a1 1 8 (70627492183612) box17503_2_gram302 box17503_2_gram303
private theorem box17503_2_gram301_checked : box17503_2_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram300_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram301_run box17503_2_gram301_left_eq box17503_2_gram301_right_eq box17503_2_gram302_checked box17503_2_gram303_checked

private theorem box17503_2_gram304_run : box17503_2_gram300_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram300_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram300_right

private def box17503_2_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram300_right 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram304_left : Option (Grid 11) := box17503_2_gram304_leftRows.map Grid.ofRows
private theorem box17503_2_gram304_left_eq : splitChild? row17503Orientation.signs box17503_2_gram300_right 0 0 1 8 (70627492183612) false = box17503_2_gram304_left := by decide +kernel

private def box17503_2_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram300_right 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram304_right : Option (Grid 11) := box17503_2_gram304_rightRows.map Grid.ofRows
private theorem box17503_2_gram304_right_eq : splitChild? row17503Orientation.signs box17503_2_gram300_right 0 0 1 8 (70627492183612) true = box17503_2_gram304_right := by decide +kernel

private def box17503_2_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram304_left.bind (run row17503Orientation.signs 8 0x809490a2a0829052a2819281408184a082a0a980958050a8a285a0819081a0419041823121803210408180312180))).map Grid.toRows)
private def box17503_2_gram305_run0 : Option (Grid 11) := box17503_2_gram305_run0Rows.map Grid.ofRows
private theorem box17503_2_gram305_run0_eq : (box17503_2_gram304_left.bind (run row17503Orientation.signs 8 0x809490a2a0829052a2819281408184a082a0a980958050a8a285a0819081a0419041823121803210408180312180)) = box17503_2_gram305_run0 := by decide +kernel

private def box17503_2_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram305_run0.bind (run row17503Orientation.signs 8 0x809490a2a0829052a2819281408184a082a0a980958050a8a285a0819081))).map Grid.toRows)
private def box17503_2_gram305_run8 : Option (Grid 11) := box17503_2_gram305_run8Rows.map Grid.ofRows
private theorem box17503_2_gram305_run8_eq : (box17503_2_gram305_run0.bind (run row17503Orientation.signs 8 0x809490a2a0829052a2819281408184a082a0a980958050a8a285a0819081)) = box17503_2_gram305_run8 := by decide +kernel

private def box17503_2_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram305_run8.bind (run row17503Orientation.signs 7 0x809490a2a0829052a28192814081))).map Grid.toRows)
private def box17503_2_gram305_run16 : Option (Grid 11) := box17503_2_gram305_run16Rows.map Grid.ofRows
private theorem box17503_2_gram305_run16_eq : (box17503_2_gram305_run8.bind (run row17503Orientation.signs 7 0x809490a2a0829052a28192814081)) = box17503_2_gram305_run16 := by decide +kernel

private theorem box17503_2_gram305_run : box17503_2_gram304_left.bind (run row17503Orientation.signs 23 0x809490a2a0829052a2819281408184a082a0a980958050a8a285a0819081a0419041823121803210408180312180) = box17503_2_gram305_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2a0829052a2819281408184a082a0a980958050a8a285a0819081a0419041823121803210408180312180 box17503_2_gram305_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2a0829052a2819281408184a082a0a980958050a8a285a0819081 box17503_2_gram305_run8_eq (box17503_2_gram305_run16_eq))

def box17503_2_gram305 : Tree 11 := .close 23 0x809490a2a0829052a2819281408184a082a0a980958050a8a285a0819081a0419041823121803210408180312180
private theorem box17503_2_gram305_checked : box17503_2_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram304_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram305_run (by decide +kernel)

private def box17503_2_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram304_right.bind (run row17503Orientation.signs 8 0xa852a2718271726121806120729682a5a285619491a292818231a980218064203210a28590a4a08282314280218082a5a28584a1a981a081408182318031))).map Grid.toRows)
private def box17503_2_gram306_run0 : Option (Grid 11) := box17503_2_gram306_run0Rows.map Grid.ofRows
private theorem box17503_2_gram306_run0_eq : (box17503_2_gram304_right.bind (run row17503Orientation.signs 8 0xa852a2718271726121806120729682a5a285619491a292818231a980218064203210a28590a4a08282314280218082a5a28584a1a981a081408182318031)) = box17503_2_gram306_run0 := by decide +kernel

private def box17503_2_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram306_run0.bind (run row17503Orientation.signs 8 0xa852a2718271726121806120729682a5a285619491a292818231a980218064203210a28590a4a082823142802180))).map Grid.toRows)
private def box17503_2_gram306_run8 : Option (Grid 11) := box17503_2_gram306_run8Rows.map Grid.ofRows
private theorem box17503_2_gram306_run8_eq : (box17503_2_gram306_run0.bind (run row17503Orientation.signs 8 0xa852a2718271726121806120729682a5a285619491a292818231a980218064203210a28590a4a082823142802180)) = box17503_2_gram306_run8 := by decide +kernel

private def box17503_2_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram306_run8.bind (run row17503Orientation.signs 8 0xa852a2718271726121806120729682a5a285619491a292818231a9802180))).map Grid.toRows)
private def box17503_2_gram306_run16 : Option (Grid 11) := box17503_2_gram306_run16Rows.map Grid.ofRows
private theorem box17503_2_gram306_run16_eq : (box17503_2_gram306_run8.bind (run row17503Orientation.signs 8 0xa852a2718271726121806120729682a5a285619491a292818231a9802180)) = box17503_2_gram306_run16 := by decide +kernel

private def box17503_2_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram306_run16.bind (run row17503Orientation.signs 7 0xa852a27182717261218061207296))).map Grid.toRows)
private def box17503_2_gram306_run24 : Option (Grid 11) := box17503_2_gram306_run24Rows.map Grid.ofRows
private theorem box17503_2_gram306_run24_eq : (box17503_2_gram306_run16.bind (run row17503Orientation.signs 7 0xa852a27182717261218061207296)) = box17503_2_gram306_run24 := by decide +kernel

private theorem box17503_2_gram306_run : box17503_2_gram304_right.bind (run row17503Orientation.signs 31 0xa852a2718271726121806120729682a5a285619491a292818231a980218064203210a28590a4a08282314280218082a5a28584a1a981a081408182318031) = box17503_2_gram306_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa852a2718271726121806120729682a5a285619491a292818231a980218064203210a28590a4a08282314280218082a5a28584a1a981a081408182318031 box17503_2_gram306_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa852a2718271726121806120729682a5a285619491a292818231a980218064203210a28590a4a082823142802180 box17503_2_gram306_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa852a2718271726121806120729682a5a285619491a292818231a9802180 box17503_2_gram306_run16_eq (box17503_2_gram306_run24_eq)))

def box17503_2_gram306 : Tree 11 := .close 31 0xa852a2718271726121806120729682a5a285619491a292818231a980218064203210a28590a4a08282314280218082a5a28584a1a981a081408182318031
private theorem box17503_2_gram306_checked : box17503_2_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram304_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram306_run (by decide +kernel)

def box17503_2_gram304 : Tree 11 := .split 0 0x0 1 8 (70627492183612) box17503_2_gram305 box17503_2_gram306
private theorem box17503_2_gram304_checked : box17503_2_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram300_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram304_run box17503_2_gram304_left_eq box17503_2_gram304_right_eq box17503_2_gram305_checked box17503_2_gram306_checked

def box17503_2_gram300 : Tree 11 := .split 5 0x42a14210408191a484a1 8 10 (-169684363381541) box17503_2_gram301 box17503_2_gram304
private theorem box17503_2_gram300_checked : box17503_2_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram292_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram300_run box17503_2_gram300_left_eq box17503_2_gram300_right_eq box17503_2_gram301_checked box17503_2_gram304_checked

def box17503_2_gram292 : Tree 11 := .split 3 0x321021808031 1 10 (118038431887946) box17503_2_gram293 box17503_2_gram300
private theorem box17503_2_gram292_checked : box17503_2_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram284_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram292_run box17503_2_gram292_left_eq box17503_2_gram292_right_eq box17503_2_gram293_checked box17503_2_gram300_checked

def box17503_2_gram284 : Tree 11 := .split 8 0x82a5a28582a5a28582a5a28582a5a285 1 8 (45651524794667) box17503_2_gram285 box17503_2_gram292
private theorem box17503_2_gram284_checked : box17503_2_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram283_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram284_run box17503_2_gram284_left_eq box17503_2_gram284_right_eq box17503_2_gram285_checked box17503_2_gram292_checked

private theorem box17503_2_gram307_run : box17503_2_gram283_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram283_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram283_right

private def box17503_2_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram283_right 0 0 1 8 (45651524794667) false).map Grid.toRows)
private def box17503_2_gram307_left : Option (Grid 11) := box17503_2_gram307_leftRows.map Grid.ofRows
private theorem box17503_2_gram307_left_eq : splitChild? row17503Orientation.signs box17503_2_gram283_right 0 0 1 8 (45651524794667) false = box17503_2_gram307_left := by decide +kernel

private def box17503_2_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram283_right 0 0 1 8 (45651524794667) true).map Grid.toRows)
private def box17503_2_gram307_right : Option (Grid 11) := box17503_2_gram307_rightRows.map Grid.ofRows
private theorem box17503_2_gram307_right_eq : splitChild? row17503Orientation.signs box17503_2_gram283_right 0 0 1 8 (45651524794667) true = box17503_2_gram307_right := by decide +kernel

private def box17503_2_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram307_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731))).map Grid.toRows)
private def box17503_2_gram308_run0 : Option (Grid 11) := box17503_2_gram308_run0Rows.map Grid.ofRows
private theorem box17503_2_gram308_run0_eq : (box17503_2_gram307_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731)) = box17503_2_gram308_run0 := by decide +kernel

private theorem box17503_2_gram308_run : box17503_2_gram307_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731) = box17503_2_gram308_run0 :=
  box17503_2_gram308_run0_eq

def box17503_2_gram308 : Tree 11 := .close 4 0x81a787a1a8718731
private theorem box17503_2_gram308_checked : box17503_2_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram307_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram308_run (by decide +kernel)

private def box17503_2_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram307_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram309_run0 : Option (Grid 11) := box17503_2_gram309_run0Rows.map Grid.ofRows
private theorem box17503_2_gram309_run0_eq : (box17503_2_gram307_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram309_run0 := by decide +kernel

private theorem box17503_2_gram309_run : box17503_2_gram307_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram309_run0 :=
  box17503_2_gram309_run0_eq

private def box17503_2_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram309_run0 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram309_left : Option (Grid 11) := box17503_2_gram309_leftRows.map Grid.ofRows
private theorem box17503_2_gram309_left_eq : splitChild? row17503Orientation.signs box17503_2_gram309_run0 0 0 1 10 (118038431887946) false = box17503_2_gram309_left := by decide +kernel

private def box17503_2_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram309_run0 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram309_right : Option (Grid 11) := box17503_2_gram309_rightRows.map Grid.ofRows
private theorem box17503_2_gram309_right_eq : splitChild? row17503Orientation.signs box17503_2_gram309_run0 0 0 1 10 (118038431887946) true = box17503_2_gram309_right := by decide +kernel

private def box17503_2_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram309_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_2_gram310_run0 : Option (Grid 11) := box17503_2_gram310_run0Rows.map Grid.ofRows
private theorem box17503_2_gram310_run0_eq : (box17503_2_gram309_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_2_gram310_run0 := by decide +kernel

private theorem box17503_2_gram310_run : box17503_2_gram309_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_2_gram310_run0 :=
  box17503_2_gram310_run0_eq

private def box17503_2_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram310_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram310_left : Option (Grid 11) := box17503_2_gram310_leftRows.map Grid.ofRows
private theorem box17503_2_gram310_left_eq : splitChild? row17503Orientation.signs box17503_2_gram310_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram310_left := by decide +kernel

private def box17503_2_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram310_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram310_right : Option (Grid 11) := box17503_2_gram310_rightRows.map Grid.ofRows
private theorem box17503_2_gram310_right_eq : splitChild? row17503Orientation.signs box17503_2_gram310_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram310_right := by decide +kernel

private def box17503_2_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram310_left.bind (run row17503Orientation.signs 4 0x408184a082a5a081))).map Grid.toRows)
private def box17503_2_gram311_run0 : Option (Grid 11) := box17503_2_gram311_run0Rows.map Grid.ofRows
private theorem box17503_2_gram311_run0_eq : (box17503_2_gram310_left.bind (run row17503Orientation.signs 4 0x408184a082a5a081)) = box17503_2_gram311_run0 := by decide +kernel

private theorem box17503_2_gram311_run : box17503_2_gram310_left.bind (run row17503Orientation.signs 4 0x408184a082a5a081) = box17503_2_gram311_run0 :=
  box17503_2_gram311_run0_eq

private def box17503_2_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram311_run0 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram311_left : Option (Grid 11) := box17503_2_gram311_leftRows.map Grid.ofRows
private theorem box17503_2_gram311_left_eq : splitChild? row17503Orientation.signs box17503_2_gram311_run0 0 0 1 8 (70627492183612) false = box17503_2_gram311_left := by decide +kernel

private def box17503_2_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram311_run0 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram311_right : Option (Grid 11) := box17503_2_gram311_rightRows.map Grid.ofRows
private theorem box17503_2_gram311_right_eq : splitChild? row17503Orientation.signs box17503_2_gram311_run0 0 0 1 8 (70627492183612) true = box17503_2_gram311_right := by decide +kernel

private def box17503_2_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram311_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_2_gram312_run0 : Option (Grid 11) := box17503_2_gram312_run0Rows.map Grid.ofRows
private theorem box17503_2_gram312_run0_eq : (box17503_2_gram311_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_2_gram312_run0 := by decide +kernel

private theorem box17503_2_gram312_run : box17503_2_gram311_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_2_gram312_run0 :=
  box17503_2_gram312_run0_eq

def box17503_2_gram312 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_2_gram312_checked : box17503_2_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram311_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram312_run (by decide +kernel)

private def box17503_2_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram311_right.bind (run row17503Orientation.signs 8 0x812082102198918482a19281a2419241823184a04280421032109184408184a021804081803184a0))).map Grid.toRows)
private def box17503_2_gram313_run0 : Option (Grid 11) := box17503_2_gram313_run0Rows.map Grid.ofRows
private theorem box17503_2_gram313_run0_eq : (box17503_2_gram311_right.bind (run row17503Orientation.signs 8 0x812082102198918482a19281a2419241823184a04280421032109184408184a021804081803184a0)) = box17503_2_gram313_run0 := by decide +kernel

private def box17503_2_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram313_run0.bind (run row17503Orientation.signs 8 0x812082102198918482a19281a2419241823184a042804210))).map Grid.toRows)
private def box17503_2_gram313_run8 : Option (Grid 11) := box17503_2_gram313_run8Rows.map Grid.ofRows
private theorem box17503_2_gram313_run8_eq : (box17503_2_gram313_run0.bind (run row17503Orientation.signs 8 0x812082102198918482a19281a2419241823184a042804210)) = box17503_2_gram313_run8 := by decide +kernel

private def box17503_2_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram313_run8.bind (run row17503Orientation.signs 4 0x8120821021989184))).map Grid.toRows)
private def box17503_2_gram313_run16 : Option (Grid 11) := box17503_2_gram313_run16Rows.map Grid.ofRows
private theorem box17503_2_gram313_run16_eq : (box17503_2_gram313_run8.bind (run row17503Orientation.signs 4 0x8120821021989184)) = box17503_2_gram313_run16 := by decide +kernel

private theorem box17503_2_gram313_run : box17503_2_gram311_right.bind (run row17503Orientation.signs 20 0x812082102198918482a19281a2419241823184a04280421032109184408184a021804081803184a0) = box17503_2_gram313_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x812082102198918482a19281a2419241823184a04280421032109184408184a021804081803184a0 box17503_2_gram313_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x812082102198918482a19281a2419241823184a042804210 box17503_2_gram313_run8_eq (box17503_2_gram313_run16_eq))

def box17503_2_gram313 : Tree 11 := .close 20 0x812082102198918482a19281a2419241823184a04280421032109184408184a021804081803184a0
private theorem box17503_2_gram313_checked : box17503_2_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram311_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram313_run (by decide +kernel)

def box17503_2_gram311 : Tree 11 := .split 4 0x408184a082a5a081 1 8 (70627492183612) box17503_2_gram312 box17503_2_gram313
private theorem box17503_2_gram311_checked : box17503_2_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram310_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram311_run box17503_2_gram311_left_eq box17503_2_gram311_right_eq box17503_2_gram312_checked box17503_2_gram313_checked

private theorem box17503_2_gram314_run : box17503_2_gram310_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram310_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram310_right

private def box17503_2_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram310_right 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram314_left : Option (Grid 11) := box17503_2_gram314_leftRows.map Grid.ofRows
private theorem box17503_2_gram314_left_eq : splitChild? row17503Orientation.signs box17503_2_gram310_right 0 0 1 8 (70627492183612) false = box17503_2_gram314_left := by decide +kernel

private def box17503_2_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram310_right 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram314_right : Option (Grid 11) := box17503_2_gram314_rightRows.map Grid.ofRows
private theorem box17503_2_gram314_right_eq : splitChild? row17503Orientation.signs box17503_2_gram310_right 0 0 1 8 (70627492183612) true = box17503_2_gram314_right := by decide +kernel

private def box17503_2_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram314_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_2_gram315_run0 : Option (Grid 11) := box17503_2_gram315_run0Rows.map Grid.ofRows
private theorem box17503_2_gram315_run0_eq : (box17503_2_gram314_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_2_gram315_run0 := by decide +kernel

private theorem box17503_2_gram315_run : box17503_2_gram314_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_2_gram315_run0 :=
  box17503_2_gram315_run0_eq

def box17503_2_gram315 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_2_gram315_checked : box17503_2_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram314_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram315_run (by decide +kernel)

private def box17503_2_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram314_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_2_gram316_run0 : Option (Grid 11) := box17503_2_gram316_run0Rows.map Grid.ofRows
private theorem box17503_2_gram316_run0_eq : (box17503_2_gram314_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_2_gram316_run0 := by decide +kernel

private theorem box17503_2_gram316_run : box17503_2_gram314_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_2_gram316_run0 :=
  box17503_2_gram316_run0_eq

def box17503_2_gram316 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_2_gram316_checked : box17503_2_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram314_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram316_run (by decide +kernel)

def box17503_2_gram314 : Tree 11 := .split 0 0x0 1 8 (70627492183612) box17503_2_gram315 box17503_2_gram316
private theorem box17503_2_gram314_checked : box17503_2_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram310_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram314_run box17503_2_gram314_left_eq box17503_2_gram314_right_eq box17503_2_gram315_checked box17503_2_gram316_checked

def box17503_2_gram310 : Tree 11 := .split 3 0xa041408184a1 8 10 (-118038431887948) box17503_2_gram311 box17503_2_gram314
private theorem box17503_2_gram310_checked : box17503_2_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram309_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram310_run box17503_2_gram310_left_eq box17503_2_gram310_right_eq box17503_2_gram311_checked box17503_2_gram314_checked

private def box17503_2_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram309_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_2_gram317_run0 : Option (Grid 11) := box17503_2_gram317_run0Rows.map Grid.ofRows
private theorem box17503_2_gram317_run0_eq : (box17503_2_gram309_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_2_gram317_run0 := by decide +kernel

private theorem box17503_2_gram317_run : box17503_2_gram309_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_2_gram317_run0 :=
  box17503_2_gram317_run0_eq

private def box17503_2_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram317_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram317_left : Option (Grid 11) := box17503_2_gram317_leftRows.map Grid.ofRows
private theorem box17503_2_gram317_left_eq : splitChild? row17503Orientation.signs box17503_2_gram317_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram317_left := by decide +kernel

private def box17503_2_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram317_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram317_right : Option (Grid 11) := box17503_2_gram317_rightRows.map Grid.ofRows
private theorem box17503_2_gram317_right_eq : splitChild? row17503Orientation.signs box17503_2_gram317_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram317_right := by decide +kernel

private def box17503_2_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram317_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1))).map Grid.toRows)
private def box17503_2_gram318_run0 : Option (Grid 11) := box17503_2_gram318_run0Rows.map Grid.ofRows
private theorem box17503_2_gram318_run0_eq : (box17503_2_gram317_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1)) = box17503_2_gram318_run0 := by decide +kernel

private theorem box17503_2_gram318_run : box17503_2_gram317_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1) = box17503_2_gram318_run0 :=
  box17503_2_gram318_run0_eq

private def box17503_2_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram318_run0 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram318_left : Option (Grid 11) := box17503_2_gram318_leftRows.map Grid.ofRows
private theorem box17503_2_gram318_left_eq : splitChild? row17503Orientation.signs box17503_2_gram318_run0 0 0 1 8 (70627492183612) false = box17503_2_gram318_left := by decide +kernel

private def box17503_2_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram318_run0 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram318_right : Option (Grid 11) := box17503_2_gram318_rightRows.map Grid.ofRows
private theorem box17503_2_gram318_right_eq : splitChild? row17503Orientation.signs box17503_2_gram318_run0 0 0 1 8 (70627492183612) true = box17503_2_gram318_right := by decide +kernel

private def box17503_2_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram318_left.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180a940821021a8a28592a49184908482549062605242814081904184a0a9802180421050a8a081408180312180))).map Grid.toRows)
private def box17503_2_gram319_run0 : Option (Grid 11) := box17503_2_gram319_run0Rows.map Grid.ofRows
private theorem box17503_2_gram319_run0_eq : (box17503_2_gram318_left.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180a940821021a8a28592a49184908482549062605242814081904184a0a9802180421050a8a081408180312180)) = box17503_2_gram319_run0 := by decide +kernel

private def box17503_2_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram319_run0.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180a940821021a8a28592a49184908482549062605242814081904184a0))).map Grid.toRows)
private def box17503_2_gram319_run8 : Option (Grid 11) := box17503_2_gram319_run8Rows.map Grid.ofRows
private theorem box17503_2_gram319_run8_eq : (box17503_2_gram319_run0.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180a940821021a8a28592a49184908482549062605242814081904184a0)) = box17503_2_gram319_run8 := by decide +kernel

private def box17503_2_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram319_run8.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180a940821021a8a28592a49184))).map Grid.toRows)
private def box17503_2_gram319_run16 : Option (Grid 11) := box17503_2_gram319_run16Rows.map Grid.ofRows
private theorem box17503_2_gram319_run16_eq : (box17503_2_gram319_run8.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180a940821021a8a28592a49184)) = box17503_2_gram319_run16 := by decide +kernel

private def box17503_2_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram319_run16.bind (run row17503Orientation.signs 3 0x982192a082a0))).map Grid.toRows)
private def box17503_2_gram319_run24 : Option (Grid 11) := box17503_2_gram319_run24Rows.map Grid.ofRows
private theorem box17503_2_gram319_run24_eq : (box17503_2_gram319_run16.bind (run row17503Orientation.signs 3 0x982192a082a0)) = box17503_2_gram319_run24 := by decide +kernel

private theorem box17503_2_gram319_run : box17503_2_gram318_left.bind (run row17503Orientation.signs 27 0x982192a082a0a2802180a940821021a8a28592a49184908482549062605242814081904184a0a9802180421050a8a081408180312180) = box17503_2_gram319_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x982192a082a0a2802180a940821021a8a28592a49184908482549062605242814081904184a0a9802180421050a8a081408180312180 box17503_2_gram319_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x982192a082a0a2802180a940821021a8a28592a49184908482549062605242814081904184a0 box17503_2_gram319_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x982192a082a0a2802180a940821021a8a28592a49184 box17503_2_gram319_run16_eq (box17503_2_gram319_run24_eq)))

def box17503_2_gram319 : Tree 11 := .close 27 0x982192a082a0a2802180a940821021a8a28592a49184908482549062605242814081904184a0a9802180421050a8a081408180312180
private theorem box17503_2_gram319_checked : box17503_2_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram318_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram319_run (by decide +kernel)

private def box17503_2_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram318_right.bind (run row17503Orientation.signs 8 0x8064869260929082906292819081904182a0a280a28592a491844281823184a0a98042103210a0814081a0419041218084a140818031))).map Grid.toRows)
private def box17503_2_gram320_run0 : Option (Grid 11) := box17503_2_gram320_run0Rows.map Grid.ofRows
private theorem box17503_2_gram320_run0_eq : (box17503_2_gram318_right.bind (run row17503Orientation.signs 8 0x8064869260929082906292819081904182a0a280a28592a491844281823184a0a98042103210a0814081a0419041218084a140818031)) = box17503_2_gram320_run0 := by decide +kernel

private def box17503_2_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram320_run0.bind (run row17503Orientation.signs 8 0x8064869260929082906292819081904182a0a280a28592a491844281823184a0a98042103210))).map Grid.toRows)
private def box17503_2_gram320_run8 : Option (Grid 11) := box17503_2_gram320_run8Rows.map Grid.ofRows
private theorem box17503_2_gram320_run8_eq : (box17503_2_gram320_run0.bind (run row17503Orientation.signs 8 0x8064869260929082906292819081904182a0a280a28592a491844281823184a0a98042103210)) = box17503_2_gram320_run8 := by decide +kernel

private def box17503_2_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram320_run8.bind (run row17503Orientation.signs 8 0x8064869260929082906292819081904182a0a280a285))).map Grid.toRows)
private def box17503_2_gram320_run16 : Option (Grid 11) := box17503_2_gram320_run16Rows.map Grid.ofRows
private theorem box17503_2_gram320_run16_eq : (box17503_2_gram320_run8.bind (run row17503Orientation.signs 8 0x8064869260929082906292819081904182a0a280a285)) = box17503_2_gram320_run16 := by decide +kernel

private def box17503_2_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram320_run16.bind (run row17503Orientation.signs 3 0x806486926092))).map Grid.toRows)
private def box17503_2_gram320_run24 : Option (Grid 11) := box17503_2_gram320_run24Rows.map Grid.ofRows
private theorem box17503_2_gram320_run24_eq : (box17503_2_gram320_run16.bind (run row17503Orientation.signs 3 0x806486926092)) = box17503_2_gram320_run24 := by decide +kernel

private theorem box17503_2_gram320_run : box17503_2_gram318_right.bind (run row17503Orientation.signs 27 0x8064869260929082906292819081904182a0a280a28592a491844281823184a0a98042103210a0814081a0419041218084a140818031) = box17503_2_gram320_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8064869260929082906292819081904182a0a280a28592a491844281823184a0a98042103210a0814081a0419041218084a140818031 box17503_2_gram320_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8064869260929082906292819081904182a0a280a28592a491844281823184a0a98042103210 box17503_2_gram320_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8064869260929082906292819081904182a0a280a285 box17503_2_gram320_run16_eq (box17503_2_gram320_run24_eq)))

def box17503_2_gram320 : Tree 11 := .close 27 0x8064869260929082906292819081904182a0a280a28592a491844281823184a0a98042103210a0814081a0419041218084a140818031
private theorem box17503_2_gram320_checked : box17503_2_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram318_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram320_run (by decide +kernel)

def box17503_2_gram318 : Tree 11 := .split 4 0xa041408182a584a1 1 8 (70627492183612) box17503_2_gram319 box17503_2_gram320
private theorem box17503_2_gram318_checked : box17503_2_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram317_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram318_run box17503_2_gram318_left_eq box17503_2_gram318_right_eq box17503_2_gram319_checked box17503_2_gram320_checked

private def box17503_2_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram317_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram321_run0 : Option (Grid 11) := box17503_2_gram321_run0Rows.map Grid.ofRows
private theorem box17503_2_gram321_run0_eq : (box17503_2_gram317_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram321_run0 := by decide +kernel

private theorem box17503_2_gram321_run : box17503_2_gram317_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram321_run0 :=
  box17503_2_gram321_run0_eq

private def box17503_2_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram321_run0 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram321_left : Option (Grid 11) := box17503_2_gram321_leftRows.map Grid.ofRows
private theorem box17503_2_gram321_left_eq : splitChild? row17503Orientation.signs box17503_2_gram321_run0 0 0 1 8 (70627492183612) false = box17503_2_gram321_left := by decide +kernel

private def box17503_2_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram321_run0 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram321_right : Option (Grid 11) := box17503_2_gram321_rightRows.map Grid.ofRows
private theorem box17503_2_gram321_right_eq : splitChild? row17503Orientation.signs box17503_2_gram321_run0 0 0 1 8 (70627492183612) true = box17503_2_gram321_right := by decide +kernel

private def box17503_2_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram321_left.bind (run row17503Orientation.signs 8 0x982192a082a092802180a9402130321021a9a2859184908490524081904184a082a021a0a980a25050a850a240a1a0818031))).map Grid.toRows)
private def box17503_2_gram322_run0 : Option (Grid 11) := box17503_2_gram322_run0Rows.map Grid.ofRows
private theorem box17503_2_gram322_run0_eq : (box17503_2_gram321_left.bind (run row17503Orientation.signs 8 0x982192a082a092802180a9402130321021a9a2859184908490524081904184a082a021a0a980a25050a850a240a1a0818031)) = box17503_2_gram322_run0 := by decide +kernel

private def box17503_2_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram322_run0.bind (run row17503Orientation.signs 8 0x982192a082a092802180a9402130321021a9a2859184908490524081904184a082a0))).map Grid.toRows)
private def box17503_2_gram322_run8 : Option (Grid 11) := box17503_2_gram322_run8Rows.map Grid.ofRows
private theorem box17503_2_gram322_run8_eq : (box17503_2_gram322_run0.bind (run row17503Orientation.signs 8 0x982192a082a092802180a9402130321021a9a2859184908490524081904184a082a0)) = box17503_2_gram322_run8 := by decide +kernel

private def box17503_2_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram322_run8.bind (run row17503Orientation.signs 8 0x982192a082a092802180a9402130321021a9))).map Grid.toRows)
private def box17503_2_gram322_run16 : Option (Grid 11) := box17503_2_gram322_run16Rows.map Grid.ofRows
private theorem box17503_2_gram322_run16_eq : (box17503_2_gram322_run8.bind (run row17503Orientation.signs 8 0x982192a082a092802180a9402130321021a9)) = box17503_2_gram322_run16 := by decide +kernel

private def box17503_2_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram322_run16.bind (run row17503Orientation.signs 1 0x9821))).map Grid.toRows)
private def box17503_2_gram322_run24 : Option (Grid 11) := box17503_2_gram322_run24Rows.map Grid.ofRows
private theorem box17503_2_gram322_run24_eq : (box17503_2_gram322_run16.bind (run row17503Orientation.signs 1 0x9821)) = box17503_2_gram322_run24 := by decide +kernel

private theorem box17503_2_gram322_run : box17503_2_gram321_left.bind (run row17503Orientation.signs 25 0x982192a082a092802180a9402130321021a9a2859184908490524081904184a082a021a0a980a25050a850a240a1a0818031) = box17503_2_gram322_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x982192a082a092802180a9402130321021a9a2859184908490524081904184a082a021a0a980a25050a850a240a1a0818031 box17503_2_gram322_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x982192a082a092802180a9402130321021a9a2859184908490524081904184a082a0 box17503_2_gram322_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x982192a082a092802180a9402130321021a9 box17503_2_gram322_run16_eq (box17503_2_gram322_run24_eq)))

def box17503_2_gram322 : Tree 11 := .close 25 0x982192a082a092802180a9402130321021a9a2859184908490524081904184a082a021a0a980a25050a850a240a1a0818031
private theorem box17503_2_gram322_checked : box17503_2_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram321_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram322_run (by decide +kernel)

private def box17503_2_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram321_right.bind (run row17503Orientation.signs 8 0x93814381743043109184408184a04081904184a070a8a08140818031))).map Grid.toRows)
private def box17503_2_gram323_run0 : Option (Grid 11) := box17503_2_gram323_run0Rows.map Grid.ofRows
private theorem box17503_2_gram323_run0_eq : (box17503_2_gram321_right.bind (run row17503Orientation.signs 8 0x93814381743043109184408184a04081904184a070a8a08140818031)) = box17503_2_gram323_run0 := by decide +kernel

private def box17503_2_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram323_run0.bind (run row17503Orientation.signs 6 0x938143817430431091844081))).map Grid.toRows)
private def box17503_2_gram323_run8 : Option (Grid 11) := box17503_2_gram323_run8Rows.map Grid.ofRows
private theorem box17503_2_gram323_run8_eq : (box17503_2_gram323_run0.bind (run row17503Orientation.signs 6 0x938143817430431091844081)) = box17503_2_gram323_run8 := by decide +kernel

private theorem box17503_2_gram323_run : box17503_2_gram321_right.bind (run row17503Orientation.signs 14 0x93814381743043109184408184a04081904184a070a8a08140818031) = box17503_2_gram323_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93814381743043109184408184a04081904184a070a8a08140818031 box17503_2_gram323_run0_eq (box17503_2_gram323_run8_eq)

private def box17503_2_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram323_run8 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram323_left : Option (Grid 11) := box17503_2_gram323_leftRows.map Grid.ofRows
private theorem box17503_2_gram323_left_eq : splitChild? row17503Orientation.signs box17503_2_gram323_run8 0 0 1 10 (130949914761344) false = box17503_2_gram323_left := by decide +kernel

private def box17503_2_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram323_run8 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram323_right : Option (Grid 11) := box17503_2_gram323_rightRows.map Grid.ofRows
private theorem box17503_2_gram323_right_eq : splitChild? row17503Orientation.signs box17503_2_gram323_run8 0 0 1 10 (130949914761344) true = box17503_2_gram323_right := by decide +kernel

private def box17503_2_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram323_left.bind (run row17503Orientation.signs 8 0x9052923132a021a03270a2507230a31070a850a8a0879276908497a187a19781873184a0723071a470a487a350a274a1a981a381a081))).map Grid.toRows)
private def box17503_2_gram324_run0 : Option (Grid 11) := box17503_2_gram324_run0Rows.map Grid.ofRows
private theorem box17503_2_gram324_run0_eq : (box17503_2_gram323_left.bind (run row17503Orientation.signs 8 0x9052923132a021a03270a2507230a31070a850a8a0879276908497a187a19781873184a0723071a470a487a350a274a1a981a381a081)) = box17503_2_gram324_run0 := by decide +kernel

private def box17503_2_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram324_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a03270a2507230a31070a850a8a0879276908497a187a19781873184a07230))).map Grid.toRows)
private def box17503_2_gram324_run8 : Option (Grid 11) := box17503_2_gram324_run8Rows.map Grid.ofRows
private theorem box17503_2_gram324_run8_eq : (box17503_2_gram324_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a03270a2507230a31070a850a8a0879276908497a187a19781873184a07230)) = box17503_2_gram324_run8 := by decide +kernel

private def box17503_2_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram324_run8.bind (run row17503Orientation.signs 8 0x9052923132a021a03270a2507230a31070a850a8a087))).map Grid.toRows)
private def box17503_2_gram324_run16 : Option (Grid 11) := box17503_2_gram324_run16Rows.map Grid.ofRows
private theorem box17503_2_gram324_run16_eq : (box17503_2_gram324_run8.bind (run row17503Orientation.signs 8 0x9052923132a021a03270a2507230a31070a850a8a087)) = box17503_2_gram324_run16 := by decide +kernel

private def box17503_2_gram324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram324_run16.bind (run row17503Orientation.signs 3 0x9052923132a0))).map Grid.toRows)
private def box17503_2_gram324_run24 : Option (Grid 11) := box17503_2_gram324_run24Rows.map Grid.ofRows
private theorem box17503_2_gram324_run24_eq : (box17503_2_gram324_run16.bind (run row17503Orientation.signs 3 0x9052923132a0)) = box17503_2_gram324_run24 := by decide +kernel

private theorem box17503_2_gram324_run : box17503_2_gram323_left.bind (run row17503Orientation.signs 27 0x9052923132a021a03270a2507230a31070a850a8a0879276908497a187a19781873184a0723071a470a487a350a274a1a981a381a081) = box17503_2_gram324_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9052923132a021a03270a2507230a31070a850a8a0879276908497a187a19781873184a0723071a470a487a350a274a1a981a381a081 box17503_2_gram324_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9052923132a021a03270a2507230a31070a850a8a0879276908497a187a19781873184a07230 box17503_2_gram324_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9052923132a021a03270a2507230a31070a850a8a087 box17503_2_gram324_run16_eq (box17503_2_gram324_run24_eq)))

def box17503_2_gram324 : Tree 11 := .close 27 0x9052923132a021a03270a2507230a31070a850a8a0879276908497a187a19781873184a0723071a470a487a350a274a1a981a381a081
private theorem box17503_2_gram324_checked : box17503_2_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram323_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram324_run (by decide +kernel)

private def box17503_2_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram323_right.bind (run row17503Orientation.signs 8 0x706260526571726175a870a86198519872969781867187319231958061206198918490847183605287a184a050a887a3a381a341a041))).map Grid.toRows)
private def box17503_2_gram325_run0 : Option (Grid 11) := box17503_2_gram325_run0Rows.map Grid.ofRows
private theorem box17503_2_gram325_run0_eq : (box17503_2_gram323_right.bind (run row17503Orientation.signs 8 0x706260526571726175a870a86198519872969781867187319231958061206198918490847183605287a184a050a887a3a381a341a041)) = box17503_2_gram325_run0 := by decide +kernel

private def box17503_2_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram325_run0.bind (run row17503Orientation.signs 8 0x706260526571726175a870a86198519872969781867187319231958061206198918490847183))).map Grid.toRows)
private def box17503_2_gram325_run8 : Option (Grid 11) := box17503_2_gram325_run8Rows.map Grid.ofRows
private theorem box17503_2_gram325_run8_eq : (box17503_2_gram325_run0.bind (run row17503Orientation.signs 8 0x706260526571726175a870a86198519872969781867187319231958061206198918490847183)) = box17503_2_gram325_run8 := by decide +kernel

private def box17503_2_gram325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram325_run8.bind (run row17503Orientation.signs 8 0x706260526571726175a870a861985198729697818671))).map Grid.toRows)
private def box17503_2_gram325_run16 : Option (Grid 11) := box17503_2_gram325_run16Rows.map Grid.ofRows
private theorem box17503_2_gram325_run16_eq : (box17503_2_gram325_run8.bind (run row17503Orientation.signs 8 0x706260526571726175a870a861985198729697818671)) = box17503_2_gram325_run16 := by decide +kernel

private def box17503_2_gram325_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram325_run16.bind (run row17503Orientation.signs 3 0x706260526571))).map Grid.toRows)
private def box17503_2_gram325_run24 : Option (Grid 11) := box17503_2_gram325_run24Rows.map Grid.ofRows
private theorem box17503_2_gram325_run24_eq : (box17503_2_gram325_run16.bind (run row17503Orientation.signs 3 0x706260526571)) = box17503_2_gram325_run24 := by decide +kernel

private theorem box17503_2_gram325_run : box17503_2_gram323_right.bind (run row17503Orientation.signs 27 0x706260526571726175a870a86198519872969781867187319231958061206198918490847183605287a184a050a887a3a381a341a041) = box17503_2_gram325_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x706260526571726175a870a86198519872969781867187319231958061206198918490847183605287a184a050a887a3a381a341a041 box17503_2_gram325_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x706260526571726175a870a86198519872969781867187319231958061206198918490847183 box17503_2_gram325_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x706260526571726175a870a861985198729697818671 box17503_2_gram325_run16_eq (box17503_2_gram325_run24_eq)))

def box17503_2_gram325 : Tree 11 := .close 27 0x706260526571726175a870a86198519872969781867187319231958061206198918490847183605287a184a050a887a3a381a341a041
private theorem box17503_2_gram325_checked : box17503_2_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram323_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram325_run (by decide +kernel)

def box17503_2_gram323 : Tree 11 := .split 14 0x93814381743043109184408184a04081904184a070a8a08140818031 1 10 (130949914761344) box17503_2_gram324 box17503_2_gram325
private theorem box17503_2_gram323_checked : box17503_2_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram321_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram323_run box17503_2_gram323_left_eq box17503_2_gram323_right_eq box17503_2_gram324_checked box17503_2_gram325_checked

def box17503_2_gram321 : Tree 11 := .split 1 0xa041 1 8 (70627492183612) box17503_2_gram322 box17503_2_gram323
private theorem box17503_2_gram321_checked : box17503_2_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram317_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram321_run box17503_2_gram321_left_eq box17503_2_gram321_right_eq box17503_2_gram322_checked box17503_2_gram323_checked

def box17503_2_gram317 : Tree 11 := .split 1 0x91a4 8 10 (-118038431887948) box17503_2_gram318 box17503_2_gram321
private theorem box17503_2_gram317_checked : box17503_2_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram309_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram317_run box17503_2_gram317_left_eq box17503_2_gram317_right_eq box17503_2_gram318_checked box17503_2_gram321_checked

def box17503_2_gram309 : Tree 11 := .split 1 0x8031 1 10 (118038431887946) box17503_2_gram310 box17503_2_gram317
private theorem box17503_2_gram309_checked : box17503_2_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram307_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram309_run box17503_2_gram309_left_eq box17503_2_gram309_right_eq box17503_2_gram310_checked box17503_2_gram317_checked

def box17503_2_gram307 : Tree 11 := .split 0 0x0 1 8 (45651524794667) box17503_2_gram308 box17503_2_gram309
private theorem box17503_2_gram307_checked : box17503_2_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram283_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram307_run box17503_2_gram307_left_eq box17503_2_gram307_right_eq box17503_2_gram308_checked box17503_2_gram309_checked

def box17503_2_gram283 : Tree 11 := .split 1 0x61a4 8 10 (-143861397634744) box17503_2_gram284 box17503_2_gram307
theorem box17503_2_gram283_checked : box17503_2_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram282_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram283_run box17503_2_gram283_left_eq box17503_2_gram283_right_eq box17503_2_gram284_checked box17503_2_gram307_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
