module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram387_right.bind (run row21995Orientation.signs 2 0xb39898b1))).map Grid.toRows)
private def box21995_14_gram525_run0 : Option (Grid 12) := box21995_14_gram525_run0Rows.map Grid.ofRows
private theorem box21995_14_gram525_run0_eq : (box21995_14_gram387_right.bind (run row21995Orientation.signs 2 0xb39898b1)) = box21995_14_gram525_run0 := by decide +kernel

private theorem box21995_14_gram525_run : box21995_14_gram387_right.bind (run row21995Orientation.signs 2 0xb39898b1) = box21995_14_gram525_run0 :=
  box21995_14_gram525_run0_eq

private def box21995_14_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram525_run0 0 0 0 5 (187845852848703) false).map Grid.toRows)
private def box21995_14_gram525_left : Option (Grid 12) := box21995_14_gram525_leftRows.map Grid.ofRows
private theorem box21995_14_gram525_left_eq : splitChild? row21995Orientation.signs box21995_14_gram525_run0 0 0 0 5 (187845852848703) false = box21995_14_gram525_left := by decide +kernel

private def box21995_14_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram525_run0 0 0 0 5 (187845852848703) true).map Grid.toRows)
private def box21995_14_gram525_right : Option (Grid 12) := box21995_14_gram525_rightRows.map Grid.ofRows
private theorem box21995_14_gram525_right_eq : splitChild? row21995Orientation.signs box21995_14_gram525_run0 0 0 0 5 (187845852848703) true = box21995_14_gram525_right := by decide +kernel

private def box21995_14_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram525_left.bind (run row21995Orientation.signs 1 0x8051))).map Grid.toRows)
private def box21995_14_gram526_run0 : Option (Grid 12) := box21995_14_gram526_run0Rows.map Grid.ofRows
private theorem box21995_14_gram526_run0_eq : (box21995_14_gram525_left.bind (run row21995Orientation.signs 1 0x8051)) = box21995_14_gram526_run0 := by decide +kernel

private theorem box21995_14_gram526_run : box21995_14_gram525_left.bind (run row21995Orientation.signs 1 0x8051) = box21995_14_gram526_run0 :=
  box21995_14_gram526_run0_eq

private def box21995_14_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram526_run0 0 0 1 11 (147718395146330) false).map Grid.toRows)
private def box21995_14_gram526_left : Option (Grid 12) := box21995_14_gram526_leftRows.map Grid.ofRows
private theorem box21995_14_gram526_left_eq : splitChild? row21995Orientation.signs box21995_14_gram526_run0 0 0 1 11 (147718395146330) false = box21995_14_gram526_left := by decide +kernel

private def box21995_14_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram526_run0 0 0 1 11 (147718395146330) true).map Grid.toRows)
private def box21995_14_gram526_right : Option (Grid 12) := box21995_14_gram526_rightRows.map Grid.ofRows
private theorem box21995_14_gram526_right_eq : splitChild? row21995Orientation.signs box21995_14_gram526_run0 0 0 1 11 (147718395146330) true = box21995_14_gram526_right := by decide +kernel

private def box21995_14_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram526_left.bind (run row21995Orientation.signs 6 0xb39898b18130809390b1b051))).map Grid.toRows)
private def box21995_14_gram527_run0 : Option (Grid 12) := box21995_14_gram527_run0Rows.map Grid.ofRows
private theorem box21995_14_gram527_run0_eq : (box21995_14_gram526_left.bind (run row21995Orientation.signs 6 0xb39898b18130809390b1b051)) = box21995_14_gram527_run0 := by decide +kernel

private theorem box21995_14_gram527_run : box21995_14_gram526_left.bind (run row21995Orientation.signs 6 0xb39898b18130809390b1b051) = box21995_14_gram527_run0 :=
  box21995_14_gram527_run0_eq

private def box21995_14_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram527_run0 0 0 0 5 (177104068401801) false).map Grid.toRows)
private def box21995_14_gram527_left : Option (Grid 12) := box21995_14_gram527_leftRows.map Grid.ofRows
private theorem box21995_14_gram527_left_eq : splitChild? row21995Orientation.signs box21995_14_gram527_run0 0 0 0 5 (177104068401801) false = box21995_14_gram527_left := by decide +kernel

private def box21995_14_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram527_run0 0 0 0 5 (177104068401801) true).map Grid.toRows)
private def box21995_14_gram527_right : Option (Grid 12) := box21995_14_gram527_rightRows.map Grid.ofRows
private theorem box21995_14_gram527_right_eq : splitChild? row21995Orientation.signs box21995_14_gram527_run0 0 0 0 5 (177104068401801) true = box21995_14_gram527_right := by decide +kernel

private def box21995_14_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram527_left.bind (run row21995Orientation.signs 5 0xb531b39898b3b3515310))).map Grid.toRows)
private def box21995_14_gram528_run0 : Option (Grid 12) := box21995_14_gram528_run0Rows.map Grid.ofRows
private theorem box21995_14_gram528_run0_eq : (box21995_14_gram527_left.bind (run row21995Orientation.signs 5 0xb531b39898b3b3515310)) = box21995_14_gram528_run0 := by decide +kernel

private theorem box21995_14_gram528_run : box21995_14_gram527_left.bind (run row21995Orientation.signs 5 0xb531b39898b3b3515310) = box21995_14_gram528_run0 :=
  box21995_14_gram528_run0_eq

def box21995_14_gram528 : Tree 12 := .close 5 0xb531b39898b3b3515310
private theorem box21995_14_gram528_checked : box21995_14_gram528.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram527_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram528_run (by decide +kernel)

private def box21995_14_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram527_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_14_gram529_run0 : Option (Grid 12) := box21995_14_gram529_run0Rows.map Grid.ofRows
private theorem box21995_14_gram529_run0_eq : (box21995_14_gram527_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_14_gram529_run0 := by decide +kernel

private theorem box21995_14_gram529_run : box21995_14_gram527_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_14_gram529_run0 :=
  box21995_14_gram529_run0_eq

private def box21995_14_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram529_run0 0 0 1 11 (142312030015074) false).map Grid.toRows)
private def box21995_14_gram529_left : Option (Grid 12) := box21995_14_gram529_leftRows.map Grid.ofRows
private theorem box21995_14_gram529_left_eq : splitChild? row21995Orientation.signs box21995_14_gram529_run0 0 0 1 11 (142312030015074) false = box21995_14_gram529_left := by decide +kernel

private def box21995_14_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram529_run0 0 0 1 11 (142312030015074) true).map Grid.toRows)
private def box21995_14_gram529_right : Option (Grid 12) := box21995_14_gram529_rightRows.map Grid.ofRows
private theorem box21995_14_gram529_right_eq : splitChild? row21995Orientation.signs box21995_14_gram529_run0 0 0 1 11 (142312030015074) true = box21995_14_gram529_right := by decide +kernel

private def box21995_14_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram529_left.bind (run row21995Orientation.signs 7 0xb031b39898b18130809390b1b051))).map Grid.toRows)
private def box21995_14_gram530_run0 : Option (Grid 12) := box21995_14_gram530_run0Rows.map Grid.ofRows
private theorem box21995_14_gram530_run0_eq : (box21995_14_gram529_left.bind (run row21995Orientation.signs 7 0xb031b39898b18130809390b1b051)) = box21995_14_gram530_run0 := by decide +kernel

private theorem box21995_14_gram530_run : box21995_14_gram529_left.bind (run row21995Orientation.signs 7 0xb031b39898b18130809390b1b051) = box21995_14_gram530_run0 :=
  box21995_14_gram530_run0_eq

def box21995_14_gram530 : Tree 12 := .close 7 0xb031b39898b18130809390b1b051
private theorem box21995_14_gram530_checked : box21995_14_gram530.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram529_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram530_run (by decide +kernel)

private def box21995_14_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram529_right.bind (run row21995Orientation.signs 1 0xb531))).map Grid.toRows)
private def box21995_14_gram531_run0 : Option (Grid 12) := box21995_14_gram531_run0Rows.map Grid.ofRows
private theorem box21995_14_gram531_run0_eq : (box21995_14_gram529_right.bind (run row21995Orientation.signs 1 0xb531)) = box21995_14_gram531_run0 := by decide +kernel

private theorem box21995_14_gram531_run : box21995_14_gram529_right.bind (run row21995Orientation.signs 1 0xb531) = box21995_14_gram531_run0 :=
  box21995_14_gram531_run0_eq

def box21995_14_gram531 : Tree 12 := .close 1 0xb531
private theorem box21995_14_gram531_checked : box21995_14_gram531.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram529_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram531_run (by decide +kernel)

def box21995_14_gram529 : Tree 12 := .split 1 0x5310 1 11 (142312030015074) box21995_14_gram530 box21995_14_gram531
private theorem box21995_14_gram529_checked : box21995_14_gram529.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram527_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram529_run box21995_14_gram529_left_eq box21995_14_gram529_right_eq box21995_14_gram530_checked box21995_14_gram531_checked

def box21995_14_gram527 : Tree 12 := .split 6 0xb39898b18130809390b1b051 0 5 (177104068401801) box21995_14_gram528 box21995_14_gram529
private theorem box21995_14_gram527_checked : box21995_14_gram527.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram526_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram527_run box21995_14_gram527_left_eq box21995_14_gram527_right_eq box21995_14_gram528_checked box21995_14_gram529_checked

private def box21995_14_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram526_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_14_gram532_run0 : Option (Grid 12) := box21995_14_gram532_run0Rows.map Grid.ofRows
private theorem box21995_14_gram532_run0_eq : (box21995_14_gram526_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_14_gram532_run0 := by decide +kernel

private theorem box21995_14_gram532_run : box21995_14_gram526_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_14_gram532_run0 :=
  box21995_14_gram532_run0_eq

def box21995_14_gram532 : Tree 12 := .close 1 0x98b1
private theorem box21995_14_gram532_checked : box21995_14_gram532.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram526_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram532_run (by decide +kernel)

def box21995_14_gram526 : Tree 12 := .split 1 0x8051 1 11 (147718395146330) box21995_14_gram527 box21995_14_gram532
private theorem box21995_14_gram526_checked : box21995_14_gram526.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram525_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram526_run box21995_14_gram526_left_eq box21995_14_gram526_right_eq box21995_14_gram527_checked box21995_14_gram532_checked

private theorem box21995_14_gram533_run : box21995_14_gram525_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram525_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram525_right

private def box21995_14_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram525_right 0 0 1 11 (147718395146330) false).map Grid.toRows)
private def box21995_14_gram533_left : Option (Grid 12) := box21995_14_gram533_leftRows.map Grid.ofRows
private theorem box21995_14_gram533_left_eq : splitChild? row21995Orientation.signs box21995_14_gram525_right 0 0 1 11 (147718395146330) false = box21995_14_gram533_left := by decide +kernel

private def box21995_14_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram525_right 0 0 1 11 (147718395146330) true).map Grid.toRows)
private def box21995_14_gram533_right : Option (Grid 12) := box21995_14_gram533_rightRows.map Grid.ofRows
private theorem box21995_14_gram533_right_eq : splitChild? row21995Orientation.signs box21995_14_gram525_right 0 0 1 11 (147718395146330) true = box21995_14_gram533_right := by decide +kernel

private def box21995_14_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram533_left.bind (run row21995Orientation.signs 2 0x80b9b051))).map Grid.toRows)
private def box21995_14_gram534_run0 : Option (Grid 12) := box21995_14_gram534_run0Rows.map Grid.ofRows
private theorem box21995_14_gram534_run0_eq : (box21995_14_gram533_left.bind (run row21995Orientation.signs 2 0x80b9b051)) = box21995_14_gram534_run0 := by decide +kernel

private theorem box21995_14_gram534_run : box21995_14_gram533_left.bind (run row21995Orientation.signs 2 0x80b9b051) = box21995_14_gram534_run0 :=
  box21995_14_gram534_run0_eq

private def box21995_14_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram534_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
private def box21995_14_gram534_left : Option (Grid 12) := box21995_14_gram534_leftRows.map Grid.ofRows
private theorem box21995_14_gram534_left_eq : splitChild? row21995Orientation.signs box21995_14_gram534_run0 0 0 0 5 (198587637295604) false = box21995_14_gram534_left := by decide +kernel

private def box21995_14_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram534_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
private def box21995_14_gram534_right : Option (Grid 12) := box21995_14_gram534_rightRows.map Grid.ofRows
private theorem box21995_14_gram534_right_eq : splitChild? row21995Orientation.signs box21995_14_gram534_run0 0 0 0 5 (198587637295604) true = box21995_14_gram534_right := by decide +kernel

private theorem box21995_14_gram535_run : box21995_14_gram534_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram534_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram534_left

private def box21995_14_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram534_left 0 0 1 11 (142312030015074) false).map Grid.toRows)
private def box21995_14_gram535_left : Option (Grid 12) := box21995_14_gram535_leftRows.map Grid.ofRows
private theorem box21995_14_gram535_left_eq : splitChild? row21995Orientation.signs box21995_14_gram534_left 0 0 1 11 (142312030015074) false = box21995_14_gram535_left := by decide +kernel

private def box21995_14_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram534_left 0 0 1 11 (142312030015074) true).map Grid.toRows)
private def box21995_14_gram535_right : Option (Grid 12) := box21995_14_gram535_rightRows.map Grid.ofRows
private theorem box21995_14_gram535_right_eq : splitChild? row21995Orientation.signs box21995_14_gram534_left 0 0 1 11 (142312030015074) true = box21995_14_gram535_right := by decide +kernel

private theorem box21995_14_gram536_run : box21995_14_gram535_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram535_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram535_left

private def box21995_14_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram535_left 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram536_left : Option (Grid 12) := box21995_14_gram536_leftRows.map Grid.ofRows
private theorem box21995_14_gram536_left_eq : splitChild? row21995Orientation.signs box21995_14_gram535_left 0 0 0 5 (193216745072153) false = box21995_14_gram536_left := by decide +kernel

private def box21995_14_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram535_left 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram536_right : Option (Grid 12) := box21995_14_gram536_rightRows.map Grid.ofRows
private theorem box21995_14_gram536_right_eq : splitChild? row21995Orientation.signs box21995_14_gram535_left 0 0 0 5 (193216745072153) true = box21995_14_gram536_right := by decide +kernel

private def box21995_14_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram536_left.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310))).map Grid.toRows)
private def box21995_14_gram537_run0 : Option (Grid 12) := box21995_14_gram537_run0Rows.map Grid.ofRows
private theorem box21995_14_gram537_run0_eq : (box21995_14_gram536_left.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310)) = box21995_14_gram537_run0 := by decide +kernel

private theorem box21995_14_gram537_run : box21995_14_gram536_left.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310) = box21995_14_gram537_run0 :=
  box21995_14_gram537_run0_eq

def box21995_14_gram537 : Tree 12 := .close 5 0xb031b39898b3b3515310
private theorem box21995_14_gram537_checked : box21995_14_gram537.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram536_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram537_run (by decide +kernel)

private def box21995_14_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram536_right.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310))).map Grid.toRows)
private def box21995_14_gram538_run0 : Option (Grid 12) := box21995_14_gram538_run0Rows.map Grid.ofRows
private theorem box21995_14_gram538_run0_eq : (box21995_14_gram536_right.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310)) = box21995_14_gram538_run0 := by decide +kernel

private theorem box21995_14_gram538_run : box21995_14_gram536_right.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310) = box21995_14_gram538_run0 :=
  box21995_14_gram538_run0_eq

def box21995_14_gram538 : Tree 12 := .close 5 0xb031b39898b3b3515310
private theorem box21995_14_gram538_checked : box21995_14_gram538.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram536_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram538_run (by decide +kernel)

def box21995_14_gram536 : Tree 12 := .split 0 0x0 0 5 (193216745072153) box21995_14_gram537 box21995_14_gram538
private theorem box21995_14_gram536_checked : box21995_14_gram536.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram535_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram536_run box21995_14_gram536_left_eq box21995_14_gram536_right_eq box21995_14_gram537_checked box21995_14_gram538_checked

private def box21995_14_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram535_right.bind (run row21995Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box21995_14_gram539_run0 : Option (Grid 12) := box21995_14_gram539_run0Rows.map Grid.ofRows
private theorem box21995_14_gram539_run0_eq : (box21995_14_gram535_right.bind (run row21995Orientation.signs 3 0xb031b39898b1)) = box21995_14_gram539_run0 := by decide +kernel

private theorem box21995_14_gram539_run : box21995_14_gram535_right.bind (run row21995Orientation.signs 3 0xb031b39898b1) = box21995_14_gram539_run0 :=
  box21995_14_gram539_run0_eq

def box21995_14_gram539 : Tree 12 := .close 3 0xb031b39898b1
private theorem box21995_14_gram539_checked : box21995_14_gram539.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram535_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram539_run (by decide +kernel)

def box21995_14_gram535 : Tree 12 := .split 0 0x0 1 11 (142312030015074) box21995_14_gram536 box21995_14_gram539
private theorem box21995_14_gram535_checked : box21995_14_gram535.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram534_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram535_run box21995_14_gram535_left_eq box21995_14_gram535_right_eq box21995_14_gram536_checked box21995_14_gram539_checked

private def box21995_14_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram534_right.bind (run row21995Orientation.signs 32 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091409197814351a6b0b6909460321097b8b398a09798b391b381b3b753b253215360b2a09140919781b690946071203210a1b997b8b3987385718598b385b391b381b39083b253215360b2703254b1b6903210b39898b380b39083b2532153a0b260b2b6903210b398738598b380b39083b25321538053b351b051325021505310))).map Grid.toRows)
private def box21995_14_gram540_run0 : Option (Grid 12) := box21995_14_gram540_run0Rows.map Grid.ofRows
private theorem box21995_14_gram540_run0_eq : (box21995_14_gram534_right.bind (run row21995Orientation.signs 32 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091409197814351a6b0b6909460321097b8b398a09798b391b381b3b753b253215360b2a09140919781b690946071203210a1b997b8b3987385718598b385b391b381b39083b253215360b2703254b1b6903210b39898b380b39083b2532153a0b260b2b6903210b398738598b380b39083b25321538053b351b051325021505310)) = box21995_14_gram540_run0 := by decide +kernel

private def box21995_14_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram540_run0.bind (run row21995Orientation.signs 32 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091409197814351a6b0b6909460321097b8b398a09798b391b381b3b753b253215360b2a09140919781b690946071203210a1b997b8b3987385718598b385b391b3))).map Grid.toRows)
private def box21995_14_gram540_run32 : Option (Grid 12) := box21995_14_gram540_run32Rows.map Grid.ofRows
private theorem box21995_14_gram540_run32_eq : (box21995_14_gram540_run0.bind (run row21995Orientation.signs 32 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091409197814351a6b0b6909460321097b8b398a09798b391b381b3b753b253215360b2a09140919781b690946071203210a1b997b8b3987385718598b385b391b3)) = box21995_14_gram540_run32 := by decide +kernel

private def box21995_14_gram540_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram540_run32.bind (run row21995Orientation.signs 32 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091))).map Grid.toRows)
private def box21995_14_gram540_run64 : Option (Grid 12) := box21995_14_gram540_run64Rows.map Grid.ofRows
private theorem box21995_14_gram540_run64_eq : (box21995_14_gram540_run32.bind (run row21995Orientation.signs 32 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091)) = box21995_14_gram540_run64 := by decide +kernel

private def box21995_14_gram540_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram540_run64.bind (run row21995Orientation.signs 25 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b3))).map Grid.toRows)
private def box21995_14_gram540_run96 : Option (Grid 12) := box21995_14_gram540_run96Rows.map Grid.ofRows
private theorem box21995_14_gram540_run96_eq : (box21995_14_gram540_run64.bind (run row21995Orientation.signs 25 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b3)) = box21995_14_gram540_run96 := by decide +kernel

private theorem box21995_14_gram540_run : box21995_14_gram534_right.bind (run row21995Orientation.signs 121 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091409197814351a6b0b6909460321097b8b398a09798b391b381b3b753b253215360b2a09140919781b690946071203210a1b997b8b3987385718598b385b391b381b39083b253215360b2703254b1b6903210b39898b380b39083b2532153a0b260b2b6903210b398738598b380b39083b25321538053b351b051325021505310) = box21995_14_gram540_run96 :=
  run_from_eq row21995Orientation.signs 32 89 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091409197814351a6b0b6909460321097b8b398a09798b391b381b3b753b253215360b2a09140919781b690946071203210a1b997b8b3987385718598b385b391b381b39083b253215360b2703254b1b6903210b39898b380b39083b2532153a0b260b2b6903210b398738598b380b39083b25321538053b351b051325021505310 box21995_14_gram540_run0_eq (run_from_eq row21995Orientation.signs 32 57 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091409197814351a6b0b6909460321097b8b398a09798b391b381b3b753b253215360b2a09140919781b690946071203210a1b997b8b3987385718598b385b391b3 box21995_14_gram540_run32_eq (run_from_eq row21995Orientation.signs 32 25 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091 box21995_14_gram540_run64_eq (box21995_14_gram540_run96_eq)))

private def box21995_14_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram540_run96 0 0 1 11 (142312030015074) false).map Grid.toRows)
private def box21995_14_gram540_left : Option (Grid 12) := box21995_14_gram540_leftRows.map Grid.ofRows
private theorem box21995_14_gram540_left_eq : splitChild? row21995Orientation.signs box21995_14_gram540_run96 0 0 1 11 (142312030015074) false = box21995_14_gram540_left := by decide +kernel

private def box21995_14_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram540_run96 0 0 1 11 (142312030015074) true).map Grid.toRows)
private def box21995_14_gram540_right : Option (Grid 12) := box21995_14_gram540_rightRows.map Grid.ofRows
private theorem box21995_14_gram540_right_eq : splitChild? row21995Orientation.signs box21995_14_gram540_run96 0 0 1 11 (142312030015074) true = box21995_14_gram540_right := by decide +kernel

private def box21995_14_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram540_left.bind (run row21995Orientation.signs 32 0x54a8a59797a584a5a975a875a9b1a5b195b154b1a89184919781b4a094a09460a1b971a9a097a194a094a16485b391b381b3908340919781a6906190b4609460b398a09498b391b381b380b3908360b24091b6909460b39898b391b380b3b25360b24091b351b051b6909460))).map Grid.toRows)
private def box21995_14_gram541_run0 : Option (Grid 12) := box21995_14_gram541_run0Rows.map Grid.ofRows
private theorem box21995_14_gram541_run0_eq : (box21995_14_gram540_left.bind (run row21995Orientation.signs 32 0x54a8a59797a584a5a975a875a9b1a5b195b154b1a89184919781b4a094a09460a1b971a9a097a194a094a16485b391b381b3908340919781a6906190b4609460b398a09498b391b381b380b3908360b24091b6909460b39898b391b380b3b25360b24091b351b051b6909460)) = box21995_14_gram541_run0 := by decide +kernel

private def box21995_14_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram541_run0.bind (run row21995Orientation.signs 22 0x54a8a59797a584a5a975a875a9b1a5b195b154b1a89184919781b4a094a09460a1b971a9a097a194a094a164))).map Grid.toRows)
private def box21995_14_gram541_run32 : Option (Grid 12) := box21995_14_gram541_run32Rows.map Grid.ofRows
private theorem box21995_14_gram541_run32_eq : (box21995_14_gram541_run0.bind (run row21995Orientation.signs 22 0x54a8a59797a584a5a975a875a9b1a5b195b154b1a89184919781b4a094a09460a1b971a9a097a194a094a164)) = box21995_14_gram541_run32 := by decide +kernel

private theorem box21995_14_gram541_run : box21995_14_gram540_left.bind (run row21995Orientation.signs 54 0x54a8a59797a584a5a975a875a9b1a5b195b154b1a89184919781b4a094a09460a1b971a9a097a194a094a16485b391b381b3908340919781a6906190b4609460b398a09498b391b381b380b3908360b24091b6909460b39898b391b380b3b25360b24091b351b051b6909460) = box21995_14_gram541_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x54a8a59797a584a5a975a875a9b1a5b195b154b1a89184919781b4a094a09460a1b971a9a097a194a094a16485b391b381b3908340919781a6906190b4609460b398a09498b391b381b380b3908360b24091b6909460b39898b391b380b3b25360b24091b351b051b6909460 box21995_14_gram541_run0_eq (box21995_14_gram541_run32_eq)

def box21995_14_gram541 : Tree 12 := .close 54 0x54a8a59797a584a5a975a875a9b1a5b195b154b1a89184919781b4a094a09460a1b971a9a097a194a094a16485b391b381b3908340919781a6906190b4609460b398a09498b391b381b380b3908360b24091b6909460b39898b391b380b3b25360b24091b351b051b6909460
private theorem box21995_14_gram541_checked : box21995_14_gram541.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram540_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram541_run (by decide +kernel)

private def box21995_14_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram540_right.bind (run row21995Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21995_14_gram542_run0 : Option (Grid 12) := box21995_14_gram542_run0Rows.map Grid.ofRows
private theorem box21995_14_gram542_run0_eq : (box21995_14_gram540_right.bind (run row21995Orientation.signs 1 0xb031)) = box21995_14_gram542_run0 := by decide +kernel

private theorem box21995_14_gram542_run : box21995_14_gram540_right.bind (run row21995Orientation.signs 1 0xb031) = box21995_14_gram542_run0 :=
  box21995_14_gram542_run0_eq

def box21995_14_gram542 : Tree 12 := .close 1 0xb031
private theorem box21995_14_gram542_checked : box21995_14_gram542.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram540_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram542_run (by decide +kernel)

def box21995_14_gram540 : Tree 12 := .split 121 0xb39860b240919460a06498b34091b690a6909460a09791b3b25360b2a0b140919781b690946097b8b3987185a06498b385b391b381b3b753b25360b24091b690a6909460b398738598b385b391b3b25360b2a0914091b6909460a64071203210b398a09798b391b38493b253215360b2a091409197814351a6b0b6909460321097b8b398a09798b391b381b3b753b253215360b2a09140919781b690946071203210a1b997b8b3987385718598b385b391b381b39083b253215360b2703254b1b6903210b39898b380b39083b2532153a0b260b2b6903210b398738598b380b39083b25321538053b351b051325021505310 1 11 (142312030015074) box21995_14_gram541 box21995_14_gram542
private theorem box21995_14_gram540_checked : box21995_14_gram540.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram534_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram540_run box21995_14_gram540_left_eq box21995_14_gram540_right_eq box21995_14_gram541_checked box21995_14_gram542_checked

def box21995_14_gram534 : Tree 12 := .split 2 0x80b9b051 0 5 (198587637295604) box21995_14_gram535 box21995_14_gram540
private theorem box21995_14_gram534_checked : box21995_14_gram534.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram533_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram534_run box21995_14_gram534_left_eq box21995_14_gram534_right_eq box21995_14_gram535_checked box21995_14_gram540_checked

private def box21995_14_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram533_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_14_gram543_run0 : Option (Grid 12) := box21995_14_gram543_run0Rows.map Grid.ofRows
private theorem box21995_14_gram543_run0_eq : (box21995_14_gram533_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_14_gram543_run0 := by decide +kernel

private theorem box21995_14_gram543_run : box21995_14_gram533_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_14_gram543_run0 :=
  box21995_14_gram543_run0_eq

def box21995_14_gram543 : Tree 12 := .close 1 0x98b1
private theorem box21995_14_gram543_checked : box21995_14_gram543.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram533_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram543_run (by decide +kernel)

def box21995_14_gram533 : Tree 12 := .split 0 0x0 1 11 (147718395146330) box21995_14_gram534 box21995_14_gram543
private theorem box21995_14_gram533_checked : box21995_14_gram533.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram525_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram533_run box21995_14_gram533_left_eq box21995_14_gram533_right_eq box21995_14_gram534_checked box21995_14_gram543_checked

def box21995_14_gram525 : Tree 12 := .split 2 0xb39898b1 0 5 (187845852848703) box21995_14_gram526 box21995_14_gram533
theorem box21995_14_gram525_checked : box21995_14_gram525.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram387_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram525_run box21995_14_gram525_left_eq box21995_14_gram525_right_eq box21995_14_gram526_checked box21995_14_gram533_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
