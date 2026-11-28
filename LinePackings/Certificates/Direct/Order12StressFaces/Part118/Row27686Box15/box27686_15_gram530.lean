module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram530_run : box27686_15_gram484_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram484_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram484_right

private def box27686_15_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram484_right 0 0 3 7 (63323387106319) false).map Grid.toRows)
private def box27686_15_gram530_left : Option (Grid 12) := box27686_15_gram530_leftRows.map Grid.ofRows
private theorem box27686_15_gram530_left_eq : splitChild? row27686Orientation.signs box27686_15_gram484_right 0 0 3 7 (63323387106319) false = box27686_15_gram530_left := by decide +kernel

private def box27686_15_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram484_right 0 0 3 7 (63323387106319) true).map Grid.toRows)
private def box27686_15_gram530_right : Option (Grid 12) := box27686_15_gram530_rightRows.map Grid.ofRows
private theorem box27686_15_gram530_right_eq : splitChild? row27686Orientation.signs box27686_15_gram484_right 0 0 3 7 (63323387106319) true = box27686_15_gram530_right := by decide +kernel

private def box27686_15_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram530_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_15_gram531_run0 : Option (Grid 12) := box27686_15_gram531_run0Rows.map Grid.ofRows
private theorem box27686_15_gram531_run0_eq : (box27686_15_gram530_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_15_gram531_run0 := by decide +kernel

private theorem box27686_15_gram531_run : box27686_15_gram530_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_15_gram531_run0 :=
  box27686_15_gram531_run0_eq

private def box27686_15_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram531_run0 0 0 1 10 (160479671668762) false).map Grid.toRows)
private def box27686_15_gram531_left : Option (Grid 12) := box27686_15_gram531_leftRows.map Grid.ofRows
private theorem box27686_15_gram531_left_eq : splitChild? row27686Orientation.signs box27686_15_gram531_run0 0 0 1 10 (160479671668762) false = box27686_15_gram531_left := by decide +kernel

private def box27686_15_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram531_run0 0 0 1 10 (160479671668762) true).map Grid.toRows)
private def box27686_15_gram531_right : Option (Grid 12) := box27686_15_gram531_rightRows.map Grid.ofRows
private theorem box27686_15_gram531_right_eq : splitChild? row27686Orientation.signs box27686_15_gram531_run0 0 0 1 10 (160479671668762) true = box27686_15_gram531_right := by decide +kernel

private theorem box27686_15_gram532_run : box27686_15_gram531_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram531_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram531_left

private def box27686_15_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram531_left 0 0 1 7 (-153431845380105) false).map Grid.toRows)
private def box27686_15_gram532_left : Option (Grid 12) := box27686_15_gram532_leftRows.map Grid.ofRows
private theorem box27686_15_gram532_left_eq : splitChild? row27686Orientation.signs box27686_15_gram531_left 0 0 1 7 (-153431845380105) false = box27686_15_gram532_left := by decide +kernel

private def box27686_15_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram531_left 0 0 1 7 (-153431845380105) true).map Grid.toRows)
private def box27686_15_gram532_right : Option (Grid 12) := box27686_15_gram532_rightRows.map Grid.ofRows
private theorem box27686_15_gram532_right_eq : splitChild? row27686Orientation.signs box27686_15_gram531_left 0 0 1 7 (-153431845380105) true = box27686_15_gram532_right := by decide +kernel

private def box27686_15_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram532_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531))).map Grid.toRows)
private def box27686_15_gram533_run0 : Option (Grid 12) := box27686_15_gram533_run0Rows.map Grid.ofRows
private theorem box27686_15_gram533_run0_eq : (box27686_15_gram532_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531)) = box27686_15_gram533_run0 := by decide +kernel

private theorem box27686_15_gram533_run : box27686_15_gram532_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531) = box27686_15_gram533_run0 :=
  box27686_15_gram533_run0_eq

def box27686_15_gram533 : Tree 12 := .close 6 0x321021a771a575a132717531
private theorem box27686_15_gram533_checked : box27686_15_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram532_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram533_run (by decide +kernel)

private def box27686_15_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram532_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_15_gram534_run0 : Option (Grid 12) := box27686_15_gram534_run0Rows.map Grid.ofRows
private theorem box27686_15_gram534_run0_eq : (box27686_15_gram532_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_15_gram534_run0 := by decide +kernel

private theorem box27686_15_gram534_run : box27686_15_gram532_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_15_gram534_run0 :=
  box27686_15_gram534_run0_eq

private def box27686_15_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram534_run0 0 0 3 7 (39420056558376) false).map Grid.toRows)
private def box27686_15_gram534_left : Option (Grid 12) := box27686_15_gram534_leftRows.map Grid.ofRows
private theorem box27686_15_gram534_left_eq : splitChild? row27686Orientation.signs box27686_15_gram534_run0 0 0 3 7 (39420056558376) false = box27686_15_gram534_left := by decide +kernel

private def box27686_15_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram534_run0 0 0 3 7 (39420056558376) true).map Grid.toRows)
private def box27686_15_gram534_right : Option (Grid 12) := box27686_15_gram534_rightRows.map Grid.ofRows
private theorem box27686_15_gram534_right_eq : splitChild? row27686Orientation.signs box27686_15_gram534_run0 0 0 3 7 (39420056558376) true = box27686_15_gram534_right := by decide +kernel

private def box27686_15_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram534_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_15_gram535_run0 : Option (Grid 12) := box27686_15_gram535_run0Rows.map Grid.ofRows
private theorem box27686_15_gram535_run0_eq : (box27686_15_gram534_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_15_gram535_run0 := by decide +kernel

private theorem box27686_15_gram535_run : box27686_15_gram534_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_15_gram535_run0 :=
  box27686_15_gram535_run0_eq

private def box27686_15_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram535_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram535_left : Option (Grid 12) := box27686_15_gram535_leftRows.map Grid.ofRows
private theorem box27686_15_gram535_left_eq : splitChild? row27686Orientation.signs box27686_15_gram535_run0 0 0 1 10 (137347822306155) false = box27686_15_gram535_left := by decide +kernel

private def box27686_15_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram535_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram535_right : Option (Grid 12) := box27686_15_gram535_rightRows.map Grid.ofRows
private theorem box27686_15_gram535_right_eq : splitChild? row27686Orientation.signs box27686_15_gram535_run0 0 0 1 10 (137347822306155) true = box27686_15_gram535_right := by decide +kernel

private def box27686_15_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram535_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_15_gram536_run0 : Option (Grid 12) := box27686_15_gram536_run0Rows.map Grid.ofRows
private theorem box27686_15_gram536_run0_eq : (box27686_15_gram535_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_15_gram536_run0 := by decide +kernel

private theorem box27686_15_gram536_run : box27686_15_gram535_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_15_gram536_run0 :=
  box27686_15_gram536_run0_eq

private def box27686_15_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram536_run0 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram536_left : Option (Grid 12) := box27686_15_gram536_leftRows.map Grid.ofRows
private theorem box27686_15_gram536_left_eq : splitChild? row27686Orientation.signs box27686_15_gram536_run0 0 0 1 7 (-133823909161827) false = box27686_15_gram536_left := by decide +kernel

private def box27686_15_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram536_run0 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram536_right : Option (Grid 12) := box27686_15_gram536_rightRows.map Grid.ofRows
private theorem box27686_15_gram536_right_eq : splitChild? row27686Orientation.signs box27686_15_gram536_run0 0 0 1 7 (-133823909161827) true = box27686_15_gram536_right := by decide +kernel

private def box27686_15_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram536_left.bind (run row27686Orientation.signs 30 0xa983a34198a0a4909870a9409740a98390738073435140319870974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031))).map Grid.toRows)
private def box27686_15_gram537_run0 : Option (Grid 12) := box27686_15_gram537_run0Rows.map Grid.ofRows
private theorem box27686_15_gram537_run0_eq : (box27686_15_gram536_left.bind (run row27686Orientation.signs 30 0xa983a34198a0a4909870a9409740a98390738073435140319870974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031)) = box27686_15_gram537_run0 := by decide +kernel

private theorem box27686_15_gram537_run : box27686_15_gram536_left.bind (run row27686Orientation.signs 30 0xa983a34198a0a4909870a9409740a98390738073435140319870974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031) = box27686_15_gram537_run0 :=
  box27686_15_gram537_run0_eq

def box27686_15_gram537 : Tree 12 := .close 30 0xa983a34198a0a4909870a9409740a98390738073435140319870974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031
private theorem box27686_15_gram537_checked : box27686_15_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram537_run (by decide +kernel)

private def box27686_15_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram536_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371))).map Grid.toRows)
private def box27686_15_gram538_run0 : Option (Grid 12) := box27686_15_gram538_run0Rows.map Grid.ofRows
private theorem box27686_15_gram538_run0_eq : (box27686_15_gram536_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371)) = box27686_15_gram538_run0 := by decide +kernel

private theorem box27686_15_gram538_run : box27686_15_gram536_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371) = box27686_15_gram538_run0 :=
  box27686_15_gram538_run0_eq

private def box27686_15_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram538_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram538_left : Option (Grid 12) := box27686_15_gram538_leftRows.map Grid.ofRows
private theorem box27686_15_gram538_left_eq : splitChild? row27686Orientation.signs box27686_15_gram538_run0 0 0 3 7 (27468391284405) false = box27686_15_gram538_left := by decide +kernel

private def box27686_15_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram538_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram538_right : Option (Grid 12) := box27686_15_gram538_rightRows.map Grid.ofRows
private theorem box27686_15_gram538_right_eq : splitChild? row27686Orientation.signs box27686_15_gram538_run0 0 0 3 7 (27468391284405) true = box27686_15_gram538_right := by decide +kernel

private def box27686_15_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram538_left.bind (run row27686Orientation.signs 27 0xa09790a4a094a9839073a34198a0a490a9409840974084a787938493a983a073907380739871a3414031974087a39173914343717031))).map Grid.toRows)
private def box27686_15_gram539_run0 : Option (Grid 12) := box27686_15_gram539_run0Rows.map Grid.ofRows
private theorem box27686_15_gram539_run0_eq : (box27686_15_gram538_left.bind (run row27686Orientation.signs 27 0xa09790a4a094a9839073a34198a0a490a9409840974084a787938493a983a073907380739871a3414031974087a39173914343717031)) = box27686_15_gram539_run0 := by decide +kernel

private theorem box27686_15_gram539_run : box27686_15_gram538_left.bind (run row27686Orientation.signs 27 0xa09790a4a094a9839073a34198a0a490a9409840974084a787938493a983a073907380739871a3414031974087a39173914343717031) = box27686_15_gram539_run0 :=
  box27686_15_gram539_run0_eq

def box27686_15_gram539 : Tree 12 := .close 27 0xa09790a4a094a9839073a34198a0a490a9409840974084a787938493a983a073907380739871a3414031974087a39173914343717031
private theorem box27686_15_gram539_checked : box27686_15_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram538_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram539_run (by decide +kernel)

private def box27686_15_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram538_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031))).map Grid.toRows)
private def box27686_15_gram540_run0 : Option (Grid 12) := box27686_15_gram540_run0Rows.map Grid.ofRows
private theorem box27686_15_gram540_run0_eq : (box27686_15_gram538_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031)) = box27686_15_gram540_run0 := by decide +kernel

private theorem box27686_15_gram540_run : box27686_15_gram538_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031) = box27686_15_gram540_run0 :=
  box27686_15_gram540_run0_eq

def box27686_15_gram540 : Tree 12 := .close 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031
private theorem box27686_15_gram540_checked : box27686_15_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram538_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram540_run (by decide +kernel)

def box27686_15_gram538 : Tree 12 := .split 5 0x87a3a3414031a4714371 3 7 (27468391284405) box27686_15_gram539 box27686_15_gram540
private theorem box27686_15_gram538_checked : box27686_15_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram536_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram538_run box27686_15_gram538_left_eq box27686_15_gram538_right_eq box27686_15_gram539_checked box27686_15_gram540_checked

def box27686_15_gram536 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133823909161827) box27686_15_gram537 box27686_15_gram538
private theorem box27686_15_gram536_checked : box27686_15_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram535_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram536_run box27686_15_gram536_left_eq box27686_15_gram536_right_eq box27686_15_gram537_checked box27686_15_gram538_checked

private def box27686_15_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram535_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1))).map Grid.toRows)
private def box27686_15_gram541_run0 : Option (Grid 12) := box27686_15_gram541_run0Rows.map Grid.ofRows
private theorem box27686_15_gram541_run0_eq : (box27686_15_gram535_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1)) = box27686_15_gram541_run0 := by decide +kernel

private theorem box27686_15_gram541_run : box27686_15_gram535_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1) = box27686_15_gram541_run0 :=
  box27686_15_gram541_run0_eq

private def box27686_15_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram541_run0 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram541_left : Option (Grid 12) := box27686_15_gram541_leftRows.map Grid.ofRows
private theorem box27686_15_gram541_left_eq : splitChild? row27686Orientation.signs box27686_15_gram541_run0 0 0 1 7 (-133823909161827) false = box27686_15_gram541_left := by decide +kernel

private def box27686_15_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram541_run0 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram541_right : Option (Grid 12) := box27686_15_gram541_rightRows.map Grid.ofRows
private theorem box27686_15_gram541_right_eq : splitChild? row27686Orientation.signs box27686_15_gram541_run0 0 0 1 7 (-133823909161827) true = box27686_15_gram541_right := by decide +kernel

private def box27686_15_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram541_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_15_gram542_run0 : Option (Grid 12) := box27686_15_gram542_run0Rows.map Grid.ofRows
private theorem box27686_15_gram542_run0_eq : (box27686_15_gram541_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_15_gram542_run0 := by decide +kernel

private theorem box27686_15_gram542_run : box27686_15_gram541_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_15_gram542_run0 :=
  box27686_15_gram542_run0_eq

def box27686_15_gram542 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_15_gram542_checked : box27686_15_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram541_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram542_run (by decide +kernel)

private def box27686_15_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram541_right.bind (run row27686Orientation.signs 16 0x98a3a9409740907370515031974087a3a0735371a341403175a1a47143717031))).map Grid.toRows)
private def box27686_15_gram543_run0 : Option (Grid 12) := box27686_15_gram543_run0Rows.map Grid.ofRows
private theorem box27686_15_gram543_run0_eq : (box27686_15_gram541_right.bind (run row27686Orientation.signs 16 0x98a3a9409740907370515031974087a3a0735371a341403175a1a47143717031)) = box27686_15_gram543_run0 := by decide +kernel

private theorem box27686_15_gram543_run : box27686_15_gram541_right.bind (run row27686Orientation.signs 16 0x98a3a9409740907370515031974087a3a0735371a341403175a1a47143717031) = box27686_15_gram543_run0 :=
  box27686_15_gram543_run0_eq

private def box27686_15_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram543_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram543_left : Option (Grid 12) := box27686_15_gram543_leftRows.map Grid.ofRows
private theorem box27686_15_gram543_left_eq : splitChild? row27686Orientation.signs box27686_15_gram543_run0 0 0 3 7 (27468391284405) false = box27686_15_gram543_left := by decide +kernel

private def box27686_15_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram543_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram543_right : Option (Grid 12) := box27686_15_gram543_rightRows.map Grid.ofRows
private theorem box27686_15_gram543_right_eq : splitChild? row27686Orientation.signs box27686_15_gram543_run0 0 0 3 7 (27468391284405) true = box27686_15_gram543_right := by decide +kernel

private def box27686_15_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram543_left.bind (run row27686Orientation.signs 14 0x984084a78793849340319840974084a787a387938493807343717031))).map Grid.toRows)
private def box27686_15_gram544_run0 : Option (Grid 12) := box27686_15_gram544_run0Rows.map Grid.ofRows
private theorem box27686_15_gram544_run0_eq : (box27686_15_gram543_left.bind (run row27686Orientation.signs 14 0x984084a78793849340319840974084a787a387938493807343717031)) = box27686_15_gram544_run0 := by decide +kernel

private theorem box27686_15_gram544_run : box27686_15_gram543_left.bind (run row27686Orientation.signs 14 0x984084a78793849340319840974084a787a387938493807343717031) = box27686_15_gram544_run0 :=
  box27686_15_gram544_run0_eq

private def box27686_15_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram544_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram544_left : Option (Grid 12) := box27686_15_gram544_leftRows.map Grid.ofRows
private theorem box27686_15_gram544_left_eq : splitChild? row27686Orientation.signs box27686_15_gram544_run0 0 0 1 10 (148913746987458) false = box27686_15_gram544_left := by decide +kernel

private def box27686_15_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram544_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram544_right : Option (Grid 12) := box27686_15_gram544_rightRows.map Grid.ofRows
private theorem box27686_15_gram544_right_eq : splitChild? row27686Orientation.signs box27686_15_gram544_run0 0 0 1 10 (148913746987458) true = box27686_15_gram544_right := by decide +kernel

private def box27686_15_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram544_left.bind (run row27686Orientation.signs 13 0xa09490a3a9839873a341a490a94087a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_15_gram545_run0 : Option (Grid 12) := box27686_15_gram545_run0Rows.map Grid.ofRows
private theorem box27686_15_gram545_run0_eq : (box27686_15_gram544_left.bind (run row27686Orientation.signs 13 0xa09490a3a9839873a341a490a94087a3a983a073a471a051a341)) = box27686_15_gram545_run0 := by decide +kernel

private theorem box27686_15_gram545_run : box27686_15_gram544_left.bind (run row27686Orientation.signs 13 0xa09490a3a9839873a341a490a94087a3a983a073a471a051a341) = box27686_15_gram545_run0 :=
  box27686_15_gram545_run0_eq

def box27686_15_gram545 : Tree 12 := .close 13 0xa09490a3a9839873a341a490a94087a3a983a073a471a051a341
private theorem box27686_15_gram545_checked : box27686_15_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram545_run (by decide +kernel)

private def box27686_15_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram544_right.bind (run row27686Orientation.signs 5 0x8793987387a375a3a341))).map Grid.toRows)
private def box27686_15_gram546_run0 : Option (Grid 12) := box27686_15_gram546_run0Rows.map Grid.ofRows
private theorem box27686_15_gram546_run0_eq : (box27686_15_gram544_right.bind (run row27686Orientation.signs 5 0x8793987387a375a3a341)) = box27686_15_gram546_run0 := by decide +kernel

private theorem box27686_15_gram546_run : box27686_15_gram544_right.bind (run row27686Orientation.signs 5 0x8793987387a375a3a341) = box27686_15_gram546_run0 :=
  box27686_15_gram546_run0_eq

private def box27686_15_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram546_run0 0 0 1 7 (-124019941052688) false).map Grid.toRows)
private def box27686_15_gram546_left : Option (Grid 12) := box27686_15_gram546_leftRows.map Grid.ofRows
private theorem box27686_15_gram546_left_eq : splitChild? row27686Orientation.signs box27686_15_gram546_run0 0 0 1 7 (-124019941052688) false = box27686_15_gram546_left := by decide +kernel

private def box27686_15_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram546_run0 0 0 1 7 (-124019941052688) true).map Grid.toRows)
private def box27686_15_gram546_right : Option (Grid 12) := box27686_15_gram546_rightRows.map Grid.ofRows
private theorem box27686_15_gram546_right_eq : splitChild? row27686Orientation.signs box27686_15_gram546_run0 0 0 1 7 (-124019941052688) true = box27686_15_gram546_right := by decide +kernel

private def box27686_15_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram546_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_15_gram547_run0 : Option (Grid 12) := box27686_15_gram547_run0Rows.map Grid.ofRows
private theorem box27686_15_gram547_run0_eq : (box27686_15_gram546_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_15_gram547_run0 := by decide +kernel

private theorem box27686_15_gram547_run : box27686_15_gram546_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_15_gram547_run0 :=
  box27686_15_gram547_run0_eq

def box27686_15_gram547 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_15_gram547_checked : box27686_15_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram546_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram547_run (by decide +kernel)

private def box27686_15_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram546_right.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a490a9839073a341a0414031a47143717031))).map Grid.toRows)
private def box27686_15_gram548_run0 : Option (Grid 12) := box27686_15_gram548_run0Rows.map Grid.ofRows
private theorem box27686_15_gram548_run0_eq : (box27686_15_gram546_right.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a490a9839073a341a0414031a47143717031)) = box27686_15_gram548_run0 := by decide +kernel

private theorem box27686_15_gram548_run : box27686_15_gram546_right.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a490a9839073a341a0414031a47143717031) = box27686_15_gram548_run0 :=
  box27686_15_gram548_run0_eq

def box27686_15_gram548 : Tree 12 := .close 13 0xa09490a3a983a341a490a9839073a341a0414031a47143717031
private theorem box27686_15_gram548_checked : box27686_15_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram546_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram548_run (by decide +kernel)

def box27686_15_gram546 : Tree 12 := .split 5 0x8793987387a375a3a341 1 7 (-124019941052688) box27686_15_gram547 box27686_15_gram548
private theorem box27686_15_gram546_checked : box27686_15_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram544_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram546_run box27686_15_gram546_left_eq box27686_15_gram546_right_eq box27686_15_gram547_checked box27686_15_gram548_checked

def box27686_15_gram544 : Tree 12 := .split 14 0x984084a78793849340319840974084a787a387938493807343717031 1 10 (148913746987458) box27686_15_gram545 box27686_15_gram546
private theorem box27686_15_gram544_checked : box27686_15_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram543_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram544_run box27686_15_gram544_left_eq box27686_15_gram544_right_eq box27686_15_gram545_checked box27686_15_gram546_checked

private def box27686_15_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram543_right.bind (run row27686Orientation.signs 30 0x73a8a37575a387935371a341a490a983a073907398a09840974084a7a37587a375a38493a98390738073a34140319740a37553714371705175317031))).map Grid.toRows)
private def box27686_15_gram549_run0 : Option (Grid 12) := box27686_15_gram549_run0Rows.map Grid.ofRows
private theorem box27686_15_gram549_run0_eq : (box27686_15_gram543_right.bind (run row27686Orientation.signs 30 0x73a8a37575a387935371a341a490a983a073907398a09840974084a7a37587a375a38493a98390738073a34140319740a37553714371705175317031)) = box27686_15_gram549_run0 := by decide +kernel

private theorem box27686_15_gram549_run : box27686_15_gram543_right.bind (run row27686Orientation.signs 30 0x73a8a37575a387935371a341a490a983a073907398a09840974084a7a37587a375a38493a98390738073a34140319740a37553714371705175317031) = box27686_15_gram549_run0 :=
  box27686_15_gram549_run0_eq

def box27686_15_gram549 : Tree 12 := .close 30 0x73a8a37575a387935371a341a490a983a073907398a09840974084a7a37587a375a38493a98390738073a34140319740a37553714371705175317031
private theorem box27686_15_gram549_checked : box27686_15_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram543_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram549_run (by decide +kernel)

def box27686_15_gram543 : Tree 12 := .split 16 0x98a3a9409740907370515031974087a3a0735371a341403175a1a47143717031 3 7 (27468391284405) box27686_15_gram544 box27686_15_gram549
private theorem box27686_15_gram543_checked : box27686_15_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram543_run box27686_15_gram543_left_eq box27686_15_gram543_right_eq box27686_15_gram544_checked box27686_15_gram549_checked

def box27686_15_gram541 : Tree 12 := .split 5 0xa0514375507375a154a1 1 7 (-133823909161827) box27686_15_gram542 box27686_15_gram543
private theorem box27686_15_gram541_checked : box27686_15_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram535_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram541_run box27686_15_gram541_left_eq box27686_15_gram541_right_eq box27686_15_gram542_checked box27686_15_gram543_checked

def box27686_15_gram535 : Tree 12 := .split 1 0x7031 1 10 (137347822306155) box27686_15_gram536 box27686_15_gram541
private theorem box27686_15_gram535_checked : box27686_15_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram534_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram535_run box27686_15_gram535_left_eq box27686_15_gram535_right_eq box27686_15_gram536_checked box27686_15_gram541_checked

private def box27686_15_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram534_right.bind (run row27686Orientation.signs 3 0x507375317031))).map Grid.toRows)
private def box27686_15_gram550_run0 : Option (Grid 12) := box27686_15_gram550_run0Rows.map Grid.ofRows
private theorem box27686_15_gram550_run0_eq : (box27686_15_gram534_right.bind (run row27686Orientation.signs 3 0x507375317031)) = box27686_15_gram550_run0 := by decide +kernel

private theorem box27686_15_gram550_run : box27686_15_gram534_right.bind (run row27686Orientation.signs 3 0x507375317031) = box27686_15_gram550_run0 :=
  box27686_15_gram550_run0_eq

private def box27686_15_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram550_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram550_left : Option (Grid 12) := box27686_15_gram550_leftRows.map Grid.ofRows
private theorem box27686_15_gram550_left_eq : splitChild? row27686Orientation.signs box27686_15_gram550_run0 0 0 1 10 (137347822306155) false = box27686_15_gram550_left := by decide +kernel

private def box27686_15_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram550_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram550_right : Option (Grid 12) := box27686_15_gram550_rightRows.map Grid.ofRows
private theorem box27686_15_gram550_right_eq : splitChild? row27686Orientation.signs box27686_15_gram550_run0 0 0 1 10 (137347822306155) true = box27686_15_gram550_right := by decide +kernel

private def box27686_15_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram550_left.bind (run row27686Orientation.signs 4 0x435154a1a471a051))).map Grid.toRows)
private def box27686_15_gram551_run0 : Option (Grid 12) := box27686_15_gram551_run0Rows.map Grid.ofRows
private theorem box27686_15_gram551_run0_eq : (box27686_15_gram550_left.bind (run row27686Orientation.signs 4 0x435154a1a471a051)) = box27686_15_gram551_run0 := by decide +kernel

private theorem box27686_15_gram551_run : box27686_15_gram550_left.bind (run row27686Orientation.signs 4 0x435154a1a471a051) = box27686_15_gram551_run0 :=
  box27686_15_gram551_run0_eq

private def box27686_15_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram551_run0 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram551_left : Option (Grid 12) := box27686_15_gram551_leftRows.map Grid.ofRows
private theorem box27686_15_gram551_left_eq : splitChild? row27686Orientation.signs box27686_15_gram551_run0 0 0 1 7 (-133823909161827) false = box27686_15_gram551_left := by decide +kernel

private def box27686_15_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram551_run0 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram551_right : Option (Grid 12) := box27686_15_gram551_rightRows.map Grid.ofRows
private theorem box27686_15_gram551_right_eq : splitChild? row27686Orientation.signs box27686_15_gram551_run0 0 0 1 7 (-133823909161827) true = box27686_15_gram551_right := by decide +kernel

private def box27686_15_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram551_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_15_gram552_run0 : Option (Grid 12) := box27686_15_gram552_run0Rows.map Grid.ofRows
private theorem box27686_15_gram552_run0_eq : (box27686_15_gram551_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_15_gram552_run0 := by decide +kernel

private theorem box27686_15_gram552_run : box27686_15_gram551_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_15_gram552_run0 :=
  box27686_15_gram552_run0_eq

def box27686_15_gram552 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_15_gram552_checked : box27686_15_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram551_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram552_run (by decide +kernel)

private def box27686_15_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram551_right.bind (run row27686Orientation.signs 24 0x40a990a8a9838073a34198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a47143717031))).map Grid.toRows)
private def box27686_15_gram553_run0 : Option (Grid 12) := box27686_15_gram553_run0Rows.map Grid.ofRows
private theorem box27686_15_gram553_run0_eq : (box27686_15_gram551_right.bind (run row27686Orientation.signs 24 0x40a990a8a9838073a34198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a47143717031)) = box27686_15_gram553_run0 := by decide +kernel

private theorem box27686_15_gram553_run : box27686_15_gram551_right.bind (run row27686Orientation.signs 24 0x40a990a8a9838073a34198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a47143717031) = box27686_15_gram553_run0 :=
  box27686_15_gram553_run0_eq

def box27686_15_gram553 : Tree 12 := .close 24 0x40a990a8a9838073a34198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a47143717031
private theorem box27686_15_gram553_checked : box27686_15_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram551_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram553_run (by decide +kernel)

def box27686_15_gram551 : Tree 12 := .split 4 0x435154a1a471a051 1 7 (-133823909161827) box27686_15_gram552 box27686_15_gram553
private theorem box27686_15_gram551_checked : box27686_15_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram550_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram551_run box27686_15_gram551_left_eq box27686_15_gram551_right_eq box27686_15_gram552_checked box27686_15_gram553_checked

private def box27686_15_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram550_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1))).map Grid.toRows)
private def box27686_15_gram554_run0 : Option (Grid 12) := box27686_15_gram554_run0Rows.map Grid.ofRows
private theorem box27686_15_gram554_run0_eq : (box27686_15_gram550_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1)) = box27686_15_gram554_run0 := by decide +kernel

private theorem box27686_15_gram554_run : box27686_15_gram550_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1) = box27686_15_gram554_run0 :=
  box27686_15_gram554_run0_eq

def box27686_15_gram554 : Tree 12 := .close 4 0xa751753171a575a1
private theorem box27686_15_gram554_checked : box27686_15_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram550_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram554_run (by decide +kernel)

def box27686_15_gram550 : Tree 12 := .split 3 0x507375317031 1 10 (137347822306155) box27686_15_gram551 box27686_15_gram554
private theorem box27686_15_gram550_checked : box27686_15_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram534_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram550_run box27686_15_gram550_left_eq box27686_15_gram550_right_eq box27686_15_gram551_checked box27686_15_gram554_checked

def box27686_15_gram534 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (39420056558376) box27686_15_gram535 box27686_15_gram550
private theorem box27686_15_gram534_checked : box27686_15_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram532_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram534_run box27686_15_gram534_left_eq box27686_15_gram534_right_eq box27686_15_gram535_checked box27686_15_gram550_checked

def box27686_15_gram532 : Tree 12 := .split 0 0x0 1 7 (-153431845380105) box27686_15_gram533 box27686_15_gram534
private theorem box27686_15_gram532_checked : box27686_15_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram531_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram532_run box27686_15_gram532_left_eq box27686_15_gram532_right_eq box27686_15_gram533_checked box27686_15_gram534_checked

private def box27686_15_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram531_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_15_gram555_run0 : Option (Grid 12) := box27686_15_gram555_run0Rows.map Grid.ofRows
private theorem box27686_15_gram555_run0_eq : (box27686_15_gram531_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_15_gram555_run0 := by decide +kernel

private theorem box27686_15_gram555_run : box27686_15_gram531_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_15_gram555_run0 :=
  box27686_15_gram555_run0_eq

private def box27686_15_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram555_run0 0 0 1 7 (-141150510986437) false).map Grid.toRows)
private def box27686_15_gram555_left : Option (Grid 12) := box27686_15_gram555_leftRows.map Grid.ofRows
private theorem box27686_15_gram555_left_eq : splitChild? row27686Orientation.signs box27686_15_gram555_run0 0 0 1 7 (-141150510986437) false = box27686_15_gram555_left := by decide +kernel

private def box27686_15_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram555_run0 0 0 1 7 (-141150510986437) true).map Grid.toRows)
private def box27686_15_gram555_right : Option (Grid 12) := box27686_15_gram555_rightRows.map Grid.ofRows
private theorem box27686_15_gram555_right_eq : splitChild? row27686Orientation.signs box27686_15_gram555_run0 0 0 1 7 (-141150510986437) true = box27686_15_gram555_right := by decide +kernel

private def box27686_15_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram555_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_15_gram556_run0 : Option (Grid 12) := box27686_15_gram556_run0Rows.map Grid.ofRows
private theorem box27686_15_gram556_run0_eq : (box27686_15_gram555_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_15_gram556_run0 := by decide +kernel

private theorem box27686_15_gram556_run : box27686_15_gram555_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_15_gram556_run0 :=
  box27686_15_gram556_run0_eq

def box27686_15_gram556 : Tree 12 := .close 1 0x7531
private theorem box27686_15_gram556_checked : box27686_15_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram556_run (by decide +kernel)

private def box27686_15_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram555_right.bind (run row27686Orientation.signs 19 0x437598a375a3a3515371a94092303210a47575a35471a3517351a05121735073537197417031))).map Grid.toRows)
private def box27686_15_gram557_run0 : Option (Grid 12) := box27686_15_gram557_run0Rows.map Grid.ofRows
private theorem box27686_15_gram557_run0_eq : (box27686_15_gram555_right.bind (run row27686Orientation.signs 19 0x437598a375a3a3515371a94092303210a47575a35471a3517351a05121735073537197417031)) = box27686_15_gram557_run0 := by decide +kernel

private theorem box27686_15_gram557_run : box27686_15_gram555_right.bind (run row27686Orientation.signs 19 0x437598a375a3a3515371a94092303210a47575a35471a3517351a05121735073537197417031) = box27686_15_gram557_run0 :=
  box27686_15_gram557_run0_eq

private def box27686_15_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram557_run0 0 0 1 10 (181434799670652) false).map Grid.toRows)
private def box27686_15_gram557_left : Option (Grid 12) := box27686_15_gram557_leftRows.map Grid.ofRows
private theorem box27686_15_gram557_left_eq : splitChild? row27686Orientation.signs box27686_15_gram557_run0 0 0 1 10 (181434799670652) false = box27686_15_gram557_left := by decide +kernel

private def box27686_15_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram557_run0 0 0 1 10 (181434799670652) true).map Grid.toRows)
private def box27686_15_gram557_right : Option (Grid 12) := box27686_15_gram557_rightRows.map Grid.ofRows
private theorem box27686_15_gram557_right_eq : splitChild? row27686Orientation.signs box27686_15_gram557_run0 0 0 1 10 (181434799670652) true = box27686_15_gram557_right := by decide +kernel

private def box27686_15_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram557_left.bind (run row27686Orientation.signs 32 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a39840974084a787a380a387938493a27390735371a3517351a0517031503140319840974084a7437587a375a380a370a38793849354715371a3517351a0517031503140319840974084a7437587a375a380a370a3849354715371a3517351a051703150314031984084a7437587a375a380a3849380a1a471547153717351a05150314031))).map Grid.toRows)
private def box27686_15_gram558_run0 : Option (Grid 12) := box27686_15_gram558_run0Rows.map Grid.ofRows
private theorem box27686_15_gram558_run0_eq : (box27686_15_gram557_left.bind (run row27686Orientation.signs 32 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a39840974084a787a380a387938493a27390735371a3517351a0517031503140319840974084a7437587a375a380a370a38793849354715371a3517351a0517031503140319840974084a7437587a375a380a370a3849354715371a3517351a051703150314031984084a7437587a375a380a3849380a1a471547153717351a05150314031)) = box27686_15_gram558_run0 := by decide +kernel

private def box27686_15_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram558_run0.bind (run row27686Orientation.signs 32 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a39840974084a787a380a387938493a27390735371a3517351a0517031503140319840974084a7437587a375a380a370a38793849354715371a3517351a051703150314031))).map Grid.toRows)
private def box27686_15_gram558_run32 : Option (Grid 12) := box27686_15_gram558_run32Rows.map Grid.ofRows
private theorem box27686_15_gram558_run32_eq : (box27686_15_gram558_run0.bind (run row27686Orientation.signs 32 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a39840974084a787a380a387938493a27390735371a3517351a0517031503140319840974084a7437587a375a380a370a38793849354715371a3517351a051703150314031)) = box27686_15_gram558_run32 := by decide +kernel

private def box27686_15_gram558_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram558_run32.bind (run row27686Orientation.signs 28 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a398409740))).map Grid.toRows)
private def box27686_15_gram558_run64 : Option (Grid 12) := box27686_15_gram558_run64Rows.map Grid.ofRows
private theorem box27686_15_gram558_run64_eq : (box27686_15_gram558_run32.bind (run row27686Orientation.signs 28 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a398409740)) = box27686_15_gram558_run64 := by decide +kernel

private theorem box27686_15_gram558_run : box27686_15_gram557_left.bind (run row27686Orientation.signs 92 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a39840974084a787a380a387938493a27390735371a3517351a0517031503140319840974084a7437587a375a380a370a38793849354715371a3517351a0517031503140319840974084a7437587a375a380a370a3849354715371a3517351a051703150314031984084a7437587a375a380a3849380a1a471547153717351a05150314031) = box27686_15_gram558_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a39840974084a787a380a387938493a27390735371a3517351a0517031503140319840974084a7437587a375a380a370a38793849354715371a3517351a0517031503140319840974084a7437587a375a380a370a3849354715371a3517351a051703150314031984084a7437587a375a380a3849380a1a471547153717351a05150314031 box27686_15_gram558_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a39840974084a787a380a387938493a27390735371a3517351a0517031503140319840974084a7437587a375a380a370a38793849354715371a3517351a051703150314031 box27686_15_gram558_run32_eq (box27686_15_gram558_run64_eq))

private def box27686_15_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram558_run64 0 0 1 7 (-127683241964993) false).map Grid.toRows)
private def box27686_15_gram558_left : Option (Grid 12) := box27686_15_gram558_leftRows.map Grid.ofRows
private theorem box27686_15_gram558_left_eq : splitChild? row27686Orientation.signs box27686_15_gram558_run64 0 0 1 7 (-127683241964993) false = box27686_15_gram558_left := by decide +kernel

private def box27686_15_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram558_run64 0 0 1 7 (-127683241964993) true).map Grid.toRows)
private def box27686_15_gram558_right : Option (Grid 12) := box27686_15_gram558_rightRows.map Grid.ofRows
private theorem box27686_15_gram558_right_eq : splitChild? row27686Orientation.signs box27686_15_gram558_run64 0 0 1 7 (-127683241964993) true = box27686_15_gram558_right := by decide +kernel

private def box27686_15_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram558_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_15_gram559_run0 : Option (Grid 12) := box27686_15_gram559_run0Rows.map Grid.ofRows
private theorem box27686_15_gram559_run0_eq : (box27686_15_gram558_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_15_gram559_run0 := by decide +kernel

private theorem box27686_15_gram559_run : box27686_15_gram558_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_15_gram559_run0 :=
  box27686_15_gram559_run0_eq

def box27686_15_gram559 : Tree 12 := .close 1 0x7531
private theorem box27686_15_gram559_checked : box27686_15_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram558_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram559_run (by decide +kernel)

private def box27686_15_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram558_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351705170315031403132a09740437587a375a38793a27390735371a3517351705170315031403132a09740437575a3a2739073a4715471537143717351705170315031403132a09740))).map Grid.toRows)
private def box27686_15_gram560_run0 : Option (Grid 12) := box27686_15_gram560_run0Rows.map Grid.ofRows
private theorem box27686_15_gram560_run0_eq : (box27686_15_gram558_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351705170315031403132a09740437587a375a38793a27390735371a3517351705170315031403132a09740437575a3a2739073a4715471537143717351705170315031403132a09740)) = box27686_15_gram560_run0 := by decide +kernel

private def box27686_15_gram560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram560_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517051703150314031))).map Grid.toRows)
private def box27686_15_gram560_run32 : Option (Grid 12) := box27686_15_gram560_run32Rows.map Grid.ofRows
private theorem box27686_15_gram560_run32_eq : (box27686_15_gram560_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517051703150314031)) = box27686_15_gram560_run32 := by decide +kernel

private def box27686_15_gram560_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram560_run32.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a3))).map Grid.toRows)
private def box27686_15_gram560_run64 : Option (Grid 12) := box27686_15_gram560_run64Rows.map Grid.ofRows
private theorem box27686_15_gram560_run64_eq : (box27686_15_gram560_run32.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a3)) = box27686_15_gram560_run64 := by decide +kernel

private def box27686_15_gram560_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram560_run64.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8))).map Grid.toRows)
private def box27686_15_gram560_run96 : Option (Grid 12) := box27686_15_gram560_run96Rows.map Grid.ofRows
private theorem box27686_15_gram560_run96_eq : (box27686_15_gram560_run64.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8)) = box27686_15_gram560_run96 := by decide +kernel

private def box27686_15_gram560_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram560_run96.bind (run row27686Orientation.signs 17 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a3517351))).map Grid.toRows)
private def box27686_15_gram560_run128 : Option (Grid 12) := box27686_15_gram560_run128Rows.map Grid.ofRows
private theorem box27686_15_gram560_run128_eq : (box27686_15_gram560_run96.bind (run row27686Orientation.signs 17 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a3517351)) = box27686_15_gram560_run128 := by decide +kernel

private theorem box27686_15_gram560_run : box27686_15_gram558_right.bind (run row27686Orientation.signs 145 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351705170315031403132a09740437587a375a38793a27390735371a3517351705170315031403132a09740437575a3a2739073a4715471537143717351705170315031403132a09740) = box27686_15_gram560_run128 :=
  run_from_eq row27686Orientation.signs 32 113 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351705170315031403132a09740437587a375a38793a27390735371a3517351705170315031403132a09740437575a3a2739073a4715471537143717351705170315031403132a09740 box27686_15_gram560_run0_eq (run_from_eq row27686Orientation.signs 32 81 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517051703150314031 box27686_15_gram560_run32_eq (run_from_eq row27686Orientation.signs 32 49 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a3 box27686_15_gram560_run64_eq (run_from_eq row27686Orientation.signs 32 17 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8 box27686_15_gram560_run96_eq (box27686_15_gram560_run128_eq))))

def box27686_15_gram560 : Tree 12 := .close 145 0xb265b573b273b753b7325371b3a9a9b8b7a8b37587a39873b573b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a3a983ba739873b573a27352739073b7925371a3517351a051705170315031403192a032a0a9409740b7a8b398b3754375b26587a375a392a38793ba83a983b7839873b573a2735273907354715371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351705170315031403132a09740437587a375a38793a27390735371a3517351705170315031403132a09740437575a3a2739073a4715471537143717351705170315031403132a09740
private theorem box27686_15_gram560_checked : box27686_15_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram558_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram560_run (by decide +kernel)

def box27686_15_gram558 : Tree 12 := .split 92 0x437575a370a3a2739073a3517351703154715371403132a0437575a3a2735371a35132a075a3a27354715371a351735132a075a39840974084a787a380a387938493a27390735371a3517351a0517031503140319840974084a7437587a375a380a370a38793849354715371a3517351a0517031503140319840974084a7437587a375a380a370a3849354715371a3517351a051703150314031984084a7437587a375a380a3849380a1a471547153717351a05150314031 1 7 (-127683241964993) box27686_15_gram559 box27686_15_gram560
private theorem box27686_15_gram558_checked : box27686_15_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram557_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram558_run box27686_15_gram558_left_eq box27686_15_gram558_right_eq box27686_15_gram559_checked box27686_15_gram560_checked

private def box27686_15_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram557_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram561_run0 : Option (Grid 12) := box27686_15_gram561_run0Rows.map Grid.ofRows
private theorem box27686_15_gram561_run0_eq : (box27686_15_gram557_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram561_run0 := by decide +kernel

private theorem box27686_15_gram561_run : box27686_15_gram557_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram561_run0 :=
  box27686_15_gram561_run0_eq

def box27686_15_gram561 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram561_checked : box27686_15_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram557_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram561_run (by decide +kernel)

def box27686_15_gram557 : Tree 12 := .split 19 0x437598a375a3a3515371a94092303210a47575a35471a3517351a05121735073537197417031 1 10 (181434799670652) box27686_15_gram558 box27686_15_gram561
private theorem box27686_15_gram557_checked : box27686_15_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram555_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram557_run box27686_15_gram557_left_eq box27686_15_gram557_right_eq box27686_15_gram558_checked box27686_15_gram561_checked

def box27686_15_gram555 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-141150510986437) box27686_15_gram556 box27686_15_gram557
private theorem box27686_15_gram555_checked : box27686_15_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram531_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram555_run box27686_15_gram555_left_eq box27686_15_gram555_right_eq box27686_15_gram556_checked box27686_15_gram557_checked

def box27686_15_gram531 : Tree 12 := .split 1 0x9173 1 10 (160479671668762) box27686_15_gram532 box27686_15_gram555
private theorem box27686_15_gram531_checked : box27686_15_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram530_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram531_run box27686_15_gram531_left_eq box27686_15_gram531_right_eq box27686_15_gram532_checked box27686_15_gram555_checked

private def box27686_15_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram530_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531))).map Grid.toRows)
private def box27686_15_gram562_run0 : Option (Grid 12) := box27686_15_gram562_run0Rows.map Grid.ofRows
private theorem box27686_15_gram562_run0_eq : (box27686_15_gram530_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531)) = box27686_15_gram562_run0 := by decide +kernel

private theorem box27686_15_gram562_run : box27686_15_gram530_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531) = box27686_15_gram562_run0 :=
  box27686_15_gram562_run0_eq

def box27686_15_gram562 : Tree 12 := .close 7 0x73212130321071a5217332717531
private theorem box27686_15_gram562_checked : box27686_15_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram530_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram562_run (by decide +kernel)

def box27686_15_gram530 : Tree 12 := .split 0 0x0 3 7 (63323387106319) box27686_15_gram531 box27686_15_gram562
theorem box27686_15_gram530_checked : box27686_15_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram484_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram530_run box27686_15_gram530_left_eq box27686_15_gram530_right_eq box27686_15_gram531_checked box27686_15_gram562_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
