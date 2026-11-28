module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram528_run : box17503_14_gram527_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram527_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram527_left

private def box17503_14_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram527_left 0 0 8 10 (-52726045636846) false).map Grid.toRows)
private def box17503_14_gram528_left : Option (Grid 11) := box17503_14_gram528_leftRows.map Grid.ofRows
private theorem box17503_14_gram528_left_eq : splitChild? row17503Orientation.signs box17503_14_gram527_left 0 0 8 10 (-52726045636846) false = box17503_14_gram528_left := by decide +kernel

private def box17503_14_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram527_left 0 0 8 10 (-52726045636846) true).map Grid.toRows)
private def box17503_14_gram528_right : Option (Grid 11) := box17503_14_gram528_rightRows.map Grid.ofRows
private theorem box17503_14_gram528_right_eq : splitChild? row17503Orientation.signs box17503_14_gram527_left 0 0 8 10 (-52726045636846) true = box17503_14_gram528_right := by decide +kernel

private theorem box17503_14_gram529_run : box17503_14_gram528_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram528_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram528_left

private def box17503_14_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram528_left 0 0 1 8 (152751990878627) false).map Grid.toRows)
private def box17503_14_gram529_left : Option (Grid 11) := box17503_14_gram529_leftRows.map Grid.ofRows
private theorem box17503_14_gram529_left_eq : splitChild? row17503Orientation.signs box17503_14_gram528_left 0 0 1 8 (152751990878627) false = box17503_14_gram529_left := by decide +kernel

private def box17503_14_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram528_left 0 0 1 8 (152751990878627) true).map Grid.toRows)
private def box17503_14_gram529_right : Option (Grid 11) := box17503_14_gram529_rightRows.map Grid.ofRows
private theorem box17503_14_gram529_right_eq : splitChild? row17503Orientation.signs box17503_14_gram528_left 0 0 1 8 (152751990878627) true = box17503_14_gram529_right := by decide +kernel

private theorem box17503_14_gram530_run : box17503_14_gram529_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram529_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram529_left

private def box17503_14_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram529_left 0 0 1 10 (28069434922940) false).map Grid.toRows)
private def box17503_14_gram530_left : Option (Grid 11) := box17503_14_gram530_leftRows.map Grid.ofRows
private theorem box17503_14_gram530_left_eq : splitChild? row17503Orientation.signs box17503_14_gram529_left 0 0 1 10 (28069434922940) false = box17503_14_gram530_left := by decide +kernel

private def box17503_14_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram529_left 0 0 1 10 (28069434922940) true).map Grid.toRows)
private def box17503_14_gram530_right : Option (Grid 11) := box17503_14_gram530_rightRows.map Grid.ofRows
private theorem box17503_14_gram530_right_eq : splitChild? row17503Orientation.signs box17503_14_gram529_left 0 0 1 10 (28069434922940) true = box17503_14_gram530_right := by decide +kernel

private def box17503_14_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram530_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram531_run0 : Option (Grid 11) := box17503_14_gram531_run0Rows.map Grid.ofRows
private theorem box17503_14_gram531_run0_eq : (box17503_14_gram530_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram531_run0 := by decide +kernel

private theorem box17503_14_gram531_run : box17503_14_gram530_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram531_run0 :=
  box17503_14_gram531_run0_eq

def box17503_14_gram531 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram531_checked : box17503_14_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram530_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram531_run (by decide +kernel)

private def box17503_14_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram530_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram532_run0 : Option (Grid 11) := box17503_14_gram532_run0Rows.map Grid.ofRows
private theorem box17503_14_gram532_run0_eq : (box17503_14_gram530_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram532_run0 := by decide +kernel

private theorem box17503_14_gram532_run : box17503_14_gram530_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram532_run0 :=
  box17503_14_gram532_run0_eq

def box17503_14_gram532 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram532_checked : box17503_14_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram530_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram532_run (by decide +kernel)

def box17503_14_gram530 : Tree 11 := .split 0 0x0 1 10 (28069434922940) box17503_14_gram531 box17503_14_gram532
private theorem box17503_14_gram530_checked : box17503_14_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram529_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram530_run box17503_14_gram530_left_eq box17503_14_gram530_right_eq box17503_14_gram531_checked box17503_14_gram532_checked

private theorem box17503_14_gram533_run : box17503_14_gram529_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram529_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram529_right

private def box17503_14_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram529_right 0 0 1 10 (28069434922940) false).map Grid.toRows)
private def box17503_14_gram533_left : Option (Grid 11) := box17503_14_gram533_leftRows.map Grid.ofRows
private theorem box17503_14_gram533_left_eq : splitChild? row17503Orientation.signs box17503_14_gram529_right 0 0 1 10 (28069434922940) false = box17503_14_gram533_left := by decide +kernel

private def box17503_14_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram529_right 0 0 1 10 (28069434922940) true).map Grid.toRows)
private def box17503_14_gram533_right : Option (Grid 11) := box17503_14_gram533_rightRows.map Grid.ofRows
private theorem box17503_14_gram533_right_eq : splitChild? row17503Orientation.signs box17503_14_gram529_right 0 0 1 10 (28069434922940) true = box17503_14_gram533_right := by decide +kernel

private theorem box17503_14_gram534_run : box17503_14_gram533_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram533_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram533_left

private def box17503_14_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram533_left 0 0 8 10 (-77382656350752) false).map Grid.toRows)
private def box17503_14_gram534_left : Option (Grid 11) := box17503_14_gram534_leftRows.map Grid.ofRows
private theorem box17503_14_gram534_left_eq : splitChild? row17503Orientation.signs box17503_14_gram533_left 0 0 8 10 (-77382656350752) false = box17503_14_gram534_left := by decide +kernel

private def box17503_14_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram533_left 0 0 8 10 (-77382656350752) true).map Grid.toRows)
private def box17503_14_gram534_right : Option (Grid 11) := box17503_14_gram534_rightRows.map Grid.ofRows
private theorem box17503_14_gram534_right_eq : splitChild? row17503Orientation.signs box17503_14_gram533_left 0 0 8 10 (-77382656350752) true = box17503_14_gram534_right := by decide +kernel

private def box17503_14_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram534_left.bind (run row17503Orientation.signs 8 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1a871a371a25187318431803171a851a881a7518787a575a151a8518353a8a381))).map Grid.toRows)
private def box17503_14_gram535_run0 : Option (Grid 11) := box17503_14_gram535_run0Rows.map Grid.ofRows
private theorem box17503_14_gram535_run0_eq : (box17503_14_gram534_left.bind (run row17503Orientation.signs 8 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1a871a371a25187318431803171a851a881a7518787a575a151a8518353a8a381)) = box17503_14_gram535_run0 := by decide +kernel

private def box17503_14_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram535_run0.bind (run row17503Orientation.signs 8 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1a871a371a25187318431803171a851a8))).map Grid.toRows)
private def box17503_14_gram535_run8 : Option (Grid 11) := box17503_14_gram535_run8Rows.map Grid.ofRows
private theorem box17503_14_gram535_run8_eq : (box17503_14_gram535_run0.bind (run row17503Orientation.signs 8 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1a871a371a25187318431803171a851a8)) = box17503_14_gram535_run8 := by decide +kernel

private def box17503_14_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram535_run8.bind (run row17503Orientation.signs 8 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1))).map Grid.toRows)
private def box17503_14_gram535_run16 : Option (Grid 11) := box17503_14_gram535_run16Rows.map Grid.ofRows
private theorem box17503_14_gram535_run16_eq : (box17503_14_gram535_run8.bind (run row17503Orientation.signs 8 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1)) = box17503_14_gram535_run16 := by decide +kernel

private def box17503_14_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram535_run16.bind (run row17503Orientation.signs 8 0xa951a921952121a0927672a19781a251))).map Grid.toRows)
private def box17503_14_gram535_run24 : Option (Grid 11) := box17503_14_gram535_run24Rows.map Grid.ofRows
private theorem box17503_14_gram535_run24_eq : (box17503_14_gram535_run16.bind (run row17503Orientation.signs 8 0xa951a921952121a0927672a19781a251)) = box17503_14_gram535_run24 := by decide +kernel

private theorem box17503_14_gram535_run : box17503_14_gram534_left.bind (run row17503Orientation.signs 32 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1a871a371a25187318431803171a851a881a7518787a575a151a8518353a8a381) = box17503_14_gram535_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1a871a371a25187318431803171a851a881a7518787a575a151a8518353a8a381 box17503_14_gram535_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1a871a371a25187318431803171a851a8 box17503_14_gram535_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1 box17503_14_gram535_run16_eq (box17503_14_gram535_run24_eq)))

def box17503_14_gram535 : Tree 11 := .close 32 0xa951a921952121a0927672a19781a25121a05187a0879184a083a07387a184a1a871a371a25187318431803171a851a881a7518787a575a151a8518353a8a381
private theorem box17503_14_gram535_checked : box17503_14_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram534_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram535_run (by decide +kernel)

private def box17503_14_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram534_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram536_run0 : Option (Grid 11) := box17503_14_gram536_run0Rows.map Grid.ofRows
private theorem box17503_14_gram536_run0_eq : (box17503_14_gram534_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram536_run0 := by decide +kernel

private theorem box17503_14_gram536_run : box17503_14_gram534_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram536_run0 :=
  box17503_14_gram536_run0_eq

def box17503_14_gram536 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram536_checked : box17503_14_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram534_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram536_run (by decide +kernel)

def box17503_14_gram534 : Tree 11 := .split 0 0x0 8 10 (-77382656350752) box17503_14_gram535 box17503_14_gram536
private theorem box17503_14_gram534_checked : box17503_14_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram534_run box17503_14_gram534_left_eq box17503_14_gram534_right_eq box17503_14_gram535_checked box17503_14_gram536_checked

private theorem box17503_14_gram537_run : box17503_14_gram533_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram533_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram533_right

private def box17503_14_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram533_right 0 0 8 10 (-77382656350752) false).map Grid.toRows)
private def box17503_14_gram537_left : Option (Grid 11) := box17503_14_gram537_leftRows.map Grid.ofRows
private theorem box17503_14_gram537_left_eq : splitChild? row17503Orientation.signs box17503_14_gram533_right 0 0 8 10 (-77382656350752) false = box17503_14_gram537_left := by decide +kernel

private def box17503_14_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram533_right 0 0 8 10 (-77382656350752) true).map Grid.toRows)
private def box17503_14_gram537_right : Option (Grid 11) := box17503_14_gram537_rightRows.map Grid.ofRows
private theorem box17503_14_gram537_right_eq : splitChild? row17503Orientation.signs box17503_14_gram533_right 0 0 8 10 (-77382656350752) true = box17503_14_gram537_right := by decide +kernel

private def box17503_14_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram537_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_14_gram538_run0 : Option (Grid 11) := box17503_14_gram538_run0Rows.map Grid.ofRows
private theorem box17503_14_gram538_run0_eq : (box17503_14_gram537_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_14_gram538_run0 := by decide +kernel

private theorem box17503_14_gram538_run : box17503_14_gram537_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_14_gram538_run0 :=
  box17503_14_gram538_run0_eq

private def box17503_14_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram538_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram538_left : Option (Grid 11) := box17503_14_gram538_leftRows.map Grid.ofRows
private theorem box17503_14_gram538_left_eq : splitChild? row17503Orientation.signs box17503_14_gram538_run0 0 0 1 8 (176708850399454) false = box17503_14_gram538_left := by decide +kernel

private def box17503_14_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram538_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram538_right : Option (Grid 11) := box17503_14_gram538_rightRows.map Grid.ofRows
private theorem box17503_14_gram538_right_eq : splitChild? row17503Orientation.signs box17503_14_gram538_run0 0 0 1 8 (176708850399454) true = box17503_14_gram538_right := by decide +kernel

private def box17503_14_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram538_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0a98071a8a1875187a087708387a1a25175a851a887a391835183a38193818031))).map Grid.toRows)
private def box17503_14_gram539_run0 : Option (Grid 11) := box17503_14_gram539_run0Rows.map Grid.ofRows
private theorem box17503_14_gram539_run0_eq : (box17503_14_gram538_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0a98071a8a1875187a087708387a1a25175a851a887a391835183a38193818031)) = box17503_14_gram539_run0 := by decide +kernel

private def box17503_14_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram539_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0a98071a8a1875187a087708387a1a251))).map Grid.toRows)
private def box17503_14_gram539_run8 : Option (Grid 11) := box17503_14_gram539_run8Rows.map Grid.ofRows
private theorem box17503_14_gram539_run8_eq : (box17503_14_gram539_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0a98071a8a1875187a087708387a1a251)) = box17503_14_gram539_run8 := by decide +kernel

private def box17503_14_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram539_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0))).map Grid.toRows)
private def box17503_14_gram539_run16 : Option (Grid 11) := box17503_14_gram539_run16Rows.map Grid.ofRows
private theorem box17503_14_gram539_run16_eq : (box17503_14_gram539_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0)) = box17503_14_gram539_run16 := by decide +kernel

private def box17503_14_gram539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram539_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a051874296))).map Grid.toRows)
private def box17503_14_gram539_run24 : Option (Grid 11) := box17503_14_gram539_run24Rows.map Grid.ofRows
private theorem box17503_14_gram539_run24_eq : (box17503_14_gram539_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a051874296)) = box17503_14_gram539_run24 := by decide +kernel

private def box17503_14_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram539_run24.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_14_gram539_run32 : Option (Grid 11) := box17503_14_gram539_run32Rows.map Grid.ofRows
private theorem box17503_14_gram539_run32_eq : (box17503_14_gram539_run24.bind (run row17503Orientation.signs 1 0xa942)) = box17503_14_gram539_run32 := by decide +kernel

private theorem box17503_14_gram539_run : box17503_14_gram538_left.bind (run row17503Orientation.signs 33 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0a98071a8a1875187a087708387a1a25175a851a887a391835183a38193818031) = box17503_14_gram539_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0a98071a8a1875187a087708387a1a25175a851a887a391835183a38193818031 box17503_14_gram539_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0a98071a8a1875187a087708387a1a251 box17503_14_gram539_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0 box17503_14_gram539_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa94292a142a1a2514251a92121a051874296 box17503_14_gram539_run24_eq (box17503_14_gram539_run32_eq))))

def box17503_14_gram539 : Tree 11 := .close 33 0xa94292a142a1a2514251a92121a0518742969276728575a154a19781a25182a021a0a98071a8a1875187a087708387a1a25175a851a887a391835183a38193818031
private theorem box17503_14_gram539_checked : box17503_14_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram538_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram539_run (by decide +kernel)

private def box17503_14_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram538_right.bind (run row17503Orientation.signs 6 0x518353a8a083a38184318031))).map Grid.toRows)
private def box17503_14_gram540_run0 : Option (Grid 11) := box17503_14_gram540_run0Rows.map Grid.ofRows
private theorem box17503_14_gram540_run0_eq : (box17503_14_gram538_right.bind (run row17503Orientation.signs 6 0x518353a8a083a38184318031)) = box17503_14_gram540_run0 := by decide +kernel

private theorem box17503_14_gram540_run : box17503_14_gram538_right.bind (run row17503Orientation.signs 6 0x518353a8a083a38184318031) = box17503_14_gram540_run0 :=
  box17503_14_gram540_run0_eq

private def box17503_14_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram540_run0 0 0 1 10 (40397740279893) false).map Grid.toRows)
private def box17503_14_gram540_left : Option (Grid 11) := box17503_14_gram540_leftRows.map Grid.ofRows
private theorem box17503_14_gram540_left_eq : splitChild? row17503Orientation.signs box17503_14_gram540_run0 0 0 1 10 (40397740279893) false = box17503_14_gram540_left := by decide +kernel

private def box17503_14_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram540_run0 0 0 1 10 (40397740279893) true).map Grid.toRows)
private def box17503_14_gram540_right : Option (Grid 11) := box17503_14_gram540_rightRows.map Grid.ofRows
private theorem box17503_14_gram540_right_eq : splitChild? row17503Orientation.signs box17503_14_gram540_run0 0 0 1 10 (40397740279893) true = box17503_14_gram540_right := by decide +kernel

private def box17503_14_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram540_left.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25171a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram541_run0 : Option (Grid 11) := box17503_14_gram541_run0Rows.map Grid.ofRows
private theorem box17503_14_gram541_run0_eq : (box17503_14_gram540_left.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25171a851a887a384a1a381a081)) = box17503_14_gram541_run0 := by decide +kernel

private def box17503_14_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram541_run0.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a071a85187a0879384708387a175a154a1))).map Grid.toRows)
private def box17503_14_gram541_run8 : Option (Grid 11) := box17503_14_gram541_run8Rows.map Grid.ofRows
private theorem box17503_14_gram541_run8_eq : (box17503_14_gram541_run0.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a071a85187a0879384708387a175a154a1)) = box17503_14_gram541_run8 := by decide +kernel

private def box17503_14_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram541_run8.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a0))).map Grid.toRows)
private def box17503_14_gram541_run16 : Option (Grid 11) := box17503_14_gram541_run16Rows.map Grid.ofRows
private theorem box17503_14_gram541_run16_eq : (box17503_14_gram541_run8.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a0)) = box17503_14_gram541_run16 := by decide +kernel

private def box17503_14_gram541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram541_run16.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980321092769781a2517251425190414031))).map Grid.toRows)
private def box17503_14_gram541_run24 : Option (Grid 11) := box17503_14_gram541_run24Rows.map Grid.ofRows
private theorem box17503_14_gram541_run24_eq : (box17503_14_gram541_run16.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980321092769781a2517251425190414031)) = box17503_14_gram541_run24 := by decide +kernel

private def box17503_14_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram541_run24.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980))).map Grid.toRows)
private def box17503_14_gram541_run32 : Option (Grid 11) := box17503_14_gram541_run32Rows.map Grid.ofRows
private theorem box17503_14_gram541_run32_eq : (box17503_14_gram541_run24.bind (run row17503Orientation.signs 8 0xa294a9749243976292a142a1a251a92121a0a980)) = box17503_14_gram541_run32 := by decide +kernel

private def box17503_14_gram541_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram541_run32.bind (run row17503Orientation.signs 2 0xa294a974))).map Grid.toRows)
private def box17503_14_gram541_run40 : Option (Grid 11) := box17503_14_gram541_run40Rows.map Grid.ofRows
private theorem box17503_14_gram541_run40_eq : (box17503_14_gram541_run32.bind (run row17503Orientation.signs 2 0xa294a974)) = box17503_14_gram541_run40 := by decide +kernel

private theorem box17503_14_gram541_run : box17503_14_gram540_left.bind (run row17503Orientation.signs 42 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25171a851a887a384a1a381a081) = box17503_14_gram541_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25171a851a887a384a1a381a081 box17503_14_gram541_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a071a85187a0879384708387a175a154a1 box17503_14_gram541_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a0 box17503_14_gram541_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa294a9749243976292a142a1a251a92121a0a980321092769781a2517251425190414031 box17503_14_gram541_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa294a9749243976292a142a1a251a92121a0a980 box17503_14_gram541_run32_eq (box17503_14_gram541_run40_eq)))))

def box17503_14_gram541 : Tree 11 := .close 42 0xa294a9749243976292a142a1a251a92121a0a980321092769781a251725142519041403121a05187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25171a851a887a384a1a381a081
private theorem box17503_14_gram541_checked : box17503_14_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram540_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram541_run (by decide +kernel)

private def box17503_14_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram540_right.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_14_gram542_run0 : Option (Grid 11) := box17503_14_gram542_run0Rows.map Grid.ofRows
private theorem box17503_14_gram542_run0_eq : (box17503_14_gram540_right.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_14_gram542_run0 := by decide +kernel

private theorem box17503_14_gram542_run : box17503_14_gram540_right.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_14_gram542_run0 :=
  box17503_14_gram542_run0_eq

private def box17503_14_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram542_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram542_left : Option (Grid 11) := box17503_14_gram542_leftRows.map Grid.ofRows
private theorem box17503_14_gram542_left_eq : splitChild? row17503Orientation.signs box17503_14_gram542_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram542_left := by decide +kernel

private def box17503_14_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram542_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram542_right : Option (Grid 11) := box17503_14_gram542_rightRows.map Grid.ofRows
private theorem box17503_14_gram542_right_eq : splitChild? row17503Orientation.signs box17503_14_gram542_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram542_right := by decide +kernel

private def box17503_14_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram542_left.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0a25121a05187938475a174a174814381a25151a8a087a984708387a184a1a081))).map Grid.toRows)
private def box17503_14_gram543_run0 : Option (Grid 11) := box17503_14_gram543_run0Rows.map Grid.ofRows
private theorem box17503_14_gram543_run0_eq : (box17503_14_gram542_left.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0a25121a05187938475a174a174814381a25151a8a087a984708387a184a1a081)) = box17503_14_gram543_run0 := by decide +kernel

private def box17503_14_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram543_run0.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0a25121a05187938475a174a174814381))).map Grid.toRows)
private def box17503_14_gram543_run8 : Option (Grid 11) := box17503_14_gram543_run8Rows.map Grid.ofRows
private theorem box17503_14_gram543_run8_eq : (box17503_14_gram543_run0.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0a25121a05187938475a174a174814381)) = box17503_14_gram543_run8 := by decide +kernel

private def box17503_14_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram543_run8.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0))).map Grid.toRows)
private def box17503_14_gram543_run16 : Option (Grid 11) := box17503_14_gram543_run16Rows.map Grid.ofRows
private theorem box17503_14_gram543_run16_eq : (box17503_14_gram543_run8.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0)) = box17503_14_gram543_run16 := by decide +kernel

private def box17503_14_gram543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram543_run16.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0))).map Grid.toRows)
private def box17503_14_gram543_run24 : Option (Grid 11) := box17503_14_gram543_run24Rows.map Grid.ofRows
private theorem box17503_14_gram543_run24_eq : (box17503_14_gram543_run16.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0)) = box17503_14_gram543_run24 := by decide +kernel

private def box17503_14_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram543_run24.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a17251))).map Grid.toRows)
private def box17503_14_gram543_run32 : Option (Grid 11) := box17503_14_gram543_run32Rows.map Grid.ofRows
private theorem box17503_14_gram543_run32_eq : (box17503_14_gram543_run24.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a17251)) = box17503_14_gram543_run32 := by decide +kernel

private def box17503_14_gram543_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram543_run32.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0))).map Grid.toRows)
private def box17503_14_gram543_run40 : Option (Grid 11) := box17503_14_gram543_run40Rows.map Grid.ofRows
private theorem box17503_14_gram543_run40_eq : (box17503_14_gram543_run32.bind (run row17503Orientation.signs 8 0x91a29276a2859243976272a142a182a021a0)) = box17503_14_gram543_run40 := by decide +kernel

private def box17503_14_gram543_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram543_run40.bind (run row17503Orientation.signs 1 0x91a2))).map Grid.toRows)
private def box17503_14_gram543_run48 : Option (Grid 11) := box17503_14_gram543_run48Rows.map Grid.ofRows
private theorem box17503_14_gram543_run48_eq : (box17503_14_gram543_run40.bind (run row17503Orientation.signs 1 0x91a2)) = box17503_14_gram543_run48 := by decide +kernel

private theorem box17503_14_gram543_run : box17503_14_gram542_left.bind (run row17503Orientation.signs 49 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0a25121a05187938475a174a174814381a25151a8a087a984708387a184a1a081) = box17503_14_gram543_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0a25121a05187938475a174a174814381a25151a8a087a984708387a184a1a081 box17503_14_gram543_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0a25121a05187938475a174a174814381 box17503_14_gram543_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0 box17503_14_gram543_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0 box17503_14_gram543_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a17251 box17503_14_gram543_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x91a29276a2859243976272a142a182a021a0 box17503_14_gram543_run40_eq (box17503_14_gram543_run48_eq))))))

private def box17503_14_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram543_run48 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram543_left : Option (Grid 11) := box17503_14_gram543_leftRows.map Grid.ofRows
private theorem box17503_14_gram543_left_eq : splitChild? row17503Orientation.signs box17503_14_gram543_run48 0 0 1 8 (188687280159868) false = box17503_14_gram543_left := by decide +kernel

private def box17503_14_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram543_run48 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram543_right : Option (Grid 11) := box17503_14_gram543_rightRows.map Grid.ofRows
private theorem box17503_14_gram543_right_eq : splitChild? row17503Orientation.signs box17503_14_gram543_run48 0 0 1 8 (188687280159868) true = box17503_14_gram543_right := by decide +kernel

private def box17503_14_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram543_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a2859184a9749243976284a182a1978143813210))).map Grid.toRows)
private def box17503_14_gram544_run0 : Option (Grid 11) := box17503_14_gram544_run0Rows.map Grid.ofRows
private theorem box17503_14_gram544_run0_eq : (box17503_14_gram543_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a2859184a9749243976284a182a1978143813210)) = box17503_14_gram544_run0 := by decide +kernel

private def box17503_14_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram544_run0.bind (run row17503Orientation.signs 6 0x21a921a772969276a2859184))).map Grid.toRows)
private def box17503_14_gram544_run8 : Option (Grid 11) := box17503_14_gram544_run8Rows.map Grid.ofRows
private theorem box17503_14_gram544_run8_eq : (box17503_14_gram544_run0.bind (run row17503Orientation.signs 6 0x21a921a772969276a2859184)) = box17503_14_gram544_run8 := by decide +kernel

private theorem box17503_14_gram544_run : box17503_14_gram543_left.bind (run row17503Orientation.signs 14 0x21a921a772969276a2859184a9749243976284a182a1978143813210) = box17503_14_gram544_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a921a772969276a2859184a9749243976284a182a1978143813210 box17503_14_gram544_run0_eq (box17503_14_gram544_run8_eq)

def box17503_14_gram544 : Tree 11 := .close 14 0x21a921a772969276a2859184a9749243976284a182a1978143813210
private theorem box17503_14_gram544_checked : box17503_14_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram543_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram544_run (by decide +kernel)

private def box17503_14_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram543_right.bind (run row17503Orientation.signs 8 0xa294a9744293976292a142a1a251a92121a051a851879276a285a9849384918484a172a197814381a081803182a021a0))).map Grid.toRows)
private def box17503_14_gram545_run0 : Option (Grid 11) := box17503_14_gram545_run0Rows.map Grid.ofRows
private theorem box17503_14_gram545_run0_eq : (box17503_14_gram543_right.bind (run row17503Orientation.signs 8 0xa294a9744293976292a142a1a251a92121a051a851879276a285a9849384918484a172a197814381a081803182a021a0)) = box17503_14_gram545_run0 := by decide +kernel

private def box17503_14_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram545_run0.bind (run row17503Orientation.signs 8 0xa294a9744293976292a142a1a251a92121a051a851879276a285a98493849184))).map Grid.toRows)
private def box17503_14_gram545_run8 : Option (Grid 11) := box17503_14_gram545_run8Rows.map Grid.ofRows
private theorem box17503_14_gram545_run8_eq : (box17503_14_gram545_run0.bind (run row17503Orientation.signs 8 0xa294a9744293976292a142a1a251a92121a051a851879276a285a98493849184)) = box17503_14_gram545_run8 := by decide +kernel

private def box17503_14_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram545_run8.bind (run row17503Orientation.signs 8 0xa294a9744293976292a142a1a251a921))).map Grid.toRows)
private def box17503_14_gram545_run16 : Option (Grid 11) := box17503_14_gram545_run16Rows.map Grid.ofRows
private theorem box17503_14_gram545_run16_eq : (box17503_14_gram545_run8.bind (run row17503Orientation.signs 8 0xa294a9744293976292a142a1a251a921)) = box17503_14_gram545_run16 := by decide +kernel

private theorem box17503_14_gram545_run : box17503_14_gram543_right.bind (run row17503Orientation.signs 24 0xa294a9744293976292a142a1a251a92121a051a851879276a285a9849384918484a172a197814381a081803182a021a0) = box17503_14_gram545_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa294a9744293976292a142a1a251a92121a051a851879276a285a9849384918484a172a197814381a081803182a021a0 box17503_14_gram545_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa294a9744293976292a142a1a251a92121a051a851879276a285a98493849184 box17503_14_gram545_run8_eq (box17503_14_gram545_run16_eq))

def box17503_14_gram545 : Tree 11 := .close 24 0xa294a9744293976292a142a1a251a92121a051a851879276a285a9849384918484a172a197814381a081803182a021a0
private theorem box17503_14_gram545_checked : box17503_14_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram543_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram545_run (by decide +kernel)

def box17503_14_gram543 : Tree 11 := .split 49 0x91a29276a2859243976272a142a182a021a0a285924382a032109276a28542a1725182a0a28582a0a28582a0a28582a021a0a251425121a0518775a154a1a25121a0a25121a05187938475a174a174814381a25151a8a087a984708387a184a1a081 1 8 (188687280159868) box17503_14_gram544 box17503_14_gram545
private theorem box17503_14_gram543_checked : box17503_14_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram542_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram543_run box17503_14_gram543_left_eq box17503_14_gram543_right_eq box17503_14_gram544_checked box17503_14_gram545_checked

private def box17503_14_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram542_right.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25151a8a984918487a384a1a081))).map Grid.toRows)
private def box17503_14_gram546_run0 : Option (Grid 11) := box17503_14_gram546_run0Rows.map Grid.ofRows
private theorem box17503_14_gram546_run0_eq : (box17503_14_gram542_right.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25151a8a984918487a384a1a081)) = box17503_14_gram546_run0 := by decide +kernel

private def box17503_14_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram546_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a071a85187a0879384708387a175a154a1))).map Grid.toRows)
private def box17503_14_gram546_run8 : Option (Grid 11) := box17503_14_gram546_run8Rows.map Grid.ofRows
private theorem box17503_14_gram546_run8_eq : (box17503_14_gram546_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a071a85187a0879384708387a175a154a1)) = box17503_14_gram546_run8 := by decide +kernel

private def box17503_14_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram546_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a0))).map Grid.toRows)
private def box17503_14_gram546_run16 : Option (Grid 11) := box17503_14_gram546_run16Rows.map Grid.ofRows
private theorem box17503_14_gram546_run16_eq : (box17503_14_gram546_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a0)) = box17503_14_gram546_run16 := by decide +kernel

private def box17503_14_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram546_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a0))).map Grid.toRows)
private def box17503_14_gram546_run24 : Option (Grid 11) := box17503_14_gram546_run24Rows.map Grid.ofRows
private theorem box17503_14_gram546_run24_eq : (box17503_14_gram546_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a0)) = box17503_14_gram546_run24 := by decide +kernel

private def box17503_14_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram546_run24.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a9749243))).map Grid.toRows)
private def box17503_14_gram546_run32 : Option (Grid 11) := box17503_14_gram546_run32Rows.map Grid.ofRows
private theorem box17503_14_gram546_run32_eq : (box17503_14_gram546_run24.bind (run row17503Orientation.signs 8 0xa94242a1a92121a042989276a9749243)) = box17503_14_gram546_run32 := by decide +kernel

private theorem box17503_14_gram546_run : box17503_14_gram542_right.bind (run row17503Orientation.signs 40 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25151a8a984918487a384a1a081) = box17503_14_gram546_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25151a8a984918487a384a1a081 box17503_14_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a071a85187a0879384708387a175a154a1 box17503_14_gram546_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a0 box17503_14_gram546_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a0 box17503_14_gram546_run24_eq (box17503_14_gram546_run32_eq))))

def box17503_14_gram546 : Tree 11 := .close 40 0xa94242a1a92121a042989276a974924392a142a19781a2517251425182a021a032105187918375a174a17451a25121a071a85187a0879384708387a175a154a14381a25151a8a984918487a384a1a081
private theorem box17503_14_gram546_checked : box17503_14_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram542_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram546_run (by decide +kernel)

def box17503_14_gram542 : Tree 11 := .split 2 0x87a3a381 8 10 (-89710961707705) box17503_14_gram543 box17503_14_gram546
private theorem box17503_14_gram542_checked : box17503_14_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram540_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram542_run box17503_14_gram542_left_eq box17503_14_gram542_right_eq box17503_14_gram543_checked box17503_14_gram546_checked

def box17503_14_gram540 : Tree 11 := .split 6 0x518353a8a083a38184318031 1 10 (40397740279893) box17503_14_gram541 box17503_14_gram542
private theorem box17503_14_gram540_checked : box17503_14_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram538_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram540_run box17503_14_gram540_left_eq box17503_14_gram540_right_eq box17503_14_gram541_checked box17503_14_gram542_checked

def box17503_14_gram538 : Tree 11 := .split 2 0x53a8a381 1 8 (176708850399454) box17503_14_gram539 box17503_14_gram540
private theorem box17503_14_gram538_checked : box17503_14_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram537_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram538_run box17503_14_gram538_left_eq box17503_14_gram538_right_eq box17503_14_gram539_checked box17503_14_gram540_checked

private theorem box17503_14_gram547_run : box17503_14_gram537_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram537_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram537_right

private def box17503_14_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram537_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram547_left : Option (Grid 11) := box17503_14_gram547_leftRows.map Grid.ofRows
private theorem box17503_14_gram547_left_eq : splitChild? row17503Orientation.signs box17503_14_gram537_right 0 0 1 8 (176708850399454) false = box17503_14_gram547_left := by decide +kernel

private def box17503_14_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram537_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram547_right : Option (Grid 11) := box17503_14_gram547_rightRows.map Grid.ofRows
private theorem box17503_14_gram547_right_eq : splitChild? row17503Orientation.signs box17503_14_gram537_right 0 0 1 8 (176708850399454) true = box17503_14_gram547_right := by decide +kernel

private def box17503_14_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram547_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram548_run0 : Option (Grid 11) := box17503_14_gram548_run0Rows.map Grid.ofRows
private theorem box17503_14_gram548_run0_eq : (box17503_14_gram547_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram548_run0 := by decide +kernel

private theorem box17503_14_gram548_run : box17503_14_gram547_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram548_run0 :=
  box17503_14_gram548_run0_eq

def box17503_14_gram548 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram548_checked : box17503_14_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram547_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram548_run (by decide +kernel)

private def box17503_14_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram547_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871a3718431803175a871a851a881a7a18791835183708387a153a871a887a3a381))).map Grid.toRows)
private def box17503_14_gram549_run0 : Option (Grid 11) := box17503_14_gram549_run0Rows.map Grid.ofRows
private theorem box17503_14_gram549_run0_eq : (box17503_14_gram547_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871a3718431803175a871a851a881a7a18791835183708387a153a871a887a3a381)) = box17503_14_gram549_run0 := by decide +kernel

private def box17503_14_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram549_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871a3718431803175a871a851a881a7a187))).map Grid.toRows)
private def box17503_14_gram549_run8 : Option (Grid 11) := box17503_14_gram549_run8Rows.map Grid.ofRows
private theorem box17503_14_gram549_run8_eq : (box17503_14_gram549_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871a3718431803175a871a851a881a7a187)) = box17503_14_gram549_run8 := by decide +kernel

private def box17503_14_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram549_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871))).map Grid.toRows)
private def box17503_14_gram549_run16 : Option (Grid 11) := box17503_14_gram549_run16Rows.map Grid.ofRows
private theorem box17503_14_gram549_run16_eq : (box17503_14_gram549_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871)) = box17503_14_gram549_run16 := by decide +kernel

private def box17503_14_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram549_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974))).map Grid.toRows)
private def box17503_14_gram549_run24 : Option (Grid 11) := box17503_14_gram549_run24Rows.map Grid.ofRows
private theorem box17503_14_gram549_run24_eq : (box17503_14_gram549_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974)) = box17503_14_gram549_run24 := by decide +kernel

private def box17503_14_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram549_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251))).map Grid.toRows)
private def box17503_14_gram549_run32 : Option (Grid 11) := box17503_14_gram549_run32Rows.map Grid.ofRows
private theorem box17503_14_gram549_run32_eq : (box17503_14_gram549_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251)) = box17503_14_gram549_run32 := by decide +kernel

private def box17503_14_gram549_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram549_run32.bind (run row17503Orientation.signs 7 0xa94292a142a1a291a2514251a921))).map Grid.toRows)
private def box17503_14_gram549_run40 : Option (Grid 11) := box17503_14_gram549_run40Rows.map Grid.ofRows
private theorem box17503_14_gram549_run40_eq : (box17503_14_gram549_run32.bind (run row17503Orientation.signs 7 0xa94292a142a1a291a2514251a921)) = box17503_14_gram549_run40 := by decide +kernel

private theorem box17503_14_gram549_run : box17503_14_gram547_right.bind (run row17503Orientation.signs 47 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871a3718431803175a871a851a881a7a18791835183708387a153a871a887a3a381) = box17503_14_gram549_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871a3718431803175a871a851a881a7a18791835183708387a153a871a887a3a381 box17503_14_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871a3718431803175a871a851a881a7a187 box17503_14_gram549_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871 box17503_14_gram549_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974 box17503_14_gram549_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251 box17503_14_gram549_run32_eq (box17503_14_gram549_run40_eq)))))

def box17503_14_gram549 : Tree 11 := .close 47 0xa94292a142a1a291a2514251a92121a021a992769184a9749781a2517251215050a884a75187a08791a49184a974a08375a184a174a154a197817481a871a3718431803175a871a851a881a7a18791835183708387a153a871a887a3a381
private theorem box17503_14_gram549_checked : box17503_14_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram547_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram549_run (by decide +kernel)

def box17503_14_gram547 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram548 box17503_14_gram549
private theorem box17503_14_gram547_checked : box17503_14_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram537_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram547_run box17503_14_gram547_left_eq box17503_14_gram547_right_eq box17503_14_gram548_checked box17503_14_gram549_checked

def box17503_14_gram537 : Tree 11 := .split 0 0x0 8 10 (-77382656350752) box17503_14_gram538 box17503_14_gram547
private theorem box17503_14_gram537_checked : box17503_14_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram533_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram537_run box17503_14_gram537_left_eq box17503_14_gram537_right_eq box17503_14_gram538_checked box17503_14_gram547_checked

def box17503_14_gram533 : Tree 11 := .split 0 0x0 1 10 (28069434922940) box17503_14_gram534 box17503_14_gram537
private theorem box17503_14_gram533_checked : box17503_14_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram529_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram533_run box17503_14_gram533_left_eq box17503_14_gram533_right_eq box17503_14_gram534_checked box17503_14_gram537_checked

def box17503_14_gram529 : Tree 11 := .split 0 0x0 1 8 (152751990878627) box17503_14_gram530 box17503_14_gram533
private theorem box17503_14_gram529_checked : box17503_14_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram528_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram529_run box17503_14_gram529_left_eq box17503_14_gram529_right_eq box17503_14_gram530_checked box17503_14_gram533_checked

private def box17503_14_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram528_right.bind (run row17503Orientation.signs 8 0x31a881a7a38787a3a183a831a38787a3a38787a1))).map Grid.toRows)
private def box17503_14_gram550_run0 : Option (Grid 11) := box17503_14_gram550_run0Rows.map Grid.ofRows
private theorem box17503_14_gram550_run0_eq : (box17503_14_gram528_right.bind (run row17503Orientation.signs 8 0x31a881a7a38787a3a183a831a38787a3a38787a1)) = box17503_14_gram550_run0 := by decide +kernel

private def box17503_14_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram550_run0.bind (run row17503Orientation.signs 2 0x31a881a7))).map Grid.toRows)
private def box17503_14_gram550_run8 : Option (Grid 11) := box17503_14_gram550_run8Rows.map Grid.ofRows
private theorem box17503_14_gram550_run8_eq : (box17503_14_gram550_run0.bind (run row17503Orientation.signs 2 0x31a881a7)) = box17503_14_gram550_run8 := by decide +kernel

private theorem box17503_14_gram550_run : box17503_14_gram528_right.bind (run row17503Orientation.signs 10 0x31a881a7a38787a3a183a831a38787a3a38787a1) = box17503_14_gram550_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x31a881a7a38787a3a183a831a38787a3a38787a1 box17503_14_gram550_run0_eq (box17503_14_gram550_run8_eq)

def box17503_14_gram550 : Tree 11 := .close 10 0x31a881a7a38787a3a183a831a38787a3a38787a1
private theorem box17503_14_gram550_checked : box17503_14_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram528_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram550_run (by decide +kernel)

def box17503_14_gram528 : Tree 11 := .split 0 0x0 8 10 (-52726045636846) box17503_14_gram529 box17503_14_gram550
theorem box17503_14_gram528_checked : box17503_14_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram527_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram528_run box17503_14_gram528_left_eq box17503_14_gram528_right_eq box17503_14_gram529_checked box17503_14_gram550_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
