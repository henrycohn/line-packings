module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram297_run : box17503_6_gram296_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram296_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram296_left

private def box17503_6_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram296_left 0 0 1 8 (147939440568982) false).map Grid.toRows)
private def box17503_6_gram297_left : Option (Grid 11) := box17503_6_gram297_leftRows.map Grid.ofRows
private theorem box17503_6_gram297_left_eq : splitChild? row17503Orientation.signs box17503_6_gram296_left 0 0 1 8 (147939440568982) false = box17503_6_gram297_left := by decide +kernel

private def box17503_6_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram296_left 0 0 1 8 (147939440568982) true).map Grid.toRows)
private def box17503_6_gram297_right : Option (Grid 11) := box17503_6_gram297_rightRows.map Grid.ofRows
private theorem box17503_6_gram297_right_eq : splitChild? row17503Orientation.signs box17503_6_gram296_left 0 0 1 8 (147939440568982) true = box17503_6_gram297_right := by decide +kernel

private def box17503_6_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram297_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_6_gram298_run0 : Option (Grid 11) := box17503_6_gram298_run0Rows.map Grid.ofRows
private theorem box17503_6_gram298_run0_eq : (box17503_6_gram297_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_6_gram298_run0 := by decide +kernel

private theorem box17503_6_gram298_run : box17503_6_gram297_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_6_gram298_run0 :=
  box17503_6_gram298_run0_eq

def box17503_6_gram298 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_6_gram298_checked : box17503_6_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram297_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram298_run (by decide +kernel)

private theorem box17503_6_gram299_run : box17503_6_gram297_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram297_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram297_right

private def box17503_6_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram297_right 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram299_left : Option (Grid 11) := box17503_6_gram299_leftRows.map Grid.ofRows
private theorem box17503_6_gram299_left_eq : splitChild? row17503Orientation.signs box17503_6_gram297_right 0 0 8 10 (-70029626330935) false = box17503_6_gram299_left := by decide +kernel

private def box17503_6_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram297_right 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram299_right : Option (Grid 11) := box17503_6_gram299_rightRows.map Grid.ofRows
private theorem box17503_6_gram299_right_eq : splitChild? row17503Orientation.signs box17503_6_gram297_right 0 0 8 10 (-70029626330935) true = box17503_6_gram299_right := by decide +kernel

private def box17503_6_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram299_left.bind (run row17503Orientation.signs 8 0x87a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a851a8a381))).map Grid.toRows)
private def box17503_6_gram300_run0 : Option (Grid 11) := box17503_6_gram300_run0Rows.map Grid.ofRows
private theorem box17503_6_gram300_run0_eq : (box17503_6_gram299_left.bind (run row17503Orientation.signs 8 0x87a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a851a8a381)) = box17503_6_gram300_run0 := by decide +kernel

private def box17503_6_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram300_run0.bind (run row17503Orientation.signs 8 0x87a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a8))).map Grid.toRows)
private def box17503_6_gram300_run8 : Option (Grid 11) := box17503_6_gram300_run8Rows.map Grid.ofRows
private theorem box17503_6_gram300_run8_eq : (box17503_6_gram300_run0.bind (run row17503Orientation.signs 8 0x87a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a8)) = box17503_6_gram300_run8 := by decide +kernel

private def box17503_6_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram300_run8.bind (run row17503Orientation.signs 8 0x87a575a1518353a8a38181a787a575a1))).map Grid.toRows)
private def box17503_6_gram300_run16 : Option (Grid 11) := box17503_6_gram300_run16Rows.map Grid.ofRows
private theorem box17503_6_gram300_run16_eq : (box17503_6_gram300_run8.bind (run row17503Orientation.signs 8 0x87a575a1518353a8a38181a787a575a1)) = box17503_6_gram300_run16 := by decide +kernel

private theorem box17503_6_gram300_run : box17503_6_gram299_left.bind (run row17503Orientation.signs 24 0x87a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a851a8a381) = box17503_6_gram300_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x87a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a851a8a381 box17503_6_gram300_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x87a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a8 box17503_6_gram300_run8_eq (box17503_6_gram300_run16_eq))

private def box17503_6_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram300_run16 0 0 1 10 (19150761106380) false).map Grid.toRows)
private def box17503_6_gram300_left : Option (Grid 11) := box17503_6_gram300_leftRows.map Grid.ofRows
private theorem box17503_6_gram300_left_eq : splitChild? row17503Orientation.signs box17503_6_gram300_run16 0 0 1 10 (19150761106380) false = box17503_6_gram300_left := by decide +kernel

private def box17503_6_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram300_run16 0 0 1 10 (19150761106380) true).map Grid.toRows)
private def box17503_6_gram300_right : Option (Grid 11) := box17503_6_gram300_rightRows.map Grid.ofRows
private theorem box17503_6_gram300_right_eq : splitChild? row17503Orientation.signs box17503_6_gram300_run16 0 0 1 10 (19150761106380) true = box17503_6_gram300_right := by decide +kernel

private def box17503_6_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram300_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_6_gram301_run0 : Option (Grid 11) := box17503_6_gram301_run0Rows.map Grid.ofRows
private theorem box17503_6_gram301_run0_eq : (box17503_6_gram300_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_6_gram301_run0 := by decide +kernel

private theorem box17503_6_gram301_run : box17503_6_gram300_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_6_gram301_run0 :=
  box17503_6_gram301_run0_eq

def box17503_6_gram301 : Tree 11 := .close 1 0x87a1
private theorem box17503_6_gram301_checked : box17503_6_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram300_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram301_run (by decide +kernel)

private def box17503_6_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram300_right.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087a9749183a083a07375a174a197817481a371a2518431803171a851a881a7a387a1875187918387a1))).map Grid.toRows)
private def box17503_6_gram302_run0 : Option (Grid 11) := box17503_6_gram302_run0Rows.map Grid.ofRows
private theorem box17503_6_gram302_run0_eq : (box17503_6_gram300_right.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087a9749183a083a07375a174a197817481a371a2518431803171a851a881a7a387a1875187918387a1)) = box17503_6_gram302_run0 := by decide +kernel

private def box17503_6_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram302_run0.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087a9749183a083a07375a174a197817481a371a25184318031))).map Grid.toRows)
private def box17503_6_gram302_run8 : Option (Grid 11) := box17503_6_gram302_run8Rows.map Grid.ofRows
private theorem box17503_6_gram302_run8_eq : (box17503_6_gram302_run0.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087a9749183a083a07375a174a197817481a371a25184318031)) = box17503_6_gram302_run8 := by decide +kernel

private def box17503_6_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram302_run8.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087a9749183a083a073))).map Grid.toRows)
private def box17503_6_gram302_run16 : Option (Grid 11) := box17503_6_gram302_run16Rows.map Grid.ofRows
private theorem box17503_6_gram302_run16_eq : (box17503_6_gram302_run8.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a05187a087a9749183a083a073)) = box17503_6_gram302_run16 := by decide +kernel

private def box17503_6_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram302_run16.bind (run row17503Orientation.signs 4 0x729692a172a19781))).map Grid.toRows)
private def box17503_6_gram302_run24 : Option (Grid 11) := box17503_6_gram302_run24Rows.map Grid.ofRows
private theorem box17503_6_gram302_run24_eq : (box17503_6_gram302_run16.bind (run row17503Orientation.signs 4 0x729692a172a19781)) = box17503_6_gram302_run24 := by decide +kernel

private theorem box17503_6_gram302_run : box17503_6_gram300_right.bind (run row17503Orientation.signs 28 0x729692a172a19781a25121a05187a087a9749183a083a07375a174a197817481a371a2518431803171a851a881a7a387a1875187918387a1) = box17503_6_gram302_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x729692a172a19781a25121a05187a087a9749183a083a07375a174a197817481a371a2518431803171a851a881a7a387a1875187918387a1 box17503_6_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x729692a172a19781a25121a05187a087a9749183a083a07375a174a197817481a371a25184318031 box17503_6_gram302_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x729692a172a19781a25121a05187a087a9749183a083a073 box17503_6_gram302_run16_eq (box17503_6_gram302_run24_eq)))

def box17503_6_gram302 : Tree 11 := .close 28 0x729692a172a19781a25121a05187a087a9749183a083a07375a174a197817481a371a2518431803171a851a881a7a387a1875187918387a1
private theorem box17503_6_gram302_checked : box17503_6_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram300_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram302_run (by decide +kernel)

def box17503_6_gram300 : Tree 11 := .split 24 0x87a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a8a38181a787a575a1518353a851a8a381 1 10 (19150761106380) box17503_6_gram301 box17503_6_gram302
private theorem box17503_6_gram300_checked : box17503_6_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram299_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram300_run box17503_6_gram300_left_eq box17503_6_gram300_right_eq box17503_6_gram301_checked box17503_6_gram302_checked

private def box17503_6_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram299_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_6_gram303_run0 : Option (Grid 11) := box17503_6_gram303_run0Rows.map Grid.ofRows
private theorem box17503_6_gram303_run0_eq : (box17503_6_gram299_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_6_gram303_run0 := by decide +kernel

private theorem box17503_6_gram303_run : box17503_6_gram299_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_6_gram303_run0 :=
  box17503_6_gram303_run0_eq

def box17503_6_gram303 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_6_gram303_checked : box17503_6_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram299_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram303_run (by decide +kernel)

def box17503_6_gram299 : Tree 11 := .split 0 0x0 8 10 (-70029626330935) box17503_6_gram300 box17503_6_gram303
private theorem box17503_6_gram299_checked : box17503_6_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram297_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram299_run box17503_6_gram299_left_eq box17503_6_gram299_right_eq box17503_6_gram300_checked box17503_6_gram303_checked

def box17503_6_gram297 : Tree 11 := .split 0 0x0 1 8 (147939440568982) box17503_6_gram298 box17503_6_gram299
theorem box17503_6_gram297_checked : box17503_6_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram296_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram297_run box17503_6_gram297_left_eq box17503_6_gram297_right_eq box17503_6_gram298_checked box17503_6_gram299_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
