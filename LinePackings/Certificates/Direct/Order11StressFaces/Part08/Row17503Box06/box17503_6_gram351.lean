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
private theorem box17503_6_gram351_run : box17503_6_gram295_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram295_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram295_right

private def box17503_6_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram295_right 0 0 1 10 (44590193718657) false).map Grid.toRows)
private def box17503_6_gram351_left : Option (Grid 11) := box17503_6_gram351_leftRows.map Grid.ofRows
private theorem box17503_6_gram351_left_eq : splitChild? row17503Orientation.signs box17503_6_gram295_right 0 0 1 10 (44590193718657) false = box17503_6_gram351_left := by decide +kernel

private def box17503_6_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram295_right 0 0 1 10 (44590193718657) true).map Grid.toRows)
private def box17503_6_gram351_right : Option (Grid 11) := box17503_6_gram351_rightRows.map Grid.ofRows
private theorem box17503_6_gram351_right_eq : splitChild? row17503Orientation.signs box17503_6_gram295_right 0 0 1 10 (44590193718657) true = box17503_6_gram351_right := by decide +kernel

private def box17503_6_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram351_left.bind (run row17503Orientation.signs 6 0xa831a387a87387a1a381a371))).map Grid.toRows)
private def box17503_6_gram352_run0 : Option (Grid 11) := box17503_6_gram352_run0Rows.map Grid.ofRows
private theorem box17503_6_gram352_run0_eq : (box17503_6_gram351_left.bind (run row17503Orientation.signs 6 0xa831a387a87387a1a381a371)) = box17503_6_gram352_run0 := by decide +kernel

private theorem box17503_6_gram352_run : box17503_6_gram351_left.bind (run row17503Orientation.signs 6 0xa831a387a87387a1a381a371) = box17503_6_gram352_run0 :=
  box17503_6_gram352_run0_eq

def box17503_6_gram352 : Tree 11 := .close 6 0xa831a387a87387a1a381a371
private theorem box17503_6_gram352_checked : box17503_6_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram351_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram352_run (by decide +kernel)

private theorem box17503_6_gram353_run : box17503_6_gram351_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram351_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram351_right

private def box17503_6_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram351_right 0 0 1 8 (147939440568982) false).map Grid.toRows)
private def box17503_6_gram353_left : Option (Grid 11) := box17503_6_gram353_leftRows.map Grid.ofRows
private theorem box17503_6_gram353_left_eq : splitChild? row17503Orientation.signs box17503_6_gram351_right 0 0 1 8 (147939440568982) false = box17503_6_gram353_left := by decide +kernel

private def box17503_6_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram351_right 0 0 1 8 (147939440568982) true).map Grid.toRows)
private def box17503_6_gram353_right : Option (Grid 11) := box17503_6_gram353_rightRows.map Grid.ofRows
private theorem box17503_6_gram353_right_eq : splitChild? row17503Orientation.signs box17503_6_gram351_right 0 0 1 8 (147939440568982) true = box17503_6_gram353_right := by decide +kernel

private def box17503_6_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram353_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_6_gram354_run0 : Option (Grid 11) := box17503_6_gram354_run0Rows.map Grid.ofRows
private theorem box17503_6_gram354_run0_eq : (box17503_6_gram353_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_6_gram354_run0 := by decide +kernel

private theorem box17503_6_gram354_run : box17503_6_gram353_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_6_gram354_run0 :=
  box17503_6_gram354_run0_eq

def box17503_6_gram354 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_6_gram354_checked : box17503_6_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram353_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram354_run (by decide +kernel)

private theorem box17503_6_gram355_run : box17503_6_gram353_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram353_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram353_right

private def box17503_6_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram353_right 0 0 1 10 (70029626330934) false).map Grid.toRows)
private def box17503_6_gram355_left : Option (Grid 11) := box17503_6_gram355_leftRows.map Grid.ofRows
private theorem box17503_6_gram355_left_eq : splitChild? row17503Orientation.signs box17503_6_gram353_right 0 0 1 10 (70029626330934) false = box17503_6_gram355_left := by decide +kernel

private def box17503_6_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram353_right 0 0 1 10 (70029626330934) true).map Grid.toRows)
private def box17503_6_gram355_right : Option (Grid 11) := box17503_6_gram355_rightRows.map Grid.ofRows
private theorem box17503_6_gram355_right_eq : splitChild? row17503Orientation.signs box17503_6_gram353_right 0 0 1 10 (70029626330934) true = box17503_6_gram355_right := by decide +kernel

private def box17503_6_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram355_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_6_gram356_run0 : Option (Grid 11) := box17503_6_gram356_run0Rows.map Grid.ofRows
private theorem box17503_6_gram356_run0_eq : (box17503_6_gram355_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_6_gram356_run0 := by decide +kernel

private theorem box17503_6_gram356_run : box17503_6_gram355_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_6_gram356_run0 :=
  box17503_6_gram356_run0_eq

def box17503_6_gram356 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_6_gram356_checked : box17503_6_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram355_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram356_run (by decide +kernel)

private theorem box17503_6_gram357_run : box17503_6_gram355_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram355_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram355_right

private def box17503_6_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram355_right 0 0 8 10 (-19150761106381) false).map Grid.toRows)
private def box17503_6_gram357_left : Option (Grid 11) := box17503_6_gram357_leftRows.map Grid.ofRows
private theorem box17503_6_gram357_left_eq : splitChild? row17503Orientation.signs box17503_6_gram355_right 0 0 8 10 (-19150761106381) false = box17503_6_gram357_left := by decide +kernel

private def box17503_6_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram355_right 0 0 8 10 (-19150761106381) true).map Grid.toRows)
private def box17503_6_gram357_right : Option (Grid 11) := box17503_6_gram357_rightRows.map Grid.ofRows
private theorem box17503_6_gram357_right_eq : splitChild? row17503Orientation.signs box17503_6_gram355_right 0 0 8 10 (-19150761106381) true = box17503_6_gram357_right := by decide +kernel

private theorem box17503_6_gram358_run : box17503_6_gram357_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram357_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram357_left

private def box17503_6_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram357_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram358_left : Option (Grid 11) := box17503_6_gram358_leftRows.map Grid.ofRows
private theorem box17503_6_gram358_left_eq : splitChild? row17503Orientation.signs box17503_6_gram357_left 0 0 1 8 (172583114980650) false = box17503_6_gram358_left := by decide +kernel

private def box17503_6_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram357_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram358_right : Option (Grid 11) := box17503_6_gram358_rightRows.map Grid.ofRows
private theorem box17503_6_gram358_right_eq : splitChild? row17503Orientation.signs box17503_6_gram357_left 0 0 1 8 (172583114980650) true = box17503_6_gram358_right := by decide +kernel

private def box17503_6_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram358_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_6_gram359_run0 : Option (Grid 11) := box17503_6_gram359_run0Rows.map Grid.ofRows
private theorem box17503_6_gram359_run0_eq : (box17503_6_gram358_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_6_gram359_run0 := by decide +kernel

private theorem box17503_6_gram359_run : box17503_6_gram358_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_6_gram359_run0 :=
  box17503_6_gram359_run0_eq

def box17503_6_gram359 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_6_gram359_checked : box17503_6_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram358_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram359_run (by decide +kernel)

private def box17503_6_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram358_right.bind (run row17503Orientation.signs 8 0x87a5918375a1518375a853a851a8918487a384a1a3818431))).map Grid.toRows)
private def box17503_6_gram360_run0 : Option (Grid 11) := box17503_6_gram360_run0Rows.map Grid.ofRows
private theorem box17503_6_gram360_run0_eq : (box17503_6_gram358_right.bind (run row17503Orientation.signs 8 0x87a5918375a1518375a853a851a8918487a384a1a3818431)) = box17503_6_gram360_run0 := by decide +kernel

private def box17503_6_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram360_run0.bind (run row17503Orientation.signs 4 0x87a5918375a15183))).map Grid.toRows)
private def box17503_6_gram360_run8 : Option (Grid 11) := box17503_6_gram360_run8Rows.map Grid.ofRows
private theorem box17503_6_gram360_run8_eq : (box17503_6_gram360_run0.bind (run row17503Orientation.signs 4 0x87a5918375a15183)) = box17503_6_gram360_run8 := by decide +kernel

private theorem box17503_6_gram360_run : box17503_6_gram358_right.bind (run row17503Orientation.signs 12 0x87a5918375a1518375a853a851a8918487a384a1a3818431) = box17503_6_gram360_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x87a5918375a1518375a853a851a8918487a384a1a3818431 box17503_6_gram360_run0_eq (box17503_6_gram360_run8_eq)

private def box17503_6_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram360_run8 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram360_left : Option (Grid 11) := box17503_6_gram360_leftRows.map Grid.ofRows
private theorem box17503_6_gram360_left_eq : splitChild? row17503Orientation.signs box17503_6_gram360_run8 0 0 1 10 (82749342637072) false = box17503_6_gram360_left := by decide +kernel

private def box17503_6_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram360_run8 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram360_right : Option (Grid 11) := box17503_6_gram360_rightRows.map Grid.ofRows
private theorem box17503_6_gram360_right_eq : splitChild? row17503Orientation.signs box17503_6_gram360_run8 0 0 1 10 (82749342637072) true = box17503_6_gram360_right := by decide +kernel

private def box17503_6_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram360_left.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978174818270723071a851a881a7a1875187708387a175a1))).map Grid.toRows)
private def box17503_6_gram361_run0 : Option (Grid 11) := box17503_6_gram361_run0Rows.map Grid.ofRows
private theorem box17503_6_gram361_run0_eq : (box17503_6_gram360_left.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978174818270723071a851a881a7a1875187708387a175a1)) = box17503_6_gram361_run0 := by decide +kernel

private def box17503_6_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram361_run0.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a19781748182707230))).map Grid.toRows)
private def box17503_6_gram361_run8 : Option (Grid 11) := box17503_6_gram361_run8Rows.map Grid.ofRows
private theorem box17503_6_gram361_run8_eq : (box17503_6_gram361_run0.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a19781748182707230)) = box17503_6_gram361_run8 := by decide +kernel

private def box17503_6_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram361_run8.bind (run row17503Orientation.signs 4 0x7296978592857285))).map Grid.toRows)
private def box17503_6_gram361_run16 : Option (Grid 11) := box17503_6_gram361_run16Rows.map Grid.ofRows
private theorem box17503_6_gram361_run16_eq : (box17503_6_gram361_run8.bind (run row17503Orientation.signs 4 0x7296978592857285)) = box17503_6_gram361_run16 := by decide +kernel

private theorem box17503_6_gram361_run : box17503_6_gram360_left.bind (run row17503Orientation.signs 20 0x7296978592857285957475a174a154a1978174818270723071a851a881a7a1875187708387a175a1) = box17503_6_gram361_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x7296978592857285957475a174a154a1978174818270723071a851a881a7a1875187708387a175a1 box17503_6_gram361_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x7296978592857285957475a174a154a19781748182707230 box17503_6_gram361_run8_eq (box17503_6_gram361_run16_eq))

def box17503_6_gram361 : Tree 11 := .close 20 0x7296978592857285957475a174a154a1978174818270723071a851a881a7a1875187708387a175a1
private theorem box17503_6_gram361_checked : box17503_6_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram360_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram361_run (by decide +kernel)

private def box17503_6_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram360_right.bind (run row17503Orientation.signs 8 0x312021a99276728575a1a25182a097a85187a087a974a083a07375a174a197817481a371a25171a851a851879184918387a184a19381))).map Grid.toRows)
private def box17503_6_gram362_run0 : Option (Grid 11) := box17503_6_gram362_run0Rows.map Grid.ofRows
private theorem box17503_6_gram362_run0_eq : (box17503_6_gram360_right.bind (run row17503Orientation.signs 8 0x312021a99276728575a1a25182a097a85187a087a974a083a07375a174a197817481a371a25171a851a851879184918387a184a19381)) = box17503_6_gram362_run0 := by decide +kernel

private def box17503_6_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram362_run0.bind (run row17503Orientation.signs 8 0x312021a99276728575a1a25182a097a85187a087a974a083a07375a174a197817481a371a251))).map Grid.toRows)
private def box17503_6_gram362_run8 : Option (Grid 11) := box17503_6_gram362_run8Rows.map Grid.ofRows
private theorem box17503_6_gram362_run8_eq : (box17503_6_gram362_run0.bind (run row17503Orientation.signs 8 0x312021a99276728575a1a25182a097a85187a087a974a083a07375a174a197817481a371a251)) = box17503_6_gram362_run8 := by decide +kernel

private def box17503_6_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram362_run8.bind (run row17503Orientation.signs 8 0x312021a99276728575a1a25182a097a85187a087a974))).map Grid.toRows)
private def box17503_6_gram362_run16 : Option (Grid 11) := box17503_6_gram362_run16Rows.map Grid.ofRows
private theorem box17503_6_gram362_run16_eq : (box17503_6_gram362_run8.bind (run row17503Orientation.signs 8 0x312021a99276728575a1a25182a097a85187a087a974)) = box17503_6_gram362_run16 := by decide +kernel

private def box17503_6_gram362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram362_run16.bind (run row17503Orientation.signs 3 0x312021a99276))).map Grid.toRows)
private def box17503_6_gram362_run24 : Option (Grid 11) := box17503_6_gram362_run24Rows.map Grid.ofRows
private theorem box17503_6_gram362_run24_eq : (box17503_6_gram362_run16.bind (run row17503Orientation.signs 3 0x312021a99276)) = box17503_6_gram362_run24 := by decide +kernel

private theorem box17503_6_gram362_run : box17503_6_gram360_right.bind (run row17503Orientation.signs 27 0x312021a99276728575a1a25182a097a85187a087a974a083a07375a174a197817481a371a25171a851a851879184918387a184a19381) = box17503_6_gram362_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a99276728575a1a25182a097a85187a087a974a083a07375a174a197817481a371a25171a851a851879184918387a184a19381 box17503_6_gram362_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a99276728575a1a25182a097a85187a087a974a083a07375a174a197817481a371a251 box17503_6_gram362_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a99276728575a1a25182a097a85187a087a974 box17503_6_gram362_run16_eq (box17503_6_gram362_run24_eq)))

def box17503_6_gram362 : Tree 11 := .close 27 0x312021a99276728575a1a25182a097a85187a087a974a083a07375a174a197817481a371a25171a851a851879184918387a184a19381
private theorem box17503_6_gram362_checked : box17503_6_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram360_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram362_run (by decide +kernel)

def box17503_6_gram360 : Tree 11 := .split 12 0x87a5918375a1518375a853a851a8918487a384a1a3818431 1 10 (82749342637072) box17503_6_gram361 box17503_6_gram362
private theorem box17503_6_gram360_checked : box17503_6_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram358_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram360_run box17503_6_gram360_left_eq box17503_6_gram360_right_eq box17503_6_gram361_checked box17503_6_gram362_checked

def box17503_6_gram358 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram359 box17503_6_gram360
private theorem box17503_6_gram358_checked : box17503_6_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram357_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram358_run box17503_6_gram358_left_eq box17503_6_gram358_right_eq box17503_6_gram359_checked box17503_6_gram360_checked

private def box17503_6_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram357_right.bind (run row17503Orientation.signs 8 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a8718731703171a881a7a18787a584a5708375a154a1518353a871a851a887a3a381))).map Grid.toRows)
private def box17503_6_gram363_run0 : Option (Grid 11) := box17503_6_gram363_run0Rows.map Grid.ofRows
private theorem box17503_6_gram363_run0_eq : (box17503_6_gram357_right.bind (run row17503Orientation.signs 8 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a8718731703171a881a7a18787a584a5708375a154a1518353a871a851a887a3a381)) = box17503_6_gram363_run0 := by decide +kernel

private def box17503_6_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram363_run0.bind (run row17503Orientation.signs 8 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a8718731703171a881a7a18787a584a57083))).map Grid.toRows)
private def box17503_6_gram363_run8 : Option (Grid 11) := box17503_6_gram363_run8Rows.map Grid.ofRows
private theorem box17503_6_gram363_run8_eq : (box17503_6_gram363_run0.bind (run row17503Orientation.signs 8 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a8718731703171a881a7a18787a584a57083)) = box17503_6_gram363_run8 := by decide +kernel

private def box17503_6_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram363_run8.bind (run row17503Orientation.signs 8 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a871))).map Grid.toRows)
private def box17503_6_gram363_run16 : Option (Grid 11) := box17503_6_gram363_run16Rows.map Grid.ofRows
private theorem box17503_6_gram363_run16_eq : (box17503_6_gram363_run8.bind (run row17503Orientation.signs 8 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a871)) = box17503_6_gram363_run16 := by decide +kernel

private def box17503_6_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram363_run16.bind (run row17503Orientation.signs 8 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187))).map Grid.toRows)
private def box17503_6_gram363_run24 : Option (Grid 11) := box17503_6_gram363_run24Rows.map Grid.ofRows
private theorem box17503_6_gram363_run24_eq : (box17503_6_gram363_run16.bind (run row17503Orientation.signs 8 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187)) = box17503_6_gram363_run24 := by decide +kernel

private def box17503_6_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram363_run24.bind (run row17503Orientation.signs 7 0x92a1a9719751a251a941a92121a0))).map Grid.toRows)
private def box17503_6_gram363_run32 : Option (Grid 11) := box17503_6_gram363_run32Rows.map Grid.ofRows
private theorem box17503_6_gram363_run32_eq : (box17503_6_gram363_run24.bind (run row17503Orientation.signs 7 0x92a1a9719751a251a941a92121a0)) = box17503_6_gram363_run32 := by decide +kernel

private theorem box17503_6_gram363_run : box17503_6_gram357_right.bind (run row17503Orientation.signs 39 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a8718731703171a881a7a18787a584a5708375a154a1518353a871a851a887a3a381) = box17503_6_gram363_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a8718731703171a881a7a18787a584a5708375a154a1518353a871a851a887a3a381 box17503_6_gram363_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a8718731703171a881a7a18787a584a57083 box17503_6_gram363_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a871 box17503_6_gram363_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187 box17503_6_gram363_run24_eq (box17503_6_gram363_run32_eq))))

def box17503_6_gram363 : Tree 11 := .close 39 0x92a1a9719751a251a941a92121a0a25095a875a891a871a851a850a8a187a087918470838173807387a184a1a8718731703171a881a7a18787a584a5708375a154a1518353a871a851a887a3a381
private theorem box17503_6_gram363_checked : box17503_6_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram357_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram363_run (by decide +kernel)

def box17503_6_gram357 : Tree 11 := .split 0 0x0 8 10 (-19150761106381) box17503_6_gram358 box17503_6_gram363
private theorem box17503_6_gram357_checked : box17503_6_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram355_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram357_run box17503_6_gram357_left_eq box17503_6_gram357_right_eq box17503_6_gram358_checked box17503_6_gram363_checked

def box17503_6_gram355 : Tree 11 := .split 0 0x0 1 10 (70029626330934) box17503_6_gram356 box17503_6_gram357
private theorem box17503_6_gram355_checked : box17503_6_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram353_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram355_run box17503_6_gram355_left_eq box17503_6_gram355_right_eq box17503_6_gram356_checked box17503_6_gram357_checked

def box17503_6_gram353 : Tree 11 := .split 0 0x0 1 8 (147939440568982) box17503_6_gram354 box17503_6_gram355
private theorem box17503_6_gram353_checked : box17503_6_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram351_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram353_run box17503_6_gram353_left_eq box17503_6_gram353_right_eq box17503_6_gram354_checked box17503_6_gram355_checked

def box17503_6_gram351 : Tree 11 := .split 0 0x0 1 10 (44590193718657) box17503_6_gram352 box17503_6_gram353
theorem box17503_6_gram351_checked : box17503_6_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram295_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram351_run box17503_6_gram351_left_eq box17503_6_gram351_right_eq box17503_6_gram352_checked box17503_6_gram353_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
