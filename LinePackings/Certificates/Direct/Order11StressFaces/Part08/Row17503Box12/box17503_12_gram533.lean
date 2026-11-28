module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram533_run : box17503_12_gram532_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram532_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram532_left

private def box17503_12_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram532_left 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram533_left : Option (Grid 11) := box17503_12_gram533_leftRows.map Grid.ofRows
private theorem box17503_12_gram533_left_eq : splitChild? row17503Orientation.signs box17503_12_gram532_left 0 0 1 8 (175674654394200) false = box17503_12_gram533_left := by decide +kernel

private def box17503_12_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram532_left 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram533_right : Option (Grid 11) := box17503_12_gram533_rightRows.map Grid.ofRows
private theorem box17503_12_gram533_right_eq : splitChild? row17503Orientation.signs box17503_12_gram532_left 0 0 1 8 (175674654394200) true = box17503_12_gram533_right := by decide +kernel

private def box17503_12_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram533_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_12_gram534_run0 : Option (Grid 11) := box17503_12_gram534_run0Rows.map Grid.ofRows
private theorem box17503_12_gram534_run0_eq : (box17503_12_gram533_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_12_gram534_run0 := by decide +kernel

private theorem box17503_12_gram534_run : box17503_12_gram533_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_12_gram534_run0 :=
  box17503_12_gram534_run0_eq

private def box17503_12_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram534_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram534_left : Option (Grid 11) := box17503_12_gram534_leftRows.map Grid.ofRows
private theorem box17503_12_gram534_left_eq : splitChild? row17503Orientation.signs box17503_12_gram534_run0 0 0 1 10 (87961694398547) false = box17503_12_gram534_left := by decide +kernel

private def box17503_12_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram534_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram534_right : Option (Grid 11) := box17503_12_gram534_rightRows.map Grid.ofRows
private theorem box17503_12_gram534_right_eq : splitChild? row17503Orientation.signs box17503_12_gram534_run0 0 0 1 10 (87961694398547) true = box17503_12_gram534_right := by decide +kernel

private def box17503_12_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram534_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a087708387a174a1745187a5918375a154a151a893845183438153a8918484a1a381a081))).map Grid.toRows)
private def box17503_12_gram535_run0 : Option (Grid 11) := box17503_12_gram535_run0Rows.map Grid.ofRows
private theorem box17503_12_gram535_run0_eq : (box17503_12_gram534_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a087708387a174a1745187a5918375a154a151a893845183438153a8918484a1a381a081)) = box17503_12_gram535_run0 := by decide +kernel

private def box17503_12_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram535_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a087708387a174a1745187a5918375a154a151a8))).map Grid.toRows)
private def box17503_12_gram535_run8 : Option (Grid 11) := box17503_12_gram535_run8Rows.map Grid.ofRows
private theorem box17503_12_gram535_run8_eq : (box17503_12_gram535_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a087708387a174a1745187a5918375a154a151a8)) = box17503_12_gram535_run8 := by decide +kernel

private def box17503_12_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram535_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a0877083))).map Grid.toRows)
private def box17503_12_gram535_run16 : Option (Grid 11) := box17503_12_gram535_run16Rows.map Grid.ofRows
private theorem box17503_12_gram535_run16_eq : (box17503_12_gram535_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a0877083)) = box17503_12_gram535_run16 := by decide +kernel

private def box17503_12_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram535_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0))).map Grid.toRows)
private def box17503_12_gram535_run24 : Option (Grid 11) := box17503_12_gram535_run24Rows.map Grid.ofRows
private theorem box17503_12_gram535_run24_eq : (box17503_12_gram535_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0)) = box17503_12_gram535_run24 := by decide +kernel

private def box17503_12_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram535_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram535_run32 : Option (Grid 11) := box17503_12_gram535_run32Rows.map Grid.ofRows
private theorem box17503_12_gram535_run32_eq : (box17503_12_gram535_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram535_run32 := by decide +kernel

private theorem box17503_12_gram535_run : box17503_12_gram534_left.bind (run row17503Orientation.signs 33 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a087708387a174a1745187a5918375a154a151a893845183438153a8918484a1a381a081) = box17503_12_gram535_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a087708387a174a1745187a5918375a154a151a893845183438153a8918484a1a381a081 box17503_12_gram535_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a087708387a174a1745187a5918375a154a151a8 box17503_12_gram535_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a0877083 box17503_12_gram535_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a042a0a28582a0 box17503_12_gram535_run24_eq (box17503_12_gram535_run32_eq))))

private def box17503_12_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram535_run32 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram535_left : Option (Grid 11) := box17503_12_gram535_leftRows.map Grid.ofRows
private theorem box17503_12_gram535_left_eq : splitChild? row17503Orientation.signs box17503_12_gram535_run32 0 0 8 10 (-87961694398549) false = box17503_12_gram535_left := by decide +kernel

private def box17503_12_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram535_run32 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram535_right : Option (Grid 11) := box17503_12_gram535_rightRows.map Grid.ofRows
private theorem box17503_12_gram535_right_eq : splitChild? row17503Orientation.signs box17503_12_gram535_run32 0 0 8 10 (-87961694398549) true = box17503_12_gram535_right := by decide +kernel

private def box17503_12_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram535_left.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a941a28591a282a021a09276a28572a1a98182a021a082a5a285918484a182a0))).map Grid.toRows)
private def box17503_12_gram536_run0 : Option (Grid 11) := box17503_12_gram536_run0Rows.map Grid.ofRows
private theorem box17503_12_gram536_run0_eq : (box17503_12_gram535_left.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a941a28591a282a021a09276a28572a1a98182a021a082a5a285918484a182a0)) = box17503_12_gram536_run0 := by decide +kernel

private def box17503_12_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram536_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a941a28591a282a021a09276a28572a1))).map Grid.toRows)
private def box17503_12_gram536_run8 : Option (Grid 11) := box17503_12_gram536_run8Rows.map Grid.ofRows
private theorem box17503_12_gram536_run8_eq : (box17503_12_gram536_run0.bind (run row17503Orientation.signs 8 0x4298927692a172a142a19781a941a28591a282a021a09276a28572a1)) = box17503_12_gram536_run8 := by decide +kernel

private def box17503_12_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram536_run8.bind (run row17503Orientation.signs 6 0x4298927692a172a142a19781))).map Grid.toRows)
private def box17503_12_gram536_run16 : Option (Grid 11) := box17503_12_gram536_run16Rows.map Grid.ofRows
private theorem box17503_12_gram536_run16_eq : (box17503_12_gram536_run8.bind (run row17503Orientation.signs 6 0x4298927692a172a142a19781)) = box17503_12_gram536_run16 := by decide +kernel

private theorem box17503_12_gram536_run : box17503_12_gram535_left.bind (run row17503Orientation.signs 22 0x4298927692a172a142a19781a941a28591a282a021a09276a28572a1a98182a021a082a5a285918484a182a0) = box17503_12_gram536_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x4298927692a172a142a19781a941a28591a282a021a09276a28572a1a98182a021a082a5a285918484a182a0 box17503_12_gram536_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x4298927692a172a142a19781a941a28591a282a021a09276a28572a1 box17503_12_gram536_run8_eq (box17503_12_gram536_run16_eq))

def box17503_12_gram536 : Tree 11 := .close 22 0x4298927692a172a142a19781a941a28591a282a021a09276a28572a1a98182a021a082a5a285918484a182a0
private theorem box17503_12_gram536_checked : box17503_12_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram535_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram536_run (by decide +kernel)

private def box17503_12_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram535_right.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285a974976292a172a1978182a021a0a980a0879276a285918487a184a172a1a08182a021a0))).map Grid.toRows)
private def box17503_12_gram537_run0 : Option (Grid 11) := box17503_12_gram537_run0Rows.map Grid.ofRows
private theorem box17503_12_gram537_run0_eq : (box17503_12_gram535_right.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285a974976292a172a1978182a021a0a980a0879276a285918487a184a172a1a08182a021a0)) = box17503_12_gram537_run0 := by decide +kernel

private def box17503_12_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram537_run0.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285a974976292a172a1978182a021a0a980a0879276))).map Grid.toRows)
private def box17503_12_gram537_run8 : Option (Grid 11) := box17503_12_gram537_run8Rows.map Grid.ofRows
private theorem box17503_12_gram537_run8_eq : (box17503_12_gram537_run0.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285a974976292a172a1978182a021a0a980a0879276)) = box17503_12_gram537_run8 := by decide +kernel

private def box17503_12_gram537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram537_run8.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285a9749762))).map Grid.toRows)
private def box17503_12_gram537_run16 : Option (Grid 11) := box17503_12_gram537_run16Rows.map Grid.ofRows
private theorem box17503_12_gram537_run16_eq : (box17503_12_gram537_run8.bind (run row17503Orientation.signs 8 0xa24121a021a942989276a285a9749762)) = box17503_12_gram537_run16 := by decide +kernel

private theorem box17503_12_gram537_run : box17503_12_gram535_right.bind (run row17503Orientation.signs 24 0xa24121a021a942989276a285a974976292a172a1978182a021a0a980a0879276a285918487a184a172a1a08182a021a0) = box17503_12_gram537_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa24121a021a942989276a285a974976292a172a1978182a021a0a980a0879276a285918487a184a172a1a08182a021a0 box17503_12_gram537_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa24121a021a942989276a285a974976292a172a1978182a021a0a980a0879276 box17503_12_gram537_run8_eq (box17503_12_gram537_run16_eq))

def box17503_12_gram537 : Tree 11 := .close 24 0xa24121a021a942989276a285a974976292a172a1978182a021a0a980a0879276a285918487a184a172a1a08182a021a0
private theorem box17503_12_gram537_checked : box17503_12_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram535_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram537_run (by decide +kernel)

def box17503_12_gram535 : Tree 11 := .split 33 0xa28582a0a28582a0a28582a042a0a28582a0a285904182a040a1a2515187a087708387a174a1745187a5918375a154a151a893845183438153a8918484a1a381a081 8 10 (-87961694398549) box17503_12_gram536 box17503_12_gram537
private theorem box17503_12_gram535_checked : box17503_12_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram534_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram535_run box17503_12_gram535_left_eq box17503_12_gram535_right_eq box17503_12_gram536_checked box17503_12_gram537_checked

private def box17503_12_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram534_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_12_gram538_run0 : Option (Grid 11) := box17503_12_gram538_run0Rows.map Grid.ofRows
private theorem box17503_12_gram538_run0_eq : (box17503_12_gram534_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_12_gram538_run0 := by decide +kernel

private theorem box17503_12_gram538_run : box17503_12_gram534_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_12_gram538_run0 :=
  box17503_12_gram538_run0_eq

private def box17503_12_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram538_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram538_left : Option (Grid 11) := box17503_12_gram538_leftRows.map Grid.ofRows
private theorem box17503_12_gram538_left_eq : splitChild? row17503Orientation.signs box17503_12_gram538_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram538_left := by decide +kernel

private def box17503_12_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram538_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram538_right : Option (Grid 11) := box17503_12_gram538_rightRows.map Grid.ofRows
private theorem box17503_12_gram538_right_eq : splitChild? row17503Orientation.signs box17503_12_gram538_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram538_right := by decide +kernel

private def box17503_12_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram538_left.bind (run row17503Orientation.signs 6 0x74a1745175a154a1a25151a8))).map Grid.toRows)
private def box17503_12_gram539_run0 : Option (Grid 11) := box17503_12_gram539_run0Rows.map Grid.ofRows
private theorem box17503_12_gram539_run0_eq : (box17503_12_gram538_left.bind (run row17503Orientation.signs 6 0x74a1745175a154a1a25151a8)) = box17503_12_gram539_run0 := by decide +kernel

private theorem box17503_12_gram539_run : box17503_12_gram538_left.bind (run row17503Orientation.signs 6 0x74a1745175a154a1a25151a8) = box17503_12_gram539_run0 :=
  box17503_12_gram539_run0_eq

private def box17503_12_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram539_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram539_left : Option (Grid 11) := box17503_12_gram539_leftRows.map Grid.ofRows
private theorem box17503_12_gram539_left_eq : splitChild? row17503Orientation.signs box17503_12_gram539_run0 0 0 1 8 (163608991697155) false = box17503_12_gram539_left := by decide +kernel

private def box17503_12_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram539_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram539_right : Option (Grid 11) := box17503_12_gram539_rightRows.map Grid.ofRows
private theorem box17503_12_gram539_right_eq : splitChild? row17503Orientation.signs box17503_12_gram539_run0 0 0 1 8 (163608991697155) true = box17503_12_gram539_right := by decide +kernel

private def box17503_12_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram539_left.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a1a981938143817251425182a0215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram540_run0 : Option (Grid 11) := box17503_12_gram540_run0Rows.map Grid.ofRows
private theorem box17503_12_gram540_run0_eq : (box17503_12_gram539_left.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a1a981938143817251425182a0215053a851a850a8918484a1a381a0818031)) = box17503_12_gram540_run0 := by decide +kernel

private def box17503_12_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram540_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a1a981938143817251425182a02150))).map Grid.toRows)
private def box17503_12_gram540_run8 : Option (Grid 11) := box17503_12_gram540_run8Rows.map Grid.ofRows
private theorem box17503_12_gram540_run8_eq : (box17503_12_gram540_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a1a981938143817251425182a02150)) = box17503_12_gram540_run8 := by decide +kernel

private def box17503_12_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram540_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a1))).map Grid.toRows)
private def box17503_12_gram540_run16 : Option (Grid 11) := box17503_12_gram540_run16Rows.map Grid.ofRows
private theorem box17503_12_gram540_run16_eq : (box17503_12_gram540_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a1)) = box17503_12_gram540_run16 := by decide +kernel

private theorem box17503_12_gram540_run : box17503_12_gram539_left.bind (run row17503Orientation.signs 24 0x429842a772969276a2859285954397a154a1a981938143817251425182a0215053a851a850a8918484a1a381a0818031) = box17503_12_gram540_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x429842a772969276a2859285954397a154a1a981938143817251425182a0215053a851a850a8918484a1a381a0818031 box17503_12_gram540_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x429842a772969276a2859285954397a154a1a981938143817251425182a02150 box17503_12_gram540_run8_eq (box17503_12_gram540_run16_eq))

def box17503_12_gram540 : Tree 11 := .close 24 0x429842a772969276a2859285954397a154a1a981938143817251425182a0215053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram540_checked : box17503_12_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram539_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram540_run (by decide +kernel)

private def box17503_12_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram539_right.bind (run row17503Orientation.signs 8 0x927697a4a9209276a285905292a1a251725182a021a0a28590849543a98143814081903182a053a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_12_gram541_run0 : Option (Grid 11) := box17503_12_gram541_run0Rows.map Grid.ofRows
private theorem box17503_12_gram541_run0_eq : (box17503_12_gram539_right.bind (run row17503Orientation.signs 8 0x927697a4a9209276a285905292a1a251725182a021a0a28590849543a98143814081903182a053a851a850a89384918484a14381a0818031)) = box17503_12_gram541_run0 := by decide +kernel

private def box17503_12_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram541_run0.bind (run row17503Orientation.signs 8 0x927697a4a9209276a285905292a1a251725182a021a0a28590849543a98143814081903182a053a8))).map Grid.toRows)
private def box17503_12_gram541_run8 : Option (Grid 11) := box17503_12_gram541_run8Rows.map Grid.ofRows
private theorem box17503_12_gram541_run8_eq : (box17503_12_gram541_run0.bind (run row17503Orientation.signs 8 0x927697a4a9209276a285905292a1a251725182a021a0a28590849543a98143814081903182a053a8)) = box17503_12_gram541_run8 := by decide +kernel

private def box17503_12_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram541_run8.bind (run row17503Orientation.signs 8 0x927697a4a9209276a285905292a1a251725182a021a0a285))).map Grid.toRows)
private def box17503_12_gram541_run16 : Option (Grid 11) := box17503_12_gram541_run16Rows.map Grid.ofRows
private theorem box17503_12_gram541_run16_eq : (box17503_12_gram541_run8.bind (run row17503Orientation.signs 8 0x927697a4a9209276a285905292a1a251725182a021a0a285)) = box17503_12_gram541_run16 := by decide +kernel

private def box17503_12_gram541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram541_run16.bind (run row17503Orientation.signs 4 0x927697a4a9209276))).map Grid.toRows)
private def box17503_12_gram541_run24 : Option (Grid 11) := box17503_12_gram541_run24Rows.map Grid.ofRows
private theorem box17503_12_gram541_run24_eq : (box17503_12_gram541_run16.bind (run row17503Orientation.signs 4 0x927697a4a9209276)) = box17503_12_gram541_run24 := by decide +kernel

private theorem box17503_12_gram541_run : box17503_12_gram539_right.bind (run row17503Orientation.signs 28 0x927697a4a9209276a285905292a1a251725182a021a0a28590849543a98143814081903182a053a851a850a89384918484a14381a0818031) = box17503_12_gram541_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x927697a4a9209276a285905292a1a251725182a021a0a28590849543a98143814081903182a053a851a850a89384918484a14381a0818031 box17503_12_gram541_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x927697a4a9209276a285905292a1a251725182a021a0a28590849543a98143814081903182a053a8 box17503_12_gram541_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a4a9209276a285905292a1a251725182a021a0a285 box17503_12_gram541_run16_eq (box17503_12_gram541_run24_eq)))

def box17503_12_gram541 : Tree 11 := .close 28 0x927697a4a9209276a285905292a1a251725182a021a0a28590849543a98143814081903182a053a851a850a89384918484a14381a0818031
private theorem box17503_12_gram541_checked : box17503_12_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram539_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram541_run (by decide +kernel)

def box17503_12_gram539 : Tree 11 := .split 6 0x74a1745175a154a1a25151a8 1 8 (163608991697155) box17503_12_gram540 box17503_12_gram541
private theorem box17503_12_gram539_checked : box17503_12_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram538_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram539_run box17503_12_gram539_left_eq box17503_12_gram539_right_eq box17503_12_gram540_checked box17503_12_gram541_checked

private def box17503_12_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram538_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285918374a193817451425182a0a08787a175a154a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram542_run0 : Option (Grid 11) := box17503_12_gram542_run0Rows.map Grid.ofRows
private theorem box17503_12_gram542_run0_eq : (box17503_12_gram538_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285918374a193817451425182a0a08787a175a154a1a25151a8918487a384a1a381a081)) = box17503_12_gram542_run0 := by decide +kernel

private def box17503_12_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram542_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285918374a193817451425182a0a08787a175a1))).map Grid.toRows)
private def box17503_12_gram542_run8 : Option (Grid 11) := box17503_12_gram542_run8Rows.map Grid.ofRows
private theorem box17503_12_gram542_run8_eq : (box17503_12_gram542_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285918374a193817451425182a0a08787a175a1)) = box17503_12_gram542_run8 := by decide +kernel

private def box17503_12_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram542_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a2859183))).map Grid.toRows)
private def box17503_12_gram542_run16 : Option (Grid 11) := box17503_12_gram542_run16Rows.map Grid.ofRows
private theorem box17503_12_gram542_run16_eq : (box17503_12_gram542_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a2859183)) = box17503_12_gram542_run16 := by decide +kernel

private theorem box17503_12_gram542_run : box17503_12_gram538_right.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a285918374a193817451425182a0a08787a175a154a1a25151a8918487a384a1a381a081) = box17503_12_gram542_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a285918374a193817451425182a0a08787a175a154a1a25151a8918487a384a1a381a081 box17503_12_gram542_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a285918374a193817451425182a0a08787a175a1 box17503_12_gram542_run8_eq (box17503_12_gram542_run16_eq))

private def box17503_12_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram542_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram542_left : Option (Grid 11) := box17503_12_gram542_leftRows.map Grid.ofRows
private theorem box17503_12_gram542_left_eq : splitChild? row17503Orientation.signs box17503_12_gram542_run16 0 0 1 8 (163608991697155) false = box17503_12_gram542_left := by decide +kernel

private def box17503_12_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram542_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram542_right : Option (Grid 11) := box17503_12_gram542_rightRows.map Grid.ofRows
private theorem box17503_12_gram542_right_eq : splitChild? row17503Orientation.signs box17503_12_gram542_run16 0 0 1 8 (163608991697155) true = box17503_12_gram542_right := by decide +kernel

private def box17503_12_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram542_left.bind (run row17503Orientation.signs 8 0x92a1a291a981a92121a021a99276a285918484a172a1a9819781a081803182a021a0))).map Grid.toRows)
private def box17503_12_gram543_run0 : Option (Grid 11) := box17503_12_gram543_run0Rows.map Grid.ofRows
private theorem box17503_12_gram543_run0_eq : (box17503_12_gram542_left.bind (run row17503Orientation.signs 8 0x92a1a291a981a92121a021a99276a285918484a172a1a9819781a081803182a021a0)) = box17503_12_gram543_run0 := by decide +kernel

private def box17503_12_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram543_run0.bind (run row17503Orientation.signs 8 0x92a1a291a981a92121a021a99276a2859184))).map Grid.toRows)
private def box17503_12_gram543_run8 : Option (Grid 11) := box17503_12_gram543_run8Rows.map Grid.ofRows
private theorem box17503_12_gram543_run8_eq : (box17503_12_gram543_run0.bind (run row17503Orientation.signs 8 0x92a1a291a981a92121a021a99276a2859184)) = box17503_12_gram543_run8 := by decide +kernel

private def box17503_12_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram543_run8.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_12_gram543_run16 : Option (Grid 11) := box17503_12_gram543_run16Rows.map Grid.ofRows
private theorem box17503_12_gram543_run16_eq : (box17503_12_gram543_run8.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_12_gram543_run16 := by decide +kernel

private theorem box17503_12_gram543_run : box17503_12_gram542_left.bind (run row17503Orientation.signs 17 0x92a1a291a981a92121a021a99276a285918484a172a1a9819781a081803182a021a0) = box17503_12_gram543_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x92a1a291a981a92121a021a99276a285918484a172a1a9819781a081803182a021a0 box17503_12_gram543_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a291a981a92121a021a99276a2859184 box17503_12_gram543_run8_eq (box17503_12_gram543_run16_eq))

def box17503_12_gram543 : Tree 11 := .close 17 0x92a1a291a981a92121a021a99276a285918484a172a1a9819781a081803182a021a0
private theorem box17503_12_gram543_checked : box17503_12_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram542_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram543_run (by decide +kernel)

private def box17503_12_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram542_right.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a142a1a9819781725182a021a051a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_12_gram544_run0 : Option (Grid 11) := box17503_12_gram544_run0Rows.map Grid.ofRows
private theorem box17503_12_gram544_run0_eq : (box17503_12_gram542_right.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a142a1a9819781725182a021a051a89184918384a19381a0818031)) = box17503_12_gram544_run0 := by decide +kernel

private def box17503_12_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram544_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a142a1a9819781725182a0))).map Grid.toRows)
private def box17503_12_gram544_run8 : Option (Grid 11) := box17503_12_gram544_run8Rows.map Grid.ofRows
private theorem box17503_12_gram544_run8_eq : (box17503_12_gram544_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a142a1a9819781725182a0)) = box17503_12_gram544_run8 := by decide +kernel

private def box17503_12_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram544_run8.bind (run row17503Orientation.signs 3 0x429842a77296))).map Grid.toRows)
private def box17503_12_gram544_run16 : Option (Grid 11) := box17503_12_gram544_run16Rows.map Grid.ofRows
private theorem box17503_12_gram544_run16_eq : (box17503_12_gram544_run8.bind (run row17503Orientation.signs 3 0x429842a77296)) = box17503_12_gram544_run16 := by decide +kernel

private theorem box17503_12_gram544_run : box17503_12_gram542_right.bind (run row17503Orientation.signs 19 0x429842a772969276a28592a142a1a9819781725182a021a051a89184918384a19381a0818031) = box17503_12_gram544_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x429842a772969276a28592a142a1a9819781725182a021a051a89184918384a19381a0818031 box17503_12_gram544_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x429842a772969276a28592a142a1a9819781725182a0 box17503_12_gram544_run8_eq (box17503_12_gram544_run16_eq))

def box17503_12_gram544 : Tree 11 := .close 19 0x429842a772969276a28592a142a1a9819781725182a021a051a89184918384a19381a0818031
private theorem box17503_12_gram544_checked : box17503_12_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram542_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram544_run (by decide +kernel)

def box17503_12_gram542 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a285918374a193817451425182a0a08787a175a154a1a25151a8918487a384a1a381a081 1 8 (163608991697155) box17503_12_gram543 box17503_12_gram544
private theorem box17503_12_gram542_checked : box17503_12_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram538_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram542_run box17503_12_gram542_left_eq box17503_12_gram542_right_eq box17503_12_gram543_checked box17503_12_gram544_checked

def box17503_12_gram538 : Tree 11 := .split 2 0x51a4a371 8 10 (-87961694398549) box17503_12_gram539 box17503_12_gram542
private theorem box17503_12_gram538_checked : box17503_12_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram534_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram538_run box17503_12_gram538_left_eq box17503_12_gram538_right_eq box17503_12_gram539_checked box17503_12_gram542_checked

def box17503_12_gram534 : Tree 11 := .split 3 0xa083a3818031 1 10 (87961694398547) box17503_12_gram535 box17503_12_gram538
private theorem box17503_12_gram534_checked : box17503_12_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram534_run box17503_12_gram534_left_eq box17503_12_gram534_right_eq box17503_12_gram535_checked box17503_12_gram538_checked

private def box17503_12_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram533_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_12_gram545_run0 : Option (Grid 11) := box17503_12_gram545_run0Rows.map Grid.ofRows
private theorem box17503_12_gram545_run0_eq : (box17503_12_gram533_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram545_run0 := by decide +kernel

private theorem box17503_12_gram545_run : box17503_12_gram533_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram545_run0 :=
  box17503_12_gram545_run0_eq

private def box17503_12_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram545_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram545_left : Option (Grid 11) := box17503_12_gram545_leftRows.map Grid.ofRows
private theorem box17503_12_gram545_left_eq : splitChild? row17503Orientation.signs box17503_12_gram545_run0 0 0 1 10 (87961694398547) false = box17503_12_gram545_left := by decide +kernel

private def box17503_12_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram545_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram545_right : Option (Grid 11) := box17503_12_gram545_rightRows.map Grid.ofRows
private theorem box17503_12_gram545_right_eq : splitChild? row17503Orientation.signs box17503_12_gram545_run0 0 0 1 10 (87961694398547) true = box17503_12_gram545_right := by decide +kernel

private theorem box17503_12_gram546_run : box17503_12_gram545_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram545_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram545_left

private def box17503_12_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram545_left 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram546_left : Option (Grid 11) := box17503_12_gram546_leftRows.map Grid.ofRows
private theorem box17503_12_gram546_left_eq : splitChild? row17503Orientation.signs box17503_12_gram545_left 0 0 8 10 (-87961694398549) false = box17503_12_gram546_left := by decide +kernel

private def box17503_12_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram545_left 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram546_right : Option (Grid 11) := box17503_12_gram546_rightRows.map Grid.ofRows
private theorem box17503_12_gram546_right_eq : splitChild? row17503Orientation.signs box17503_12_gram545_left 0 0 8 10 (-87961694398549) true = box17503_12_gram546_right := by decide +kernel

private def box17503_12_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram546_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_12_gram547_run0 : Option (Grid 11) := box17503_12_gram547_run0Rows.map Grid.ofRows
private theorem box17503_12_gram547_run0_eq : (box17503_12_gram546_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_12_gram547_run0 := by decide +kernel

private theorem box17503_12_gram547_run : box17503_12_gram546_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_12_gram547_run0 :=
  box17503_12_gram547_run0_eq

private def box17503_12_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram547_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram547_left : Option (Grid 11) := box17503_12_gram547_leftRows.map Grid.ofRows
private theorem box17503_12_gram547_left_eq : splitChild? row17503Orientation.signs box17503_12_gram547_run0 0 0 1 8 (187740317091245) false = box17503_12_gram547_left := by decide +kernel

private def box17503_12_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram547_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram547_right : Option (Grid 11) := box17503_12_gram547_rightRows.map Grid.ofRows
private theorem box17503_12_gram547_right_eq : splitChild? row17503Orientation.signs box17503_12_gram547_run0 0 0 1 8 (187740317091245) true = box17503_12_gram547_right := by decide +kernel

private def box17503_12_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram547_left.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543904375a154a143814081a2519031215053a851a850a89384918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram548_run0 : Option (Grid 11) := box17503_12_gram548_run0Rows.map Grid.ofRows
private theorem box17503_12_gram548_run0_eq : (box17503_12_gram547_left.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543904375a154a143814081a2519031215053a851a850a89384918484a1a0818031)) = box17503_12_gram548_run0 := by decide +kernel

private def box17503_12_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram548_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543904375a154a143814081a25190312150))).map Grid.toRows)
private def box17503_12_gram548_run8 : Option (Grid 11) := box17503_12_gram548_run8Rows.map Grid.ofRows
private theorem box17503_12_gram548_run8_eq : (box17503_12_gram548_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543904375a154a143814081a25190312150)) = box17503_12_gram548_run8 := by decide +kernel

private def box17503_12_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram548_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543))).map Grid.toRows)
private def box17503_12_gram548_run16 : Option (Grid 11) := box17503_12_gram548_run16Rows.map Grid.ofRows
private theorem box17503_12_gram548_run16_eq : (box17503_12_gram548_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543)) = box17503_12_gram548_run16 := by decide +kernel

private def box17503_12_gram548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram548_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a2857251))).map Grid.toRows)
private def box17503_12_gram548_run24 : Option (Grid 11) := box17503_12_gram548_run24Rows.map Grid.ofRows
private theorem box17503_12_gram548_run24_eq : (box17503_12_gram548_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a2857251)) = box17503_12_gram548_run24 := by decide +kernel

private def box17503_12_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram548_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a297629052))).map Grid.toRows)
private def box17503_12_gram548_run32 : Option (Grid 11) := box17503_12_gram548_run32Rows.map Grid.ofRows
private theorem box17503_12_gram548_run32_eq : (box17503_12_gram548_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a971a941a92121a0a92072969276a28591a297629052)) = box17503_12_gram548_run32 := by decide +kernel

private def box17503_12_gram548_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram548_run32.bind (run row17503Orientation.signs 6 0x976297a192a1a971a941a921))).map Grid.toRows)
private def box17503_12_gram548_run40 : Option (Grid 11) := box17503_12_gram548_run40Rows.map Grid.ofRows
private theorem box17503_12_gram548_run40_eq : (box17503_12_gram548_run32.bind (run row17503Orientation.signs 6 0x976297a192a1a971a941a921)) = box17503_12_gram548_run40 := by decide +kernel

private theorem box17503_12_gram548_run : box17503_12_gram547_left.bind (run row17503Orientation.signs 46 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543904375a154a143814081a2519031215053a851a850a89384918484a1a0818031) = box17503_12_gram548_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543904375a154a143814081a2519031215053a851a850a89384918484a1a0818031 box17503_12_gram548_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543904375a154a143814081a25190312150 box17503_12_gram548_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543 box17503_12_gram548_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a2857251 box17503_12_gram548_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a1a971a941a92121a0a92072969276a28591a297629052 box17503_12_gram548_run32_eq (box17503_12_gram548_run40_eq)))))

def box17503_12_gram548 : Tree 11 := .close 46 0x976297a192a1a971a941a92121a0a92072969276a28591a29762905292a17251502182a021a09276a285725182a021a0a28582a0a98082a590849543904375a154a143814081a2519031215053a851a850a89384918484a1a0818031
private theorem box17503_12_gram548_checked : box17503_12_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram547_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram548_run (by decide +kernel)

private def box17503_12_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram547_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a89384518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram549_run0 : Option (Grid 11) := box17503_12_gram549_run0Rows.map Grid.ofRows
private theorem box17503_12_gram549_run0_eq : (box17503_12_gram547_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a89384518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031)) = box17503_12_gram549_run0 := by decide +kernel

private def box17503_12_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram549_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a89384518397a190a14381a9419041215053a891a8))).map Grid.toRows)
private def box17503_12_gram549_run8 : Option (Grid 11) := box17503_12_gram549_run8Rows.map Grid.ofRows
private theorem box17503_12_gram549_run8_eq : (box17503_12_gram549_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a89384518397a190a14381a9419041215053a891a8)) = box17503_12_gram549_run8 := by decide +kernel

private def box17503_12_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram549_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a893845183))).map Grid.toRows)
private def box17503_12_gram549_run16 : Option (Grid 11) := box17503_12_gram549_run16Rows.map Grid.ofRows
private theorem box17503_12_gram549_run16_eq : (box17503_12_gram549_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a893845183)) = box17503_12_gram549_run16 := by decide +kernel

private def box17503_12_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram549_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a251))).map Grid.toRows)
private def box17503_12_gram549_run24 : Option (Grid 11) := box17503_12_gram549_run24Rows.map Grid.ofRows
private theorem box17503_12_gram549_run24_eq : (box17503_12_gram549_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a251)) = box17503_12_gram549_run24 := by decide +kernel

private def box17503_12_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram549_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251))).map Grid.toRows)
private def box17503_12_gram549_run32 : Option (Grid 11) := box17503_12_gram549_run32Rows.map Grid.ofRows
private theorem box17503_12_gram549_run32_eq : (box17503_12_gram549_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251)) = box17503_12_gram549_run32 := by decide +kernel

private def box17503_12_gram549_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram549_run32.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a9415021))).map Grid.toRows)
private def box17503_12_gram549_run40 : Option (Grid 11) := box17503_12_gram549_run40Rows.map Grid.ofRows
private theorem box17503_12_gram549_run40_eq : (box17503_12_gram549_run32.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a9415021)) = box17503_12_gram549_run40 := by decide +kernel

private def box17503_12_gram549_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram549_run40.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2))).map Grid.toRows)
private def box17503_12_gram549_run48 : Option (Grid 11) := box17503_12_gram549_run48Rows.map Grid.ofRows
private theorem box17503_12_gram549_run48_eq : (box17503_12_gram549_run40.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321021a992763294908491a2)) = box17503_12_gram549_run48 := by decide +kernel

private def box17503_12_gram549_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram549_run48.bind (run row17503Orientation.signs 5 0x92a1a291a251a941a921))).map Grid.toRows)
private def box17503_12_gram549_run56 : Option (Grid 11) := box17503_12_gram549_run56Rows.map Grid.ofRows
private theorem box17503_12_gram549_run56_eq : (box17503_12_gram549_run48.bind (run row17503Orientation.signs 5 0x92a1a291a251a941a921)) = box17503_12_gram549_run56 := by decide +kernel

private theorem box17503_12_gram549_run : box17503_12_gram547_right.bind (run row17503Orientation.signs 61 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a89384518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031) = box17503_12_gram549_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a89384518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031 box17503_12_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a89384518397a190a14381a9419041215053a891a8 box17503_12_gram549_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a893845183 box17503_12_gram549_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a251 box17503_12_gram549_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251 box17503_12_gram549_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a9415021 box17503_12_gram549_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a291a251a941a92191802130321021a992763294908491a2 box17503_12_gram549_run48_eq (box17503_12_gram549_run56_eq)))))))

def box17503_12_gram549 : Tree 11 := .close 61 0x92a1a291a251a941a92191802130321021a992763294908491a2905297a192a142a1a2517251a941502121a04098927691a2905292a1a2517251502121a09276a2517251425121a0a25121a0954375a154a1a25151a89384518397a190a14381a9419041215053a891a851a850a8918484a140a1a381a0818031
private theorem box17503_12_gram549_checked : box17503_12_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram547_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram549_run (by decide +kernel)

def box17503_12_gram547 : Tree 11 := .split 3 0xa04140314381 1 8 (187740317091245) box17503_12_gram548 box17503_12_gram549
private theorem box17503_12_gram547_checked : box17503_12_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram546_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram547_run box17503_12_gram547_left_eq box17503_12_gram547_right_eq box17503_12_gram548_checked box17503_12_gram549_checked

private def box17503_12_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram546_right.bind (run row17503Orientation.signs 3 0xa08384a1a381))).map Grid.toRows)
private def box17503_12_gram550_run0 : Option (Grid 11) := box17503_12_gram550_run0Rows.map Grid.ofRows
private theorem box17503_12_gram550_run0_eq : (box17503_12_gram546_right.bind (run row17503Orientation.signs 3 0xa08384a1a381)) = box17503_12_gram550_run0 := by decide +kernel

private theorem box17503_12_gram550_run : box17503_12_gram546_right.bind (run row17503Orientation.signs 3 0xa08384a1a381) = box17503_12_gram550_run0 :=
  box17503_12_gram550_run0_eq

private def box17503_12_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram550_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram550_left : Option (Grid 11) := box17503_12_gram550_leftRows.map Grid.ofRows
private theorem box17503_12_gram550_left_eq : splitChild? row17503Orientation.signs box17503_12_gram550_run0 0 0 1 8 (187740317091245) false = box17503_12_gram550_left := by decide +kernel

private def box17503_12_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram550_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram550_right : Option (Grid 11) := box17503_12_gram550_rightRows.map Grid.ofRows
private theorem box17503_12_gram550_right_eq : splitChild? row17503Orientation.signs box17503_12_gram550_run0 0 0 1 8 (187740317091245) true = box17503_12_gram550_right := by decide +kernel

private def box17503_12_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram550_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a0918387a175a1a981a251215051a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram551_run0 : Option (Grid 11) := box17503_12_gram551_run0Rows.map Grid.ofRows
private theorem box17503_12_gram551_run0_eq : (box17503_12_gram550_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a0918387a175a1a981a251215051a850a89384918487a384a1a3814381a0818031)) = box17503_12_gram551_run0 := by decide +kernel

private def box17503_12_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram551_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a0918387a175a1a981a251215051a850a8))).map Grid.toRows)
private def box17503_12_gram551_run8 : Option (Grid 11) := box17503_12_gram551_run8Rows.map Grid.ofRows
private theorem box17503_12_gram551_run8_eq : (box17503_12_gram551_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a0918387a175a1a981a251215051a850a8)) = box17503_12_gram551_run8 := by decide +kernel

private def box17503_12_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram551_run8.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a0))).map Grid.toRows)
private def box17503_12_gram551_run16 : Option (Grid 11) := box17503_12_gram551_run16Rows.map Grid.ofRows
private theorem box17503_12_gram551_run16_eq : (box17503_12_gram551_run8.bind (run row17503Orientation.signs 8 0x512021a99276a28597a19781725182a021a0)) = box17503_12_gram551_run16 := by decide +kernel

private def box17503_12_gram551_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram551_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_12_gram551_run24 : Option (Grid 11) := box17503_12_gram551_run24Rows.map Grid.ofRows
private theorem box17503_12_gram551_run24_eq : (box17503_12_gram551_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_12_gram551_run24 := by decide +kernel

private theorem box17503_12_gram551_run : box17503_12_gram550_left.bind (run row17503Orientation.signs 25 0x512021a99276a28597a19781725182a021a0918387a175a1a981a251215051a850a89384918487a384a1a3814381a0818031) = box17503_12_gram551_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a99276a28597a19781725182a021a0918387a175a1a981a251215051a850a89384918487a384a1a3814381a0818031 box17503_12_gram551_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a99276a28597a19781725182a021a0918387a175a1a981a251215051a850a8 box17503_12_gram551_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a99276a28597a19781725182a021a0 box17503_12_gram551_run16_eq (box17503_12_gram551_run24_eq)))

def box17503_12_gram551 : Tree 11 := .close 25 0x512021a99276a28597a19781725182a021a0918387a175a1a981a251215051a850a89384918487a384a1a3814381a0818031
private theorem box17503_12_gram551_checked : box17503_12_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram550_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram551_run (by decide +kernel)

private def box17503_12_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram550_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a075a1a25151a8a0818031))).map Grid.toRows)
private def box17503_12_gram552_run0 : Option (Grid 11) := box17503_12_gram552_run0Rows.map Grid.ofRows
private theorem box17503_12_gram552_run0_eq : (box17503_12_gram550_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a075a1a25151a8a0818031)) = box17503_12_gram552_run0 := by decide +kernel

private def box17503_12_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram552_run0.bind (run row17503Orientation.signs 2 0x82a0a285))).map Grid.toRows)
private def box17503_12_gram552_run8 : Option (Grid 11) := box17503_12_gram552_run8Rows.map Grid.ofRows
private theorem box17503_12_gram552_run8_eq : (box17503_12_gram552_run0.bind (run row17503Orientation.signs 2 0x82a0a285)) = box17503_12_gram552_run8 := by decide +kernel

private theorem box17503_12_gram552_run : box17503_12_gram550_right.bind (run row17503Orientation.signs 10 0x82a0a28582a0a28582a075a1a25151a8a0818031) = box17503_12_gram552_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a0a28582a0a28582a075a1a25151a8a0818031 box17503_12_gram552_run0_eq (box17503_12_gram552_run8_eq)

private def box17503_12_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram552_run8 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram552_left : Option (Grid 11) := box17503_12_gram552_leftRows.map Grid.ofRows
private theorem box17503_12_gram552_left_eq : splitChild? row17503Orientation.signs box17503_12_gram552_run8 0 0 8 10 (-81748122988008) false = box17503_12_gram552_left := by decide +kernel

private def box17503_12_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram552_run8 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram552_right : Option (Grid 11) := box17503_12_gram552_rightRows.map Grid.ofRows
private theorem box17503_12_gram552_right_eq : splitChild? row17503Orientation.signs box17503_12_gram552_run8 0 0 8 10 (-81748122988008) true = box17503_12_gram552_right := by decide +kernel

private def box17503_12_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram552_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8a285918484a1))).map Grid.toRows)
private def box17503_12_gram553_run0 : Option (Grid 11) := box17503_12_gram553_run0Rows.map Grid.ofRows
private theorem box17503_12_gram553_run0_eq : (box17503_12_gram552_left.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8a285918484a1)) = box17503_12_gram553_run0 := by decide +kernel

private def box17503_12_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram553_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_12_gram553_run8 : Option (Grid 11) := box17503_12_gram553_run8Rows.map Grid.ofRows
private theorem box17503_12_gram553_run8_eq : (box17503_12_gram553_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_12_gram553_run8 := by decide +kernel

private theorem box17503_12_gram553_run : box17503_12_gram552_left.bind (run row17503Orientation.signs 11 0x927697a192a17251a94121a091a851a8a285918484a1) = box17503_12_gram553_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a17251a94121a091a851a8a285918484a1 box17503_12_gram553_run0_eq (box17503_12_gram553_run8_eq)

def box17503_12_gram553 : Tree 11 := .close 11 0x927697a192a17251a94121a091a851a8a285918484a1
private theorem box17503_12_gram553_checked : box17503_12_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram552_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram553_run (by decide +kernel)

private def box17503_12_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram552_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8a285918484a1a081))).map Grid.toRows)
private def box17503_12_gram554_run0 : Option (Grid 11) := box17503_12_gram554_run0Rows.map Grid.ofRows
private theorem box17503_12_gram554_run0_eq : (box17503_12_gram552_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8a285918484a1a081)) = box17503_12_gram554_run0 := by decide +kernel

private def box17503_12_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram554_run0.bind (run row17503Orientation.signs 4 0x927697a192a17251))).map Grid.toRows)
private def box17503_12_gram554_run8 : Option (Grid 11) := box17503_12_gram554_run8Rows.map Grid.ofRows
private theorem box17503_12_gram554_run8_eq : (box17503_12_gram554_run0.bind (run row17503Orientation.signs 4 0x927697a192a17251)) = box17503_12_gram554_run8 := by decide +kernel

private theorem box17503_12_gram554_run : box17503_12_gram552_right.bind (run row17503Orientation.signs 12 0x927697a192a17251a94121a091a851a8a285918484a1a081) = box17503_12_gram554_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a17251a94121a091a851a8a285918484a1a081 box17503_12_gram554_run0_eq (box17503_12_gram554_run8_eq)

def box17503_12_gram554 : Tree 11 := .close 12 0x927697a192a17251a94121a091a851a8a285918484a1a081
private theorem box17503_12_gram554_checked : box17503_12_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram552_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram554_run (by decide +kernel)

def box17503_12_gram552 : Tree 11 := .split 10 0x82a0a28582a0a28582a075a1a25151a8a0818031 8 10 (-81748122988008) box17503_12_gram553 box17503_12_gram554
private theorem box17503_12_gram552_checked : box17503_12_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram550_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram552_run box17503_12_gram552_left_eq box17503_12_gram552_right_eq box17503_12_gram553_checked box17503_12_gram554_checked

def box17503_12_gram550 : Tree 11 := .split 3 0xa08384a1a381 1 8 (187740317091245) box17503_12_gram551 box17503_12_gram552
private theorem box17503_12_gram550_checked : box17503_12_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram546_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram550_run box17503_12_gram550_left_eq box17503_12_gram550_right_eq box17503_12_gram551_checked box17503_12_gram552_checked

def box17503_12_gram546 : Tree 11 := .split 0 0x0 8 10 (-87961694398549) box17503_12_gram547 box17503_12_gram550
private theorem box17503_12_gram546_checked : box17503_12_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram545_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram546_run box17503_12_gram546_left_eq box17503_12_gram546_right_eq box17503_12_gram547_checked box17503_12_gram550_checked

private def box17503_12_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram545_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram555_run0 : Option (Grid 11) := box17503_12_gram555_run0Rows.map Grid.ofRows
private theorem box17503_12_gram555_run0_eq : (box17503_12_gram545_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram555_run0 := by decide +kernel

private theorem box17503_12_gram555_run : box17503_12_gram545_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram555_run0 :=
  box17503_12_gram555_run0_eq

private def box17503_12_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram555_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram555_left : Option (Grid 11) := box17503_12_gram555_leftRows.map Grid.ofRows
private theorem box17503_12_gram555_left_eq : splitChild? row17503Orientation.signs box17503_12_gram555_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram555_left := by decide +kernel

private def box17503_12_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram555_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram555_right : Option (Grid 11) := box17503_12_gram555_rightRows.map Grid.ofRows
private theorem box17503_12_gram555_right_eq : splitChild? row17503Orientation.signs box17503_12_gram555_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram555_right := by decide +kernel

private def box17503_12_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram555_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1))).map Grid.toRows)
private def box17503_12_gram556_run0 : Option (Grid 11) := box17503_12_gram556_run0Rows.map Grid.ofRows
private theorem box17503_12_gram556_run0_eq : (box17503_12_gram555_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1)) = box17503_12_gram556_run0 := by decide +kernel

private theorem box17503_12_gram556_run : box17503_12_gram555_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1) = box17503_12_gram556_run0 :=
  box17503_12_gram556_run0_eq

private def box17503_12_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram556_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram556_left : Option (Grid 11) := box17503_12_gram556_leftRows.map Grid.ofRows
private theorem box17503_12_gram556_left_eq : splitChild? row17503Orientation.signs box17503_12_gram556_run0 0 0 1 8 (187740317091245) false = box17503_12_gram556_left := by decide +kernel

private def box17503_12_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram556_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram556_right : Option (Grid 11) := box17503_12_gram556_rightRows.map Grid.ofRows
private theorem box17503_12_gram556_right_eq : splitChild? row17503Orientation.signs box17503_12_gram556_run0 0 0 1 8 (187740317091245) true = box17503_12_gram556_right := by decide +kernel

private def box17503_12_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram556_left.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28582a075a1a25151a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram557_run0 : Option (Grid 11) := box17503_12_gram557_run0Rows.map Grid.ofRows
private theorem box17503_12_gram557_run0_eq : (box17503_12_gram556_left.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28582a075a1a25151a8918484a1a0818031)) = box17503_12_gram557_run0 := by decide +kernel

private def box17503_12_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram557_run0.bind (run row17503Orientation.signs 7 0x725121a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram557_run8 : Option (Grid 11) := box17503_12_gram557_run8Rows.map Grid.ofRows
private theorem box17503_12_gram557_run8_eq : (box17503_12_gram557_run0.bind (run row17503Orientation.signs 7 0x725121a0a28582a0a28582a0a285)) = box17503_12_gram557_run8 := by decide +kernel

private theorem box17503_12_gram557_run : box17503_12_gram556_left.bind (run row17503Orientation.signs 15 0x725121a0a28582a0a28582a0a28582a075a1a25151a8918484a1a0818031) = box17503_12_gram557_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x725121a0a28582a0a28582a0a28582a075a1a25151a8918484a1a0818031 box17503_12_gram557_run0_eq (box17503_12_gram557_run8_eq)

private def box17503_12_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram557_run8 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram557_left : Option (Grid 11) := box17503_12_gram557_leftRows.map Grid.ofRows
private theorem box17503_12_gram557_left_eq : splitChild? row17503Orientation.signs box17503_12_gram557_run8 0 0 1 10 (94175265809088) false = box17503_12_gram557_left := by decide +kernel

private def box17503_12_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram557_run8 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram557_right : Option (Grid 11) := box17503_12_gram557_rightRows.map Grid.ofRows
private theorem box17503_12_gram557_right_eq : splitChild? row17503Orientation.signs box17503_12_gram557_run8 0 0 1 10 (94175265809088) true = box17503_12_gram557_right := by decide +kernel

private def box17503_12_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram557_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276918497a184a1a941))).map Grid.toRows)
private def box17503_12_gram558_run0 : Option (Grid 11) := box17503_12_gram558_run0Rows.map Grid.ofRows
private theorem box17503_12_gram558_run0_eq : (box17503_12_gram557_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950a89276918497a184a1a941)) = box17503_12_gram558_run0 := by decide +kernel

private def box17503_12_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram558_run0.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_12_gram558_run8 : Option (Grid 11) := box17503_12_gram558_run8Rows.map Grid.ofRows
private theorem box17503_12_gram558_run8_eq : (box17503_12_gram558_run0.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_12_gram558_run8 := by decide +kernel

private theorem box17503_12_gram558_run : box17503_12_gram557_left.bind (run row17503Orientation.signs 11 0xa52121a05120a21021a950a89276918497a184a1a941) = box17503_12_gram558_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a950a89276918497a184a1a941 box17503_12_gram558_run0_eq (box17503_12_gram558_run8_eq)

def box17503_12_gram558 : Tree 11 := .close 11 0xa52121a05120a21021a950a89276918497a184a1a941
private theorem box17503_12_gram558_checked : box17503_12_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram557_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram558_run (by decide +kernel)

private def box17503_12_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram557_right.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a091a872969276918497a184a192a1a081a941))).map Grid.toRows)
private def box17503_12_gram559_run0 : Option (Grid 11) := box17503_12_gram559_run0Rows.map Grid.ofRows
private theorem box17503_12_gram559_run0_eq : (box17503_12_gram557_right.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a091a872969276918497a184a192a1a081a941)) = box17503_12_gram559_run0 := by decide +kernel

private def box17503_12_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram559_run0.bind (run row17503Orientation.signs 7 0x976297a192a1a941a92121a091a8))).map Grid.toRows)
private def box17503_12_gram559_run8 : Option (Grid 11) := box17503_12_gram559_run8Rows.map Grid.ofRows
private theorem box17503_12_gram559_run8_eq : (box17503_12_gram559_run0.bind (run row17503Orientation.signs 7 0x976297a192a1a941a92121a091a8)) = box17503_12_gram559_run8 := by decide +kernel

private theorem box17503_12_gram559_run : box17503_12_gram557_right.bind (run row17503Orientation.signs 15 0x976297a192a1a941a92121a091a872969276918497a184a192a1a081a941) = box17503_12_gram559_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x976297a192a1a941a92121a091a872969276918497a184a192a1a081a941 box17503_12_gram559_run0_eq (box17503_12_gram559_run8_eq)

def box17503_12_gram559 : Tree 11 := .close 15 0x976297a192a1a941a92121a091a872969276918497a184a192a1a081a941
private theorem box17503_12_gram559_checked : box17503_12_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram557_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram559_run (by decide +kernel)

def box17503_12_gram557 : Tree 11 := .split 15 0x725121a0a28582a0a28582a0a28582a075a1a25151a8918484a1a0818031 1 10 (94175265809088) box17503_12_gram558 box17503_12_gram559
private theorem box17503_12_gram557_checked : box17503_12_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram556_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram557_run box17503_12_gram557_left_eq box17503_12_gram557_right_eq box17503_12_gram558_checked box17503_12_gram559_checked

private def box17503_12_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram556_right.bind (run row17503Orientation.signs 2 0x91a88031))).map Grid.toRows)
private def box17503_12_gram560_run0 : Option (Grid 11) := box17503_12_gram560_run0Rows.map Grid.ofRows
private theorem box17503_12_gram560_run0_eq : (box17503_12_gram556_right.bind (run row17503Orientation.signs 2 0x91a88031)) = box17503_12_gram560_run0 := by decide +kernel

private theorem box17503_12_gram560_run : box17503_12_gram556_right.bind (run row17503Orientation.signs 2 0x91a88031) = box17503_12_gram560_run0 :=
  box17503_12_gram560_run0_eq

private def box17503_12_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram560_run0 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram560_left : Option (Grid 11) := box17503_12_gram560_leftRows.map Grid.ofRows
private theorem box17503_12_gram560_left_eq : splitChild? row17503Orientation.signs box17503_12_gram560_run0 0 0 1 10 (94175265809088) false = box17503_12_gram560_left := by decide +kernel

private def box17503_12_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram560_run0 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram560_right : Option (Grid 11) := box17503_12_gram560_rightRows.map Grid.ofRows
private theorem box17503_12_gram560_right_eq : splitChild? row17503Orientation.signs box17503_12_gram560_run0 0 0 1 10 (94175265809088) true = box17503_12_gram560_right := by decide +kernel

private def box17503_12_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram560_left.bind (run row17503Orientation.signs 8 0x3294938442934392934292a142a1a25121a0321021a942969276a251725142a021a0938497a175a14381a251a941215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram561_run0 : Option (Grid 11) := box17503_12_gram561_run0Rows.map Grid.ofRows
private theorem box17503_12_gram561_run0_eq : (box17503_12_gram560_left.bind (run row17503Orientation.signs 8 0x3294938442934392934292a142a1a25121a0321021a942969276a251725142a021a0938497a175a14381a251a941215051a850a8918484a1a081)) = box17503_12_gram561_run0 := by decide +kernel

private def box17503_12_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram561_run0.bind (run row17503Orientation.signs 8 0x3294938442934392934292a142a1a25121a0321021a942969276a251725142a021a0938497a175a14381))).map Grid.toRows)
private def box17503_12_gram561_run8 : Option (Grid 11) := box17503_12_gram561_run8Rows.map Grid.ofRows
private theorem box17503_12_gram561_run8_eq : (box17503_12_gram561_run0.bind (run row17503Orientation.signs 8 0x3294938442934392934292a142a1a25121a0321021a942969276a251725142a021a0938497a175a14381)) = box17503_12_gram561_run8 := by decide +kernel

private def box17503_12_gram561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram561_run8.bind (run row17503Orientation.signs 8 0x3294938442934392934292a142a1a25121a0321021a942969276))).map Grid.toRows)
private def box17503_12_gram561_run16 : Option (Grid 11) := box17503_12_gram561_run16Rows.map Grid.ofRows
private theorem box17503_12_gram561_run16_eq : (box17503_12_gram561_run8.bind (run row17503Orientation.signs 8 0x3294938442934392934292a142a1a25121a0321021a942969276)) = box17503_12_gram561_run16 := by decide +kernel

private def box17503_12_gram561_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram561_run16.bind (run row17503Orientation.signs 5 0x32949384429343929342))).map Grid.toRows)
private def box17503_12_gram561_run24 : Option (Grid 11) := box17503_12_gram561_run24Rows.map Grid.ofRows
private theorem box17503_12_gram561_run24_eq : (box17503_12_gram561_run16.bind (run row17503Orientation.signs 5 0x32949384429343929342)) = box17503_12_gram561_run24 := by decide +kernel

private theorem box17503_12_gram561_run : box17503_12_gram560_left.bind (run row17503Orientation.signs 29 0x3294938442934392934292a142a1a25121a0321021a942969276a251725142a021a0938497a175a14381a251a941215051a850a8918484a1a081) = box17503_12_gram561_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x3294938442934392934292a142a1a25121a0321021a942969276a251725142a021a0938497a175a14381a251a941215051a850a8918484a1a081 box17503_12_gram561_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x3294938442934392934292a142a1a25121a0321021a942969276a251725142a021a0938497a175a14381 box17503_12_gram561_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x3294938442934392934292a142a1a25121a0321021a942969276 box17503_12_gram561_run16_eq (box17503_12_gram561_run24_eq)))

def box17503_12_gram561 : Tree 11 := .close 29 0x3294938442934392934292a142a1a25121a0321021a942969276a251725142a021a0938497a175a14381a251a941215051a850a8918484a1a081
private theorem box17503_12_gram561_checked : box17503_12_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram560_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram561_run (by decide +kernel)

private def box17503_12_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram560_right.bind (run row17503Orientation.signs 8 0x97a175a1a251a941215091a851a850a891a451a4a081))).map Grid.toRows)
private def box17503_12_gram562_run0 : Option (Grid 11) := box17503_12_gram562_run0Rows.map Grid.ofRows
private theorem box17503_12_gram562_run0_eq : (box17503_12_gram560_right.bind (run row17503Orientation.signs 8 0x97a175a1a251a941215091a851a850a891a451a4a081)) = box17503_12_gram562_run0 := by decide +kernel

private def box17503_12_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram562_run0.bind (run row17503Orientation.signs 3 0x97a175a1a251))).map Grid.toRows)
private def box17503_12_gram562_run8 : Option (Grid 11) := box17503_12_gram562_run8Rows.map Grid.ofRows
private theorem box17503_12_gram562_run8_eq : (box17503_12_gram562_run0.bind (run row17503Orientation.signs 3 0x97a175a1a251)) = box17503_12_gram562_run8 := by decide +kernel

private theorem box17503_12_gram562_run : box17503_12_gram560_right.bind (run row17503Orientation.signs 11 0x97a175a1a251a941215091a851a850a891a451a4a081) = box17503_12_gram562_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x97a175a1a251a941215091a851a850a891a451a4a081 box17503_12_gram562_run0_eq (box17503_12_gram562_run8_eq)

private def box17503_12_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram562_run8 0 0 8 10 (-94175265809090) false).map Grid.toRows)
private def box17503_12_gram562_left : Option (Grid 11) := box17503_12_gram562_leftRows.map Grid.ofRows
private theorem box17503_12_gram562_left_eq : splitChild? row17503Orientation.signs box17503_12_gram562_run8 0 0 8 10 (-94175265809090) false = box17503_12_gram562_left := by decide +kernel

private def box17503_12_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram562_run8 0 0 8 10 (-94175265809090) true).map Grid.toRows)
private def box17503_12_gram562_right : Option (Grid 11) := box17503_12_gram562_rightRows.map Grid.ofRows
private theorem box17503_12_gram562_right_eq : splitChild? row17503Orientation.signs box17503_12_gram562_run8 0 0 8 10 (-94175265809090) true = box17503_12_gram562_right := by decide +kernel

private def box17503_12_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram562_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3979276976292a1a25172512130321093a872969276938475a192a1a25172513251a94121a053a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram563_run0 : Option (Grid 11) := box17503_12_gram563_run0Rows.map Grid.ofRows
private theorem box17503_12_gram563_run0_eq : (box17503_12_gram562_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3979276976292a1a25172512130321093a872969276938475a192a1a25172513251a94121a053a891a851a8a381a081a25121a0)) = box17503_12_gram563_run0 := by decide +kernel

private def box17503_12_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram563_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3979276976292a1a25172512130321093a872969276938475a192a1a25172513251a941))).map Grid.toRows)
private def box17503_12_gram563_run8 : Option (Grid 11) := box17503_12_gram563_run8Rows.map Grid.ofRows
private theorem box17503_12_gram563_run8_eq : (box17503_12_gram563_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3979276976292a1a25172512130321093a872969276938475a192a1a25172513251a941)) = box17503_12_gram563_run8 := by decide +kernel

private def box17503_12_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram563_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3979276976292a1a25172512130321093a87296))).map Grid.toRows)
private def box17503_12_gram563_run16 : Option (Grid 11) := box17503_12_gram563_run16Rows.map Grid.ofRows
private theorem box17503_12_gram563_run16_eq : (box17503_12_gram563_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3979276976292a1a25172512130321093a87296)) = box17503_12_gram563_run16 := by decide +kernel

private def box17503_12_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram563_run16.bind (run row17503Orientation.signs 6 0x312032a921a993a8a3979276))).map Grid.toRows)
private def box17503_12_gram563_run24 : Option (Grid 11) := box17503_12_gram563_run24Rows.map Grid.ofRows
private theorem box17503_12_gram563_run24_eq : (box17503_12_gram563_run16.bind (run row17503Orientation.signs 6 0x312032a921a993a8a3979276)) = box17503_12_gram563_run24 := by decide +kernel

private theorem box17503_12_gram563_run : box17503_12_gram562_left.bind (run row17503Orientation.signs 30 0x312032a921a993a8a3979276976292a1a25172512130321093a872969276938475a192a1a25172513251a94121a053a891a851a8a381a081a25121a0) = box17503_12_gram563_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312032a921a993a8a3979276976292a1a25172512130321093a872969276938475a192a1a25172513251a94121a053a891a851a8a381a081a25121a0 box17503_12_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a8a3979276976292a1a25172512130321093a872969276938475a192a1a25172513251a941 box17503_12_gram563_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a8a3979276976292a1a25172512130321093a87296 box17503_12_gram563_run16_eq (box17503_12_gram563_run24_eq)))

def box17503_12_gram563 : Tree 11 := .close 30 0x312032a921a993a8a3979276976292a1a25172512130321093a872969276938475a192a1a25172513251a94121a053a891a851a8a381a081a25121a0
private theorem box17503_12_gram563_checked : box17503_12_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram562_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram563_run (by decide +kernel)

private def box17503_12_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram562_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a1a2517251a94121a051a89384918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram564_run0 : Option (Grid 11) := box17503_12_gram564_run0Rows.map Grid.ofRows
private theorem box17503_12_gram564_run0_eq : (box17503_12_gram562_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a1a2517251a94121a051a89384918484a1a381a081a25121a0)) = box17503_12_gram564_run0 := by decide +kernel

private def box17503_12_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram564_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a1a2517251a94121a0))).map Grid.toRows)
private def box17503_12_gram564_run8 : Option (Grid 11) := box17503_12_gram564_run8Rows.map Grid.ofRows
private theorem box17503_12_gram564_run8_eq : (box17503_12_gram564_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a1a2517251a94121a0)) = box17503_12_gram564_run8 := by decide +kernel

private def box17503_12_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram564_run8.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_12_gram564_run16 : Option (Grid 11) := box17503_12_gram564_run16Rows.map Grid.ofRows
private theorem box17503_12_gram564_run16_eq : (box17503_12_gram564_run8.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_12_gram564_run16 := by decide +kernel

private theorem box17503_12_gram564_run : box17503_12_gram562_right.bind (run row17503Orientation.signs 18 0x321032a921a993a8927697a1a2517251a94121a051a89384918484a1a381a081a25121a0) = box17503_12_gram564_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8927697a1a2517251a94121a051a89384918484a1a381a081a25121a0 box17503_12_gram564_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8927697a1a2517251a94121a0 box17503_12_gram564_run8_eq (box17503_12_gram564_run16_eq))

def box17503_12_gram564 : Tree 11 := .close 18 0x321032a921a993a8927697a1a2517251a94121a051a89384918484a1a381a081a25121a0
private theorem box17503_12_gram564_checked : box17503_12_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram562_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram564_run (by decide +kernel)

def box17503_12_gram562 : Tree 11 := .split 11 0x97a175a1a251a941215091a851a850a891a451a4a081 8 10 (-94175265809090) box17503_12_gram563 box17503_12_gram564
private theorem box17503_12_gram562_checked : box17503_12_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram560_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram562_run box17503_12_gram562_left_eq box17503_12_gram562_right_eq box17503_12_gram563_checked box17503_12_gram564_checked

def box17503_12_gram560 : Tree 11 := .split 2 0x91a88031 1 10 (94175265809088) box17503_12_gram561 box17503_12_gram562
private theorem box17503_12_gram560_checked : box17503_12_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram556_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram560_run box17503_12_gram560_left_eq box17503_12_gram560_right_eq box17503_12_gram561_checked box17503_12_gram562_checked

def box17503_12_gram556 : Tree 11 := .split 5 0xa0414031438191a884a1 1 8 (187740317091245) box17503_12_gram557 box17503_12_gram560
private theorem box17503_12_gram556_checked : box17503_12_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram555_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram556_run box17503_12_gram556_left_eq box17503_12_gram556_right_eq box17503_12_gram557_checked box17503_12_gram560_checked

private def box17503_12_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram555_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_12_gram565_run0 : Option (Grid 11) := box17503_12_gram565_run0Rows.map Grid.ofRows
private theorem box17503_12_gram565_run0_eq : (box17503_12_gram555_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_12_gram565_run0 := by decide +kernel

private theorem box17503_12_gram565_run : box17503_12_gram555_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_12_gram565_run0 :=
  box17503_12_gram565_run0_eq

private def box17503_12_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram565_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram565_left : Option (Grid 11) := box17503_12_gram565_leftRows.map Grid.ofRows
private theorem box17503_12_gram565_left_eq : splitChild? row17503Orientation.signs box17503_12_gram565_run0 0 0 1 8 (187740317091245) false = box17503_12_gram565_left := by decide +kernel

private def box17503_12_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram565_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram565_right : Option (Grid 11) := box17503_12_gram565_rightRows.map Grid.ofRows
private theorem box17503_12_gram565_right_eq : splitChild? row17503Orientation.signs box17503_12_gram565_run0 0 0 1 8 (187740317091245) true = box17503_12_gram565_right := by decide +kernel

private def box17503_12_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram565_left.bind (run row17503Orientation.signs 8 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0938475a154a14381a251903151a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram566_run0 : Option (Grid 11) := box17503_12_gram566_run0Rows.map Grid.ofRows
private theorem box17503_12_gram566_run0_eq : (box17503_12_gram565_left.bind (run row17503Orientation.signs 8 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0938475a154a14381a251903151a850a89384918487a384a1a3814381a0818031)) = box17503_12_gram566_run0 := by decide +kernel

private def box17503_12_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram566_run0.bind (run row17503Orientation.signs 8 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0938475a154a14381a251903151a850a8))).map Grid.toRows)
private def box17503_12_gram566_run8 : Option (Grid 11) := box17503_12_gram566_run8Rows.map Grid.ofRows
private theorem box17503_12_gram566_run8_eq : (box17503_12_gram566_run0.bind (run row17503Orientation.signs 8 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0938475a154a14381a251903151a850a8)) = box17503_12_gram566_run8 := by decide +kernel

private def box17503_12_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram566_run8.bind (run row17503Orientation.signs 8 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0))).map Grid.toRows)
private def box17503_12_gram566_run16 : Option (Grid 11) := box17503_12_gram566_run16Rows.map Grid.ofRows
private theorem box17503_12_gram566_run16_eq : (box17503_12_gram566_run8.bind (run row17503Orientation.signs 8 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0)) = box17503_12_gram566_run16 := by decide +kernel

private def box17503_12_gram566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram566_run16.bind (run row17503Orientation.signs 8 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a0))).map Grid.toRows)
private def box17503_12_gram566_run24 : Option (Grid 11) := box17503_12_gram566_run24Rows.map Grid.ofRows
private theorem box17503_12_gram566_run24_eq : (box17503_12_gram566_run16.bind (run row17503Orientation.signs 8 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a0)) = box17503_12_gram566_run24 := by decide +kernel

private def box17503_12_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram566_run24.bind (run row17503Orientation.signs 7 0x905253a872969276a28592859543))).map Grid.toRows)
private def box17503_12_gram566_run32 : Option (Grid 11) := box17503_12_gram566_run32Rows.map Grid.ofRows
private theorem box17503_12_gram566_run32_eq : (box17503_12_gram566_run24.bind (run row17503Orientation.signs 7 0x905253a872969276a28592859543)) = box17503_12_gram566_run32 := by decide +kernel

private theorem box17503_12_gram566_run : box17503_12_gram565_left.bind (run row17503Orientation.signs 39 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0938475a154a14381a251903151a850a89384918487a384a1a3814381a0818031) = box17503_12_gram566_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0938475a154a14381a251903151a850a89384918487a384a1a3814381a0818031 box17503_12_gram566_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0938475a154a14381a251903151a850a8 box17503_12_gram566_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0 box17503_12_gram566_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a0 box17503_12_gram566_run24_eq (box17503_12_gram566_run32_eq))))

private def box17503_12_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram566_run32 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram566_left : Option (Grid 11) := box17503_12_gram566_leftRows.map Grid.ofRows
private theorem box17503_12_gram566_left_eq : splitChild? row17503Orientation.signs box17503_12_gram566_run32 0 0 1 10 (94175265809088) false = box17503_12_gram566_left := by decide +kernel

private def box17503_12_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram566_run32 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram566_right : Option (Grid 11) := box17503_12_gram566_rightRows.map Grid.ofRows
private theorem box17503_12_gram566_right_eq : splitChild? row17503Orientation.signs box17503_12_gram566_run32 0 0 1 10 (94175265809088) true = box17503_12_gram566_right := by decide +kernel

private def box17503_12_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram566_left.bind (run row17503Orientation.signs 8 0x97212130321021a972969276978592853294938491849543976287a175a184a154a172a142a1a98121a0))).map Grid.toRows)
private def box17503_12_gram567_run0 : Option (Grid 11) := box17503_12_gram567_run0Rows.map Grid.ofRows
private theorem box17503_12_gram567_run0_eq : (box17503_12_gram566_left.bind (run row17503Orientation.signs 8 0x97212130321021a972969276978592853294938491849543976287a175a184a154a172a142a1a98121a0)) = box17503_12_gram567_run0 := by decide +kernel

private def box17503_12_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram567_run0.bind (run row17503Orientation.signs 8 0x97212130321021a9729692769785928532949384918495439762))).map Grid.toRows)
private def box17503_12_gram567_run8 : Option (Grid 11) := box17503_12_gram567_run8Rows.map Grid.ofRows
private theorem box17503_12_gram567_run8_eq : (box17503_12_gram567_run0.bind (run row17503Orientation.signs 8 0x97212130321021a9729692769785928532949384918495439762)) = box17503_12_gram567_run8 := by decide +kernel

private def box17503_12_gram567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram567_run8.bind (run row17503Orientation.signs 5 0x97212130321021a97296))).map Grid.toRows)
private def box17503_12_gram567_run16 : Option (Grid 11) := box17503_12_gram567_run16Rows.map Grid.ofRows
private theorem box17503_12_gram567_run16_eq : (box17503_12_gram567_run8.bind (run row17503Orientation.signs 5 0x97212130321021a97296)) = box17503_12_gram567_run16 := by decide +kernel

private theorem box17503_12_gram567_run : box17503_12_gram566_left.bind (run row17503Orientation.signs 21 0x97212130321021a972969276978592853294938491849543976287a175a184a154a172a142a1a98121a0) = box17503_12_gram567_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x97212130321021a972969276978592853294938491849543976287a175a184a154a172a142a1a98121a0 box17503_12_gram567_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x97212130321021a9729692769785928532949384918495439762 box17503_12_gram567_run8_eq (box17503_12_gram567_run16_eq))

def box17503_12_gram567 : Tree 11 := .close 21 0x97212130321021a972969276978592853294938491849543976287a175a184a154a172a142a1a98121a0
private theorem box17503_12_gram567_checked : box17503_12_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram566_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram567_run (by decide +kernel)

private def box17503_12_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram566_right.bind (run row17503Orientation.signs 8 0x927697a192a1a940908440a1a981a081))).map Grid.toRows)
private def box17503_12_gram568_run0 : Option (Grid 11) := box17503_12_gram568_run0Rows.map Grid.ofRows
private theorem box17503_12_gram568_run0_eq : (box17503_12_gram566_right.bind (run row17503Orientation.signs 8 0x927697a192a1a940908440a1a981a081)) = box17503_12_gram568_run0 := by decide +kernel

private theorem box17503_12_gram568_run : box17503_12_gram566_right.bind (run row17503Orientation.signs 8 0x927697a192a1a940908440a1a981a081) = box17503_12_gram568_run0 :=
  box17503_12_gram568_run0_eq

def box17503_12_gram568 : Tree 11 := .close 8 0x927697a192a1a940908440a1a981a081
private theorem box17503_12_gram568_checked : box17503_12_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram566_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram568_run (by decide +kernel)

def box17503_12_gram566 : Tree 11 := .split 39 0x905253a872969276a285928595437251a32182a021a053a8a285a32182a021a03210a28582a021a0a285425182a0938475a154a14381a251903151a850a89384918487a384a1a3814381a0818031 1 10 (94175265809088) box17503_12_gram567 box17503_12_gram568
private theorem box17503_12_gram566_checked : box17503_12_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram565_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram566_run box17503_12_gram566_left_eq box17503_12_gram566_right_eq box17503_12_gram567_checked box17503_12_gram568_checked

private def box17503_12_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram565_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25191a851a8a0818031))).map Grid.toRows)
private def box17503_12_gram569_run0 : Option (Grid 11) := box17503_12_gram569_run0Rows.map Grid.ofRows
private theorem box17503_12_gram569_run0_eq : (box17503_12_gram565_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25191a851a8a0818031)) = box17503_12_gram569_run0 := by decide +kernel

private def box17503_12_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram569_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251))).map Grid.toRows)
private def box17503_12_gram569_run8 : Option (Grid 11) := box17503_12_gram569_run8Rows.map Grid.ofRows
private theorem box17503_12_gram569_run8_eq : (box17503_12_gram569_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251)) = box17503_12_gram569_run8 := by decide +kernel

private theorem box17503_12_gram569_run : box17503_12_gram565_right.bind (run row17503Orientation.signs 13 0xa25121a0a25121a0a25121a0a25121a0a25191a851a8a0818031) = box17503_12_gram569_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a0a25121a0a25121a0a25191a851a8a0818031 box17503_12_gram569_run0_eq (box17503_12_gram569_run8_eq)

private def box17503_12_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram569_run8 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram569_left : Option (Grid 11) := box17503_12_gram569_leftRows.map Grid.ofRows
private theorem box17503_12_gram569_left_eq : splitChild? row17503Orientation.signs box17503_12_gram569_run8 0 0 1 10 (94175265809088) false = box17503_12_gram569_left := by decide +kernel

private def box17503_12_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram569_run8 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram569_right : Option (Grid 11) := box17503_12_gram569_rightRows.map Grid.ofRows
private theorem box17503_12_gram569_right_eq : splitChild? row17503Orientation.signs box17503_12_gram569_run8 0 0 1 10 (94175265809088) true = box17503_12_gram569_right := by decide +kernel

private def box17503_12_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram569_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a0918475a184a1a081a25121a0))).map Grid.toRows)
private def box17503_12_gram570_run0 : Option (Grid 11) := box17503_12_gram570_run0Rows.map Grid.ofRows
private theorem box17503_12_gram570_run0_eq : (box17503_12_gram569_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a0918475a184a1a081a25121a0)) = box17503_12_gram570_run0 := by decide +kernel

private def box17503_12_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram570_run0.bind (run row17503Orientation.signs 5 0x927697a192a1a2517251))).map Grid.toRows)
private def box17503_12_gram570_run8 : Option (Grid 11) := box17503_12_gram570_run8Rows.map Grid.ofRows
private theorem box17503_12_gram570_run8_eq : (box17503_12_gram570_run0.bind (run row17503Orientation.signs 5 0x927697a192a1a2517251)) = box17503_12_gram570_run8 := by decide +kernel

private theorem box17503_12_gram570_run : box17503_12_gram569_left.bind (run row17503Orientation.signs 13 0x927697a192a1a2517251a94121a0918475a184a1a081a25121a0) = box17503_12_gram570_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a1a2517251a94121a0918475a184a1a081a25121a0 box17503_12_gram570_run0_eq (box17503_12_gram570_run8_eq)

def box17503_12_gram570 : Tree 11 := .close 13 0x927697a192a1a2517251a94121a0918475a184a1a081a25121a0
private theorem box17503_12_gram570_checked : box17503_12_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram569_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram570_run (by decide +kernel)

private def box17503_12_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram569_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a8918475a184a1a081a25121a0))).map Grid.toRows)
private def box17503_12_gram571_run0 : Option (Grid 11) := box17503_12_gram571_run0Rows.map Grid.ofRows
private theorem box17503_12_gram571_run0_eq : (box17503_12_gram569_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a8918475a184a1a081a25121a0)) = box17503_12_gram571_run0 := by decide +kernel

private def box17503_12_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram571_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_12_gram571_run8 : Option (Grid 11) := box17503_12_gram571_run8Rows.map Grid.ofRows
private theorem box17503_12_gram571_run8_eq : (box17503_12_gram571_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a091a8)) = box17503_12_gram571_run8 := by decide +kernel

private def box17503_12_gram571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram571_run8.bind (run row17503Orientation.signs 4 0xa52121a05120a210))).map Grid.toRows)
private def box17503_12_gram571_run16 : Option (Grid 11) := box17503_12_gram571_run16Rows.map Grid.ofRows
private theorem box17503_12_gram571_run16_eq : (box17503_12_gram571_run8.bind (run row17503Orientation.signs 4 0xa52121a05120a210)) = box17503_12_gram571_run16 := by decide +kernel

private theorem box17503_12_gram571_run : box17503_12_gram569_right.bind (run row17503Orientation.signs 20 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a8918475a184a1a081a25121a0) = box17503_12_gram571_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a8918475a184a1a081a25121a0 box17503_12_gram571_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa52121a05120a21021a9927697a1a2517251a94121a091a8 box17503_12_gram571_run8_eq (box17503_12_gram571_run16_eq))

def box17503_12_gram571 : Tree 11 := .close 20 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a8918475a184a1a081a25121a0
private theorem box17503_12_gram571_checked : box17503_12_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram569_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram571_run (by decide +kernel)

def box17503_12_gram569 : Tree 11 := .split 13 0xa25121a0a25121a0a25121a0a25121a0a25191a851a8a0818031 1 10 (94175265809088) box17503_12_gram570 box17503_12_gram571
private theorem box17503_12_gram569_checked : box17503_12_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram565_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram569_run box17503_12_gram569_left_eq box17503_12_gram569_right_eq box17503_12_gram570_checked box17503_12_gram571_checked

def box17503_12_gram565 : Tree 11 := .split 2 0xa083a381 1 8 (187740317091245) box17503_12_gram566 box17503_12_gram569
private theorem box17503_12_gram565_checked : box17503_12_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram555_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram565_run box17503_12_gram565_left_eq box17503_12_gram565_right_eq box17503_12_gram566_checked box17503_12_gram569_checked

def box17503_12_gram555 : Tree 11 := .split 1 0x51a4 8 10 (-87961694398549) box17503_12_gram556 box17503_12_gram565
private theorem box17503_12_gram555_checked : box17503_12_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram545_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram555_run box17503_12_gram555_left_eq box17503_12_gram555_right_eq box17503_12_gram556_checked box17503_12_gram565_checked

def box17503_12_gram545 : Tree 11 := .split 1 0x8431 1 10 (87961694398547) box17503_12_gram546 box17503_12_gram555
private theorem box17503_12_gram545_checked : box17503_12_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram533_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram545_run box17503_12_gram545_left_eq box17503_12_gram545_right_eq box17503_12_gram546_checked box17503_12_gram555_checked

def box17503_12_gram533 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram534 box17503_12_gram545
theorem box17503_12_gram533_checked : box17503_12_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram532_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram533_run box17503_12_gram533_left_eq box17503_12_gram533_right_eq box17503_12_gram534_checked box17503_12_gram545_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
