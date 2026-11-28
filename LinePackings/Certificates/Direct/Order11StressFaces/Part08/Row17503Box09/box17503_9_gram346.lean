module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram346_run : box17503_9_gram312_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram312_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram312_right

private def box17503_9_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram312_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram346_left : Option (Grid 11) := box17503_9_gram346_leftRows.map Grid.ofRows
private theorem box17503_9_gram346_left_eq : splitChild? row17503Orientation.signs box17503_9_gram312_right 0 0 1 8 (174126806918569) false = box17503_9_gram346_left := by decide +kernel

private def box17503_9_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram312_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram346_right : Option (Grid 11) := box17503_9_gram346_rightRows.map Grid.ofRows
private theorem box17503_9_gram346_right_eq : splitChild? row17503Orientation.signs box17503_9_gram312_right 0 0 1 8 (174126806918569) true = box17503_9_gram346_right := by decide +kernel

private def box17503_9_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram346_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram347_run0 : Option (Grid 11) := box17503_9_gram347_run0Rows.map Grid.ofRows
private theorem box17503_9_gram347_run0_eq : (box17503_9_gram346_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram347_run0 := by decide +kernel

private theorem box17503_9_gram347_run : box17503_9_gram346_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram347_run0 :=
  box17503_9_gram347_run0_eq

private def box17503_9_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram347_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram347_left : Option (Grid 11) := box17503_9_gram347_leftRows.map Grid.ofRows
private theorem box17503_9_gram347_left_eq : splitChild? row17503Orientation.signs box17503_9_gram347_run0 0 0 1 10 (85348871611685) false = box17503_9_gram347_left := by decide +kernel

private def box17503_9_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram347_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram347_right : Option (Grid 11) := box17503_9_gram347_rightRows.map Grid.ofRows
private theorem box17503_9_gram347_right_eq : splitChild? row17503Orientation.signs box17503_9_gram347_run0 0 0 1 10 (85348871611685) true = box17503_9_gram347_right := by decide +kernel

private def box17503_9_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram347_left.bind (run row17503Orientation.signs 3 0xa083a381a371))).map Grid.toRows)
private def box17503_9_gram348_run0 : Option (Grid 11) := box17503_9_gram348_run0Rows.map Grid.ofRows
private theorem box17503_9_gram348_run0_eq : (box17503_9_gram347_left.bind (run row17503Orientation.signs 3 0xa083a381a371)) = box17503_9_gram348_run0 := by decide +kernel

private theorem box17503_9_gram348_run : box17503_9_gram347_left.bind (run row17503Orientation.signs 3 0xa083a381a371) = box17503_9_gram348_run0 :=
  box17503_9_gram348_run0_eq

private def box17503_9_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram348_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram348_left : Option (Grid 11) := box17503_9_gram348_leftRows.map Grid.ofRows
private theorem box17503_9_gram348_left_eq : splitChild? row17503Orientation.signs box17503_9_gram348_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram348_left := by decide +kernel

private def box17503_9_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram348_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram348_right : Option (Grid 11) := box17503_9_gram348_rightRows.map Grid.ofRows
private theorem box17503_9_gram348_right_eq : splitChild? row17503Orientation.signs box17503_9_gram348_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram348_right := by decide +kernel

private def box17503_9_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram348_left.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a28597a474a1745182a082a575a154a1a25151a85183438153a8a984918484a1a081))).map Grid.toRows)
private def box17503_9_gram349_run0 : Option (Grid 11) := box17503_9_gram349_run0Rows.map Grid.ofRows
private theorem box17503_9_gram349_run0_eq : (box17503_9_gram348_left.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a28597a474a1745182a082a575a154a1a25151a85183438153a8a984918484a1a081)) = box17503_9_gram349_run0 := by decide +kernel

private def box17503_9_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram349_run0.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a28597a474a1745182a082a575a154a1a251))).map Grid.toRows)
private def box17503_9_gram349_run8 : Option (Grid 11) := box17503_9_gram349_run8Rows.map Grid.ofRows
private theorem box17503_9_gram349_run8_eq : (box17503_9_gram349_run0.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a28597a474a1745182a082a575a154a1a251)) = box17503_9_gram349_run8 := by decide +kernel

private def box17503_9_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram349_run8.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a285))).map Grid.toRows)
private def box17503_9_gram349_run16 : Option (Grid 11) := box17503_9_gram349_run16Rows.map Grid.ofRows
private theorem box17503_9_gram349_run16_eq : (box17503_9_gram349_run8.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a285)) = box17503_9_gram349_run16 := by decide +kernel

private def box17503_9_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram349_run16.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276))).map Grid.toRows)
private def box17503_9_gram349_run24 : Option (Grid 11) := box17503_9_gram349_run24Rows.map Grid.ofRows
private theorem box17503_9_gram349_run24_eq : (box17503_9_gram349_run16.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276)) = box17503_9_gram349_run24 := by decide +kernel

private def box17503_9_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram349_run24.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a285))).map Grid.toRows)
private def box17503_9_gram349_run32 : Option (Grid 11) := box17503_9_gram349_run32Rows.map Grid.ofRows
private theorem box17503_9_gram349_run32_eq : (box17503_9_gram349_run24.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a285)) = box17503_9_gram349_run32 := by decide +kernel

private def box17503_9_gram349_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram349_run32.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a1))).map Grid.toRows)
private def box17503_9_gram349_run40 : Option (Grid 11) := box17503_9_gram349_run40Rows.map Grid.ofRows
private theorem box17503_9_gram349_run40_eq : (box17503_9_gram349_run32.bind (run row17503Orientation.signs 8 0x92769285829495439762934297a192a1)) = box17503_9_gram349_run40 := by decide +kernel

private theorem box17503_9_gram349_run : box17503_9_gram348_left.bind (run row17503Orientation.signs 48 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a28597a474a1745182a082a575a154a1a25151a85183438153a8a984918484a1a081) = box17503_9_gram349_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a28597a474a1745182a082a575a154a1a25151a85183438153a8a984918484a1a081 box17503_9_gram349_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a28597a474a1745182a082a575a154a1a251 box17503_9_gram349_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a285 box17503_9_gram349_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276 box17503_9_gram349_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x92769285829495439762934297a192a172a142a19381a94153a842989276a285 box17503_9_gram349_run32_eq (box17503_9_gram349_run40_eq)))))

def box17503_9_gram349 : Tree 11 := .close 48 0x92769285829495439762934297a192a172a142a19381a94153a842989276a28591a292a172a1a32182a021a032109276a285725182a021a0a285425182a0a28597a474a1745182a082a575a154a1a25151a85183438153a8a984918484a1a081
private theorem box17503_9_gram349_checked : box17503_9_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram348_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram349_run (by decide +kernel)

private def box17503_9_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram348_right.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481a251904151a85187a0879384904387a1438175a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram350_run0 : Option (Grid 11) := box17503_9_gram350_run0Rows.map Grid.ofRows
private theorem box17503_9_gram350_run0_eq : (box17503_9_gram348_right.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481a251904151a85187a0879384904387a1438175a8918487a384a140a1a381a081)) = box17503_9_gram350_run0 := by decide +kernel

private def box17503_9_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram350_run0.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481a251904151a85187a0879384904387a1))).map Grid.toRows)
private def box17503_9_gram350_run8 : Option (Grid 11) := box17503_9_gram350_run8Rows.map Grid.ofRows
private theorem box17503_9_gram350_run8_eq : (box17503_9_gram350_run0.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481a251904151a85187a0879384904387a1)) = box17503_9_gram350_run8 := by decide +kernel

private def box17503_9_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram350_run8.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481))).map Grid.toRows)
private def box17503_9_gram350_run16 : Option (Grid 11) := box17503_9_gram350_run16Rows.map Grid.ofRows
private theorem box17503_9_gram350_run16_eq : (box17503_9_gram350_run8.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481)) = box17503_9_gram350_run16 := by decide +kernel

private def box17503_9_gram350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram350_run16.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a0))).map Grid.toRows)
private def box17503_9_gram350_run24 : Option (Grid 11) := box17503_9_gram350_run24Rows.map Grid.ofRows
private theorem box17503_9_gram350_run24_eq : (box17503_9_gram350_run16.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a0)) = box17503_9_gram350_run24 := by decide +kernel

private def box17503_9_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram350_run24.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0))).map Grid.toRows)
private def box17503_9_gram350_run32 : Option (Grid 11) := box17503_9_gram350_run32Rows.map Grid.ofRows
private theorem box17503_9_gram350_run32_eq : (box17503_9_gram350_run24.bind (run row17503Orientation.signs 8 0x4298927682949243976292a172a142a121a0)) = box17503_9_gram350_run32 := by decide +kernel

private def box17503_9_gram350_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram350_run32.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_9_gram350_run40 : Option (Grid 11) := box17503_9_gram350_run40Rows.map Grid.ofRows
private theorem box17503_9_gram350_run40_eq : (box17503_9_gram350_run32.bind (run row17503Orientation.signs 1 0x4298)) = box17503_9_gram350_run40 := by decide +kernel

private theorem box17503_9_gram350_run : box17503_9_gram348_right.bind (run row17503Orientation.signs 41 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481a251904151a85187a0879384904387a1438175a8918487a384a140a1a381a081) = box17503_9_gram350_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481a251904151a85187a0879384904387a1438175a8918487a384a140a1a381a081 box17503_9_gram350_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481a251904151a85187a0879384904387a1 box17503_9_gram350_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481 box17503_9_gram350_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a0 box17503_9_gram350_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x4298927682949243976292a172a142a121a0 box17503_9_gram350_run32_eq (box17503_9_gram350_run40_eq)))))

def box17503_9_gram350 : Tree 11 := .close 41 0x4298927682949243976292a172a142a121a0321042989276a285728592a182a042a021a0a28582a0a98097a475a174a17481a251904151a85187a0879384904387a1438175a8918487a384a140a1a381a081
private theorem box17503_9_gram350_checked : box17503_9_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram348_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram350_run (by decide +kernel)

def box17503_9_gram348 : Tree 11 := .split 3 0xa083a381a371 8 10 (-110497207829158) box17503_9_gram349 box17503_9_gram350
private theorem box17503_9_gram348_checked : box17503_9_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram347_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram348_run box17503_9_gram348_left_eq box17503_9_gram348_right_eq box17503_9_gram349_checked box17503_9_gram350_checked

private theorem box17503_9_gram351_run : box17503_9_gram347_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram347_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram347_right

private def box17503_9_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram347_right 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram351_left : Option (Grid 11) := box17503_9_gram351_leftRows.map Grid.ofRows
private theorem box17503_9_gram351_left_eq : splitChild? row17503Orientation.signs box17503_9_gram347_right 0 0 8 10 (-110497207829158) false = box17503_9_gram351_left := by decide +kernel

private def box17503_9_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram347_right 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram351_right : Option (Grid 11) := box17503_9_gram351_rightRows.map Grid.ofRows
private theorem box17503_9_gram351_right_eq : splitChild? row17503Orientation.signs box17503_9_gram347_right 0 0 8 10 (-110497207829158) true = box17503_9_gram351_right := by decide +kernel

private def box17503_9_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram351_left.bind (run row17503Orientation.signs 3 0xa03153a8a381))).map Grid.toRows)
private def box17503_9_gram352_run0 : Option (Grid 11) := box17503_9_gram352_run0Rows.map Grid.ofRows
private theorem box17503_9_gram352_run0_eq : (box17503_9_gram351_left.bind (run row17503Orientation.signs 3 0xa03153a8a381)) = box17503_9_gram352_run0 := by decide +kernel

private theorem box17503_9_gram352_run : box17503_9_gram351_left.bind (run row17503Orientation.signs 3 0xa03153a8a381) = box17503_9_gram352_run0 :=
  box17503_9_gram352_run0_eq

private def box17503_9_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram352_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram352_left : Option (Grid 11) := box17503_9_gram352_leftRows.map Grid.ofRows
private theorem box17503_9_gram352_left_eq : splitChild? row17503Orientation.signs box17503_9_gram352_run0 0 0 1 8 (161932018082701) false = box17503_9_gram352_left := by decide +kernel

private def box17503_9_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram352_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram352_right : Option (Grid 11) := box17503_9_gram352_rightRows.map Grid.ofRows
private theorem box17503_9_gram352_right_eq : splitChild? row17503Orientation.signs box17503_9_gram352_run0 0 0 1 8 (161932018082701) true = box17503_9_gram352_right := by decide +kernel

private def box17503_9_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram352_left.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a89184518384a19381a0818031))).map Grid.toRows)
private def box17503_9_gram353_run0 : Option (Grid 11) := box17503_9_gram353_run0Rows.map Grid.ofRows
private theorem box17503_9_gram353_run0_eq : (box17503_9_gram352_left.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a89184518384a19381a0818031)) = box17503_9_gram353_run0 := by decide +kernel

private def box17503_9_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram353_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a25190312150))).map Grid.toRows)
private def box17503_9_gram353_run8 : Option (Grid 11) := box17503_9_gram353_run8Rows.map Grid.ofRows
private theorem box17503_9_gram353_run8_eq : (box17503_9_gram353_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a25190312150)) = box17503_9_gram353_run8 := by decide +kernel

private def box17503_9_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram353_run8.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a992769084))).map Grid.toRows)
private def box17503_9_gram353_run16 : Option (Grid 11) := box17503_9_gram353_run16Rows.map Grid.ofRows
private theorem box17503_9_gram353_run16_eq : (box17503_9_gram353_run8.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a992769084)) = box17503_9_gram353_run16 := by decide +kernel

private def box17503_9_gram353_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram353_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_9_gram353_run24 : Option (Grid 11) := box17503_9_gram353_run24Rows.map Grid.ofRows
private theorem box17503_9_gram353_run24_eq : (box17503_9_gram353_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_9_gram353_run24 := by decide +kernel

private theorem box17503_9_gram353_run : box17503_9_gram352_left.bind (run row17503Orientation.signs 25 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a89184518384a19381a0818031) = box17503_9_gram353_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a89184518384a19381a0818031 box17503_9_gram353_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a25190312150 box17503_9_gram353_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1a251502121a0a98021a992769084 box17503_9_gram353_run16_eq (box17503_9_gram353_run24_eq)))

def box17503_9_gram353 : Tree 11 := .close 25 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a89184518384a19381a0818031
private theorem box17503_9_gram353_checked : box17503_9_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram352_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram353_run (by decide +kernel)

private def box17503_9_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram352_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a14081a9419031512091a850a8918484a19381a0818031))).map Grid.toRows)
private def box17503_9_gram354_run0 : Option (Grid 11) := box17503_9_gram354_run0Rows.map Grid.ofRows
private theorem box17503_9_gram354_run0_eq : (box17503_9_gram352_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a14081a9419031512091a850a8918484a19381a0818031)) = box17503_9_gram354_run0 := by decide +kernel

private def box17503_9_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram354_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a14081a9419031))).map Grid.toRows)
private def box17503_9_gram354_run8 : Option (Grid 11) := box17503_9_gram354_run8Rows.map Grid.ofRows
private theorem box17503_9_gram354_run8_eq : (box17503_9_gram354_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a14081a9419031)) = box17503_9_gram354_run8 := by decide +kernel

private def box17503_9_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram354_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1))).map Grid.toRows)
private def box17503_9_gram354_run16 : Option (Grid 11) := box17503_9_gram354_run16Rows.map Grid.ofRows
private theorem box17503_9_gram354_run16_eq : (box17503_9_gram354_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1)) = box17503_9_gram354_run16 := by decide +kernel

private def box17503_9_gram354_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram354_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_9_gram354_run24 : Option (Grid 11) := box17503_9_gram354_run24Rows.map Grid.ofRows
private theorem box17503_9_gram354_run24_eq : (box17503_9_gram354_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_9_gram354_run24 := by decide +kernel

private theorem box17503_9_gram354_run : box17503_9_gram352_right.bind (run row17503Orientation.signs 25 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a14081a9419031512091a850a8918484a19381a0818031) = box17503_9_gram354_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a14081a9419031512091a850a8918484a19381a0818031 box17503_9_gram354_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a14081a9419031 box17503_9_gram354_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a285725182a021a097a175a1 box17503_9_gram354_run16_eq (box17503_9_gram354_run24_eq)))

def box17503_9_gram354 : Tree 11 := .close 25 0xa21021a99276a285725182a021a097a175a1a251a98051a8908490a14081a9419031512091a850a8918484a19381a0818031
private theorem box17503_9_gram354_checked : box17503_9_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram352_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram354_run (by decide +kernel)

def box17503_9_gram352 : Tree 11 := .split 3 0xa03153a8a381 1 8 (161932018082701) box17503_9_gram353 box17503_9_gram354
private theorem box17503_9_gram352_checked : box17503_9_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram351_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram352_run box17503_9_gram352_left_eq box17503_9_gram352_right_eq box17503_9_gram353_checked box17503_9_gram354_checked

private def box17503_9_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram351_right.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a85183a08153a8a083a381))).map Grid.toRows)
private def box17503_9_gram355_run0 : Option (Grid 11) := box17503_9_gram355_run0Rows.map Grid.ofRows
private theorem box17503_9_gram355_run0_eq : (box17503_9_gram351_right.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a85183a08153a8a083a381)) = box17503_9_gram355_run0 := by decide +kernel

private def box17503_9_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram355_run0.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_9_gram355_run8 : Option (Grid 11) := box17503_9_gram355_run8Rows.map Grid.ofRows
private theorem box17503_9_gram355_run8_eq : (box17503_9_gram355_run0.bind (run row17503Orientation.signs 8 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_9_gram355_run8 := by decide +kernel

private def box17503_9_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram355_run8.bind (run row17503Orientation.signs 4 0x927672a121a0a285))).map Grid.toRows)
private def box17503_9_gram355_run16 : Option (Grid 11) := box17503_9_gram355_run16Rows.map Grid.ofRows
private theorem box17503_9_gram355_run16_eq : (box17503_9_gram355_run8.bind (run row17503Orientation.signs 4 0x927672a121a0a285)) = box17503_9_gram355_run16 := by decide +kernel

private theorem box17503_9_gram355_run : box17503_9_gram351_right.bind (run row17503Orientation.signs 20 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a85183a08153a8a083a381) = box17503_9_gram355_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a85183a08153a8a083a381 box17503_9_gram355_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a285 box17503_9_gram355_run8_eq (box17503_9_gram355_run16_eq))

private def box17503_9_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram355_run16 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram355_left : Option (Grid 11) := box17503_9_gram355_leftRows.map Grid.ofRows
private theorem box17503_9_gram355_left_eq : splitChild? row17503Orientation.signs box17503_9_gram355_run16 0 0 1 8 (161932018082701) false = box17503_9_gram355_left := by decide +kernel

private def box17503_9_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram355_run16 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram355_right : Option (Grid 11) := box17503_9_gram355_rightRows.map Grid.ofRows
private theorem box17503_9_gram355_right_eq : splitChild? row17503Orientation.signs box17503_9_gram355_run16 0 0 1 8 (161932018082701) true = box17503_9_gram355_right := by decide +kernel

private def box17503_9_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram355_left.bind (run row17503Orientation.signs 8 0x976297a192a1a981a92121a0918484a1a0818031))).map Grid.toRows)
private def box17503_9_gram356_run0 : Option (Grid 11) := box17503_9_gram356_run0Rows.map Grid.ofRows
private theorem box17503_9_gram356_run0_eq : (box17503_9_gram355_left.bind (run row17503Orientation.signs 8 0x976297a192a1a981a92121a0918484a1a0818031)) = box17503_9_gram356_run0 := by decide +kernel

private def box17503_9_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram356_run0.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_9_gram356_run8 : Option (Grid 11) := box17503_9_gram356_run8Rows.map Grid.ofRows
private theorem box17503_9_gram356_run8_eq : (box17503_9_gram356_run0.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_9_gram356_run8 := by decide +kernel

private theorem box17503_9_gram356_run : box17503_9_gram355_left.bind (run row17503Orientation.signs 10 0x976297a192a1a981a92121a0918484a1a0818031) = box17503_9_gram356_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x976297a192a1a981a92121a0918484a1a0818031 box17503_9_gram356_run0_eq (box17503_9_gram356_run8_eq)

def box17503_9_gram356 : Tree 11 := .close 10 0x976297a192a1a981a92121a0918484a1a0818031
private theorem box17503_9_gram356_checked : box17503_9_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram355_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram356_run (by decide +kernel)

private def box17503_9_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram355_right.bind (run row17503Orientation.signs 8 0x927697a192a1a98121a091a8918484a1a081))).map Grid.toRows)
private def box17503_9_gram357_run0 : Option (Grid 11) := box17503_9_gram357_run0Rows.map Grid.ofRows
private theorem box17503_9_gram357_run0_eq : (box17503_9_gram355_right.bind (run row17503Orientation.signs 8 0x927697a192a1a98121a091a8918484a1a081)) = box17503_9_gram357_run0 := by decide +kernel

private def box17503_9_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram357_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_9_gram357_run8 : Option (Grid 11) := box17503_9_gram357_run8Rows.map Grid.ofRows
private theorem box17503_9_gram357_run8_eq : (box17503_9_gram357_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_9_gram357_run8 := by decide +kernel

private theorem box17503_9_gram357_run : box17503_9_gram355_right.bind (run row17503Orientation.signs 9 0x927697a192a1a98121a091a8918484a1a081) = box17503_9_gram357_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a98121a091a8918484a1a081 box17503_9_gram357_run0_eq (box17503_9_gram357_run8_eq)

def box17503_9_gram357 : Tree 11 := .close 9 0x927697a192a1a98121a091a8918484a1a081
private theorem box17503_9_gram357_checked : box17503_9_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram355_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram357_run (by decide +kernel)

def box17503_9_gram355 : Tree 11 := .split 20 0x927672a121a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a85183a08153a8a083a381 1 8 (161932018082701) box17503_9_gram356 box17503_9_gram357
private theorem box17503_9_gram355_checked : box17503_9_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram351_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram355_run box17503_9_gram355_left_eq box17503_9_gram355_right_eq box17503_9_gram356_checked box17503_9_gram357_checked

def box17503_9_gram351 : Tree 11 := .split 0 0x0 8 10 (-110497207829158) box17503_9_gram352 box17503_9_gram355
private theorem box17503_9_gram351_checked : box17503_9_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram347_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram351_run box17503_9_gram351_left_eq box17503_9_gram351_right_eq box17503_9_gram352_checked box17503_9_gram355_checked

def box17503_9_gram347 : Tree 11 := .split 1 0x8031 1 10 (85348871611685) box17503_9_gram348 box17503_9_gram351
private theorem box17503_9_gram347_checked : box17503_9_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram346_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram347_run box17503_9_gram347_left_eq box17503_9_gram347_right_eq box17503_9_gram348_checked box17503_9_gram351_checked

private def box17503_9_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram346_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_9_gram358_run0 : Option (Grid 11) := box17503_9_gram358_run0Rows.map Grid.ofRows
private theorem box17503_9_gram358_run0_eq : (box17503_9_gram346_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram358_run0 := by decide +kernel

private theorem box17503_9_gram358_run : box17503_9_gram346_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram358_run0 :=
  box17503_9_gram358_run0_eq

private def box17503_9_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram358_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram358_left : Option (Grid 11) := box17503_9_gram358_leftRows.map Grid.ofRows
private theorem box17503_9_gram358_left_eq : splitChild? row17503Orientation.signs box17503_9_gram358_run0 0 0 1 10 (85348871611685) false = box17503_9_gram358_left := by decide +kernel

private def box17503_9_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram358_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram358_right : Option (Grid 11) := box17503_9_gram358_rightRows.map Grid.ofRows
private theorem box17503_9_gram358_right_eq : splitChild? row17503Orientation.signs box17503_9_gram358_run0 0 0 1 10 (85348871611685) true = box17503_9_gram358_right := by decide +kernel

private theorem box17503_9_gram359_run : box17503_9_gram358_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram358_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram358_left

private def box17503_9_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram358_left 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram359_left : Option (Grid 11) := box17503_9_gram359_leftRows.map Grid.ofRows
private theorem box17503_9_gram359_left_eq : splitChild? row17503Orientation.signs box17503_9_gram358_left 0 0 8 10 (-110497207829158) false = box17503_9_gram359_left := by decide +kernel

private def box17503_9_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram358_left 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram359_right : Option (Grid 11) := box17503_9_gram359_rightRows.map Grid.ofRows
private theorem box17503_9_gram359_right_eq : splitChild? row17503Orientation.signs box17503_9_gram358_left 0 0 8 10 (-110497207829158) true = box17503_9_gram359_right := by decide +kernel

private def box17503_9_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram359_left.bind (run row17503Orientation.signs 6 0xa0414031438191a8a28584a1))).map Grid.toRows)
private def box17503_9_gram360_run0 : Option (Grid 11) := box17503_9_gram360_run0Rows.map Grid.ofRows
private theorem box17503_9_gram360_run0_eq : (box17503_9_gram359_left.bind (run row17503Orientation.signs 6 0xa0414031438191a8a28584a1)) = box17503_9_gram360_run0 := by decide +kernel

private theorem box17503_9_gram360_run : box17503_9_gram359_left.bind (run row17503Orientation.signs 6 0xa0414031438191a8a28584a1) = box17503_9_gram360_run0 :=
  box17503_9_gram360_run0_eq

private def box17503_9_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram360_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram360_left : Option (Grid 11) := box17503_9_gram360_leftRows.map Grid.ofRows
private theorem box17503_9_gram360_left_eq : splitChild? row17503Orientation.signs box17503_9_gram360_run0 0 0 1 8 (186321595754437) false = box17503_9_gram360_left := by decide +kernel

private def box17503_9_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram360_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram360_right : Option (Grid 11) := box17503_9_gram360_rightRows.map Grid.ofRows
private theorem box17503_9_gram360_right_eq : splitChild? row17503Orientation.signs box17503_9_gram360_run0 0 0 1 8 (186321595754437) true = box17503_9_gram360_right := by decide +kernel

private def box17503_9_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram360_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1a251a98051a8908490a1a94190412150512051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_9_gram361_run0 : Option (Grid 11) := box17503_9_gram361_run0Rows.map Grid.ofRows
private theorem box17503_9_gram361_run0_eq : (box17503_9_gram360_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1a251a98051a8908490a1a94190412150512051a850a8918484a140a1a0818031)) = box17503_9_gram361_run0 := by decide +kernel

private def box17503_9_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram361_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1a251a98051a8908490a1a94190412150))).map Grid.toRows)
private def box17503_9_gram361_run8 : Option (Grid 11) := box17503_9_gram361_run8Rows.map Grid.ofRows
private theorem box17503_9_gram361_run8_eq : (box17503_9_gram361_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1a251a98051a8908490a1a94190412150)) = box17503_9_gram361_run8 := by decide +kernel

private def box17503_9_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram361_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1))).map Grid.toRows)
private def box17503_9_gram361_run16 : Option (Grid 11) := box17503_9_gram361_run16Rows.map Grid.ofRows
private theorem box17503_9_gram361_run16_eq : (box17503_9_gram361_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a097a175a1)) = box17503_9_gram361_run16 := by decide +kernel

private def box17503_9_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram361_run16.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_9_gram361_run24 : Option (Grid 11) := box17503_9_gram361_run24Rows.map Grid.ofRows
private theorem box17503_9_gram361_run24_eq : (box17503_9_gram361_run16.bind (run row17503Orientation.signs 1 0x8051)) = box17503_9_gram361_run24 := by decide +kernel

private theorem box17503_9_gram361_run : box17503_9_gram360_left.bind (run row17503Orientation.signs 25 0x8051512021a99276a251725121a097a175a1a251a98051a8908490a1a94190412150512051a850a8918484a140a1a0818031) = box17503_9_gram361_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8051512021a99276a251725121a097a175a1a251a98051a8908490a1a94190412150512051a850a8918484a140a1a0818031 box17503_9_gram361_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8051512021a99276a251725121a097a175a1a251a98051a8908490a1a94190412150 box17503_9_gram361_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a99276a251725121a097a175a1 box17503_9_gram361_run16_eq (box17503_9_gram361_run24_eq)))

def box17503_9_gram361 : Tree 11 := .close 25 0x8051512021a99276a251725121a097a175a1a251a98051a8908490a1a94190412150512051a850a8918484a140a1a0818031
private theorem box17503_9_gram361_checked : box17503_9_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram360_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram361_run (by decide +kernel)

private def box17503_9_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram360_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031))).map Grid.toRows)
private def box17503_9_gram362_run0 : Option (Grid 11) := box17503_9_gram362_run0Rows.map Grid.ofRows
private theorem box17503_9_gram362_run0_eq : (box17503_9_gram360_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031)) = box17503_9_gram362_run0 := by decide +kernel

private def box17503_9_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram362_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198954397a154a193814381a941512053a8))).map Grid.toRows)
private def box17503_9_gram362_run8 : Option (Grid 11) := box17503_9_gram362_run8Rows.map Grid.ofRows
private theorem box17503_9_gram362_run8_eq : (box17503_9_gram362_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198954397a154a193814381a941512053a8)) = box17503_9_gram362_run8 := by decide +kernel

private def box17503_9_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram362_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198))).map Grid.toRows)
private def box17503_9_gram362_run16 : Option (Grid 11) := box17503_9_gram362_run16Rows.map Grid.ofRows
private theorem box17503_9_gram362_run16_eq : (box17503_9_gram362_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198)) = box17503_9_gram362_run16 := by decide +kernel

private def box17503_9_gram362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram362_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a075a1a251))).map Grid.toRows)
private def box17503_9_gram362_run24 : Option (Grid 11) := box17503_9_gram362_run24Rows.map Grid.ofRows
private theorem box17503_9_gram362_run24_eq : (box17503_9_gram362_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a075a1a251)) = box17503_9_gram362_run24 := by decide +kernel

private def box17503_9_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram362_run24.bind (run row17503Orientation.signs 3 0xa25121a05120))).map Grid.toRows)
private def box17503_9_gram362_run32 : Option (Grid 11) := box17503_9_gram362_run32Rows.map Grid.ofRows
private theorem box17503_9_gram362_run32_eq : (box17503_9_gram362_run24.bind (run row17503Orientation.signs 3 0xa25121a05120)) = box17503_9_gram362_run32 := by decide +kernel

private theorem box17503_9_gram362_run : box17503_9_gram360_right.bind (run row17503Orientation.signs 35 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031) = box17503_9_gram362_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031 box17503_9_gram362_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198954397a154a193814381a941512053a8 box17503_9_gram362_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198 box17503_9_gram362_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a05120a21021a99276a251725121a075a1a251 box17503_9_gram362_run24_eq (box17503_9_gram362_run32_eq))))

def box17503_9_gram362 : Tree 11 := .close 35 0xa25121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1a04140315198954397a154a193814381a941512053a891a851a850a884a1a381a08184318031
private theorem box17503_9_gram362_checked : box17503_9_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram360_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram362_run (by decide +kernel)

def box17503_9_gram360 : Tree 11 := .split 6 0xa0414031438191a8a28584a1 1 8 (186321595754437) box17503_9_gram361 box17503_9_gram362
private theorem box17503_9_gram360_checked : box17503_9_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram359_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram360_run box17503_9_gram360_left_eq box17503_9_gram360_right_eq box17503_9_gram361_checked box17503_9_gram362_checked

private def box17503_9_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram359_right.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_9_gram363_run0 : Option (Grid 11) := box17503_9_gram363_run0Rows.map Grid.ofRows
private theorem box17503_9_gram363_run0_eq : (box17503_9_gram359_right.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_9_gram363_run0 := by decide +kernel

private theorem box17503_9_gram363_run : box17503_9_gram359_right.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_9_gram363_run0 :=
  box17503_9_gram363_run0_eq

private def box17503_9_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram363_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram363_left : Option (Grid 11) := box17503_9_gram363_leftRows.map Grid.ofRows
private theorem box17503_9_gram363_left_eq : splitChild? row17503Orientation.signs box17503_9_gram363_run0 0 0 1 8 (186321595754437) false = box17503_9_gram363_left := by decide +kernel

private def box17503_9_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram363_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram363_right : Option (Grid 11) := box17503_9_gram363_rightRows.map Grid.ofRows
private theorem box17503_9_gram363_right_eq : splitChild? row17503Orientation.signs box17503_9_gram363_run0 0 0 1 8 (186321595754437) true = box17503_9_gram363_right := by decide +kernel

private def box17503_9_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram363_left.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a154a190a1a251a9419031215051a850a89384918487a384a1a381a08140818031))).map Grid.toRows)
private def box17503_9_gram364_run0 : Option (Grid 11) := box17503_9_gram364_run0Rows.map Grid.ofRows
private theorem box17503_9_gram364_run0_eq : (box17503_9_gram363_left.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a154a190a1a251a9419031215051a850a89384918487a384a1a381a08140818031)) = box17503_9_gram364_run0 := by decide +kernel

private def box17503_9_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram364_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a154a190a1a251a9419031215051a850a8))).map Grid.toRows)
private def box17503_9_gram364_run8 : Option (Grid 11) := box17503_9_gram364_run8Rows.map Grid.ofRows
private theorem box17503_9_gram364_run8_eq : (box17503_9_gram364_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a154a190a1a251a9419031215051a850a8)) = box17503_9_gram364_run8 := by decide +kernel

private def box17503_9_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram364_run8.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a1))).map Grid.toRows)
private def box17503_9_gram364_run16 : Option (Grid 11) := box17503_9_gram364_run16Rows.map Grid.ofRows
private theorem box17503_9_gram364_run16_eq : (box17503_9_gram364_run8.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a1)) = box17503_9_gram364_run16 := by decide +kernel

private def box17503_9_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram364_run16.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a251))).map Grid.toRows)
private def box17503_9_gram364_run24 : Option (Grid 11) := box17503_9_gram364_run24Rows.map Grid.ofRows
private theorem box17503_9_gram364_run24_eq : (box17503_9_gram364_run16.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a251)) = box17503_9_gram364_run24 := by decide +kernel

private def box17503_9_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram364_run24.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_9_gram364_run32 : Option (Grid 11) := box17503_9_gram364_run32Rows.map Grid.ofRows
private theorem box17503_9_gram364_run32_eq : (box17503_9_gram364_run24.bind (run row17503Orientation.signs 1 0x4298)) = box17503_9_gram364_run32 := by decide +kernel

private theorem box17503_9_gram364_run : box17503_9_gram363_left.bind (run row17503Orientation.signs 33 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a154a190a1a251a9419031215051a850a89384918487a384a1a381a08140818031) = box17503_9_gram364_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a154a190a1a251a9419031215051a850a89384918487a384a1a381a08140818031 box17503_9_gram364_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a154a190a1a251a9419031215051a850a8 box17503_9_gram364_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a1 box17503_9_gram364_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a772969276a28597a192a142a1a251 box17503_9_gram364_run24_eq (box17503_9_gram364_run32_eq))))

def box17503_9_gram364 : Tree 11 := .close 33 0x429882a772969276a28597a192a142a1a2517251425182a021a0a980908487a175a154a190a1a251a9419031215051a850a89384918487a384a1a381a08140818031
private theorem box17503_9_gram364_checked : box17503_9_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram363_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram364_run (by decide +kernel)

private def box17503_9_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram363_right.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451a25151a8938497a175a154a14381a9412150512091a851a850a884a1a0818031))).map Grid.toRows)
private def box17503_9_gram365_run0 : Option (Grid 11) := box17503_9_gram365_run0Rows.map Grid.ofRows
private theorem box17503_9_gram365_run0_eq : (box17503_9_gram363_right.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451a25151a8938497a175a154a14381a9412150512091a851a850a884a1a0818031)) = box17503_9_gram365_run0 := by decide +kernel

private def box17503_9_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram365_run0.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451a25151a8938497a175a154a14381a941))).map Grid.toRows)
private def box17503_9_gram365_run8 : Option (Grid 11) := box17503_9_gram365_run8Rows.map Grid.ofRows
private theorem box17503_9_gram365_run8_eq : (box17503_9_gram365_run0.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451a25151a8938497a175a154a14381a941)) = box17503_9_gram365_run8 := by decide +kernel

private def box17503_9_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram365_run8.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451))).map Grid.toRows)
private def box17503_9_gram365_run16 : Option (Grid 11) := box17503_9_gram365_run16Rows.map Grid.ofRows
private theorem box17503_9_gram365_run16_eq : (box17503_9_gram365_run8.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451)) = box17503_9_gram365_run16 := by decide +kernel

private def box17503_9_gram365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram365_run16.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a251))).map Grid.toRows)
private def box17503_9_gram365_run24 : Option (Grid 11) := box17503_9_gram365_run24Rows.map Grid.ofRows
private theorem box17503_9_gram365_run24_eq : (box17503_9_gram365_run16.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a251)) = box17503_9_gram365_run24 := by decide +kernel

private def box17503_9_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram365_run24.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251))).map Grid.toRows)
private def box17503_9_gram365_run32 : Option (Grid 11) := box17503_9_gram365_run32Rows.map Grid.ofRows
private theorem box17503_9_gram365_run32_eq : (box17503_9_gram365_run24.bind (run row17503Orientation.signs 8 0x82948254849342939243934242a1a251)) = box17503_9_gram365_run32 := by decide +kernel

private theorem box17503_9_gram365_run : box17503_9_gram363_right.bind (run row17503Orientation.signs 40 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451a25151a8938497a175a154a14381a9412150512091a851a850a884a1a0818031) = box17503_9_gram365_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451a25151a8938497a175a154a14381a9412150512091a851a850a884a1a0818031 box17503_9_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451a25151a8938497a175a154a14381a941 box17503_9_gram365_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451 box17503_9_gram365_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a251 box17503_9_gram365_run24_eq (box17503_9_gram365_run32_eq))))

def box17503_9_gram365 : Tree 11 := .close 40 0x82948254849342939243934242a1a251823121a0321021a94296927692a1a2517251425121a064a775a174a154a17451a25151a8938497a175a154a14381a9412150512091a851a850a884a1a0818031
private theorem box17503_9_gram365_checked : box17503_9_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram363_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram365_run (by decide +kernel)

def box17503_9_gram363 : Tree 11 := .split 3 0xa04140314381 1 8 (186321595754437) box17503_9_gram364 box17503_9_gram365
private theorem box17503_9_gram363_checked : box17503_9_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram359_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram363_run box17503_9_gram363_left_eq box17503_9_gram363_right_eq box17503_9_gram364_checked box17503_9_gram365_checked

def box17503_9_gram359 : Tree 11 := .split 0 0x0 8 10 (-110497207829158) box17503_9_gram360 box17503_9_gram363
private theorem box17503_9_gram359_checked : box17503_9_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram358_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram359_run box17503_9_gram359_left_eq box17503_9_gram359_right_eq box17503_9_gram360_checked box17503_9_gram363_checked

private def box17503_9_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram358_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram366_run0 : Option (Grid 11) := box17503_9_gram366_run0Rows.map Grid.ofRows
private theorem box17503_9_gram366_run0_eq : (box17503_9_gram358_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram366_run0 := by decide +kernel

private theorem box17503_9_gram366_run : box17503_9_gram358_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram366_run0 :=
  box17503_9_gram366_run0_eq

private def box17503_9_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram366_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram366_left : Option (Grid 11) := box17503_9_gram366_leftRows.map Grid.ofRows
private theorem box17503_9_gram366_left_eq : splitChild? row17503Orientation.signs box17503_9_gram366_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram366_left := by decide +kernel

private def box17503_9_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram366_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram366_right : Option (Grid 11) := box17503_9_gram366_rightRows.map Grid.ofRows
private theorem box17503_9_gram366_right_eq : splitChild? row17503Orientation.signs box17503_9_gram366_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram366_right := by decide +kernel

private def box17503_9_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram366_left.bind (run row17503Orientation.signs 3 0x91a8a28584a1))).map Grid.toRows)
private def box17503_9_gram367_run0 : Option (Grid 11) := box17503_9_gram367_run0Rows.map Grid.ofRows
private theorem box17503_9_gram367_run0_eq : (box17503_9_gram366_left.bind (run row17503Orientation.signs 3 0x91a8a28584a1)) = box17503_9_gram367_run0 := by decide +kernel

private theorem box17503_9_gram367_run : box17503_9_gram366_left.bind (run row17503Orientation.signs 3 0x91a8a28584a1) = box17503_9_gram367_run0 :=
  box17503_9_gram367_run0_eq

private def box17503_9_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram367_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram367_left : Option (Grid 11) := box17503_9_gram367_leftRows.map Grid.ofRows
private theorem box17503_9_gram367_left_eq : splitChild? row17503Orientation.signs box17503_9_gram367_run0 0 0 1 8 (186321595754437) false = box17503_9_gram367_left := by decide +kernel

private def box17503_9_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram367_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram367_right : Option (Grid 11) := box17503_9_gram367_rightRows.map Grid.ofRows
private theorem box17503_9_gram367_right_eq : splitChild? row17503Orientation.signs box17503_9_gram367_run0 0 0 1 8 (186321595754437) true = box17503_9_gram367_right := by decide +kernel

private def box17503_9_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram367_left.bind (run row17503Orientation.signs 8 0xa25121a0a251425121a075a1a25151a85198954354a15198954354a14381a081a041403153a851a884a1a381938143818031))).map Grid.toRows)
private def box17503_9_gram368_run0 : Option (Grid 11) := box17503_9_gram368_run0Rows.map Grid.ofRows
private theorem box17503_9_gram368_run0_eq : (box17503_9_gram367_left.bind (run row17503Orientation.signs 8 0xa25121a0a251425121a075a1a25151a85198954354a15198954354a14381a081a041403153a851a884a1a381938143818031)) = box17503_9_gram368_run0 := by decide +kernel

private def box17503_9_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram368_run0.bind (run row17503Orientation.signs 8 0xa25121a0a251425121a075a1a25151a85198954354a15198954354a14381a081a041))).map Grid.toRows)
private def box17503_9_gram368_run8 : Option (Grid 11) := box17503_9_gram368_run8Rows.map Grid.ofRows
private theorem box17503_9_gram368_run8_eq : (box17503_9_gram368_run0.bind (run row17503Orientation.signs 8 0xa25121a0a251425121a075a1a25151a85198954354a15198954354a14381a081a041)) = box17503_9_gram368_run8 := by decide +kernel

private def box17503_9_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram368_run8.bind (run row17503Orientation.signs 8 0xa25121a0a251425121a075a1a25151a85198))).map Grid.toRows)
private def box17503_9_gram368_run16 : Option (Grid 11) := box17503_9_gram368_run16Rows.map Grid.ofRows
private theorem box17503_9_gram368_run16_eq : (box17503_9_gram368_run8.bind (run row17503Orientation.signs 8 0xa25121a0a251425121a075a1a25151a85198)) = box17503_9_gram368_run16 := by decide +kernel

private def box17503_9_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram368_run16.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_9_gram368_run24 : Option (Grid 11) := box17503_9_gram368_run24Rows.map Grid.ofRows
private theorem box17503_9_gram368_run24_eq : (box17503_9_gram368_run16.bind (run row17503Orientation.signs 1 0xa251)) = box17503_9_gram368_run24 := by decide +kernel

private theorem box17503_9_gram368_run : box17503_9_gram367_left.bind (run row17503Orientation.signs 25 0xa25121a0a251425121a075a1a25151a85198954354a15198954354a14381a081a041403153a851a884a1a381938143818031) = box17503_9_gram368_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa25121a0a251425121a075a1a25151a85198954354a15198954354a14381a081a041403153a851a884a1a381938143818031 box17503_9_gram368_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121a0a251425121a075a1a25151a85198954354a15198954354a14381a081a041 box17503_9_gram368_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a251425121a075a1a25151a85198 box17503_9_gram368_run16_eq (box17503_9_gram368_run24_eq)))

private def box17503_9_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram368_run24 0 0 1 10 (91635955666053) false).map Grid.toRows)
private def box17503_9_gram368_left : Option (Grid 11) := box17503_9_gram368_leftRows.map Grid.ofRows
private theorem box17503_9_gram368_left_eq : splitChild? row17503Orientation.signs box17503_9_gram368_run24 0 0 1 10 (91635955666053) false = box17503_9_gram368_left := by decide +kernel

private def box17503_9_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram368_run24 0 0 1 10 (91635955666053) true).map Grid.toRows)
private def box17503_9_gram368_right : Option (Grid 11) := box17503_9_gram368_rightRows.map Grid.ofRows
private theorem box17503_9_gram368_right_eq : splitChild? row17503Orientation.signs box17503_9_gram368_run24 0 0 1 10 (91635955666053) true = box17503_9_gram368_right := by decide +kernel

private def box17503_9_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram368_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a89276918497a184a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_9_gram369_run0 : Option (Grid 11) := box17503_9_gram369_run0Rows.map Grid.ofRows
private theorem box17503_9_gram369_run0_eq : (box17503_9_gram368_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a89276918497a184a1a081a2517251a94121a0)) = box17503_9_gram369_run0 := by decide +kernel

private def box17503_9_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram369_run0.bind (run row17503Orientation.signs 7 0xa25121a05120a21021a950a89276))).map Grid.toRows)
private def box17503_9_gram369_run8 : Option (Grid 11) := box17503_9_gram369_run8Rows.map Grid.ofRows
private theorem box17503_9_gram369_run8_eq : (box17503_9_gram369_run0.bind (run row17503Orientation.signs 7 0xa25121a05120a21021a950a89276)) = box17503_9_gram369_run8 := by decide +kernel

private theorem box17503_9_gram369_run : box17503_9_gram368_left.bind (run row17503Orientation.signs 15 0xa25121a05120a21021a950a89276918497a184a1a081a2517251a94121a0) = box17503_9_gram369_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a05120a21021a950a89276918497a184a1a081a2517251a94121a0 box17503_9_gram369_run0_eq (box17503_9_gram369_run8_eq)

def box17503_9_gram369 : Tree 11 := .close 15 0xa25121a05120a21021a950a89276918497a184a1a081a2517251a94121a0
private theorem box17503_9_gram369_checked : box17503_9_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram368_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram369_run (by decide +kernel)

private def box17503_9_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram368_right.bind (run row17503Orientation.signs 8 0x312021a99276329497a192a142a19381a2517251a94121a091a851a8927691a497a1a0817251a94121a0))).map Grid.toRows)
private def box17503_9_gram370_run0 : Option (Grid 11) := box17503_9_gram370_run0Rows.map Grid.ofRows
private theorem box17503_9_gram370_run0_eq : (box17503_9_gram368_right.bind (run row17503Orientation.signs 8 0x312021a99276329497a192a142a19381a2517251a94121a091a851a8927691a497a1a0817251a94121a0)) = box17503_9_gram370_run0 := by decide +kernel

private def box17503_9_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram370_run0.bind (run row17503Orientation.signs 8 0x312021a99276329497a192a142a19381a2517251a94121a091a8))).map Grid.toRows)
private def box17503_9_gram370_run8 : Option (Grid 11) := box17503_9_gram370_run8Rows.map Grid.ofRows
private theorem box17503_9_gram370_run8_eq : (box17503_9_gram370_run0.bind (run row17503Orientation.signs 8 0x312021a99276329497a192a142a19381a2517251a94121a091a8)) = box17503_9_gram370_run8 := by decide +kernel

private def box17503_9_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram370_run8.bind (run row17503Orientation.signs 5 0x312021a99276329497a1))).map Grid.toRows)
private def box17503_9_gram370_run16 : Option (Grid 11) := box17503_9_gram370_run16Rows.map Grid.ofRows
private theorem box17503_9_gram370_run16_eq : (box17503_9_gram370_run8.bind (run row17503Orientation.signs 5 0x312021a99276329497a1)) = box17503_9_gram370_run16 := by decide +kernel

private theorem box17503_9_gram370_run : box17503_9_gram368_right.bind (run row17503Orientation.signs 21 0x312021a99276329497a192a142a19381a2517251a94121a091a851a8927691a497a1a0817251a94121a0) = box17503_9_gram370_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312021a99276329497a192a142a19381a2517251a94121a091a851a8927691a497a1a0817251a94121a0 box17503_9_gram370_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a99276329497a192a142a19381a2517251a94121a091a8 box17503_9_gram370_run8_eq (box17503_9_gram370_run16_eq))

def box17503_9_gram370 : Tree 11 := .close 21 0x312021a99276329497a192a142a19381a2517251a94121a091a851a8927691a497a1a0817251a94121a0
private theorem box17503_9_gram370_checked : box17503_9_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram368_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram370_run (by decide +kernel)

def box17503_9_gram368 : Tree 11 := .split 25 0xa25121a0a251425121a075a1a25151a85198954354a15198954354a14381a081a041403153a851a884a1a381938143818031 1 10 (91635955666053) box17503_9_gram369 box17503_9_gram370
private theorem box17503_9_gram368_checked : box17503_9_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram367_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram368_run box17503_9_gram368_left_eq box17503_9_gram368_right_eq box17503_9_gram369_checked box17503_9_gram370_checked

private def box17503_9_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram367_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198954397a154a193814381a941a041403153a891a851a884a1a3814381a0818431))).map Grid.toRows)
private def box17503_9_gram371_run0 : Option (Grid 11) := box17503_9_gram371_run0Rows.map Grid.ofRows
private theorem box17503_9_gram371_run0_eq : (box17503_9_gram367_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198954397a154a193814381a941a041403153a891a851a884a1a3814381a0818431)) = box17503_9_gram371_run0 := by decide +kernel

private def box17503_9_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram371_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198954397a154a193814381a941a0414031))).map Grid.toRows)
private def box17503_9_gram371_run8 : Option (Grid 11) := box17503_9_gram371_run8Rows.map Grid.ofRows
private theorem box17503_9_gram371_run8_eq : (box17503_9_gram371_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198954397a154a193814381a941a0414031)) = box17503_9_gram371_run8 := by decide +kernel

private def box17503_9_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram371_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198))).map Grid.toRows)
private def box17503_9_gram371_run16 : Option (Grid 11) := box17503_9_gram371_run16Rows.map Grid.ofRows
private theorem box17503_9_gram371_run16_eq : (box17503_9_gram371_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198)) = box17503_9_gram371_run16 := by decide +kernel

private def box17503_9_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram371_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a0))).map Grid.toRows)
private def box17503_9_gram371_run24 : Option (Grid 11) := box17503_9_gram371_run24Rows.map Grid.ofRows
private theorem box17503_9_gram371_run24_eq : (box17503_9_gram371_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a0)) = box17503_9_gram371_run24 := by decide +kernel

private def box17503_9_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram371_run24.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a2858231))).map Grid.toRows)
private def box17503_9_gram371_run32 : Option (Grid 11) := box17503_9_gram371_run32Rows.map Grid.ofRows
private theorem box17503_9_gram371_run32_eq : (box17503_9_gram371_run24.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a2858231)) = box17503_9_gram371_run32 := by decide +kernel

private def box17503_9_gram371_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram371_run32.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a271))).map Grid.toRows)
private def box17503_9_gram371_run40 : Option (Grid 11) := box17503_9_gram371_run40Rows.map Grid.ofRows
private theorem box17503_9_gram371_run40_eq : (box17503_9_gram371_run32.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a271)) = box17503_9_gram371_run40 := by decide +kernel

private def box17503_9_gram371_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram371_run40.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a285))).map Grid.toRows)
private def box17503_9_gram371_run48 : Option (Grid 11) := box17503_9_gram371_run48Rows.map Grid.ofRows
private theorem box17503_9_gram371_run48_eq : (box17503_9_gram371_run40.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a285)) = box17503_9_gram371_run48 := by decide +kernel

private def box17503_9_gram371_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram371_run48.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231))).map Grid.toRows)
private def box17503_9_gram371_run56 : Option (Grid 11) := box17503_9_gram371_run56Rows.map Grid.ofRows
private theorem box17503_9_gram371_run56_eq : (box17503_9_gram371_run48.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a172a1a2718231)) = box17503_9_gram371_run56 := by decide +kernel

private def box17503_9_gram371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram371_run56.bind (run row17503Orientation.signs 4 0x321021a932a821a7))).map Grid.toRows)
private def box17503_9_gram371_run64 : Option (Grid 11) := box17503_9_gram371_run64Rows.map Grid.ofRows
private theorem box17503_9_gram371_run64_eq : (box17503_9_gram371_run56.bind (run row17503Orientation.signs 4 0x321021a932a821a7)) = box17503_9_gram371_run64 := by decide +kernel

private theorem box17503_9_gram371_run : box17503_9_gram367_right.bind (run row17503Orientation.signs 68 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198954397a154a193814381a941a041403153a891a851a884a1a3814381a0818431) = box17503_9_gram371_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198954397a154a193814381a941a041403153a891a851a884a1a3814381a0818431 box17503_9_gram371_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198954397a154a193814381a941a0414031 box17503_9_gram371_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198 box17503_9_gram371_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a0 box17503_9_gram371_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a2858231 box17503_9_gram371_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a271 box17503_9_gram371_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a285 box17503_9_gram371_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a821a77296927682a5a28592a172a1a2718231 box17503_9_gram371_run56_eq (box17503_9_gram371_run64_eq))))))))

def box17503_9_gram371 : Tree 11 := .close 68 0x321021a932a821a77296927682a5a28592a172a1a2718231a3212130321032a87296927682a5a28592a172a1a271823121a0729692a1a2717296a28592a1823121a03210a285823121a03210a285823121a03210a25121a05198a251a341a041403121a095a85198954397a154a193814381a941a041403153a891a851a884a1a3814381a0818431
private theorem box17503_9_gram371_checked : box17503_9_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram367_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram371_run (by decide +kernel)

def box17503_9_gram367 : Tree 11 := .split 3 0x91a8a28584a1 1 8 (186321595754437) box17503_9_gram368 box17503_9_gram371
private theorem box17503_9_gram367_checked : box17503_9_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram366_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram367_run box17503_9_gram367_left_eq box17503_9_gram367_right_eq box17503_9_gram368_checked box17503_9_gram371_checked

private def box17503_9_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram366_right.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1))).map Grid.toRows)
private def box17503_9_gram372_run0 : Option (Grid 11) := box17503_9_gram372_run0Rows.map Grid.ofRows
private theorem box17503_9_gram372_run0_eq : (box17503_9_gram366_right.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1)) = box17503_9_gram372_run0 := by decide +kernel

private theorem box17503_9_gram372_run : box17503_9_gram366_right.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1) = box17503_9_gram372_run0 :=
  box17503_9_gram372_run0_eq

private def box17503_9_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram372_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram372_left : Option (Grid 11) := box17503_9_gram372_leftRows.map Grid.ofRows
private theorem box17503_9_gram372_left_eq : splitChild? row17503Orientation.signs box17503_9_gram372_run0 0 0 1 8 (186321595754437) false = box17503_9_gram372_left := by decide +kernel

private def box17503_9_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram372_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram372_right : Option (Grid 11) := box17503_9_gram372_rightRows.map Grid.ofRows
private theorem box17503_9_gram372_right_eq : splitChild? row17503Orientation.signs box17503_9_gram372_run0 0 0 1 8 (186321595754437) true = box17503_9_gram372_right := by decide +kernel

private def box17503_9_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram372_left.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a193814381a251a941215053a851a850a89184908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram373_run0 : Option (Grid 11) := box17503_9_gram373_run0Rows.map Grid.ofRows
private theorem box17503_9_gram373_run0_eq : (box17503_9_gram372_left.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a193814381a251a941215053a851a850a89184908384a140a1a3819381a0818031)) = box17503_9_gram373_run0 := by decide +kernel

private def box17503_9_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram373_run0.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a193814381a251a941215053a851a850a8))).map Grid.toRows)
private def box17503_9_gram373_run8 : Option (Grid 11) := box17503_9_gram373_run8Rows.map Grid.ofRows
private theorem box17503_9_gram373_run8_eq : (box17503_9_gram373_run0.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a193814381a251a941215053a851a850a8)) = box17503_9_gram373_run8 := by decide +kernel

private def box17503_9_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram373_run8.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a1))).map Grid.toRows)
private def box17503_9_gram373_run16 : Option (Grid 11) := box17503_9_gram373_run16Rows.map Grid.ofRows
private theorem box17503_9_gram373_run16_eq : (box17503_9_gram373_run8.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a1)) = box17503_9_gram373_run16 := by decide +kernel

private def box17503_9_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram373_run16.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251))).map Grid.toRows)
private def box17503_9_gram373_run24 : Option (Grid 11) := box17503_9_gram373_run24Rows.map Grid.ofRows
private theorem box17503_9_gram373_run24_eq : (box17503_9_gram373_run16.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251)) = box17503_9_gram373_run24 := by decide +kernel

private def box17503_9_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram373_run24.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1))).map Grid.toRows)
private def box17503_9_gram373_run32 : Option (Grid 11) := box17503_9_gram373_run32Rows.map Grid.ofRows
private theorem box17503_9_gram373_run32_eq : (box17503_9_gram373_run24.bind (run row17503Orientation.signs 8 0xa921a9402130321021a940989276a285329491a2905292a142a1)) = box17503_9_gram373_run32 := by decide +kernel

private def box17503_9_gram373_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram373_run32.bind (run row17503Orientation.signs 5 0xa921a9402130321021a9))).map Grid.toRows)
private def box17503_9_gram373_run40 : Option (Grid 11) := box17503_9_gram373_run40Rows.map Grid.ofRows
private theorem box17503_9_gram373_run40_eq : (box17503_9_gram373_run32.bind (run row17503Orientation.signs 5 0xa921a9402130321021a9)) = box17503_9_gram373_run40 := by decide +kernel

private theorem box17503_9_gram373_run : box17503_9_gram372_left.bind (run row17503Orientation.signs 45 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a193814381a251a941215053a851a850a89184908384a140a1a3819381a0818031) = box17503_9_gram373_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a193814381a251a941215053a851a850a89184908384a140a1a3819381a0818031 box17503_9_gram373_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a193814381a251a941215053a851a850a8 box17503_9_gram373_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a1 box17503_9_gram373_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251 box17503_9_gram373_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa921a9402130321021a940989276a285329491a2905292a142a1 box17503_9_gram373_run32_eq (box17503_9_gram373_run40_eq)))))

def box17503_9_gram373 : Tree 11 := .close 45 0xa921a9402130321021a940989276a285329491a2905292a142a1a2517251425182a021a042969276a251725121a09084954397a175a154a190a193814381a251a941215053a851a850a89184908384a140a1a3819381a0818031
private theorem box17503_9_gram373_checked : box17503_9_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram372_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram373_run (by decide +kernel)

private def box17503_9_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram372_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a04140315198954354a193814381904153a891a851a884a140a1a381a08184318031))).map Grid.toRows)
private def box17503_9_gram374_run0 : Option (Grid 11) := box17503_9_gram374_run0Rows.map Grid.ofRows
private theorem box17503_9_gram374_run0_eq : (box17503_9_gram372_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a04140315198954354a193814381904153a891a851a884a140a1a381a08184318031)) = box17503_9_gram374_run0 := by decide +kernel

private def box17503_9_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram374_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a04140315198954354a193814381904153a8))).map Grid.toRows)
private def box17503_9_gram374_run8 : Option (Grid 11) := box17503_9_gram374_run8Rows.map Grid.ofRows
private theorem box17503_9_gram374_run8_eq : (box17503_9_gram374_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a04140315198954354a193814381904153a8)) = box17503_9_gram374_run8 := by decide +kernel

private def box17503_9_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram374_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a041))).map Grid.toRows)
private def box17503_9_gram374_run16 : Option (Grid 11) := box17503_9_gram374_run16Rows.map Grid.ofRows
private theorem box17503_9_gram374_run16_eq : (box17503_9_gram374_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a041)) = box17503_9_gram374_run16 := by decide +kernel

private def box17503_9_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram374_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198))).map Grid.toRows)
private def box17503_9_gram374_run24 : Option (Grid 11) := box17503_9_gram374_run24Rows.map Grid.ofRows
private theorem box17503_9_gram374_run24_eq : (box17503_9_gram374_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198)) = box17503_9_gram374_run24 := by decide +kernel

private def box17503_9_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram374_run24.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a251))).map Grid.toRows)
private def box17503_9_gram374_run32 : Option (Grid 11) := box17503_9_gram374_run32Rows.map Grid.ofRows
private theorem box17503_9_gram374_run32_eq : (box17503_9_gram374_run24.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a075a1a251)) = box17503_9_gram374_run32 := by decide +kernel

private theorem box17503_9_gram374_run : box17503_9_gram372_right.bind (run row17503Orientation.signs 40 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a04140315198954354a193814381904153a891a851a884a140a1a381a08184318031) = box17503_9_gram374_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a04140315198954354a193814381904153a891a851a884a140a1a381a08184318031 box17503_9_gram374_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a04140315198954354a193814381904153a8 box17503_9_gram374_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a041 box17503_9_gram374_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198 box17503_9_gram374_run24_eq (box17503_9_gram374_run32_eq))))

private def box17503_9_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram374_run32 0 0 1 10 (91635955666053) false).map Grid.toRows)
private def box17503_9_gram374_left : Option (Grid 11) := box17503_9_gram374_leftRows.map Grid.ofRows
private theorem box17503_9_gram374_left_eq : splitChild? row17503Orientation.signs box17503_9_gram374_run32 0 0 1 10 (91635955666053) false = box17503_9_gram374_left := by decide +kernel

private def box17503_9_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram374_run32 0 0 1 10 (91635955666053) true).map Grid.toRows)
private def box17503_9_gram374_right : Option (Grid 11) := box17503_9_gram374_rightRows.map Grid.ofRows
private theorem box17503_9_gram374_right_eq : splitChild? row17503Orientation.signs box17503_9_gram374_run32 0 0 1 10 (91635955666053) true = box17503_9_gram374_right := by decide +kernel

private def box17503_9_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram374_left.bind (run row17503Orientation.signs 8 0x5421213051204210321021a94098927632949384905254a192a142a14381a2517251425121a095a851a850a8927697a175a184a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_9_gram375_run0 : Option (Grid 11) := box17503_9_gram375_run0Rows.map Grid.ofRows
private theorem box17503_9_gram375_run0_eq : (box17503_9_gram374_left.bind (run row17503Orientation.signs 8 0x5421213051204210321021a94098927632949384905254a192a142a14381a2517251425121a095a851a850a8927697a175a184a1a081a2517251a94121a0)) = box17503_9_gram375_run0 := by decide +kernel

private def box17503_9_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram375_run0.bind (run row17503Orientation.signs 8 0x5421213051204210321021a94098927632949384905254a192a142a14381a2517251425121a095a851a850a89276))).map Grid.toRows)
private def box17503_9_gram375_run8 : Option (Grid 11) := box17503_9_gram375_run8Rows.map Grid.ofRows
private theorem box17503_9_gram375_run8_eq : (box17503_9_gram375_run0.bind (run row17503Orientation.signs 8 0x5421213051204210321021a94098927632949384905254a192a142a14381a2517251425121a095a851a850a89276)) = box17503_9_gram375_run8 := by decide +kernel

private def box17503_9_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram375_run8.bind (run row17503Orientation.signs 8 0x5421213051204210321021a94098927632949384905254a192a142a14381))).map Grid.toRows)
private def box17503_9_gram375_run16 : Option (Grid 11) := box17503_9_gram375_run16Rows.map Grid.ofRows
private theorem box17503_9_gram375_run16_eq : (box17503_9_gram375_run8.bind (run row17503Orientation.signs 8 0x5421213051204210321021a94098927632949384905254a192a142a14381)) = box17503_9_gram375_run16 := by decide +kernel

private def box17503_9_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram375_run16.bind (run row17503Orientation.signs 7 0x5421213051204210321021a94098))).map Grid.toRows)
private def box17503_9_gram375_run24 : Option (Grid 11) := box17503_9_gram375_run24Rows.map Grid.ofRows
private theorem box17503_9_gram375_run24_eq : (box17503_9_gram375_run16.bind (run row17503Orientation.signs 7 0x5421213051204210321021a94098)) = box17503_9_gram375_run24 := by decide +kernel

private theorem box17503_9_gram375_run : box17503_9_gram374_left.bind (run row17503Orientation.signs 31 0x5421213051204210321021a94098927632949384905254a192a142a14381a2517251425121a095a851a850a8927697a175a184a1a081a2517251a94121a0) = box17503_9_gram375_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x5421213051204210321021a94098927632949384905254a192a142a14381a2517251425121a095a851a850a8927697a175a184a1a081a2517251a94121a0 box17503_9_gram375_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x5421213051204210321021a94098927632949384905254a192a142a14381a2517251425121a095a851a850a89276 box17503_9_gram375_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x5421213051204210321021a94098927632949384905254a192a142a14381 box17503_9_gram375_run16_eq (box17503_9_gram375_run24_eq)))

def box17503_9_gram375 : Tree 11 := .close 31 0x5421213051204210321021a94098927632949384905254a192a142a14381a2517251425121a095a851a850a8927697a175a184a1a081a2517251a94121a0
private theorem box17503_9_gram375_checked : box17503_9_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram374_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram375_run (by decide +kernel)

private def box17503_9_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram374_right.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381a2517251a94121a091a851a850a864a791a484a174a1a381a081a251425121a0))).map Grid.toRows)
private def box17503_9_gram376_run0 : Option (Grid 11) := box17503_9_gram376_run0Rows.map Grid.ofRows
private theorem box17503_9_gram376_run0_eq : (box17503_9_gram374_right.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381a2517251a94121a091a851a850a864a791a484a174a1a381a081a251425121a0)) = box17503_9_gram376_run0 := by decide +kernel

private def box17503_9_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram376_run0.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381a2517251a94121a091a851a850a864a7))).map Grid.toRows)
private def box17503_9_gram376_run8 : Option (Grid 11) := box17503_9_gram376_run8Rows.map Grid.ofRows
private theorem box17503_9_gram376_run8_eq : (box17503_9_gram376_run0.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381a2517251a94121a091a851a850a864a7)) = box17503_9_gram376_run8 := by decide +kernel

private def box17503_9_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram376_run8.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381))).map Grid.toRows)
private def box17503_9_gram376_run16 : Option (Grid 11) := box17503_9_gram376_run16Rows.map Grid.ofRows
private theorem box17503_9_gram376_run16_eq : (box17503_9_gram376_run8.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381)) = box17503_9_gram376_run16 := by decide +kernel

private def box17503_9_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram376_run16.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a8))).map Grid.toRows)
private def box17503_9_gram376_run24 : Option (Grid 11) := box17503_9_gram376_run24Rows.map Grid.ofRows
private theorem box17503_9_gram376_run24_eq : (box17503_9_gram376_run16.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a8)) = box17503_9_gram376_run24 := by decide +kernel

private def box17503_9_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram376_run24.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a1))).map Grid.toRows)
private def box17503_9_gram376_run32 : Option (Grid 11) := box17503_9_gram376_run32Rows.map Grid.ofRows
private theorem box17503_9_gram376_run32_eq : (box17503_9_gram376_run24.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a1)) = box17503_9_gram376_run32 := by decide +kernel

private def box17503_9_gram376_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram376_run32.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a8))).map Grid.toRows)
private def box17503_9_gram376_run40 : Option (Grid 11) := box17503_9_gram376_run40Rows.map Grid.ofRows
private theorem box17503_9_gram376_run40_eq : (box17503_9_gram376_run32.bind (run row17503Orientation.signs 8 0x504254a150a140a14251a051a0415021213051204210321021a932a8)) = box17503_9_gram376_run40 := by decide +kernel

private def box17503_9_gram376_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram376_run40.bind (run row17503Orientation.signs 6 0x504254a150a140a14251a051))).map Grid.toRows)
private def box17503_9_gram376_run48 : Option (Grid 11) := box17503_9_gram376_run48Rows.map Grid.ofRows
private theorem box17503_9_gram376_run48_eq : (box17503_9_gram376_run40.bind (run row17503Orientation.signs 6 0x504254a150a140a14251a051)) = box17503_9_gram376_run48 := by decide +kernel

private theorem box17503_9_gram376_run : box17503_9_gram374_right.bind (run row17503Orientation.signs 54 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381a2517251a94121a091a851a850a864a791a484a174a1a381a081a251425121a0) = box17503_9_gram376_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381a2517251a94121a091a851a850a864a791a484a174a1a381a081a251425121a0 box17503_9_gram376_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381a2517251a94121a091a851a850a864a7 box17503_9_gram376_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381 box17503_9_gram376_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a8 box17503_9_gram376_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a1 box17503_9_gram376_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x504254a150a140a14251a051a0415021213051204210321021a932a8 box17503_9_gram376_run40_eq (box17503_9_gram376_run48_eq))))))

def box17503_9_gram376 : Tree 11 := .close 54 0x504254a150a140a14251a051a0415021213051204210321021a932a850984098927682a590848243905292a142a1a271a2517251502121a0321095a872964296927697a175a154a192a14381a2517251a94121a091a851a850a864a791a484a174a1a381a081a251425121a0
private theorem box17503_9_gram376_checked : box17503_9_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram374_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram376_run (by decide +kernel)

def box17503_9_gram374 : Tree 11 := .split 40 0xa25121a0a25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a151987453954375a154a1a04140315198954354a193814381904153a891a851a884a140a1a381a08184318031 1 10 (91635955666053) box17503_9_gram375 box17503_9_gram376
private theorem box17503_9_gram374_checked : box17503_9_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram372_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram374_run box17503_9_gram374_left_eq box17503_9_gram374_right_eq box17503_9_gram375_checked box17503_9_gram376_checked

def box17503_9_gram372 : Tree 11 := .split 5 0xa0414031438191a884a1 1 8 (186321595754437) box17503_9_gram373 box17503_9_gram374
private theorem box17503_9_gram372_checked : box17503_9_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram366_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram372_run box17503_9_gram372_left_eq box17503_9_gram372_right_eq box17503_9_gram373_checked box17503_9_gram374_checked

def box17503_9_gram366 : Tree 11 := .split 2 0x91a451a4 8 10 (-110497207829158) box17503_9_gram367 box17503_9_gram372
private theorem box17503_9_gram366_checked : box17503_9_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram358_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram366_run box17503_9_gram366_left_eq box17503_9_gram366_right_eq box17503_9_gram367_checked box17503_9_gram372_checked

def box17503_9_gram358 : Tree 11 := .split 1 0x8431 1 10 (85348871611685) box17503_9_gram359 box17503_9_gram366
private theorem box17503_9_gram358_checked : box17503_9_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram346_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram358_run box17503_9_gram358_left_eq box17503_9_gram358_right_eq box17503_9_gram359_checked box17503_9_gram366_checked

def box17503_9_gram346 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram347 box17503_9_gram358
theorem box17503_9_gram346_checked : box17503_9_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram312_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram346_run box17503_9_gram346_left_eq box17503_9_gram346_right_eq box17503_9_gram347_checked box17503_9_gram358_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
