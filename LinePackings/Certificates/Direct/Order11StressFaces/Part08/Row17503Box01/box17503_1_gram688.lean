module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram688_run : box17503_1_gram672_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram672_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram672_right

private def box17503_1_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram672_right 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram688_left : Option (Grid 11) := box17503_1_gram688_leftRows.map Grid.ofRows
private theorem box17503_1_gram688_left_eq : splitChild? row17503Orientation.signs box17503_1_gram672_right 0 0 1 8 (170019590148610) false = box17503_1_gram688_left := by decide +kernel

private def box17503_1_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram672_right 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram688_right : Option (Grid 11) := box17503_1_gram688_rightRows.map Grid.ofRows
private theorem box17503_1_gram688_right_eq : splitChild? row17503Orientation.signs box17503_1_gram672_right 0 0 1 8 (170019590148610) true = box17503_1_gram688_right := by decide +kernel

private def box17503_1_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram688_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_1_gram689_run0 : Option (Grid 11) := box17503_1_gram689_run0Rows.map Grid.ofRows
private theorem box17503_1_gram689_run0_eq : (box17503_1_gram688_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_1_gram689_run0 := by decide +kernel

private theorem box17503_1_gram689_run : box17503_1_gram688_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_1_gram689_run0 :=
  box17503_1_gram689_run0_eq

private def box17503_1_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram689_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram689_left : Option (Grid 11) := box17503_1_gram689_leftRows.map Grid.ofRows
private theorem box17503_1_gram689_left_eq : splitChild? row17503Orientation.signs box17503_1_gram689_run0 0 0 1 10 (130282393000512) false = box17503_1_gram689_left := by decide +kernel

private def box17503_1_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram689_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram689_right : Option (Grid 11) := box17503_1_gram689_rightRows.map Grid.ofRows
private theorem box17503_1_gram689_right_eq : splitChild? row17503Orientation.signs box17503_1_gram689_run0 0 0 1 10 (130282393000512) true = box17503_1_gram689_right := by decide +kernel

private def box17503_1_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram689_left.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381745182a087a5918375a154a14381a25175a851a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_1_gram690_run0 : Option (Grid 11) := box17503_1_gram690_run0Rows.map Grid.ofRows
private theorem box17503_1_gram690_run0_eq : (box17503_1_gram689_left.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381745182a087a5918375a154a14381a25175a851a8918487a384a1a381a081a371)) = box17503_1_gram690_run0 := by decide +kernel

private def box17503_1_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram690_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381745182a087a5918375a154a14381a251))).map Grid.toRows)
private def box17503_1_gram690_run8 : Option (Grid 11) := box17503_1_gram690_run8Rows.map Grid.ofRows
private theorem box17503_1_gram690_run8_eq : (box17503_1_gram690_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381745182a087a5918375a154a14381a251)) = box17503_1_gram690_run8 := by decide +kernel

private def box17503_1_gram690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram690_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381))).map Grid.toRows)
private def box17503_1_gram690_run16 : Option (Grid 11) := box17503_1_gram690_run16Rows.map Grid.ofRows
private theorem box17503_1_gram690_run16_eq : (box17503_1_gram690_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381)) = box17503_1_gram690_run16 := by decide +kernel

private def box17503_1_gram690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram690_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a19781))).map Grid.toRows)
private def box17503_1_gram690_run24 : Option (Grid 11) := box17503_1_gram690_run24Rows.map Grid.ofRows
private theorem box17503_1_gram690_run24_eq : (box17503_1_gram690_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a19781)) = box17503_1_gram690_run24 := by decide +kernel

private def box17503_1_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram690_run24.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a0))).map Grid.toRows)
private def box17503_1_gram690_run32 : Option (Grid 11) := box17503_1_gram690_run32Rows.map Grid.ofRows
private theorem box17503_1_gram690_run32_eq : (box17503_1_gram690_run24.bind (run row17503Orientation.signs 8 0x4392934292a142a19381321021a94298a28591a292a182a042a021a0)) = box17503_1_gram690_run32 := by decide +kernel

private def box17503_1_gram690_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram690_run32.bind (run row17503Orientation.signs 6 0x4392934292a142a193813210))).map Grid.toRows)
private def box17503_1_gram690_run40 : Option (Grid 11) := box17503_1_gram690_run40Rows.map Grid.ofRows
private theorem box17503_1_gram690_run40_eq : (box17503_1_gram690_run32.bind (run row17503Orientation.signs 6 0x4392934292a142a193813210)) = box17503_1_gram690_run40 := by decide +kernel

private theorem box17503_1_gram690_run : box17503_1_gram689_left.bind (run row17503Orientation.signs 46 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381745182a087a5918375a154a14381a25175a851a8918487a384a1a381a081a371) = box17503_1_gram690_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381745182a087a5918375a154a14381a25175a851a8918487a384a1a381a081a371 box17503_1_gram690_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381745182a087a5918375a154a14381a251 box17503_1_gram690_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381 box17503_1_gram690_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a19781 box17503_1_gram690_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x4392934292a142a19381321021a94298a28591a292a182a042a021a0 box17503_1_gram690_run32_eq (box17503_1_gram690_run40_eq)))))

def box17503_1_gram690 : Tree 11 := .close 46 0x4392934292a142a19381321021a94298a28591a292a182a042a021a09276a2857285a97475a174a140a1978182a075a8a087a28571a4918387a19381745182a087a5918375a154a14381a25175a851a8918487a384a1a381a081a371
private theorem box17503_1_gram690_checked : box17503_1_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram689_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram690_run (by decide +kernel)

private def box17503_1_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram689_right.bind (run row17503Orientation.signs 8 0x903191839381438191a484a1a081a041))).map Grid.toRows)
private def box17503_1_gram691_run0 : Option (Grid 11) := box17503_1_gram691_run0Rows.map Grid.ofRows
private theorem box17503_1_gram691_run0_eq : (box17503_1_gram689_right.bind (run row17503Orientation.signs 8 0x903191839381438191a484a1a081a041)) = box17503_1_gram691_run0 := by decide +kernel

private theorem box17503_1_gram691_run : box17503_1_gram689_right.bind (run row17503Orientation.signs 8 0x903191839381438191a484a1a081a041) = box17503_1_gram691_run0 :=
  box17503_1_gram691_run0_eq

private def box17503_1_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram691_run0 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram691_left : Option (Grid 11) := box17503_1_gram691_leftRows.map Grid.ofRows
private theorem box17503_1_gram691_left_eq : splitChild? row17503Orientation.signs box17503_1_gram691_run0 0 0 8 10 (-52528307726316) false = box17503_1_gram691_left := by decide +kernel

private def box17503_1_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram691_run0 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram691_right : Option (Grid 11) := box17503_1_gram691_rightRows.map Grid.ofRows
private theorem box17503_1_gram691_right_eq : splitChild? row17503Orientation.signs box17503_1_gram691_run0 0 0 8 10 (-52528307726316) true = box17503_1_gram691_right := by decide +kernel

private def box17503_1_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram691_left.bind (run row17503Orientation.signs 8 0x74a153a8a285a37182a0a28582a0a285745182a075a154a1a25175a851a887a3a381))).map Grid.toRows)
private def box17503_1_gram692_run0 : Option (Grid 11) := box17503_1_gram692_run0Rows.map Grid.ofRows
private theorem box17503_1_gram692_run0_eq : (box17503_1_gram691_left.bind (run row17503Orientation.signs 8 0x74a153a8a285a37182a0a28582a0a285745182a075a154a1a25175a851a887a3a381)) = box17503_1_gram692_run0 := by decide +kernel

private def box17503_1_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram692_run0.bind (run row17503Orientation.signs 8 0x74a153a8a285a37182a0a28582a0a2857451))).map Grid.toRows)
private def box17503_1_gram692_run8 : Option (Grid 11) := box17503_1_gram692_run8Rows.map Grid.ofRows
private theorem box17503_1_gram692_run8_eq : (box17503_1_gram692_run0.bind (run row17503Orientation.signs 8 0x74a153a8a285a37182a0a28582a0a2857451)) = box17503_1_gram692_run8 := by decide +kernel

private def box17503_1_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram692_run8.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_1_gram692_run16 : Option (Grid 11) := box17503_1_gram692_run16Rows.map Grid.ofRows
private theorem box17503_1_gram692_run16_eq : (box17503_1_gram692_run8.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_1_gram692_run16 := by decide +kernel

private theorem box17503_1_gram692_run : box17503_1_gram691_left.bind (run row17503Orientation.signs 17 0x74a153a8a285a37182a0a28582a0a285745182a075a154a1a25175a851a887a3a381) = box17503_1_gram692_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x74a153a8a285a37182a0a28582a0a285745182a075a154a1a25175a851a887a3a381 box17503_1_gram692_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x74a153a8a285a37182a0a28582a0a2857451 box17503_1_gram692_run8_eq (box17503_1_gram692_run16_eq))

private def box17503_1_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram692_run16 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram692_left : Option (Grid 11) := box17503_1_gram692_leftRows.map Grid.ofRows
private theorem box17503_1_gram692_left_eq : splitChild? row17503Orientation.signs box17503_1_gram692_run16 0 0 1 8 (157490653191744) false = box17503_1_gram692_left := by decide +kernel

private def box17503_1_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram692_run16 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram692_right : Option (Grid 11) := box17503_1_gram692_rightRows.map Grid.ofRows
private theorem box17503_1_gram692_right_eq : splitChild? row17503Orientation.signs box17503_1_gram692_run16 0 0 1 8 (157490653191744) true = box17503_1_gram692_right := by decide +kernel

private def box17503_1_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram692_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a8a9859184954384a193814381a0818031))).map Grid.toRows)
private def box17503_1_gram693_run0 : Option (Grid 11) := box17503_1_gram693_run0Rows.map Grid.ofRows
private theorem box17503_1_gram693_run0_eq : (box17503_1_gram692_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a8a9859184954384a193814381a0818031)) = box17503_1_gram693_run0 := by decide +kernel

private def box17503_1_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram693_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408121a050a8))).map Grid.toRows)
private def box17503_1_gram693_run8 : Option (Grid 11) := box17503_1_gram693_run8Rows.map Grid.ofRows
private theorem box17503_1_gram693_run8_eq : (box17503_1_gram693_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408121a050a8)) = box17503_1_gram693_run8 := by decide +kernel

private theorem box17503_1_gram693_run : box17503_1_gram692_left.bind (run row17503Orientation.signs 15 0x8094905292a1a981408121a050a8a9859184954384a193814381a0818031) = box17503_1_gram693_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a981408121a050a8a9859184954384a193814381a0818031 box17503_1_gram693_run0_eq (box17503_1_gram693_run8_eq)

def box17503_1_gram693 : Tree 11 := .close 15 0x8094905292a1a981408121a050a8a9859184954384a193814381a0818031
private theorem box17503_1_gram693_checked : box17503_1_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram692_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram693_run (by decide +kernel)

private def box17503_1_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram692_right.bind (run row17503Orientation.signs 8 0x9276928597a4954393814381725182a021a0a98591849183954384a193814381a0818031))).map Grid.toRows)
private def box17503_1_gram694_run0 : Option (Grid 11) := box17503_1_gram694_run0Rows.map Grid.ofRows
private theorem box17503_1_gram694_run0_eq : (box17503_1_gram692_right.bind (run row17503Orientation.signs 8 0x9276928597a4954393814381725182a021a0a98591849183954384a193814381a0818031)) = box17503_1_gram694_run0 := by decide +kernel

private def box17503_1_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram694_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954393814381725182a021a0a985))).map Grid.toRows)
private def box17503_1_gram694_run8 : Option (Grid 11) := box17503_1_gram694_run8Rows.map Grid.ofRows
private theorem box17503_1_gram694_run8_eq : (box17503_1_gram694_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954393814381725182a021a0a985)) = box17503_1_gram694_run8 := by decide +kernel

private def box17503_1_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram694_run8.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_1_gram694_run16 : Option (Grid 11) := box17503_1_gram694_run16Rows.map Grid.ofRows
private theorem box17503_1_gram694_run16_eq : (box17503_1_gram694_run8.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_1_gram694_run16 := by decide +kernel

private theorem box17503_1_gram694_run : box17503_1_gram692_right.bind (run row17503Orientation.signs 18 0x9276928597a4954393814381725182a021a0a98591849183954384a193814381a0818031) = box17503_1_gram694_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9276928597a4954393814381725182a021a0a98591849183954384a193814381a0818031 box17503_1_gram694_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9276928597a4954393814381725182a021a0a985 box17503_1_gram694_run8_eq (box17503_1_gram694_run16_eq))

def box17503_1_gram694 : Tree 11 := .close 18 0x9276928597a4954393814381725182a021a0a98591849183954384a193814381a0818031
private theorem box17503_1_gram694_checked : box17503_1_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram692_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram694_run (by decide +kernel)

def box17503_1_gram692 : Tree 11 := .split 17 0x74a153a8a285a37182a0a28582a0a285745182a075a154a1a25175a851a887a3a381 1 8 (157490653191744) box17503_1_gram693 box17503_1_gram694
private theorem box17503_1_gram692_checked : box17503_1_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram691_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram692_run box17503_1_gram692_left_eq box17503_1_gram692_right_eq box17503_1_gram693_checked box17503_1_gram694_checked

private def box17503_1_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram691_right.bind (run row17503Orientation.signs 8 0x976272969781725121a0a28592859183954382a053a8a28587a19381a37182a087a575a154a1a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram695_run0 : Option (Grid 11) := box17503_1_gram695_run0Rows.map Grid.ofRows
private theorem box17503_1_gram695_run0_eq : (box17503_1_gram691_right.bind (run row17503Orientation.signs 8 0x976272969781725121a0a28592859183954382a053a8a28587a19381a37182a087a575a154a1a25175a851a8918487a384a1a381a081)) = box17503_1_gram695_run0 := by decide +kernel

private def box17503_1_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram695_run0.bind (run row17503Orientation.signs 8 0x976272969781725121a0a28592859183954382a053a8a28587a19381a37182a087a575a154a1))).map Grid.toRows)
private def box17503_1_gram695_run8 : Option (Grid 11) := box17503_1_gram695_run8Rows.map Grid.ofRows
private theorem box17503_1_gram695_run8_eq : (box17503_1_gram695_run0.bind (run row17503Orientation.signs 8 0x976272969781725121a0a28592859183954382a053a8a28587a19381a37182a087a575a154a1)) = box17503_1_gram695_run8 := by decide +kernel

private def box17503_1_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram695_run8.bind (run row17503Orientation.signs 8 0x976272969781725121a0a28592859183954382a053a8))).map Grid.toRows)
private def box17503_1_gram695_run16 : Option (Grid 11) := box17503_1_gram695_run16Rows.map Grid.ofRows
private theorem box17503_1_gram695_run16_eq : (box17503_1_gram695_run8.bind (run row17503Orientation.signs 8 0x976272969781725121a0a28592859183954382a053a8)) = box17503_1_gram695_run16 := by decide +kernel

private def box17503_1_gram695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram695_run16.bind (run row17503Orientation.signs 3 0x976272969781))).map Grid.toRows)
private def box17503_1_gram695_run24 : Option (Grid 11) := box17503_1_gram695_run24Rows.map Grid.ofRows
private theorem box17503_1_gram695_run24_eq : (box17503_1_gram695_run16.bind (run row17503Orientation.signs 3 0x976272969781)) = box17503_1_gram695_run24 := by decide +kernel

private theorem box17503_1_gram695_run : box17503_1_gram691_right.bind (run row17503Orientation.signs 27 0x976272969781725121a0a28592859183954382a053a8a28587a19381a37182a087a575a154a1a25175a851a8918487a384a1a381a081) = box17503_1_gram695_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x976272969781725121a0a28592859183954382a053a8a28587a19381a37182a087a575a154a1a25175a851a8918487a384a1a381a081 box17503_1_gram695_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x976272969781725121a0a28592859183954382a053a8a28587a19381a37182a087a575a154a1 box17503_1_gram695_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x976272969781725121a0a28592859183954382a053a8 box17503_1_gram695_run16_eq (box17503_1_gram695_run24_eq)))

private def box17503_1_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram695_run24 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram695_left : Option (Grid 11) := box17503_1_gram695_leftRows.map Grid.ofRows
private theorem box17503_1_gram695_left_eq : splitChild? row17503Orientation.signs box17503_1_gram695_run24 0 0 1 8 (157490653191744) false = box17503_1_gram695_left := by decide +kernel

private def box17503_1_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram695_run24 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram695_right : Option (Grid 11) := box17503_1_gram695_rightRows.map Grid.ofRows
private theorem box17503_1_gram695_right_eq : splitChild? row17503Orientation.signs box17503_1_gram695_run24 0 0 1 8 (157490653191744) true = box17503_1_gram695_right := by decide +kernel

private def box17503_1_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram695_left.bind (run row17503Orientation.signs 8 0x21a721977296927692859184954384a1978193814381))).map Grid.toRows)
private def box17503_1_gram696_run0 : Option (Grid 11) := box17503_1_gram696_run0Rows.map Grid.ofRows
private theorem box17503_1_gram696_run0_eq : (box17503_1_gram695_left.bind (run row17503Orientation.signs 8 0x21a721977296927692859184954384a1978193814381)) = box17503_1_gram696_run0 := by decide +kernel

private def box17503_1_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram696_run0.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_1_gram696_run8 : Option (Grid 11) := box17503_1_gram696_run8Rows.map Grid.ofRows
private theorem box17503_1_gram696_run8_eq : (box17503_1_gram696_run0.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_1_gram696_run8 := by decide +kernel

private theorem box17503_1_gram696_run : box17503_1_gram695_left.bind (run row17503Orientation.signs 11 0x21a721977296927692859184954384a1978193814381) = box17503_1_gram696_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a721977296927692859184954384a1978193814381 box17503_1_gram696_run0_eq (box17503_1_gram696_run8_eq)

def box17503_1_gram696 : Tree 11 := .close 11 0x21a721977296927692859184954384a1978193814381
private theorem box17503_1_gram696_checked : box17503_1_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram695_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram696_run (by decide +kernel)

private def box17503_1_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram695_right.bind (run row17503Orientation.signs 8 0x8094905250a89285954384a140a14381a0818031))).map Grid.toRows)
private def box17503_1_gram697_run0 : Option (Grid 11) := box17503_1_gram697_run0Rows.map Grid.ofRows
private theorem box17503_1_gram697_run0_eq : (box17503_1_gram695_right.bind (run row17503Orientation.signs 8 0x8094905250a89285954384a140a14381a0818031)) = box17503_1_gram697_run0 := by decide +kernel

private def box17503_1_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram697_run0.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_1_gram697_run8 : Option (Grid 11) := box17503_1_gram697_run8Rows.map Grid.ofRows
private theorem box17503_1_gram697_run8_eq : (box17503_1_gram697_run0.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_1_gram697_run8 := by decide +kernel

private theorem box17503_1_gram697_run : box17503_1_gram695_right.bind (run row17503Orientation.signs 10 0x8094905250a89285954384a140a14381a0818031) = box17503_1_gram697_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8094905250a89285954384a140a14381a0818031 box17503_1_gram697_run0_eq (box17503_1_gram697_run8_eq)

def box17503_1_gram697 : Tree 11 := .close 10 0x8094905250a89285954384a140a14381a0818031
private theorem box17503_1_gram697_checked : box17503_1_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram695_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram697_run (by decide +kernel)

def box17503_1_gram695 : Tree 11 := .split 27 0x976272969781725121a0a28592859183954382a053a8a28587a19381a37182a087a575a154a1a25175a851a8918487a384a1a381a081 1 8 (157490653191744) box17503_1_gram696 box17503_1_gram697
private theorem box17503_1_gram695_checked : box17503_1_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram691_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram695_run box17503_1_gram695_left_eq box17503_1_gram695_right_eq box17503_1_gram696_checked box17503_1_gram697_checked

def box17503_1_gram691 : Tree 11 := .split 8 0x903191839381438191a484a1a081a041 8 10 (-52528307726316) box17503_1_gram692 box17503_1_gram695
private theorem box17503_1_gram691_checked : box17503_1_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram689_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram691_run box17503_1_gram691_left_eq box17503_1_gram691_right_eq box17503_1_gram692_checked box17503_1_gram695_checked

def box17503_1_gram689 : Tree 11 := .split 3 0xa083a3818031 1 10 (130282393000512) box17503_1_gram690 box17503_1_gram691
private theorem box17503_1_gram689_checked : box17503_1_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram688_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram689_run box17503_1_gram689_left_eq box17503_1_gram689_right_eq box17503_1_gram690_checked box17503_1_gram691_checked

private def box17503_1_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram688_right.bind (run row17503Orientation.signs 5 0x91839381918384318031))).map Grid.toRows)
private def box17503_1_gram698_run0 : Option (Grid 11) := box17503_1_gram698_run0Rows.map Grid.ofRows
private theorem box17503_1_gram698_run0_eq : (box17503_1_gram688_right.bind (run row17503Orientation.signs 5 0x91839381918384318031)) = box17503_1_gram698_run0 := by decide +kernel

private theorem box17503_1_gram698_run : box17503_1_gram688_right.bind (run row17503Orientation.signs 5 0x91839381918384318031) = box17503_1_gram698_run0 :=
  box17503_1_gram698_run0_eq

private def box17503_1_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram698_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram698_left : Option (Grid 11) := box17503_1_gram698_leftRows.map Grid.ofRows
private theorem box17503_1_gram698_left_eq : splitChild? row17503Orientation.signs box17503_1_gram698_run0 0 0 1 10 (130282393000512) false = box17503_1_gram698_left := by decide +kernel

private def box17503_1_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram698_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram698_right : Option (Grid 11) := box17503_1_gram698_rightRows.map Grid.ofRows
private theorem box17503_1_gram698_right_eq : splitChild? row17503Orientation.signs box17503_1_gram698_run0 0 0 1 10 (130282393000512) true = box17503_1_gram698_right := by decide +kernel

private def box17503_1_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram698_left.bind (run row17503Orientation.signs 4 0x54a151a8a9419031))).map Grid.toRows)
private def box17503_1_gram699_run0 : Option (Grid 11) := box17503_1_gram699_run0Rows.map Grid.ofRows
private theorem box17503_1_gram699_run0_eq : (box17503_1_gram698_left.bind (run row17503Orientation.signs 4 0x54a151a8a9419031)) = box17503_1_gram699_run0 := by decide +kernel

private theorem box17503_1_gram699_run : box17503_1_gram698_left.bind (run row17503Orientation.signs 4 0x54a151a8a9419031) = box17503_1_gram699_run0 :=
  box17503_1_gram699_run0_eq

private def box17503_1_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram699_run0 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram699_left : Option (Grid 11) := box17503_1_gram699_leftRows.map Grid.ofRows
private theorem box17503_1_gram699_left_eq : splitChild? row17503Orientation.signs box17503_1_gram699_run0 0 0 8 10 (-52528307726316) false = box17503_1_gram699_left := by decide +kernel

private def box17503_1_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram699_run0 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram699_right : Option (Grid 11) := box17503_1_gram699_rightRows.map Grid.ofRows
private theorem box17503_1_gram699_right_eq : splitChild? row17503Orientation.signs box17503_1_gram699_run0 0 0 8 10 (-52528307726316) true = box17503_1_gram699_right := by decide +kernel

private def box17503_1_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram699_left.bind (run row17503Orientation.signs 8 0x53a887a575a1a37171a474a154a17451a25151a884a1))).map Grid.toRows)
private def box17503_1_gram700_run0 : Option (Grid 11) := box17503_1_gram700_run0Rows.map Grid.ofRows
private theorem box17503_1_gram700_run0_eq : (box17503_1_gram699_left.bind (run row17503Orientation.signs 8 0x53a887a575a1a37171a474a154a17451a25151a884a1)) = box17503_1_gram700_run0 := by decide +kernel

private def box17503_1_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram700_run0.bind (run row17503Orientation.signs 3 0x53a887a575a1))).map Grid.toRows)
private def box17503_1_gram700_run8 : Option (Grid 11) := box17503_1_gram700_run8Rows.map Grid.ofRows
private theorem box17503_1_gram700_run8_eq : (box17503_1_gram700_run0.bind (run row17503Orientation.signs 3 0x53a887a575a1)) = box17503_1_gram700_run8 := by decide +kernel

private theorem box17503_1_gram700_run : box17503_1_gram699_left.bind (run row17503Orientation.signs 11 0x53a887a575a1a37171a474a154a17451a25151a884a1) = box17503_1_gram700_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a887a575a1a37171a474a154a17451a25151a884a1 box17503_1_gram700_run0_eq (box17503_1_gram700_run8_eq)

private def box17503_1_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram700_run8 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram700_left : Option (Grid 11) := box17503_1_gram700_leftRows.map Grid.ofRows
private theorem box17503_1_gram700_left_eq : splitChild? row17503Orientation.signs box17503_1_gram700_run8 0 0 1 8 (182548527105476) false = box17503_1_gram700_left := by decide +kernel

private def box17503_1_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram700_run8 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram700_right : Option (Grid 11) := box17503_1_gram700_rightRows.map Grid.ofRows
private theorem box17503_1_gram700_right_eq : splitChild? row17503Orientation.signs box17503_1_gram700_run8 0 0 1 8 (182548527105476) true = box17503_1_gram700_right := by decide +kernel

private def box17503_1_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram700_left.bind (run row17503Orientation.signs 8 0x9276928597a4954354a14381725182a0215075a893a851a850a8a985954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram701_run0 : Option (Grid 11) := box17503_1_gram701_run0Rows.map Grid.ofRows
private theorem box17503_1_gram701_run0_eq : (box17503_1_gram700_left.bind (run row17503Orientation.signs 8 0x9276928597a4954354a14381725182a0215075a893a851a850a8a985954387a184a1a38193814381a0818031)) = box17503_1_gram701_run0 := by decide +kernel

private def box17503_1_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram701_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a14381725182a0215075a893a851a850a8a985))).map Grid.toRows)
private def box17503_1_gram701_run8 : Option (Grid 11) := box17503_1_gram701_run8Rows.map Grid.ofRows
private theorem box17503_1_gram701_run8_eq : (box17503_1_gram701_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a14381725182a0215075a893a851a850a8a985)) = box17503_1_gram701_run8 := by decide +kernel

private def box17503_1_gram701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram701_run8.bind (run row17503Orientation.signs 6 0x9276928597a4954354a14381))).map Grid.toRows)
private def box17503_1_gram701_run16 : Option (Grid 11) := box17503_1_gram701_run16Rows.map Grid.ofRows
private theorem box17503_1_gram701_run16_eq : (box17503_1_gram701_run8.bind (run row17503Orientation.signs 6 0x9276928597a4954354a14381)) = box17503_1_gram701_run16 := by decide +kernel

private theorem box17503_1_gram701_run : box17503_1_gram700_left.bind (run row17503Orientation.signs 22 0x9276928597a4954354a14381725182a0215075a893a851a850a8a985954387a184a1a38193814381a0818031) = box17503_1_gram701_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276928597a4954354a14381725182a0215075a893a851a850a8a985954387a184a1a38193814381a0818031 box17503_1_gram701_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276928597a4954354a14381725182a0215075a893a851a850a8a985 box17503_1_gram701_run8_eq (box17503_1_gram701_run16_eq))

def box17503_1_gram701 : Tree 11 := .close 22 0x9276928597a4954354a14381725182a0215075a893a851a850a8a985954387a184a1a38193814381a0818031
private theorem box17503_1_gram701_checked : box17503_1_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram700_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram701_run (by decide +kernel)

private def box17503_1_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram700_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a47251a94182a021a091a851a8a9859543a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram702_run0 : Option (Grid 11) := box17503_1_gram702_run0Rows.map Grid.ofRows
private theorem box17503_1_gram702_run0_eq : (box17503_1_gram700_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a47251a94182a021a091a851a8a9859543a38193814381a0818031)) = box17503_1_gram702_run0 := by decide +kernel

private def box17503_1_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram702_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a47251a94182a021a091a8))).map Grid.toRows)
private def box17503_1_gram702_run8 : Option (Grid 11) := box17503_1_gram702_run8Rows.map Grid.ofRows
private theorem box17503_1_gram702_run8_eq : (box17503_1_gram702_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a47251a94182a021a091a8)) = box17503_1_gram702_run8 := by decide +kernel

private def box17503_1_gram702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram702_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a89276))).map Grid.toRows)
private def box17503_1_gram702_run16 : Option (Grid 11) := box17503_1_gram702_run16Rows.map Grid.ofRows
private theorem box17503_1_gram702_run16_eq : (box17503_1_gram702_run8.bind (run row17503Orientation.signs 5 0x321032a921a993a89276)) = box17503_1_gram702_run16 := by decide +kernel

private theorem box17503_1_gram702_run : box17503_1_gram700_right.bind (run row17503Orientation.signs 21 0x321032a921a993a89276a28597a491a47251a94182a021a091a851a8a9859543a38193814381a0818031) = box17503_1_gram702_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a89276a28597a491a47251a94182a021a091a851a8a9859543a38193814381a0818031 box17503_1_gram702_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a89276a28597a491a47251a94182a021a091a8 box17503_1_gram702_run8_eq (box17503_1_gram702_run16_eq))

def box17503_1_gram702 : Tree 11 := .close 21 0x321032a921a993a89276a28597a491a47251a94182a021a091a851a8a9859543a38193814381a0818031
private theorem box17503_1_gram702_checked : box17503_1_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram700_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram702_run (by decide +kernel)

def box17503_1_gram700 : Tree 11 := .split 11 0x53a887a575a1a37171a474a154a17451a25151a884a1 1 8 (182548527105476) box17503_1_gram701 box17503_1_gram702
private theorem box17503_1_gram700_checked : box17503_1_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram699_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram700_run box17503_1_gram700_left_eq box17503_1_gram700_right_eq box17503_1_gram701_checked box17503_1_gram702_checked

private def box17503_1_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram699_right.bind (run row17503Orientation.signs 8 0x725175a8873153a887a1a37187a571a475a174a154a17451a25151a8))).map Grid.toRows)
private def box17503_1_gram703_run0 : Option (Grid 11) := box17503_1_gram703_run0Rows.map Grid.ofRows
private theorem box17503_1_gram703_run0_eq : (box17503_1_gram699_right.bind (run row17503Orientation.signs 8 0x725175a8873153a887a1a37187a571a475a174a154a17451a25151a8)) = box17503_1_gram703_run0 := by decide +kernel

private def box17503_1_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram703_run0.bind (run row17503Orientation.signs 6 0x725175a8873153a887a1a371))).map Grid.toRows)
private def box17503_1_gram703_run8 : Option (Grid 11) := box17503_1_gram703_run8Rows.map Grid.ofRows
private theorem box17503_1_gram703_run8_eq : (box17503_1_gram703_run0.bind (run row17503Orientation.signs 6 0x725175a8873153a887a1a371)) = box17503_1_gram703_run8 := by decide +kernel

private theorem box17503_1_gram703_run : box17503_1_gram699_right.bind (run row17503Orientation.signs 14 0x725175a8873153a887a1a37187a571a475a174a154a17451a25151a8) = box17503_1_gram703_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x725175a8873153a887a1a37187a571a475a174a154a17451a25151a8 box17503_1_gram703_run0_eq (box17503_1_gram703_run8_eq)

private def box17503_1_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram703_run8 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram703_left : Option (Grid 11) := box17503_1_gram703_leftRows.map Grid.ofRows
private theorem box17503_1_gram703_left_eq : splitChild? row17503Orientation.signs box17503_1_gram703_run8 0 0 1 8 (182548527105476) false = box17503_1_gram703_left := by decide +kernel

private def box17503_1_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram703_run8 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram703_right : Option (Grid 11) := box17503_1_gram703_rightRows.map Grid.ofRows
private theorem box17503_1_gram703_right_eq : splitChild? row17503Orientation.signs box17503_1_gram703_run8 0 0 1 8 (182548527105476) true = box17503_1_gram703_right := by decide +kernel

private def box17503_1_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram703_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941215051a850a8927691849183954384a140a1978193814381a08187318031))).map Grid.toRows)
private def box17503_1_gram704_run0 : Option (Grid 11) := box17503_1_gram704_run0Rows.map Grid.ofRows
private theorem box17503_1_gram704_run0_eq : (box17503_1_gram703_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941215051a850a8927691849183954384a140a1978193814381a08187318031)) = box17503_1_gram704_run0 := by decide +kernel

private def box17503_1_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram704_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941215051a850a89276918491839543))).map Grid.toRows)
private def box17503_1_gram704_run8 : Option (Grid 11) := box17503_1_gram704_run8Rows.map Grid.ofRows
private theorem box17503_1_gram704_run8_eq : (box17503_1_gram704_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941215051a850a89276918491839543)) = box17503_1_gram704_run8 := by decide +kernel

private def box17503_1_gram704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram704_run8.bind (run row17503Orientation.signs 4 0x8094905292a1a251))).map Grid.toRows)
private def box17503_1_gram704_run16 : Option (Grid 11) := box17503_1_gram704_run16Rows.map Grid.ofRows
private theorem box17503_1_gram704_run16_eq : (box17503_1_gram704_run8.bind (run row17503Orientation.signs 4 0x8094905292a1a251)) = box17503_1_gram704_run16 := by decide +kernel

private theorem box17503_1_gram704_run : box17503_1_gram703_left.bind (run row17503Orientation.signs 20 0x8094905292a1a251a941215051a850a8927691849183954384a140a1978193814381a08187318031) = box17503_1_gram704_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a1a251a941215051a850a8927691849183954384a140a1978193814381a08187318031 box17503_1_gram704_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a1a251a941215051a850a89276918491839543 box17503_1_gram704_run8_eq (box17503_1_gram704_run16_eq))

def box17503_1_gram704 : Tree 11 := .close 20 0x8094905292a1a251a941215051a850a8927691849183954384a140a1978193814381a08187318031
private theorem box17503_1_gram704_checked : box17503_1_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram703_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram704_run (by decide +kernel)

private def box17503_1_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram703_right.bind (run row17503Orientation.signs 8 0x927697859285954354a14381725182a0215075a893a851a850a884a1a3819381a08187318031))).map Grid.toRows)
private def box17503_1_gram705_run0 : Option (Grid 11) := box17503_1_gram705_run0Rows.map Grid.ofRows
private theorem box17503_1_gram705_run0_eq : (box17503_1_gram703_right.bind (run row17503Orientation.signs 8 0x927697859285954354a14381725182a0215075a893a851a850a884a1a3819381a08187318031)) = box17503_1_gram705_run0 := by decide +kernel

private def box17503_1_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram705_run0.bind (run row17503Orientation.signs 8 0x927697859285954354a14381725182a0215075a893a8))).map Grid.toRows)
private def box17503_1_gram705_run8 : Option (Grid 11) := box17503_1_gram705_run8Rows.map Grid.ofRows
private theorem box17503_1_gram705_run8_eq : (box17503_1_gram705_run0.bind (run row17503Orientation.signs 8 0x927697859285954354a14381725182a0215075a893a8)) = box17503_1_gram705_run8 := by decide +kernel

private def box17503_1_gram705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram705_run8.bind (run row17503Orientation.signs 3 0x927697859285))).map Grid.toRows)
private def box17503_1_gram705_run16 : Option (Grid 11) := box17503_1_gram705_run16Rows.map Grid.ofRows
private theorem box17503_1_gram705_run16_eq : (box17503_1_gram705_run8.bind (run row17503Orientation.signs 3 0x927697859285)) = box17503_1_gram705_run16 := by decide +kernel

private theorem box17503_1_gram705_run : box17503_1_gram703_right.bind (run row17503Orientation.signs 19 0x927697859285954354a14381725182a0215075a893a851a850a884a1a3819381a08187318031) = box17503_1_gram705_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927697859285954354a14381725182a0215075a893a851a850a884a1a3819381a08187318031 box17503_1_gram705_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927697859285954354a14381725182a0215075a893a8 box17503_1_gram705_run8_eq (box17503_1_gram705_run16_eq))

def box17503_1_gram705 : Tree 11 := .close 19 0x927697859285954354a14381725182a0215075a893a851a850a884a1a3819381a08187318031
private theorem box17503_1_gram705_checked : box17503_1_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram703_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram705_run (by decide +kernel)

def box17503_1_gram703 : Tree 11 := .split 14 0x725175a8873153a887a1a37187a571a475a174a154a17451a25151a8 1 8 (182548527105476) box17503_1_gram704 box17503_1_gram705
private theorem box17503_1_gram703_checked : box17503_1_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram699_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram703_run box17503_1_gram703_left_eq box17503_1_gram703_right_eq box17503_1_gram704_checked box17503_1_gram705_checked

def box17503_1_gram699 : Tree 11 := .split 4 0x54a151a8a9419031 8 10 (-52528307726316) box17503_1_gram700 box17503_1_gram703
private theorem box17503_1_gram699_checked : box17503_1_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram698_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram699_run box17503_1_gram699_left_eq box17503_1_gram699_right_eq box17503_1_gram700_checked box17503_1_gram703_checked

private def box17503_1_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram698_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918354a1938151a891a451a440a1a081a371))).map Grid.toRows)
private def box17503_1_gram706_run0 : Option (Grid 11) := box17503_1_gram706_run0Rows.map Grid.ofRows
private theorem box17503_1_gram706_run0_eq : (box17503_1_gram698_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918354a1938151a891a451a440a1a081a371)) = box17503_1_gram706_run0 := by decide +kernel

private def box17503_1_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram706_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183))).map Grid.toRows)
private def box17503_1_gram706_run8 : Option (Grid 11) := box17503_1_gram706_run8Rows.map Grid.ofRows
private theorem box17503_1_gram706_run8_eq : (box17503_1_gram706_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183)) = box17503_1_gram706_run8 := by decide +kernel

private def box17503_1_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram706_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_1_gram706_run16 : Option (Grid 11) := box17503_1_gram706_run16Rows.map Grid.ofRows
private theorem box17503_1_gram706_run16_eq : (box17503_1_gram706_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_1_gram706_run16 := by decide +kernel

private theorem box17503_1_gram706_run : box17503_1_gram698_right.bind (run row17503Orientation.signs 17 0x93a8a941918393a8a941918393a8a941918354a1938151a891a451a440a1a081a371) = box17503_1_gram706_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a941918393a8a941918393a8a941918354a1938151a891a451a440a1a081a371 box17503_1_gram706_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a941918393a8a941918393a8a9419183 box17503_1_gram706_run8_eq (box17503_1_gram706_run16_eq))

private def box17503_1_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram706_run16 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram706_left : Option (Grid 11) := box17503_1_gram706_leftRows.map Grid.ofRows
private theorem box17503_1_gram706_left_eq : splitChild? row17503Orientation.signs box17503_1_gram706_run16 0 0 8 10 (-52528307726316) false = box17503_1_gram706_left := by decide +kernel

private def box17503_1_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram706_run16 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram706_right : Option (Grid 11) := box17503_1_gram706_rightRows.map Grid.ofRows
private theorem box17503_1_gram706_right_eq : splitChild? row17503Orientation.signs box17503_1_gram706_run16 0 0 8 10 (-52528307726316) true = box17503_1_gram706_right := by decide +kernel

private def box17503_1_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram706_left.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a49543745193a8a9859543504354a14381a251a94193a853a851a8918384a1a081))).map Grid.toRows)
private def box17503_1_gram707_run0 : Option (Grid 11) := box17503_1_gram707_run0Rows.map Grid.ofRows
private theorem box17503_1_gram707_run0_eq : (box17503_1_gram706_left.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a49543745193a8a9859543504354a14381a251a94193a853a851a8918384a1a081)) = box17503_1_gram707_run0 := by decide +kernel

private def box17503_1_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram707_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a49543745193a8a9859543504354a14381))).map Grid.toRows)
private def box17503_1_gram707_run8 : Option (Grid 11) := box17503_1_gram707_run8Rows.map Grid.ofRows
private theorem box17503_1_gram707_run8_eq : (box17503_1_gram707_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a49543745193a8a9859543504354a14381)) = box17503_1_gram707_run8 := by decide +kernel

private def box17503_1_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram707_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a4))).map Grid.toRows)
private def box17503_1_gram707_run16 : Option (Grid 11) := box17503_1_gram707_run16Rows.map Grid.ofRows
private theorem box17503_1_gram707_run16_eq : (box17503_1_gram707_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a4)) = box17503_1_gram707_run16 := by decide +kernel

private def box17503_1_gram707_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram707_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1))).map Grid.toRows)
private def box17503_1_gram707_run24 : Option (Grid 11) := box17503_1_gram707_run24Rows.map Grid.ofRows
private theorem box17503_1_gram707_run24_eq : (box17503_1_gram707_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1)) = box17503_1_gram707_run24 := by decide +kernel

private def box17503_1_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram707_run24.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a85098))).map Grid.toRows)
private def box17503_1_gram707_run32 : Option (Grid 11) := box17503_1_gram707_run32Rows.map Grid.ofRows
private theorem box17503_1_gram707_run32_eq : (box17503_1_gram707_run24.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a3919271a941903193a891a850a85098)) = box17503_1_gram707_run32 := by decide +kernel

private def box17503_1_gram707_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram707_run32.bind (run row17503Orientation.signs 6 0x31909130931093a891a49052))).map Grid.toRows)
private def box17503_1_gram707_run40 : Option (Grid 11) := box17503_1_gram707_run40Rows.map Grid.ofRows
private theorem box17503_1_gram707_run40_eq : (box17503_1_gram707_run32.bind (run row17503Orientation.signs 6 0x31909130931093a891a49052)) = box17503_1_gram707_run40 := by decide +kernel

private theorem box17503_1_gram707_run : box17503_1_gram706_left.bind (run row17503Orientation.signs 46 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a49543745193a8a9859543504354a14381a251a94193a853a851a8918384a1a081) = box17503_1_gram707_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a49543745193a8a9859543504354a14381a251a94193a853a851a8918384a1a081 box17503_1_gram707_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a49543745193a8a9859543504354a14381 box17503_1_gram707_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a4 box17503_1_gram707_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1 box17503_1_gram707_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x31909130931093a891a49052a3919271a941903193a891a850a85098 box17503_1_gram707_run32_eq (box17503_1_gram707_run40_eq)))))

def box17503_1_gram707 : Tree 11 := .close 46 0x31909130931093a891a49052a3919271a941903193a891a850a850987296a98591a471a4a083905297a174a1903195a892a1a391a94191a8a98591a49543745193a8a9859543504354a14381a251a94193a853a851a8918384a1a081
private theorem box17503_1_gram707_checked : box17503_1_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram706_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram707_run (by decide +kernel)

private def box17503_1_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram706_right.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a98575a471a49183954374a154a143817451a251a94193a853a851a8918384a1a381))).map Grid.toRows)
private def box17503_1_gram708_run0 : Option (Grid 11) := box17503_1_gram708_run0Rows.map Grid.ofRows
private theorem box17503_1_gram708_run0_eq : (box17503_1_gram706_right.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a98575a471a49183954374a154a143817451a251a94193a853a851a8918384a1a381)) = box17503_1_gram708_run0 := by decide +kernel

private def box17503_1_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram708_run0.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a98575a471a49183954374a154a143817451))).map Grid.toRows)
private def box17503_1_gram708_run8 : Option (Grid 11) := box17503_1_gram708_run8Rows.map Grid.ofRows
private theorem box17503_1_gram708_run8_eq : (box17503_1_gram708_run0.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a98575a471a49183954374a154a143817451)) = box17503_1_gram708_run8 := by decide +kernel

private def box17503_1_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram708_run8.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a985))).map Grid.toRows)
private def box17503_1_gram708_run16 : Option (Grid 11) := box17503_1_gram708_run16Rows.map Grid.ofRows
private theorem box17503_1_gram708_run16_eq : (box17503_1_gram708_run8.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a985)) = box17503_1_gram708_run16 := by decide +kernel

private def box17503_1_gram708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram708_run16.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8))).map Grid.toRows)
private def box17503_1_gram708_run24 : Option (Grid 11) := box17503_1_gram708_run24Rows.map Grid.ofRows
private theorem box17503_1_gram708_run24_eq : (box17503_1_gram708_run16.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8)) = box17503_1_gram708_run24 := by decide +kernel

private def box17503_1_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram708_run24.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a49183))).map Grid.toRows)
private def box17503_1_gram708_run32 : Option (Grid 11) := box17503_1_gram708_run32Rows.map Grid.ofRows
private theorem box17503_1_gram708_run32_eq : (box17503_1_gram708_run24.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a49183)) = box17503_1_gram708_run32 := by decide +kernel

private def box17503_1_gram708_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram708_run32.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a3919271))).map Grid.toRows)
private def box17503_1_gram708_run40 : Option (Grid 11) := box17503_1_gram708_run40Rows.map Grid.ofRows
private theorem box17503_1_gram708_run40_eq : (box17503_1_gram708_run32.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a3919271)) = box17503_1_gram708_run40 := by decide +kernel

private def box17503_1_gram708_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram708_run40.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a8))).map Grid.toRows)
private def box17503_1_gram708_run48 : Option (Grid 11) := box17503_1_gram708_run48Rows.map Grid.ofRows
private theorem box17503_1_gram708_run48_eq : (box17503_1_gram708_run40.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a8)) = box17503_1_gram708_run48 := by decide +kernel

private def box17503_1_gram708_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram708_run48.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098))).map Grid.toRows)
private def box17503_1_gram708_run56 : Option (Grid 11) := box17503_1_gram708_run56Rows.map Grid.ofRows
private theorem box17503_1_gram708_run56_eq : (box17503_1_gram708_run48.bind (run row17503Orientation.signs 8 0x905292a1a94190319130931095a893a85098)) = box17503_1_gram708_run56 := by decide +kernel

private def box17503_1_gram708_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram708_run56.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_1_gram708_run64 : Option (Grid 11) := box17503_1_gram708_run64Rows.map Grid.ofRows
private theorem box17503_1_gram708_run64_eq : (box17503_1_gram708_run56.bind (run row17503Orientation.signs 1 0x9052)) = box17503_1_gram708_run64 := by decide +kernel

private theorem box17503_1_gram708_run : box17503_1_gram706_right.bind (run row17503Orientation.signs 65 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a98575a471a49183954374a154a143817451a251a94193a853a851a8918384a1a381) = box17503_1_gram708_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a98575a471a49183954374a154a143817451a251a94193a853a851a8918384a1a381 box17503_1_gram708_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a98575a471a49183954374a154a143817451 box17503_1_gram708_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a985 box17503_1_gram708_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8 box17503_1_gram708_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a49183 box17503_1_gram708_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a3919271 box17503_1_gram708_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a8 box17503_1_gram708_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1a94190319130931095a893a85098 box17503_1_gram708_run56_eq (box17503_1_gram708_run64_eq))))))))

def box17503_1_gram708 : Tree 11 := .close 65 0x905292a1a94190319130931095a893a85098927691a4905297a1a3919271a94150a850987296a98591a4a0839052a39192717251a941903195a87296a98591a491839543504397a175a192a1a94193a853a8a98591a491839543a371a94193a8a98575a471a49183954374a154a143817451a251a94193a853a851a8918384a1a381
private theorem box17503_1_gram708_checked : box17503_1_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram706_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram708_run (by decide +kernel)

def box17503_1_gram706 : Tree 11 := .split 17 0x93a8a941918393a8a941918393a8a941918354a1938151a891a451a440a1a081a371 8 10 (-52528307726316) box17503_1_gram707 box17503_1_gram708
private theorem box17503_1_gram706_checked : box17503_1_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram698_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram706_run box17503_1_gram706_left_eq box17503_1_gram706_right_eq box17503_1_gram707_checked box17503_1_gram708_checked

def box17503_1_gram698 : Tree 11 := .split 5 0x91839381918384318031 1 10 (130282393000512) box17503_1_gram699 box17503_1_gram706
private theorem box17503_1_gram698_checked : box17503_1_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram688_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram698_run box17503_1_gram698_left_eq box17503_1_gram698_right_eq box17503_1_gram699_checked box17503_1_gram706_checked

def box17503_1_gram688 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram689 box17503_1_gram698
theorem box17503_1_gram688_checked : box17503_1_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram672_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram688_run box17503_1_gram688_left_eq box17503_1_gram688_right_eq box17503_1_gram689_checked box17503_1_gram698_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
