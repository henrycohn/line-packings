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
private theorem box17503_9_gram269_run : box17503_9_gram268_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram268_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram268_left

private def box17503_9_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram268_left 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram269_left : Option (Grid 11) := box17503_9_gram269_leftRows.map Grid.ofRows
private theorem box17503_9_gram269_left_eq : splitChild? row17503Orientation.signs box17503_9_gram268_left 0 0 8 10 (-123071375937893) false = box17503_9_gram269_left := by decide +kernel

private def box17503_9_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram268_left 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram269_right : Option (Grid 11) := box17503_9_gram269_rightRows.map Grid.ofRows
private theorem box17503_9_gram269_right_eq : splitChild? row17503Orientation.signs box17503_9_gram268_left 0 0 8 10 (-123071375937893) true = box17503_9_gram269_right := by decide +kernel

private def box17503_9_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram269_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram270_run0 : Option (Grid 11) := box17503_9_gram270_run0Rows.map Grid.ofRows
private theorem box17503_9_gram270_run0_eq : (box17503_9_gram269_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram270_run0 := by decide +kernel

private theorem box17503_9_gram270_run : box17503_9_gram269_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_9_gram270_run0 :=
  box17503_9_gram270_run0_eq

private def box17503_9_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram270_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram270_left : Option (Grid 11) := box17503_9_gram270_leftRows.map Grid.ofRows
private theorem box17503_9_gram270_left_eq : splitChild? row17503Orientation.signs box17503_9_gram270_run0 0 0 1 8 (174126806918569) false = box17503_9_gram270_left := by decide +kernel

private def box17503_9_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram270_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram270_right : Option (Grid 11) := box17503_9_gram270_rightRows.map Grid.ofRows
private theorem box17503_9_gram270_right_eq : splitChild? row17503Orientation.signs box17503_9_gram270_run0 0 0 1 8 (174126806918569) true = box17503_9_gram270_right := by decide +kernel

private def box17503_9_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram270_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_9_gram271_run0 : Option (Grid 11) := box17503_9_gram271_run0Rows.map Grid.ofRows
private theorem box17503_9_gram271_run0_eq : (box17503_9_gram270_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_9_gram271_run0 := by decide +kernel

private theorem box17503_9_gram271_run : box17503_9_gram270_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_9_gram271_run0 :=
  box17503_9_gram271_run0_eq

private def box17503_9_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram271_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram271_left : Option (Grid 11) := box17503_9_gram271_leftRows.map Grid.ofRows
private theorem box17503_9_gram271_left_eq : splitChild? row17503Orientation.signs box17503_9_gram271_run0 0 0 1 10 (60200535394214) false = box17503_9_gram271_left := by decide +kernel

private def box17503_9_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram271_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram271_right : Option (Grid 11) := box17503_9_gram271_rightRows.map Grid.ofRows
private theorem box17503_9_gram271_right_eq : splitChild? row17503Orientation.signs box17503_9_gram271_run0 0 0 1 10 (60200535394214) true = box17503_9_gram271_right := by decide +kernel

private def box17503_9_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram271_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram272_run0 : Option (Grid 11) := box17503_9_gram272_run0Rows.map Grid.ofRows
private theorem box17503_9_gram272_run0_eq : (box17503_9_gram271_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram272_run0 := by decide +kernel

private theorem box17503_9_gram272_run : box17503_9_gram271_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram272_run0 :=
  box17503_9_gram272_run0_eq

private def box17503_9_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram272_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram272_left : Option (Grid 11) := box17503_9_gram272_leftRows.map Grid.ofRows
private theorem box17503_9_gram272_left_eq : splitChild? row17503Orientation.signs box17503_9_gram272_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram272_left := by decide +kernel

private def box17503_9_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram272_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram272_right : Option (Grid 11) := box17503_9_gram272_rightRows.map Grid.ofRows
private theorem box17503_9_gram272_right_eq : splitChild? row17503Orientation.signs box17503_9_gram272_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram272_right := by decide +kernel

private def box17503_9_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram272_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a474a17451725182a021a075a154a1a25151a8518353a8a984918484a1a381a081))).map Grid.toRows)
private def box17503_9_gram273_run0 : Option (Grid 11) := box17503_9_gram273_run0Rows.map Grid.ofRows
private theorem box17503_9_gram273_run0_eq : (box17503_9_gram272_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a474a17451725182a021a075a154a1a25151a8518353a8a984918484a1a381a081)) = box17503_9_gram273_run0 := by decide +kernel

private def box17503_9_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram273_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a474a17451725182a021a075a154a1a251))).map Grid.toRows)
private def box17503_9_gram273_run8 : Option (Grid 11) := box17503_9_gram273_run8Rows.map Grid.ofRows
private theorem box17503_9_gram273_run8_eq : (box17503_9_gram273_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a474a17451725182a021a075a154a1a251)) = box17503_9_gram273_run8 := by decide +kernel

private def box17503_9_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram273_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a4))).map Grid.toRows)
private def box17503_9_gram273_run16 : Option (Grid 11) := box17503_9_gram273_run16Rows.map Grid.ofRows
private theorem box17503_9_gram273_run16_eq : (box17503_9_gram273_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a4)) = box17503_9_gram273_run16 := by decide +kernel

private def box17503_9_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram273_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a285a974976297a1))).map Grid.toRows)
private def box17503_9_gram273_run24 : Option (Grid 11) := box17503_9_gram273_run24Rows.map Grid.ofRows
private theorem box17503_9_gram273_run24_eq : (box17503_9_gram273_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a285a974976297a1)) = box17503_9_gram273_run24 := by decide +kernel

private theorem box17503_9_gram273_run : box17503_9_gram272_left.bind (run row17503Orientation.signs 31 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a474a17451725182a021a075a154a1a25151a8518353a8a984918484a1a381a081) = box17503_9_gram273_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a474a17451725182a021a075a154a1a25151a8518353a8a984918484a1a381a081 box17503_9_gram273_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a474a17451725182a021a075a154a1a251 box17503_9_gram273_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a4 box17503_9_gram273_run16_eq (box17503_9_gram273_run24_eq)))

def box17503_9_gram273 : Tree 11 := .close 31 0xa21021a99276a285a974976297a192a1a251725182a021a09276a28597a474a17451725182a021a075a154a1a25151a8518353a8a984918484a1a381a081
private theorem box17503_9_gram273_checked : box17503_9_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram272_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram273_run (by decide +kernel)

private def box17503_9_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram272_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781a25151a850a8a08793845183708387a1438153a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram274_run0 : Option (Grid 11) := box17503_9_gram274_run0Rows.map Grid.ofRows
private theorem box17503_9_gram274_run0_eq : (box17503_9_gram272_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781a25151a850a8a08793845183708387a1438153a8a984918487a384a1a381a081)) = box17503_9_gram274_run0 := by decide +kernel

private def box17503_9_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram274_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781a25151a850a8a08793845183708387a1))).map Grid.toRows)
private def box17503_9_gram274_run8 : Option (Grid 11) := box17503_9_gram274_run8Rows.map Grid.ofRows
private theorem box17503_9_gram274_run8_eq : (box17503_9_gram274_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781a25151a850a8a08793845183708387a1)) = box17503_9_gram274_run8 := by decide +kernel

private def box17503_9_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram274_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781))).map Grid.toRows)
private def box17503_9_gram274_run16 : Option (Grid 11) := box17503_9_gram274_run16Rows.map Grid.ofRows
private theorem box17503_9_gram274_run16_eq : (box17503_9_gram274_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781)) = box17503_9_gram274_run16 := by decide +kernel

private def box17503_9_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram274_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a2517251))).map Grid.toRows)
private def box17503_9_gram274_run24 : Option (Grid 11) := box17503_9_gram274_run24Rows.map Grid.ofRows
private theorem box17503_9_gram274_run24_eq : (box17503_9_gram274_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a2517251)) = box17503_9_gram274_run24 := by decide +kernel

private def box17503_9_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram274_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a051203210))).map Grid.toRows)
private def box17503_9_gram274_run32 : Option (Grid 11) := box17503_9_gram274_run32Rows.map Grid.ofRows
private theorem box17503_9_gram274_run32_eq : (box17503_9_gram274_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a94121a051203210)) = box17503_9_gram274_run32 := by decide +kernel

private def box17503_9_gram274_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram274_run32.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_9_gram274_run40 : Option (Grid 11) := box17503_9_gram274_run40Rows.map Grid.ofRows
private theorem box17503_9_gram274_run40_eq : (box17503_9_gram274_run32.bind (run row17503Orientation.signs 1 0x9432)) = box17503_9_gram274_run40 := by decide +kernel

private theorem box17503_9_gram274_run : box17503_9_gram272_right.bind (run row17503Orientation.signs 41 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781a25151a850a8a08793845183708387a1438153a8a984918487a384a1a381a081) = box17503_9_gram274_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781a25151a850a8a08793845183708387a1438153a8a984918487a384a1a381a081 box17503_9_gram274_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781a25151a850a8a08793845183708387a1 box17503_9_gram274_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781 box17503_9_gram274_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a2517251 box17503_9_gram274_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x943292a142a1a2514251a94121a051203210 box17503_9_gram274_run32_eq (box17503_9_gram274_run40_eq)))))

def box17503_9_gram274 : Tree 11 := .close 41 0x943292a142a1a2514251a94121a05120321021a942989276a28591a254a1a251725182a021a05187927682a575a172a19781a25151a850a8a08793845183708387a1438153a8a984918487a384a1a381a081
private theorem box17503_9_gram274_checked : box17503_9_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram272_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram274_run (by decide +kernel)

def box17503_9_gram272 : Tree 11 := .split 1 0xa041 8 10 (-135645544046629) box17503_9_gram273 box17503_9_gram274
private theorem box17503_9_gram272_checked : box17503_9_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram271_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram272_run box17503_9_gram272_left_eq box17503_9_gram272_right_eq box17503_9_gram273_checked box17503_9_gram274_checked

private def box17503_9_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram271_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram275_run0 : Option (Grid 11) := box17503_9_gram275_run0Rows.map Grid.ofRows
private theorem box17503_9_gram275_run0_eq : (box17503_9_gram271_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram275_run0 := by decide +kernel

private theorem box17503_9_gram275_run : box17503_9_gram271_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram275_run0 :=
  box17503_9_gram275_run0_eq

private def box17503_9_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram275_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram275_left : Option (Grid 11) := box17503_9_gram275_leftRows.map Grid.ofRows
private theorem box17503_9_gram275_left_eq : splitChild? row17503Orientation.signs box17503_9_gram275_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram275_left := by decide +kernel

private def box17503_9_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram275_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram275_right : Option (Grid 11) := box17503_9_gram275_rightRows.map Grid.ofRows
private theorem box17503_9_gram275_right_eq : splitChild? row17503Orientation.signs box17503_9_gram275_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram275_right := by decide +kernel

private def box17503_9_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram275_left.bind (run row17503Orientation.signs 8 0x512075a850a882a5a285918487a1a081))).map Grid.toRows)
private def box17503_9_gram276_run0 : Option (Grid 11) := box17503_9_gram276_run0Rows.map Grid.ofRows
private theorem box17503_9_gram276_run0_eq : (box17503_9_gram275_left.bind (run row17503Orientation.signs 8 0x512075a850a882a5a285918487a1a081)) = box17503_9_gram276_run0 := by decide +kernel

private theorem box17503_9_gram276_run : box17503_9_gram275_left.bind (run row17503Orientation.signs 8 0x512075a850a882a5a285918487a1a081) = box17503_9_gram276_run0 :=
  box17503_9_gram276_run0_eq

private def box17503_9_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram276_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram276_left : Option (Grid 11) := box17503_9_gram276_leftRows.map Grid.ofRows
private theorem box17503_9_gram276_left_eq : splitChild? row17503Orientation.signs box17503_9_gram276_run0 0 0 1 8 (161932018082701) false = box17503_9_gram276_left := by decide +kernel

private def box17503_9_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram276_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram276_right : Option (Grid 11) := box17503_9_gram276_rightRows.map Grid.ofRows
private theorem box17503_9_gram276_right_eq : splitChild? row17503Orientation.signs box17503_9_gram276_run0 0 0 1 8 (161932018082701) true = box17503_9_gram276_right := by decide +kernel

private def box17503_9_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram276_left.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a25182a021a0a98051a85187918487a3908384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram277_run0 : Option (Grid 11) := box17503_9_gram277_run0Rows.map Grid.ofRows
private theorem box17503_9_gram277_run0_eq : (box17503_9_gram276_left.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a25182a021a0a98051a85187918487a3908384a1a3819381a0818031)) = box17503_9_gram277_run0 := by decide +kernel

private def box17503_9_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram277_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a25182a021a0a98051a85187))).map Grid.toRows)
private def box17503_9_gram277_run8 : Option (Grid 11) := box17503_9_gram277_run8Rows.map Grid.ofRows
private theorem box17503_9_gram277_run8_eq : (box17503_9_gram277_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a172a1a25182a021a0a98051a85187)) = box17503_9_gram277_run8 := by decide +kernel

private def box17503_9_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram277_run8.bind (run row17503Orientation.signs 6 0x219821a772969276a28597a1))).map Grid.toRows)
private def box17503_9_gram277_run16 : Option (Grid 11) := box17503_9_gram277_run16Rows.map Grid.ofRows
private theorem box17503_9_gram277_run16_eq : (box17503_9_gram277_run8.bind (run row17503Orientation.signs 6 0x219821a772969276a28597a1)) = box17503_9_gram277_run16 := by decide +kernel

private theorem box17503_9_gram277_run : box17503_9_gram276_left.bind (run row17503Orientation.signs 22 0x219821a772969276a28597a192a172a1a25182a021a0a98051a85187918487a3908384a1a3819381a0818031) = box17503_9_gram277_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x219821a772969276a28597a192a172a1a25182a021a0a98051a85187918487a3908384a1a3819381a0818031 box17503_9_gram277_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x219821a772969276a28597a192a172a1a25182a021a0a98051a85187 box17503_9_gram277_run8_eq (box17503_9_gram277_run16_eq))

def box17503_9_gram277 : Tree 11 := .close 22 0x219821a772969276a28597a192a172a1a25182a021a0a98051a85187918487a3908384a1a3819381a0818031
private theorem box17503_9_gram277_checked : box17503_9_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram276_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram277_run (by decide +kernel)

private def box17503_9_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram276_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8a28582a0512050a89184a981a0818031))).map Grid.toRows)
private def box17503_9_gram278_run0 : Option (Grid 11) := box17503_9_gram278_run0Rows.map Grid.ofRows
private theorem box17503_9_gram278_run0_eq : (box17503_9_gram276_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8a28582a0512050a89184a981a0818031)) = box17503_9_gram278_run0 := by decide +kernel

private def box17503_9_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram278_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8))).map Grid.toRows)
private def box17503_9_gram278_run8 : Option (Grid 11) := box17503_9_gram278_run8Rows.map Grid.ofRows
private theorem box17503_9_gram278_run8_eq : (box17503_9_gram278_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8)) = box17503_9_gram278_run8 := by decide +kernel

private theorem box17503_9_gram278_run : box17503_9_gram276_right.bind (run row17503Orientation.signs 16 0x9276976297a192a172a1a25121a051a8a28582a0512050a89184a981a0818031) = box17503_9_gram278_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9276976297a192a172a1a25121a051a8a28582a0512050a89184a981a0818031 box17503_9_gram278_run0_eq (box17503_9_gram278_run8_eq)

def box17503_9_gram278 : Tree 11 := .close 16 0x9276976297a192a172a1a25121a051a8a28582a0512050a89184a981a0818031
private theorem box17503_9_gram278_checked : box17503_9_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram276_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram278_run (by decide +kernel)

def box17503_9_gram276 : Tree 11 := .split 8 0x512075a850a882a5a285918487a1a081 1 8 (161932018082701) box17503_9_gram277 box17503_9_gram278
private theorem box17503_9_gram276_checked : box17503_9_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram275_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram276_run box17503_9_gram276_left_eq box17503_9_gram276_right_eq box17503_9_gram277_checked box17503_9_gram278_checked

private def box17503_9_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram275_right.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a474a1745182a082a5908375a154a1a25151a89384518353a8a98484a1a381a081))).map Grid.toRows)
private def box17503_9_gram279_run0 : Option (Grid 11) := box17503_9_gram279_run0Rows.map Grid.ofRows
private theorem box17503_9_gram279_run0_eq : (box17503_9_gram275_right.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a474a1745182a082a5908375a154a1a25151a89384518353a8a98484a1a381a081)) = box17503_9_gram279_run0 := by decide +kernel

private def box17503_9_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram279_run0.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a474a1745182a082a5908375a154a1a251))).map Grid.toRows)
private def box17503_9_gram279_run8 : Option (Grid 11) := box17503_9_gram279_run8Rows.map Grid.ofRows
private theorem box17503_9_gram279_run8_eq : (box17503_9_gram279_run0.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a474a1745182a082a5908375a154a1a251)) = box17503_9_gram279_run8 := by decide +kernel

private def box17503_9_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram279_run8.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a4))).map Grid.toRows)
private def box17503_9_gram279_run16 : Option (Grid 11) := box17503_9_gram279_run16Rows.map Grid.ofRows
private theorem box17503_9_gram279_run16_eq : (box17503_9_gram279_run8.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a4)) = box17503_9_gram279_run16 := by decide +kernel

private def box17503_9_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram279_run16.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a0))).map Grid.toRows)
private def box17503_9_gram279_run24 : Option (Grid 11) := box17503_9_gram279_run24Rows.map Grid.ofRows
private theorem box17503_9_gram279_run24_eq : (box17503_9_gram279_run16.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a0)) = box17503_9_gram279_run24 := by decide +kernel

private def box17503_9_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram279_run24.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a04298))).map Grid.toRows)
private def box17503_9_gram279_run32 : Option (Grid 11) := box17503_9_gram279_run32Rows.map Grid.ofRows
private theorem box17503_9_gram279_run32_eq : (box17503_9_gram279_run24.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190a1a94121a04298)) = box17503_9_gram279_run32 := by decide +kernel

private def box17503_9_gram279_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram279_run32.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_9_gram279_run40 : Option (Grid 11) := box17503_9_gram279_run40Rows.map Grid.ofRows
private theorem box17503_9_gram279_run40_eq : (box17503_9_gram279_run32.bind (run row17503Orientation.signs 1 0xa092)) = box17503_9_gram279_run40 := by decide +kernel

private theorem box17503_9_gram279_run : box17503_9_gram275_right.bind (run row17503Orientation.signs 41 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a474a1745182a082a5908375a154a1a25151a89384518353a8a98484a1a381a081) = box17503_9_gram279_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a474a1745182a082a5908375a154a1a25151a89384518353a8a98484a1a381a081 box17503_9_gram279_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a474a1745182a082a5908375a154a1a251 box17503_9_gram279_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a4 box17503_9_gram279_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a0 box17503_9_gram279_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa092a942a04292a142a190a1a94121a04298 box17503_9_gram279_run32_eq (box17503_9_gram279_run40_eq)))))

def box17503_9_gram279 : Tree 11 := .close 41 0xa092a942a04292a142a190a1a94121a042989276a28591a2976292a172a182a021a09276a2857251425182a021a0a28597a474a1745182a082a5908375a154a1a25151a89384518353a8a98484a1a381a081
private theorem box17503_9_gram279_checked : box17503_9_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram275_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram279_run (by decide +kernel)

def box17503_9_gram275 : Tree 11 := .split 1 0xa041 8 10 (-135645544046629) box17503_9_gram276 box17503_9_gram279
private theorem box17503_9_gram275_checked : box17503_9_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram271_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram275_run box17503_9_gram275_left_eq box17503_9_gram275_right_eq box17503_9_gram276_checked box17503_9_gram279_checked

def box17503_9_gram271 : Tree 11 := .split 4 0x4031438184a18031 1 10 (60200535394214) box17503_9_gram272 box17503_9_gram275
private theorem box17503_9_gram271_checked : box17503_9_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram270_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram271_run box17503_9_gram271_left_eq box17503_9_gram271_right_eq box17503_9_gram272_checked box17503_9_gram275_checked

private def box17503_9_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram270_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_9_gram280_run0 : Option (Grid 11) := box17503_9_gram280_run0Rows.map Grid.ofRows
private theorem box17503_9_gram280_run0_eq : (box17503_9_gram270_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_9_gram280_run0 := by decide +kernel

private theorem box17503_9_gram280_run : box17503_9_gram270_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_9_gram280_run0 :=
  box17503_9_gram280_run0_eq

private def box17503_9_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram280_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram280_left : Option (Grid 11) := box17503_9_gram280_leftRows.map Grid.ofRows
private theorem box17503_9_gram280_left_eq : splitChild? row17503Orientation.signs box17503_9_gram280_run0 0 0 1 10 (60200535394214) false = box17503_9_gram280_left := by decide +kernel

private def box17503_9_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram280_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram280_right : Option (Grid 11) := box17503_9_gram280_rightRows.map Grid.ofRows
private theorem box17503_9_gram280_right_eq : splitChild? row17503Orientation.signs box17503_9_gram280_run0 0 0 1 10 (60200535394214) true = box17503_9_gram280_right := by decide +kernel

private def box17503_9_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram280_left.bind (run row17503Orientation.signs 7 0xa041904140314381918484a140a1))).map Grid.toRows)
private def box17503_9_gram281_run0 : Option (Grid 11) := box17503_9_gram281_run0Rows.map Grid.ofRows
private theorem box17503_9_gram281_run0_eq : (box17503_9_gram280_left.bind (run row17503Orientation.signs 7 0xa041904140314381918484a140a1)) = box17503_9_gram281_run0 := by decide +kernel

private theorem box17503_9_gram281_run : box17503_9_gram280_left.bind (run row17503Orientation.signs 7 0xa041904140314381918484a140a1) = box17503_9_gram281_run0 :=
  box17503_9_gram281_run0_eq

private def box17503_9_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram281_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram281_left : Option (Grid 11) := box17503_9_gram281_leftRows.map Grid.ofRows
private theorem box17503_9_gram281_left_eq : splitChild? row17503Orientation.signs box17503_9_gram281_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram281_left := by decide +kernel

private def box17503_9_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram281_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram281_right : Option (Grid 11) := box17503_9_gram281_rightRows.map Grid.ofRows
private theorem box17503_9_gram281_right_eq : splitChild? row17503Orientation.signs box17503_9_gram281_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram281_right := by decide +kernel

private def box17503_9_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram281_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081))).map Grid.toRows)
private def box17503_9_gram282_run0 : Option (Grid 11) := box17503_9_gram282_run0Rows.map Grid.ofRows
private theorem box17503_9_gram282_run0_eq : (box17503_9_gram281_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081)) = box17503_9_gram282_run0 := by decide +kernel

private theorem box17503_9_gram282_run : box17503_9_gram281_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081) = box17503_9_gram282_run0 :=
  box17503_9_gram282_run0_eq

private def box17503_9_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram282_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram282_left : Option (Grid 11) := box17503_9_gram282_leftRows.map Grid.ofRows
private theorem box17503_9_gram282_left_eq : splitChild? row17503Orientation.signs box17503_9_gram282_run0 0 0 1 8 (186321595754437) false = box17503_9_gram282_left := by decide +kernel

private def box17503_9_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram282_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram282_right : Option (Grid 11) := box17503_9_gram282_rightRows.map Grid.ofRows
private theorem box17503_9_gram282_right_eq : splitChild? row17503Orientation.signs box17503_9_gram282_run0 0 0 1 8 (186321595754437) true = box17503_9_gram282_right := by decide +kernel

private def box17503_9_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram282_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a25121a0a98051a89184908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_9_gram283_run0 : Option (Grid 11) := box17503_9_gram283_run0Rows.map Grid.ofRows
private theorem box17503_9_gram283_run0_eq : (box17503_9_gram282_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a25121a0a98051a89184908484a190a140a1a0818031)) = box17503_9_gram283_run0 := by decide +kernel

private def box17503_9_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram283_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a25121a0a980))).map Grid.toRows)
private def box17503_9_gram283_run8 : Option (Grid 11) := box17503_9_gram283_run8Rows.map Grid.ofRows
private theorem box17503_9_gram283_run8_eq : (box17503_9_gram283_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a25121a0a980)) = box17503_9_gram283_run8 := by decide +kernel

private def box17503_9_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram283_run8.bind (run row17503Orientation.signs 3 0x219821a77296))).map Grid.toRows)
private def box17503_9_gram283_run16 : Option (Grid 11) := box17503_9_gram283_run16Rows.map Grid.ofRows
private theorem box17503_9_gram283_run16_eq : (box17503_9_gram283_run8.bind (run row17503Orientation.signs 3 0x219821a77296)) = box17503_9_gram283_run16 := by decide +kernel

private theorem box17503_9_gram283_run : box17503_9_gram282_left.bind (run row17503Orientation.signs 19 0x219821a77296927682a597a192a172a1a25121a0a98051a89184908484a190a140a1a0818031) = box17503_9_gram283_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x219821a77296927682a597a192a172a1a25121a0a98051a89184908484a190a140a1a0818031 box17503_9_gram283_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x219821a77296927682a597a192a172a1a25121a0a980 box17503_9_gram283_run8_eq (box17503_9_gram283_run16_eq))

def box17503_9_gram283 : Tree 11 := .close 19 0x219821a77296927682a597a192a172a1a25121a0a98051a89184908484a190a140a1a0818031
private theorem box17503_9_gram283_checked : box17503_9_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram282_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram283_run (by decide +kernel)

private def box17503_9_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram282_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031))).map Grid.toRows)
private def box17503_9_gram284_run0 : Option (Grid 11) := box17503_9_gram284_run0Rows.map Grid.ofRows
private theorem box17503_9_gram284_run0_eq : (box17503_9_gram282_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031)) = box17503_9_gram284_run0 := by decide +kernel

private def box17503_9_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram284_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_9_gram284_run8 : Option (Grid 11) := box17503_9_gram284_run8Rows.map Grid.ofRows
private theorem box17503_9_gram284_run8_eq : (box17503_9_gram284_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_9_gram284_run8 := by decide +kernel

private theorem box17503_9_gram284_run : box17503_9_gram282_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031) = box17503_9_gram284_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031 box17503_9_gram284_run0_eq (box17503_9_gram284_run8_eq)

def box17503_9_gram284 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031
private theorem box17503_9_gram284_checked : box17503_9_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram282_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram284_run (by decide +kernel)

def box17503_9_gram282 : Tree 11 := .split 5 0x512050a8a285a984a081 1 8 (186321595754437) box17503_9_gram283 box17503_9_gram284
private theorem box17503_9_gram282_checked : box17503_9_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram281_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram282_run box17503_9_gram282_left_eq box17503_9_gram282_right_eq box17503_9_gram283_checked box17503_9_gram284_checked

private def box17503_9_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram281_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_9_gram285_run0 : Option (Grid 11) := box17503_9_gram285_run0Rows.map Grid.ofRows
private theorem box17503_9_gram285_run0_eq : (box17503_9_gram281_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_9_gram285_run0 := by decide +kernel

private theorem box17503_9_gram285_run : box17503_9_gram281_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_9_gram285_run0 :=
  box17503_9_gram285_run0_eq

private def box17503_9_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram285_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram285_left : Option (Grid 11) := box17503_9_gram285_leftRows.map Grid.ofRows
private theorem box17503_9_gram285_left_eq : splitChild? row17503Orientation.signs box17503_9_gram285_run0 0 0 1 8 (186321595754437) false = box17503_9_gram285_left := by decide +kernel

private def box17503_9_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram285_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram285_right : Option (Grid 11) := box17503_9_gram285_rightRows.map Grid.ofRows
private theorem box17503_9_gram285_right_eq : splitChild? row17503Orientation.signs box17503_9_gram285_run0 0 0 1 8 (186321595754437) true = box17503_9_gram285_right := by decide +kernel

private def box17503_9_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram285_left.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a251a980215051a850a891849084904384a190a140a1a9814381a0818031))).map Grid.toRows)
private def box17503_9_gram286_run0 : Option (Grid 11) := box17503_9_gram286_run0Rows.map Grid.ofRows
private theorem box17503_9_gram286_run0_eq : (box17503_9_gram285_left.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a251a980215051a850a891849084904384a190a140a1a9814381a0818031)) = box17503_9_gram286_run0 := by decide +kernel

private def box17503_9_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram286_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a251a980215051a850a891849084))).map Grid.toRows)
private def box17503_9_gram286_run8 : Option (Grid 11) := box17503_9_gram286_run8Rows.map Grid.ofRows
private theorem box17503_9_gram286_run8_eq : (box17503_9_gram286_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a251a980215051a850a891849084)) = box17503_9_gram286_run8 := by decide +kernel

private def box17503_9_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram286_run8.bind (run row17503Orientation.signs 5 0x8051512021a9927697a1))).map Grid.toRows)
private def box17503_9_gram286_run16 : Option (Grid 11) := box17503_9_gram286_run16Rows.map Grid.ofRows
private theorem box17503_9_gram286_run16_eq : (box17503_9_gram286_run8.bind (run row17503Orientation.signs 5 0x8051512021a9927697a1)) = box17503_9_gram286_run16 := by decide +kernel

private theorem box17503_9_gram286_run : box17503_9_gram285_left.bind (run row17503Orientation.signs 21 0x8051512021a9927697a172a1a251a980215051a850a891849084904384a190a140a1a9814381a0818031) = box17503_9_gram286_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8051512021a9927697a172a1a251a980215051a850a891849084904384a190a140a1a9814381a0818031 box17503_9_gram286_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8051512021a9927697a172a1a251a980215051a850a891849084 box17503_9_gram286_run8_eq (box17503_9_gram286_run16_eq))

def box17503_9_gram286 : Tree 11 := .close 21 0x8051512021a9927697a172a1a251a980215051a850a891849084904384a190a140a1a9814381a0818031
private theorem box17503_9_gram286_checked : box17503_9_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram285_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram286_run (by decide +kernel)

private def box17503_9_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram285_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a8908490a1a041403121a0512050a8a98491844381a081408184318031))).map Grid.toRows)
private def box17503_9_gram287_run0 : Option (Grid 11) := box17503_9_gram287_run0Rows.map Grid.ofRows
private theorem box17503_9_gram287_run0_eq : (box17503_9_gram285_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a8908490a1a041403121a0512050a8a98491844381a081408184318031)) = box17503_9_gram287_run0 := by decide +kernel

private def box17503_9_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram287_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a8908490a1a041403121a05120))).map Grid.toRows)
private def box17503_9_gram287_run8 : Option (Grid 11) := box17503_9_gram287_run8Rows.map Grid.ofRows
private theorem box17503_9_gram287_run8_eq : (box17503_9_gram287_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a8908490a1a041403121a05120)) = box17503_9_gram287_run8 := by decide +kernel

private def box17503_9_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram287_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251))).map Grid.toRows)
private def box17503_9_gram287_run16 : Option (Grid 11) := box17503_9_gram287_run16Rows.map Grid.ofRows
private theorem box17503_9_gram287_run16_eq : (box17503_9_gram287_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251)) = box17503_9_gram287_run16 := by decide +kernel

private theorem box17503_9_gram287_run : box17503_9_gram285_right.bind (run row17503Orientation.signs 22 0xa21021a9927697a172a1a251a98051a8908490a1a041403121a0512050a8a98491844381a081408184318031) = box17503_9_gram287_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a9927697a172a1a251a98051a8908490a1a041403121a0512050a8a98491844381a081408184318031 box17503_9_gram287_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a172a1a251a98051a8908490a1a041403121a05120 box17503_9_gram287_run8_eq (box17503_9_gram287_run16_eq))

def box17503_9_gram287 : Tree 11 := .close 22 0xa21021a9927697a172a1a251a98051a8908490a1a041403121a0512050a8a98491844381a081408184318031
private theorem box17503_9_gram287_checked : box17503_9_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram285_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram287_run (by decide +kernel)

def box17503_9_gram285 : Tree 11 := .split 2 0x512050a8 1 8 (186321595754437) box17503_9_gram286 box17503_9_gram287
private theorem box17503_9_gram285_checked : box17503_9_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram281_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram285_run box17503_9_gram285_left_eq box17503_9_gram285_right_eq box17503_9_gram286_checked box17503_9_gram287_checked

def box17503_9_gram281 : Tree 11 := .split 7 0xa041904140314381918484a140a1 8 10 (-135645544046629) box17503_9_gram282 box17503_9_gram285
private theorem box17503_9_gram281_checked : box17503_9_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram280_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram281_run box17503_9_gram281_left_eq box17503_9_gram281_right_eq box17503_9_gram282_checked box17503_9_gram285_checked

private def box17503_9_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram280_right.bind (run row17503Orientation.signs 8 0xa04140314381904191a884a140a1a081))).map Grid.toRows)
private def box17503_9_gram288_run0 : Option (Grid 11) := box17503_9_gram288_run0Rows.map Grid.ofRows
private theorem box17503_9_gram288_run0_eq : (box17503_9_gram280_right.bind (run row17503Orientation.signs 8 0xa04140314381904191a884a140a1a081)) = box17503_9_gram288_run0 := by decide +kernel

private theorem box17503_9_gram288_run : box17503_9_gram280_right.bind (run row17503Orientation.signs 8 0xa04140314381904191a884a140a1a081) = box17503_9_gram288_run0 :=
  box17503_9_gram288_run0_eq

private def box17503_9_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram288_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram288_left : Option (Grid 11) := box17503_9_gram288_leftRows.map Grid.ofRows
private theorem box17503_9_gram288_left_eq : splitChild? row17503Orientation.signs box17503_9_gram288_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram288_left := by decide +kernel

private def box17503_9_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram288_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram288_right : Option (Grid 11) := box17503_9_gram288_rightRows.map Grid.ofRows
private theorem box17503_9_gram288_right_eq : splitChild? row17503Orientation.signs box17503_9_gram288_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram288_right := by decide +kernel

private def box17503_9_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram288_left.bind (run row17503Orientation.signs 3 0xa94191a8a285))).map Grid.toRows)
private def box17503_9_gram289_run0 : Option (Grid 11) := box17503_9_gram289_run0Rows.map Grid.ofRows
private theorem box17503_9_gram289_run0_eq : (box17503_9_gram288_left.bind (run row17503Orientation.signs 3 0xa94191a8a285)) = box17503_9_gram289_run0 := by decide +kernel

private theorem box17503_9_gram289_run : box17503_9_gram288_left.bind (run row17503Orientation.signs 3 0xa94191a8a285) = box17503_9_gram289_run0 :=
  box17503_9_gram289_run0_eq

private def box17503_9_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram289_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram289_left : Option (Grid 11) := box17503_9_gram289_leftRows.map Grid.ofRows
private theorem box17503_9_gram289_left_eq : splitChild? row17503Orientation.signs box17503_9_gram289_run0 0 0 1 8 (186321595754437) false = box17503_9_gram289_left := by decide +kernel

private def box17503_9_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram289_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram289_right : Option (Grid 11) := box17503_9_gram289_rightRows.map Grid.ofRows
private theorem box17503_9_gram289_right_eq : splitChild? row17503Orientation.signs box17503_9_gram289_run0 0 0 1 8 (186321595754437) true = box17503_9_gram289_right := by decide +kernel

private def box17503_9_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram289_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a85198954354a14381a0414031512053a851a850a8938484a14381a0818031))).map Grid.toRows)
private def box17503_9_gram290_run0 : Option (Grid 11) := box17503_9_gram290_run0Rows.map Grid.ofRows
private theorem box17503_9_gram290_run0_eq : (box17503_9_gram289_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a85198954354a14381a0414031512053a851a850a8938484a14381a0818031)) = box17503_9_gram290_run0 := by decide +kernel

private def box17503_9_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram290_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a85198954354a14381a04140315120))).map Grid.toRows)
private def box17503_9_gram290_run8 : Option (Grid 11) := box17503_9_gram290_run8Rows.map Grid.ofRows
private theorem box17503_9_gram290_run8_eq : (box17503_9_gram290_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a85198954354a14381a04140315120)) = box17503_9_gram290_run8 := by decide +kernel

private def box17503_9_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram290_run8.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a25121a0))).map Grid.toRows)
private def box17503_9_gram290_run16 : Option (Grid 11) := box17503_9_gram290_run16Rows.map Grid.ofRows
private theorem box17503_9_gram290_run16_eq : (box17503_9_gram290_run8.bind (run row17503Orientation.signs 7 0xa21021a9927697a172a1a25121a0)) = box17503_9_gram290_run16 := by decide +kernel

private theorem box17503_9_gram290_run : box17503_9_gram289_left.bind (run row17503Orientation.signs 23 0xa21021a9927697a172a1a25121a051a85198954354a14381a0414031512053a851a850a8938484a14381a0818031) = box17503_9_gram290_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a9927697a172a1a25121a051a85198954354a14381a0414031512053a851a850a8938484a14381a0818031 box17503_9_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a9927697a172a1a25121a051a85198954354a14381a04140315120 box17503_9_gram290_run8_eq (box17503_9_gram290_run16_eq))

def box17503_9_gram290 : Tree 11 := .close 23 0xa21021a9927697a172a1a25121a051a85198954354a14381a0414031512053a851a850a8938484a14381a0818031
private theorem box17503_9_gram290_checked : box17503_9_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram289_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram290_run (by decide +kernel)

private def box17503_9_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram289_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512051a850a8918484a1a0818431))).map Grid.toRows)
private def box17503_9_gram291_run0 : Option (Grid 11) := box17503_9_gram291_run0Rows.map Grid.ofRows
private theorem box17503_9_gram291_run0_eq : (box17503_9_gram289_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512051a850a8918484a1a0818431)) = box17503_9_gram291_run0 := by decide +kernel

private def box17503_9_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram291_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a941))).map Grid.toRows)
private def box17503_9_gram291_run8 : Option (Grid 11) := box17503_9_gram291_run8Rows.map Grid.ofRows
private theorem box17503_9_gram291_run8_eq : (box17503_9_gram291_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a941)) = box17503_9_gram291_run8 := by decide +kernel

private theorem box17503_9_gram291_run : box17503_9_gram289_right.bind (run row17503Orientation.signs 14 0x927697a192a172a1a251a94121a0512051a850a8918484a1a0818431) = box17503_9_gram291_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a251a94121a0512051a850a8918484a1a0818431 box17503_9_gram291_run0_eq (box17503_9_gram291_run8_eq)

def box17503_9_gram291 : Tree 11 := .close 14 0x927697a192a172a1a251a94121a0512051a850a8918484a1a0818431
private theorem box17503_9_gram291_checked : box17503_9_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram289_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram291_run (by decide +kernel)

def box17503_9_gram289 : Tree 11 := .split 3 0xa94191a8a285 1 8 (186321595754437) box17503_9_gram290 box17503_9_gram291
private theorem box17503_9_gram289_checked : box17503_9_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram288_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram289_run box17503_9_gram289_left_eq box17503_9_gram289_right_eq box17503_9_gram290_checked box17503_9_gram291_checked

private def box17503_9_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram288_right.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_9_gram292_run0 : Option (Grid 11) := box17503_9_gram292_run0Rows.map Grid.ofRows
private theorem box17503_9_gram292_run0_eq : (box17503_9_gram288_right.bind (run row17503Orientation.signs 1 0xa941)) = box17503_9_gram292_run0 := by decide +kernel

private theorem box17503_9_gram292_run : box17503_9_gram288_right.bind (run row17503Orientation.signs 1 0xa941) = box17503_9_gram292_run0 :=
  box17503_9_gram292_run0_eq

private def box17503_9_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram292_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram292_left : Option (Grid 11) := box17503_9_gram292_leftRows.map Grid.ofRows
private theorem box17503_9_gram292_left_eq : splitChild? row17503Orientation.signs box17503_9_gram292_run0 0 0 1 8 (186321595754437) false = box17503_9_gram292_left := by decide +kernel

private def box17503_9_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram292_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram292_right : Option (Grid 11) := box17503_9_gram292_rightRows.map Grid.ofRows
private theorem box17503_9_gram292_right_eq : splitChild? row17503Orientation.signs box17503_9_gram292_run0 0 0 1 8 (186321595754437) true = box17503_9_gram292_right := by decide +kernel

private def box17503_9_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram292_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031a98051a8938490844381403121a0512050a8918484a190a140a14381a0818031))).map Grid.toRows)
private def box17503_9_gram293_run0 : Option (Grid 11) := box17503_9_gram293_run0Rows.map Grid.ofRows
private theorem box17503_9_gram293_run0_eq : (box17503_9_gram292_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031a98051a8938490844381403121a0512050a8918484a190a140a14381a0818031)) = box17503_9_gram293_run0 := by decide +kernel

private def box17503_9_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram293_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031a98051a8938490844381403121a05120))).map Grid.toRows)
private def box17503_9_gram293_run8 : Option (Grid 11) := box17503_9_gram293_run8Rows.map Grid.ofRows
private theorem box17503_9_gram293_run8_eq : (box17503_9_gram293_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031a98051a8938490844381403121a05120)) = box17503_9_gram293_run8 := by decide +kernel

private def box17503_9_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram293_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031))).map Grid.toRows)
private def box17503_9_gram293_run16 : Option (Grid 11) := box17503_9_gram293_run16Rows.map Grid.ofRows
private theorem box17503_9_gram293_run16_eq : (box17503_9_gram293_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031)) = box17503_9_gram293_run16 := by decide +kernel

private def box17503_9_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram293_run16.bind (run row17503Orientation.signs 6 0x8094409390a2905292a1a251))).map Grid.toRows)
private def box17503_9_gram293_run24 : Option (Grid 11) := box17503_9_gram293_run24Rows.map Grid.ofRows
private theorem box17503_9_gram293_run24_eq : (box17503_9_gram293_run16.bind (run row17503Orientation.signs 6 0x8094409390a2905292a1a251)) = box17503_9_gram293_run24 := by decide +kernel

private theorem box17503_9_gram293_run : box17503_9_gram292_left.bind (run row17503Orientation.signs 30 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031a98051a8938490844381403121a0512050a8918484a190a140a14381a0818031) = box17503_9_gram293_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031a98051a8938490844381403121a0512050a8918484a190a140a14381a0818031 box17503_9_gram293_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031a98051a8938490844381403121a05120 box17503_9_gram293_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031 box17503_9_gram293_run16_eq (box17503_9_gram293_run24_eq)))

def box17503_9_gram293 : Tree 11 := .close 30 0x8094409390a2905292a1a25121a0a9809276908497a172a1a2514031a98051a8938490844381403121a0512050a8918484a190a140a14381a0818031
private theorem box17503_9_gram293_checked : box17503_9_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram292_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram293_run (by decide +kernel)

private def box17503_9_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram292_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031))).map Grid.toRows)
private def box17503_9_gram294_run0 : Option (Grid 11) := box17503_9_gram294_run0Rows.map Grid.ofRows
private theorem box17503_9_gram294_run0_eq : (box17503_9_gram292_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031)) = box17503_9_gram294_run0 := by decide +kernel

private def box17503_9_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram294_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8a251a941a041403121a0))).map Grid.toRows)
private def box17503_9_gram294_run8 : Option (Grid 11) := box17503_9_gram294_run8Rows.map Grid.ofRows
private theorem box17503_9_gram294_run8_eq : (box17503_9_gram294_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8a251a941a041403121a0)) = box17503_9_gram294_run8 := by decide +kernel

private def box17503_9_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram294_run8.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1))).map Grid.toRows)
private def box17503_9_gram294_run16 : Option (Grid 11) := box17503_9_gram294_run16Rows.map Grid.ofRows
private theorem box17503_9_gram294_run16_eq : (box17503_9_gram294_run8.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1)) = box17503_9_gram294_run16 := by decide +kernel

private theorem box17503_9_gram294_run : box17503_9_gram292_right.bind (run row17503Orientation.signs 21 0xa21021a9927697a172a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031) = box17503_9_gram294_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a9927697a172a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031 box17503_9_gram294_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a172a1a25121a051a8a251a941a041403121a0 box17503_9_gram294_run8_eq (box17503_9_gram294_run16_eq))

def box17503_9_gram294 : Tree 11 := .close 21 0xa21021a9927697a172a1a25121a051a8a251a941a041403121a0512091a851a850a84381a08184318031
private theorem box17503_9_gram294_checked : box17503_9_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram292_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram294_run (by decide +kernel)

def box17503_9_gram292 : Tree 11 := .split 1 0xa941 1 8 (186321595754437) box17503_9_gram293 box17503_9_gram294
private theorem box17503_9_gram292_checked : box17503_9_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram288_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram292_run box17503_9_gram292_left_eq box17503_9_gram292_right_eq box17503_9_gram293_checked box17503_9_gram294_checked

def box17503_9_gram288 : Tree 11 := .split 8 0xa04140314381904191a884a140a1a081 8 10 (-135645544046629) box17503_9_gram289 box17503_9_gram292
private theorem box17503_9_gram288_checked : box17503_9_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram280_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram288_run box17503_9_gram288_left_eq box17503_9_gram288_right_eq box17503_9_gram289_checked box17503_9_gram292_checked

def box17503_9_gram280 : Tree 11 := .split 3 0xa08184318031 1 10 (60200535394214) box17503_9_gram281 box17503_9_gram288
private theorem box17503_9_gram280_checked : box17503_9_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram270_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram280_run box17503_9_gram280_left_eq box17503_9_gram280_right_eq box17503_9_gram281_checked box17503_9_gram288_checked

def box17503_9_gram270 : Tree 11 := .split 1 0xa285 1 8 (174126806918569) box17503_9_gram271 box17503_9_gram280
private theorem box17503_9_gram270_checked : box17503_9_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram269_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram270_run box17503_9_gram270_left_eq box17503_9_gram270_right_eq box17503_9_gram271_checked box17503_9_gram280_checked

private theorem box17503_9_gram295_run : box17503_9_gram269_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram269_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram269_right

private def box17503_9_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram269_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram295_left : Option (Grid 11) := box17503_9_gram295_leftRows.map Grid.ofRows
private theorem box17503_9_gram295_left_eq : splitChild? row17503Orientation.signs box17503_9_gram269_right 0 0 1 8 (174126806918569) false = box17503_9_gram295_left := by decide +kernel

private def box17503_9_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram269_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram295_right : Option (Grid 11) := box17503_9_gram295_rightRows.map Grid.ofRows
private theorem box17503_9_gram295_right_eq : splitChild? row17503Orientation.signs box17503_9_gram269_right 0 0 1 8 (174126806918569) true = box17503_9_gram295_right := by decide +kernel

private def box17503_9_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram295_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031))).map Grid.toRows)
private def box17503_9_gram296_run0 : Option (Grid 11) := box17503_9_gram296_run0Rows.map Grid.ofRows
private theorem box17503_9_gram296_run0_eq : (box17503_9_gram295_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031)) = box17503_9_gram296_run0 := by decide +kernel

private theorem box17503_9_gram296_run : box17503_9_gram295_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031) = box17503_9_gram296_run0 :=
  box17503_9_gram296_run0_eq

private def box17503_9_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram296_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram296_left : Option (Grid 11) := box17503_9_gram296_leftRows.map Grid.ofRows
private theorem box17503_9_gram296_left_eq : splitChild? row17503Orientation.signs box17503_9_gram296_run0 0 0 1 10 (60200535394214) false = box17503_9_gram296_left := by decide +kernel

private def box17503_9_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram296_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram296_right : Option (Grid 11) := box17503_9_gram296_rightRows.map Grid.ofRows
private theorem box17503_9_gram296_right_eq : splitChild? row17503Orientation.signs box17503_9_gram296_run0 0 0 1 10 (60200535394214) true = box17503_9_gram296_right := by decide +kernel

private def box17503_9_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram296_left.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a285728591a4a97475a174a19781748182a05187a087508787a175a1a25151a870a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram297_run0 : Option (Grid 11) := box17503_9_gram297_run0Rows.map Grid.ofRows
private theorem box17503_9_gram297_run0_eq : (box17503_9_gram296_left.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a285728591a4a97475a174a19781748182a05187a087508787a175a1a25151a870a8918487a384a1a381a081)) = box17503_9_gram297_run0 := by decide +kernel

private def box17503_9_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram297_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a285728591a4a97475a174a19781748182a05187a087508787a175a1))).map Grid.toRows)
private def box17503_9_gram297_run8 : Option (Grid 11) := box17503_9_gram297_run8Rows.map Grid.ofRows
private theorem box17503_9_gram297_run8_eq : (box17503_9_gram297_run0.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a285728591a4a97475a174a19781748182a05187a087508787a175a1)) = box17503_9_gram297_run8 := by decide +kernel

private def box17503_9_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram297_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a285728591a4a97475a174a1))).map Grid.toRows)
private def box17503_9_gram297_run16 : Option (Grid 11) := box17503_9_gram297_run16Rows.map Grid.ofRows
private theorem box17503_9_gram297_run16_eq : (box17503_9_gram297_run8.bind (run row17503Orientation.signs 8 0xa291a251a92121a0512021a99276a285728591a4a97475a174a1)) = box17503_9_gram297_run16 := by decide +kernel

private def box17503_9_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram297_run16.bind (run row17503Orientation.signs 5 0xa291a251a92121a05120))).map Grid.toRows)
private def box17503_9_gram297_run24 : Option (Grid 11) := box17503_9_gram297_run24Rows.map Grid.ofRows
private theorem box17503_9_gram297_run24_eq : (box17503_9_gram297_run16.bind (run row17503Orientation.signs 5 0xa291a251a92121a05120)) = box17503_9_gram297_run24 := by decide +kernel

private theorem box17503_9_gram297_run : box17503_9_gram296_left.bind (run row17503Orientation.signs 29 0xa291a251a92121a0512021a99276a285728591a4a97475a174a19781748182a05187a087508787a175a1a25151a870a8918487a384a1a381a081) = box17503_9_gram297_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa291a251a92121a0512021a99276a285728591a4a97475a174a19781748182a05187a087508787a175a1a25151a870a8918487a384a1a381a081 box17503_9_gram297_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a251a92121a0512021a99276a285728591a4a97475a174a19781748182a05187a087508787a175a1 box17503_9_gram297_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a251a92121a0512021a99276a285728591a4a97475a174a1 box17503_9_gram297_run16_eq (box17503_9_gram297_run24_eq)))

def box17503_9_gram297 : Tree 11 := .close 29 0xa291a251a92121a0512021a99276a285728591a4a97475a174a19781748182a05187a087508787a175a1a25151a870a8918487a384a1a381a081
private theorem box17503_9_gram297_checked : box17503_9_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram296_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram297_run (by decide +kernel)

private def box17503_9_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram296_right.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a17481a25151a85187a087708387a175a14381408175a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_9_gram298_run0 : Option (Grid 11) := box17503_9_gram298_run0Rows.map Grid.ofRows
private theorem box17503_9_gram298_run0_eq : (box17503_9_gram296_right.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a17481a25151a85187a087708387a175a14381408175a887a384a1a381a081a371)) = box17503_9_gram298_run0 := by decide +kernel

private def box17503_9_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram298_run0.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a17481a25151a85187a087708387a175a1))).map Grid.toRows)
private def box17503_9_gram298_run8 : Option (Grid 11) := box17503_9_gram298_run8Rows.map Grid.ofRows
private theorem box17503_9_gram298_run8_eq : (box17503_9_gram298_run0.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a17481a25151a85187a087708387a175a1)) = box17503_9_gram298_run8 := by decide +kernel

private def box17503_9_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram298_run8.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a1))).map Grid.toRows)
private def box17503_9_gram298_run16 : Option (Grid 11) := box17503_9_gram298_run16Rows.map Grid.ofRows
private theorem box17503_9_gram298_run16_eq : (box17503_9_gram298_run8.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a1)) = box17503_9_gram298_run16 := by decide +kernel

private def box17503_9_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram298_run16.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a1))).map Grid.toRows)
private def box17503_9_gram298_run24 : Option (Grid 11) := box17503_9_gram298_run24Rows.map Grid.ofRows
private theorem box17503_9_gram298_run24_eq : (box17503_9_gram298_run16.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a1)) = box17503_9_gram298_run24 := by decide +kernel

private def box17503_9_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram298_run24.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a285))).map Grid.toRows)
private def box17503_9_gram298_run32 : Option (Grid 11) := box17503_9_gram298_run32Rows.map Grid.ofRows
private theorem box17503_9_gram298_run32_eq : (box17503_9_gram298_run24.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a285)) = box17503_9_gram298_run32 := by decide +kernel

private def box17503_9_gram298_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram298_run32.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a04298))).map Grid.toRows)
private def box17503_9_gram298_run40 : Option (Grid 11) := box17503_9_gram298_run40Rows.map Grid.ofRows
private theorem box17503_9_gram298_run40_eq : (box17503_9_gram298_run32.bind (run row17503Orientation.signs 8 0x8194918491a28492a94292a142a1a94182a021a04298)) = box17503_9_gram298_run40 := by decide +kernel

private def box17503_9_gram298_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram298_run40.bind (run row17503Orientation.signs 3 0x8194918491a2))).map Grid.toRows)
private def box17503_9_gram298_run48 : Option (Grid 11) := box17503_9_gram298_run48Rows.map Grid.ofRows
private theorem box17503_9_gram298_run48_eq : (box17503_9_gram298_run40.bind (run row17503Orientation.signs 3 0x8194918491a2)) = box17503_9_gram298_run48 := by decide +kernel

private theorem box17503_9_gram298_run : box17503_9_gram296_right.bind (run row17503Orientation.signs 51 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a17481a25151a85187a087708387a175a14381408175a887a384a1a381a081a371) = box17503_9_gram298_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a17481a25151a85187a087708387a175a14381408175a887a384a1a381a081a371 box17503_9_gram298_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a17481a25151a85187a087708387a175a1 box17503_9_gram298_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a1 box17503_9_gram298_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a1 box17503_9_gram298_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a285 box17503_9_gram298_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x8194918491a28492a94292a142a1a94182a021a04298 box17503_9_gram298_run40_eq (box17503_9_gram298_run48_eq))))))

def box17503_9_gram298 : Tree 11 := .close 51 0x8194918491a28492a94292a142a1a94182a021a042989276a28591a2725182a021a09276a2857251425182a021a0a9805187a28575a154a1904182a0518797a4904375a174a17481a25151a85187a087708387a175a14381408175a887a384a1a381a081a371
private theorem box17503_9_gram298_checked : box17503_9_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram296_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram298_run (by decide +kernel)

def box17503_9_gram296 : Tree 11 := .split 5 0x518353a8a083a3818031 1 10 (60200535394214) box17503_9_gram297 box17503_9_gram298
private theorem box17503_9_gram296_checked : box17503_9_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram295_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram296_run box17503_9_gram296_left_eq box17503_9_gram296_right_eq box17503_9_gram297_checked box17503_9_gram298_checked

private def box17503_9_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram295_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_9_gram299_run0 : Option (Grid 11) := box17503_9_gram299_run0Rows.map Grid.ofRows
private theorem box17503_9_gram299_run0_eq : (box17503_9_gram295_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_9_gram299_run0 := by decide +kernel

private theorem box17503_9_gram299_run : box17503_9_gram295_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_9_gram299_run0 :=
  box17503_9_gram299_run0_eq

private def box17503_9_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram299_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram299_left : Option (Grid 11) := box17503_9_gram299_leftRows.map Grid.ofRows
private theorem box17503_9_gram299_left_eq : splitChild? row17503Orientation.signs box17503_9_gram299_run0 0 0 1 10 (60200535394214) false = box17503_9_gram299_left := by decide +kernel

private def box17503_9_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram299_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram299_right : Option (Grid 11) := box17503_9_gram299_rightRows.map Grid.ofRows
private theorem box17503_9_gram299_right_eq : splitChild? row17503Orientation.signs box17503_9_gram299_run0 0 0 1 10 (60200535394214) true = box17503_9_gram299_right := by decide +kernel

private def box17503_9_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram299_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_9_gram300_run0 : Option (Grid 11) := box17503_9_gram300_run0Rows.map Grid.ofRows
private theorem box17503_9_gram300_run0_eq : (box17503_9_gram299_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_9_gram300_run0 := by decide +kernel

private theorem box17503_9_gram300_run : box17503_9_gram299_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_9_gram300_run0 :=
  box17503_9_gram300_run0_eq

private def box17503_9_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram300_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram300_left : Option (Grid 11) := box17503_9_gram300_leftRows.map Grid.ofRows
private theorem box17503_9_gram300_left_eq : splitChild? row17503Orientation.signs box17503_9_gram300_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram300_left := by decide +kernel

private def box17503_9_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram300_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram300_right : Option (Grid 11) := box17503_9_gram300_rightRows.map Grid.ofRows
private theorem box17503_9_gram300_right_eq : splitChild? row17503Orientation.signs box17503_9_gram300_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram300_right := by decide +kernel

private def box17503_9_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram300_left.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_9_gram301_run0 : Option (Grid 11) := box17503_9_gram301_run0Rows.map Grid.ofRows
private theorem box17503_9_gram301_run0_eq : (box17503_9_gram300_left.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_9_gram301_run0 := by decide +kernel

private theorem box17503_9_gram301_run : box17503_9_gram300_left.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_9_gram301_run0 :=
  box17503_9_gram301_run0_eq

private def box17503_9_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram301_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram301_left : Option (Grid 11) := box17503_9_gram301_leftRows.map Grid.ofRows
private theorem box17503_9_gram301_left_eq : splitChild? row17503Orientation.signs box17503_9_gram301_run0 0 0 1 8 (186321595754437) false = box17503_9_gram301_left := by decide +kernel

private def box17503_9_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram301_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram301_right : Option (Grid 11) := box17503_9_gram301_rightRows.map Grid.ofRows
private theorem box17503_9_gram301_right_eq : splitChild? row17503Orientation.signs box17503_9_gram301_run0 0 0 1 8 (186321595754437) true = box17503_9_gram301_right := by decide +kernel

private def box17503_9_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram301_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_9_gram302_run0 : Option (Grid 11) := box17503_9_gram302_run0Rows.map Grid.ofRows
private theorem box17503_9_gram302_run0_eq : (box17503_9_gram301_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031)) = box17503_9_gram302_run0 := by decide +kernel

private def box17503_9_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram302_run0.bind (run row17503Orientation.signs 5 0x512021a9927697a172a1))).map Grid.toRows)
private def box17503_9_gram302_run8 : Option (Grid 11) := box17503_9_gram302_run8Rows.map Grid.ofRows
private theorem box17503_9_gram302_run8_eq : (box17503_9_gram302_run0.bind (run row17503Orientation.signs 5 0x512021a9927697a172a1)) = box17503_9_gram302_run8 := by decide +kernel

private theorem box17503_9_gram302_run : box17503_9_gram301_left.bind (run row17503Orientation.signs 13 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031) = box17503_9_gram302_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031 box17503_9_gram302_run0_eq (box17503_9_gram302_run8_eq)

def box17503_9_gram302 : Tree 11 := .close 13 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031
private theorem box17503_9_gram302_checked : box17503_9_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram301_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram302_run (by decide +kernel)

private def box17503_9_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram301_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276938497a172a190a1a251a94190414031215051a850a8918484a14381a0818031))).map Grid.toRows)
private def box17503_9_gram303_run0 : Option (Grid 11) := box17503_9_gram303_run0Rows.map Grid.ofRows
private theorem box17503_9_gram303_run0_eq : (box17503_9_gram301_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276938497a172a190a1a251a94190414031215051a850a8918484a14381a0818031)) = box17503_9_gram303_run0 := by decide +kernel

private def box17503_9_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram303_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276938497a172a190a1a251a94190414031))).map Grid.toRows)
private def box17503_9_gram303_run8 : Option (Grid 11) := box17503_9_gram303_run8Rows.map Grid.ofRows
private theorem box17503_9_gram303_run8_eq : (box17503_9_gram303_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276938497a172a190a1a251a94190414031)) = box17503_9_gram303_run8 := by decide +kernel

private def box17503_9_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram303_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276))).map Grid.toRows)
private def box17503_9_gram303_run16 : Option (Grid 11) := box17503_9_gram303_run16Rows.map Grid.ofRows
private theorem box17503_9_gram303_run16_eq : (box17503_9_gram303_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276)) = box17503_9_gram303_run16 := by decide +kernel

private theorem box17503_9_gram303_run : box17503_9_gram301_right.bind (run row17503Orientation.signs 24 0x8094409390a2905292a1a25121a09276938497a172a190a1a251a94190414031215051a850a8918484a14381a0818031) = box17503_9_gram303_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094409390a2905292a1a25121a09276938497a172a190a1a251a94190414031215051a850a8918484a14381a0818031 box17503_9_gram303_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094409390a2905292a1a25121a09276938497a172a190a1a251a94190414031 box17503_9_gram303_run8_eq (box17503_9_gram303_run16_eq))

def box17503_9_gram303 : Tree 11 := .close 24 0x8094409390a2905292a1a25121a09276938497a172a190a1a251a94190414031215051a850a8918484a14381a0818031
private theorem box17503_9_gram303_checked : box17503_9_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram301_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram303_run (by decide +kernel)

def box17503_9_gram301 : Tree 11 := .split 3 0x518353a8a381 1 8 (186321595754437) box17503_9_gram302 box17503_9_gram303
private theorem box17503_9_gram301_checked : box17503_9_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram300_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram301_run box17503_9_gram301_left_eq box17503_9_gram301_right_eq box17503_9_gram302_checked box17503_9_gram303_checked

private def box17503_9_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram300_right.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a08797a4708387a174a17451875375a154a1a25151a8518353a8a98484a1a381a081))).map Grid.toRows)
private def box17503_9_gram304_run0 : Option (Grid 11) := box17503_9_gram304_run0Rows.map Grid.ofRows
private theorem box17503_9_gram304_run0_eq : (box17503_9_gram300_right.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a08797a4708387a174a17451875375a154a1a25151a8518353a8a98484a1a381a081)) = box17503_9_gram304_run0 := by decide +kernel

private def box17503_9_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram304_run0.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a08797a4708387a174a17451875375a154a1))).map Grid.toRows)
private def box17503_9_gram304_run8 : Option (Grid 11) := box17503_9_gram304_run8Rows.map Grid.ofRows
private theorem box17503_9_gram304_run8_eq : (box17503_9_gram304_run0.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a08797a4708387a174a17451875375a154a1)) = box17503_9_gram304_run8 := by decide +kernel

private def box17503_9_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram304_run8.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a087))).map Grid.toRows)
private def box17503_9_gram304_run16 : Option (Grid 11) := box17503_9_gram304_run16Rows.map Grid.ofRows
private theorem box17503_9_gram304_run16_eq : (box17503_9_gram304_run8.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a087)) = box17503_9_gram304_run16 := by decide +kernel

private def box17503_9_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram304_run16.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a0))).map Grid.toRows)
private def box17503_9_gram304_run24 : Option (Grid 11) := box17503_9_gram304_run24Rows.map Grid.ofRows
private theorem box17503_9_gram304_run24_eq : (box17503_9_gram304_run16.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a0)) = box17503_9_gram304_run24 := by decide +kernel

private def box17503_9_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram304_run24.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a09276))).map Grid.toRows)
private def box17503_9_gram304_run32 : Option (Grid 11) := box17503_9_gram304_run32Rows.map Grid.ofRows
private theorem box17503_9_gram304_run32_eq : (box17503_9_gram304_run24.bind (run row17503Orientation.signs 8 0x512021a99276a285a974976297a192a1a2517251a94182a021a09276)) = box17503_9_gram304_run32 := by decide +kernel

private def box17503_9_gram304_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram304_run32.bind (run row17503Orientation.signs 6 0x512021a99276a285a9749762))).map Grid.toRows)
private def box17503_9_gram304_run40 : Option (Grid 11) := box17503_9_gram304_run40Rows.map Grid.ofRows
private theorem box17503_9_gram304_run40_eq : (box17503_9_gram304_run32.bind (run row17503Orientation.signs 6 0x512021a99276a285a9749762)) = box17503_9_gram304_run40 := by decide +kernel

private theorem box17503_9_gram304_run : box17503_9_gram300_right.bind (run row17503Orientation.signs 46 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a08797a4708387a174a17451875375a154a1a25151a8518353a8a98484a1a381a081) = box17503_9_gram304_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a08797a4708387a174a17451875375a154a1a25151a8518353a8a98484a1a381a081 box17503_9_gram304_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a08797a4708387a174a17451875375a154a1 box17503_9_gram304_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a087 box17503_9_gram304_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a0 box17503_9_gram304_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a99276a285a974976297a192a1a2517251a94182a021a09276 box17503_9_gram304_run32_eq (box17503_9_gram304_run40_eq)))))

def box17503_9_gram304 : Tree 11 := .close 46 0x512021a99276a285a974976297a192a1a2517251a94182a021a0927691a2a251725121a09276a285725182a021a0a25121a0a25121a050a85187a08797a4708387a174a17451875375a154a1a25151a8518353a8a98484a1a381a081
private theorem box17503_9_gram304_checked : box17503_9_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram300_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram304_run (by decide +kernel)

def box17503_9_gram300 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-110497207829158) box17503_9_gram301 box17503_9_gram304
private theorem box17503_9_gram300_checked : box17503_9_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram299_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram300_run box17503_9_gram300_left_eq box17503_9_gram300_right_eq box17503_9_gram301_checked box17503_9_gram304_checked

private def box17503_9_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram299_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_9_gram305_run0 : Option (Grid 11) := box17503_9_gram305_run0Rows.map Grid.ofRows
private theorem box17503_9_gram305_run0_eq : (box17503_9_gram299_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_9_gram305_run0 := by decide +kernel

private theorem box17503_9_gram305_run : box17503_9_gram299_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_9_gram305_run0 :=
  box17503_9_gram305_run0_eq

private def box17503_9_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram305_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram305_left : Option (Grid 11) := box17503_9_gram305_leftRows.map Grid.ofRows
private theorem box17503_9_gram305_left_eq : splitChild? row17503Orientation.signs box17503_9_gram305_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram305_left := by decide +kernel

private def box17503_9_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram305_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram305_right : Option (Grid 11) := box17503_9_gram305_rightRows.map Grid.ofRows
private theorem box17503_9_gram305_right_eq : splitChild? row17503Orientation.signs box17503_9_gram305_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram305_right := by decide +kernel

private def box17503_9_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram305_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_9_gram306_run0 : Option (Grid 11) := box17503_9_gram306_run0Rows.map Grid.ofRows
private theorem box17503_9_gram306_run0_eq : (box17503_9_gram305_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_9_gram306_run0 := by decide +kernel

private theorem box17503_9_gram306_run : box17503_9_gram305_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_9_gram306_run0 :=
  box17503_9_gram306_run0_eq

private def box17503_9_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram306_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram306_left : Option (Grid 11) := box17503_9_gram306_leftRows.map Grid.ofRows
private theorem box17503_9_gram306_left_eq : splitChild? row17503Orientation.signs box17503_9_gram306_run0 0 0 1 8 (186321595754437) false = box17503_9_gram306_left := by decide +kernel

private def box17503_9_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram306_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram306_right : Option (Grid 11) := box17503_9_gram306_rightRows.map Grid.ofRows
private theorem box17503_9_gram306_right_eq : splitChild? row17503Orientation.signs box17503_9_gram306_run0 0 0 1 8 (186321595754437) true = box17503_9_gram306_right := by decide +kernel

private def box17503_9_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram306_left.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a8938490845183904387a190a14381a941904153a850a8918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram307_run0 : Option (Grid 11) := box17503_9_gram307_run0Rows.map Grid.ofRows
private theorem box17503_9_gram307_run0_eq : (box17503_9_gram306_left.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a8938490845183904387a190a14381a941904153a850a8918487a384a140a1a381a0818031)) = box17503_9_gram307_run0 := by decide +kernel

private def box17503_9_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram307_run0.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a8938490845183904387a190a14381a941904153a8))).map Grid.toRows)
private def box17503_9_gram307_run8 : Option (Grid 11) := box17503_9_gram307_run8Rows.map Grid.ofRows
private theorem box17503_9_gram307_run8_eq : (box17503_9_gram307_run0.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a8938490845183904387a190a14381a941904153a8)) = box17503_9_gram307_run8 := by decide +kernel

private def box17503_9_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram307_run8.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a893849084))).map Grid.toRows)
private def box17503_9_gram307_run16 : Option (Grid 11) := box17503_9_gram307_run16Rows.map Grid.ofRows
private theorem box17503_9_gram307_run16_eq : (box17503_9_gram307_run8.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a893849084)) = box17503_9_gram307_run16 := by decide +kernel

private def box17503_9_gram307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram307_run16.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a09276954397a1))).map Grid.toRows)
private def box17503_9_gram307_run24 : Option (Grid 11) := box17503_9_gram307_run24Rows.map Grid.ofRows
private theorem box17503_9_gram307_run24_eq : (box17503_9_gram307_run16.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a09276954397a1)) = box17503_9_gram307_run24 := by decide +kernel

private def box17503_9_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram307_run24.bind (run row17503Orientation.signs 2 0x50a2a092))).map Grid.toRows)
private def box17503_9_gram307_run32 : Option (Grid 11) := box17503_9_gram307_run32Rows.map Grid.ofRows
private theorem box17503_9_gram307_run32_eq : (box17503_9_gram307_run24.bind (run row17503Orientation.signs 2 0x50a2a092)) = box17503_9_gram307_run32 := by decide +kernel

private theorem box17503_9_gram307_run : box17503_9_gram306_left.bind (run row17503Orientation.signs 34 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a8938490845183904387a190a14381a941904153a850a8918487a384a140a1a381a0818031) = box17503_9_gram307_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a8938490845183904387a190a14381a941904153a850a8918487a384a140a1a381a0818031 box17503_9_gram307_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a8938490845183904387a190a14381a941904153a8 box17503_9_gram307_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a893849084 box17503_9_gram307_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x50a2a0925092905292a1a25121a09276954397a1 box17503_9_gram307_run24_eq (box17503_9_gram307_run32_eq))))

def box17503_9_gram307 : Tree 11 := .close 34 0x50a2a0925092905292a1a25121a09276954397a154a1a2517251a98075a851a8938490845183904387a190a14381a941904153a850a8918487a384a140a1a381a0818031
private theorem box17503_9_gram307_checked : box17503_9_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram306_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram307_run (by decide +kernel)

private def box17503_9_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram306_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25151a897a1a941512091a850a8a0818031))).map Grid.toRows)
private def box17503_9_gram308_run0 : Option (Grid 11) := box17503_9_gram308_run0Rows.map Grid.ofRows
private theorem box17503_9_gram308_run0_eq : (box17503_9_gram306_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25151a897a1a941512091a850a8a0818031)) = box17503_9_gram308_run0 := by decide +kernel

private def box17503_9_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram308_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a251))).map Grid.toRows)
private def box17503_9_gram308_run8 : Option (Grid 11) := box17503_9_gram308_run8Rows.map Grid.ofRows
private theorem box17503_9_gram308_run8_eq : (box17503_9_gram308_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a251)) = box17503_9_gram308_run8 := by decide +kernel

private theorem box17503_9_gram308_run : box17503_9_gram306_right.bind (run row17503Orientation.signs 16 0xa21021a99276a251725121a075a1a25151a897a1a941512091a850a8a0818031) = box17503_9_gram308_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a251725121a075a1a25151a897a1a941512091a850a8a0818031 box17503_9_gram308_run0_eq (box17503_9_gram308_run8_eq)

def box17503_9_gram308 : Tree 11 := .close 16 0xa21021a99276a251725121a075a1a25151a897a1a941512091a850a8a0818031
private theorem box17503_9_gram308_checked : box17503_9_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram306_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram308_run (by decide +kernel)

def box17503_9_gram306 : Tree 11 := .split 3 0xa04140314381 1 8 (186321595754437) box17503_9_gram307 box17503_9_gram308
private theorem box17503_9_gram306_checked : box17503_9_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram305_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram306_run box17503_9_gram306_left_eq box17503_9_gram306_right_eq box17503_9_gram307_checked box17503_9_gram308_checked

private def box17503_9_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram305_right.bind (run row17503Orientation.signs 8 0x54a1a04140315183438153a851a8a381))).map Grid.toRows)
private def box17503_9_gram309_run0 : Option (Grid 11) := box17503_9_gram309_run0Rows.map Grid.ofRows
private theorem box17503_9_gram309_run0_eq : (box17503_9_gram305_right.bind (run row17503Orientation.signs 8 0x54a1a04140315183438153a851a8a381)) = box17503_9_gram309_run0 := by decide +kernel

private theorem box17503_9_gram309_run : box17503_9_gram305_right.bind (run row17503Orientation.signs 8 0x54a1a04140315183438153a851a8a381) = box17503_9_gram309_run0 :=
  box17503_9_gram309_run0_eq

private def box17503_9_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram309_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram309_left : Option (Grid 11) := box17503_9_gram309_leftRows.map Grid.ofRows
private theorem box17503_9_gram309_left_eq : splitChild? row17503Orientation.signs box17503_9_gram309_run0 0 0 1 8 (186321595754437) false = box17503_9_gram309_left := by decide +kernel

private def box17503_9_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram309_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram309_right : Option (Grid 11) := box17503_9_gram309_rightRows.map Grid.ofRows
private theorem box17503_9_gram309_right_eq : splitChild? row17503Orientation.signs box17503_9_gram309_run0 0 0 1 8 (186321595754437) true = box17503_9_gram309_right := by decide +kernel

private def box17503_9_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram309_left.bind (run row17503Orientation.signs 8 0x512021a99276a97497a174a172a1a9817481a251215051a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram310_run0 : Option (Grid 11) := box17503_9_gram310_run0Rows.map Grid.ofRows
private theorem box17503_9_gram310_run0_eq : (box17503_9_gram309_left.bind (run row17503Orientation.signs 8 0x512021a99276a97497a174a172a1a9817481a251215051a850a8918487a384a1a381a0818031)) = box17503_9_gram310_run0 := by decide +kernel

private def box17503_9_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram310_run0.bind (run row17503Orientation.signs 8 0x512021a99276a97497a174a172a1a9817481a2512150))).map Grid.toRows)
private def box17503_9_gram310_run8 : Option (Grid 11) := box17503_9_gram310_run8Rows.map Grid.ofRows
private theorem box17503_9_gram310_run8_eq : (box17503_9_gram310_run0.bind (run row17503Orientation.signs 8 0x512021a99276a97497a174a172a1a9817481a2512150)) = box17503_9_gram310_run8 := by decide +kernel

private def box17503_9_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram310_run8.bind (run row17503Orientation.signs 3 0x512021a99276))).map Grid.toRows)
private def box17503_9_gram310_run16 : Option (Grid 11) := box17503_9_gram310_run16Rows.map Grid.ofRows
private theorem box17503_9_gram310_run16_eq : (box17503_9_gram310_run8.bind (run row17503Orientation.signs 3 0x512021a99276)) = box17503_9_gram310_run16 := by decide +kernel

private theorem box17503_9_gram310_run : box17503_9_gram309_left.bind (run row17503Orientation.signs 19 0x512021a99276a97497a174a172a1a9817481a251215051a850a8918487a384a1a381a0818031) = box17503_9_gram310_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x512021a99276a97497a174a172a1a9817481a251215051a850a8918487a384a1a381a0818031 box17503_9_gram310_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a99276a97497a174a172a1a9817481a2512150 box17503_9_gram310_run8_eq (box17503_9_gram310_run16_eq))

def box17503_9_gram310 : Tree 11 := .close 19 0x512021a99276a97497a174a172a1a9817481a251215051a850a8918487a384a1a381a0818031
private theorem box17503_9_gram310_checked : box17503_9_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram309_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram310_run (by decide +kernel)

private def box17503_9_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram309_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a143817451a2519041215075a891a851a850a8918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram311_run0 : Option (Grid 11) := box17503_9_gram311_run0Rows.map Grid.ofRows
private theorem box17503_9_gram311_run0_eq : (box17503_9_gram309_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a143817451a2519041215075a891a851a850a8918487a384a140a1a381a0818031)) = box17503_9_gram311_run0 := by decide +kernel

private def box17503_9_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram311_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a143817451a2519041215075a891a851a8))).map Grid.toRows)
private def box17503_9_gram311_run8 : Option (Grid 11) := box17503_9_gram311_run8Rows.map Grid.ofRows
private theorem box17503_9_gram311_run8_eq : (box17503_9_gram311_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a143817451a2519041215075a891a851a8)) = box17503_9_gram311_run8 := by decide +kernel

private def box17503_9_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram311_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a1))).map Grid.toRows)
private def box17503_9_gram311_run16 : Option (Grid 11) := box17503_9_gram311_run16Rows.map Grid.ofRows
private theorem box17503_9_gram311_run16_eq : (box17503_9_gram311_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a1)) = box17503_9_gram311_run16 := by decide +kernel

private def box17503_9_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram311_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a142a1a251725182a0))).map Grid.toRows)
private def box17503_9_gram311_run24 : Option (Grid 11) := box17503_9_gram311_run24Rows.map Grid.ofRows
private theorem box17503_9_gram311_run24_eq : (box17503_9_gram311_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a192a142a1a251725182a0)) = box17503_9_gram311_run24 := by decide +kernel

private def box17503_9_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram311_run24.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_9_gram311_run32 : Option (Grid 11) := box17503_9_gram311_run32Rows.map Grid.ofRows
private theorem box17503_9_gram311_run32_eq : (box17503_9_gram311_run24.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_9_gram311_run32 := by decide +kernel

private theorem box17503_9_gram311_run : box17503_9_gram309_right.bind (run row17503Orientation.signs 35 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a143817451a2519041215075a891a851a850a8918487a384a140a1a381a0818031) = box17503_9_gram311_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a143817451a2519041215075a891a851a850a8918487a384a140a1a381a0818031 box17503_9_gram311_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a143817451a2519041215075a891a851a8 box17503_9_gram311_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a1 box17503_9_gram311_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a77296927697a192a142a1a251725182a0 box17503_9_gram311_run24_eq (box17503_9_gram311_run32_eq))))

def box17503_9_gram311 : Tree 11 := .close 35 0x429882a742a77296927697a192a142a1a251725182a042a021a0a9809084904387a175a174a143817451a2519041215075a891a851a850a8918487a384a140a1a381a0818031
private theorem box17503_9_gram311_checked : box17503_9_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram309_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram311_run (by decide +kernel)

def box17503_9_gram309 : Tree 11 := .split 8 0x54a1a04140315183438153a851a8a381 1 8 (186321595754437) box17503_9_gram310 box17503_9_gram311
private theorem box17503_9_gram309_checked : box17503_9_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram305_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram309_run box17503_9_gram309_left_eq box17503_9_gram309_right_eq box17503_9_gram310_checked box17503_9_gram311_checked

def box17503_9_gram305 : Tree 11 := .split 1 0xa371 8 10 (-110497207829158) box17503_9_gram306 box17503_9_gram309
private theorem box17503_9_gram305_checked : box17503_9_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram299_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram305_run box17503_9_gram305_left_eq box17503_9_gram305_right_eq box17503_9_gram306_checked box17503_9_gram309_checked

def box17503_9_gram299 : Tree 11 := .split 2 0x84318031 1 10 (60200535394214) box17503_9_gram300 box17503_9_gram305
private theorem box17503_9_gram299_checked : box17503_9_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram295_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram299_run box17503_9_gram299_left_eq box17503_9_gram299_right_eq box17503_9_gram300_checked box17503_9_gram305_checked

def box17503_9_gram295 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram296 box17503_9_gram299
private theorem box17503_9_gram295_checked : box17503_9_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram269_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram295_run box17503_9_gram295_left_eq box17503_9_gram295_right_eq box17503_9_gram296_checked box17503_9_gram299_checked

def box17503_9_gram269 : Tree 11 := .split 0 0x0 8 10 (-123071375937893) box17503_9_gram270 box17503_9_gram295
theorem box17503_9_gram269_checked : box17503_9_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram268_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram269_run box17503_9_gram269_left_eq box17503_9_gram269_right_eq box17503_9_gram270_checked box17503_9_gram295_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
