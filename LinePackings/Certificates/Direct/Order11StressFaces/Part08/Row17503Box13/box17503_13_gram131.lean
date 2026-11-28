module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram131_run : box17503_13_gram119_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram119_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram119_right

private def box17503_13_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram119_right 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram131_left : Option (Grid 11) := box17503_13_gram131_leftRows.map Grid.ofRows
private theorem box17503_13_gram131_left_eq : splitChild? row17503Orientation.signs box17503_13_gram119_right 0 0 8 10 (-125969007956764) false = box17503_13_gram131_left := by decide +kernel

private def box17503_13_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram119_right 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram131_right : Option (Grid 11) := box17503_13_gram131_rightRows.map Grid.ofRows
private theorem box17503_13_gram131_right_eq : splitChild? row17503Orientation.signs box17503_13_gram119_right 0 0 8 10 (-125969007956764) true = box17503_13_gram131_right := by decide +kernel

private def box17503_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram131_left.bind (run row17503Orientation.signs 3 0x75a8a28584a1))).map Grid.toRows)
private def box17503_13_gram132_run0 : Option (Grid 11) := box17503_13_gram132_run0Rows.map Grid.ofRows
private theorem box17503_13_gram132_run0_eq : (box17503_13_gram131_left.bind (run row17503Orientation.signs 3 0x75a8a28584a1)) = box17503_13_gram132_run0 := by decide +kernel

private theorem box17503_13_gram132_run : box17503_13_gram131_left.bind (run row17503Orientation.signs 3 0x75a8a28584a1) = box17503_13_gram132_run0 :=
  box17503_13_gram132_run0_eq

private def box17503_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram132_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram132_left : Option (Grid 11) := box17503_13_gram132_leftRows.map Grid.ofRows
private theorem box17503_13_gram132_left_eq : splitChild? row17503Orientation.signs box17503_13_gram132_run0 0 0 1 8 (176191523173517) false = box17503_13_gram132_left := by decide +kernel

private def box17503_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram132_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram132_right : Option (Grid 11) := box17503_13_gram132_rightRows.map Grid.ofRows
private theorem box17503_13_gram132_right_eq : splitChild? row17503Orientation.signs box17503_13_gram132_run0 0 0 1 8 (176191523173517) true = box17503_13_gram132_right := by decide +kernel

private def box17503_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram132_left.bind (run row17503Orientation.signs 4 0xa041403143818031))).map Grid.toRows)
private def box17503_13_gram133_run0 : Option (Grid 11) := box17503_13_gram133_run0Rows.map Grid.ofRows
private theorem box17503_13_gram133_run0_eq : (box17503_13_gram132_left.bind (run row17503Orientation.signs 4 0xa041403143818031)) = box17503_13_gram133_run0 := by decide +kernel

private theorem box17503_13_gram133_run : box17503_13_gram132_left.bind (run row17503Orientation.signs 4 0xa041403143818031) = box17503_13_gram133_run0 :=
  box17503_13_gram133_run0_eq

private def box17503_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram133_run0 0 0 1 10 (39324364909651) false).map Grid.toRows)
private def box17503_13_gram133_left : Option (Grid 11) := box17503_13_gram133_leftRows.map Grid.ofRows
private theorem box17503_13_gram133_left_eq : splitChild? row17503Orientation.signs box17503_13_gram133_run0 0 0 1 10 (39324364909651) false = box17503_13_gram133_left := by decide +kernel

private def box17503_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram133_run0 0 0 1 10 (39324364909651) true).map Grid.toRows)
private def box17503_13_gram133_right : Option (Grid 11) := box17503_13_gram133_rightRows.map Grid.ofRows
private theorem box17503_13_gram133_right_eq : splitChild? row17503Orientation.signs box17503_13_gram133_run0 0 0 1 10 (39324364909651) true = box17503_13_gram133_right := by decide +kernel

private def box17503_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram133_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a175a1978151a85187708387a175a1512051a850a8918487a384a1a981a381a081))).map Grid.toRows)
private def box17503_13_gram134_run0 : Option (Grid 11) := box17503_13_gram134_run0Rows.map Grid.ofRows
private theorem box17503_13_gram134_run0_eq : (box17503_13_gram133_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a175a1978151a85187708387a175a1512051a850a8918487a384a1a981a381a081)) = box17503_13_gram134_run0 := by decide +kernel

private def box17503_13_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram134_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a175a1978151a85187708387a175a15120))).map Grid.toRows)
private def box17503_13_gram134_run8 : Option (Grid 11) := box17503_13_gram134_run8Rows.map Grid.ofRows
private theorem box17503_13_gram134_run8_eq : (box17503_13_gram134_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a175a1978151a85187708387a175a15120)) = box17503_13_gram134_run8 := by decide +kernel

private def box17503_13_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram134_run8.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a1))).map Grid.toRows)
private def box17503_13_gram134_run16 : Option (Grid 11) := box17503_13_gram134_run16Rows.map Grid.ofRows
private theorem box17503_13_gram134_run16_eq : (box17503_13_gram134_run8.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a1)) = box17503_13_gram134_run16 := by decide +kernel

private def box17503_13_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram134_run16.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a0))).map Grid.toRows)
private def box17503_13_gram134_run24 : Option (Grid 11) := box17503_13_gram134_run24Rows.map Grid.ofRows
private theorem box17503_13_gram134_run24_eq : (box17503_13_gram134_run16.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a0)) = box17503_13_gram134_run24 := by decide +kernel

private def box17503_13_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram134_run24.bind (run row17503Orientation.signs 7 0x729697a192a172a1a251a941a921))).map Grid.toRows)
private def box17503_13_gram134_run32 : Option (Grid 11) := box17503_13_gram134_run32Rows.map Grid.ofRows
private theorem box17503_13_gram134_run32_eq : (box17503_13_gram134_run24.bind (run row17503Orientation.signs 7 0x729697a192a172a1a251a941a921)) = box17503_13_gram134_run32 := by decide +kernel

private theorem box17503_13_gram134_run : box17503_13_gram133_left.bind (run row17503Orientation.signs 39 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a175a1978151a85187708387a175a1512051a850a8918487a384a1a981a381a081) = box17503_13_gram134_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a175a1978151a85187708387a175a1512051a850a8918487a384a1a981a381a081 box17503_13_gram134_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a175a1978151a85187708387a175a15120 box17503_13_gram134_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a1 box17503_13_gram134_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a0 box17503_13_gram134_run24_eq (box17503_13_gram134_run32_eq))))

def box17503_13_gram134 : Tree 11 := .close 39 0x729697a192a172a1a251a941a92121a09276a28591a272a1a25182a021a05187927675a172a1a2515187a07397a175a1978151a85187708387a175a1512051a850a8918487a384a1a981a381a081
private theorem box17503_13_gram134_checked : box17503_13_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram133_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram134_run (by decide +kernel)

private theorem box17503_13_gram135_run : box17503_13_gram133_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram133_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram133_right

private def box17503_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram133_right 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram135_left : Option (Grid 11) := box17503_13_gram135_leftRows.map Grid.ofRows
private theorem box17503_13_gram135_left_eq : splitChild? row17503Orientation.signs box17503_13_gram133_right 0 0 8 10 (-138346814106351) false = box17503_13_gram135_left := by decide +kernel

private def box17503_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram133_right 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram135_right : Option (Grid 11) := box17503_13_gram135_rightRows.map Grid.ofRows
private theorem box17503_13_gram135_right_eq : splitChild? row17503Orientation.signs box17503_13_gram133_right 0 0 8 10 (-138346814106351) true = box17503_13_gram135_right := by decide +kernel

private def box17503_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram135_left.bind (run row17503Orientation.signs 8 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a09276a285725182a021a075a1a25151a8518397a153a8a984918484a1a381a081))).map Grid.toRows)
private def box17503_13_gram136_run0 : Option (Grid 11) := box17503_13_gram136_run0Rows.map Grid.ofRows
private theorem box17503_13_gram136_run0_eq : (box17503_13_gram135_left.bind (run row17503Orientation.signs 8 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a09276a285725182a021a075a1a25151a8518397a153a8a984918484a1a381a081)) = box17503_13_gram136_run0 := by decide +kernel

private def box17503_13_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram136_run0.bind (run row17503Orientation.signs 8 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a09276a285725182a021a075a1a25151a8))).map Grid.toRows)
private def box17503_13_gram136_run8 : Option (Grid 11) := box17503_13_gram136_run8Rows.map Grid.ofRows
private theorem box17503_13_gram136_run8_eq : (box17503_13_gram136_run0.bind (run row17503Orientation.signs 8 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a09276a285725182a021a075a1a25151a8)) = box17503_13_gram136_run8 := by decide +kernel

private def box17503_13_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram136_run8.bind (run row17503Orientation.signs 8 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a0))).map Grid.toRows)
private def box17503_13_gram136_run16 : Option (Grid 11) := box17503_13_gram136_run16Rows.map Grid.ofRows
private theorem box17503_13_gram136_run16_eq : (box17503_13_gram136_run8.bind (run row17503Orientation.signs 8 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a0)) = box17503_13_gram136_run16 := by decide +kernel

private def box17503_13_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram136_run16.bind (run row17503Orientation.signs 5 0x91a491a2a941a92121a0))).map Grid.toRows)
private def box17503_13_gram136_run24 : Option (Grid 11) := box17503_13_gram136_run24Rows.map Grid.ofRows
private theorem box17503_13_gram136_run24_eq : (box17503_13_gram136_run16.bind (run row17503Orientation.signs 5 0x91a491a2a941a92121a0)) = box17503_13_gram136_run24 := by decide +kernel

private theorem box17503_13_gram136_run : box17503_13_gram135_left.bind (run row17503Orientation.signs 29 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a09276a285725182a021a075a1a25151a8518397a153a8a984918484a1a381a081) = box17503_13_gram136_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a09276a285725182a021a075a1a25151a8518397a153a8a984918484a1a381a081 box17503_13_gram136_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a09276a285725182a021a075a1a25151a8 box17503_13_gram136_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a0 box17503_13_gram136_run16_eq (box17503_13_gram136_run24_eq)))

def box17503_13_gram136 : Tree 11 := .close 29 0x91a491a2a941a92121a021a99276a28591a2a251725182a021a09276a285725182a021a075a1a25151a8518397a153a8a984918484a1a381a081
private theorem box17503_13_gram136_checked : box17503_13_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram135_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram136_run (by decide +kernel)

private def box17503_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram135_right.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a19781a25151a8a0879384708387a14381512050a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram137_run0 : Option (Grid 11) := box17503_13_gram137_run0Rows.map Grid.ofRows
private theorem box17503_13_gram137_run0_eq : (box17503_13_gram135_right.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a19781a25151a8a0879384708387a14381512050a8a984918487a384a1a381a081)) = box17503_13_gram137_run0 := by decide +kernel

private def box17503_13_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram137_run0.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a19781a25151a8a0879384708387a14381))).map Grid.toRows)
private def box17503_13_gram137_run8 : Option (Grid 11) := box17503_13_gram137_run8Rows.map Grid.ofRows
private theorem box17503_13_gram137_run8_eq : (box17503_13_gram137_run0.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a19781a25151a8a0879384708387a14381)) = box17503_13_gram137_run8 := by decide +kernel

private def box17503_13_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram137_run8.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a1))).map Grid.toRows)
private def box17503_13_gram137_run16 : Option (Grid 11) := box17503_13_gram137_run16Rows.map Grid.ofRows
private theorem box17503_13_gram137_run16_eq : (box17503_13_gram137_run8.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a1)) = box17503_13_gram137_run16 := by decide +kernel

private def box17503_13_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram137_run16.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a285))).map Grid.toRows)
private def box17503_13_gram137_run24 : Option (Grid 11) := box17503_13_gram137_run24Rows.map Grid.ofRows
private theorem box17503_13_gram137_run24_eq : (box17503_13_gram137_run16.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a285)) = box17503_13_gram137_run24 := by decide +kernel

private def box17503_13_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram137_run24.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1))).map Grid.toRows)
private def box17503_13_gram137_run32 : Option (Grid 11) := box17503_13_gram137_run32Rows.map Grid.ofRows
private theorem box17503_13_gram137_run32_eq : (box17503_13_gram137_run24.bind (run row17503Orientation.signs 8 0x321021a99276a285728532949762a94275a192a142a1)) = box17503_13_gram137_run32 := by decide +kernel

private def box17503_13_gram137_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram137_run32.bind (run row17503Orientation.signs 3 0x321021a99276))).map Grid.toRows)
private def box17503_13_gram137_run40 : Option (Grid 11) := box17503_13_gram137_run40Rows.map Grid.ofRows
private theorem box17503_13_gram137_run40_eq : (box17503_13_gram137_run32.bind (run row17503Orientation.signs 3 0x321021a99276)) = box17503_13_gram137_run40 := by decide +kernel

private theorem box17503_13_gram137_run : box17503_13_gram135_right.bind (run row17503Orientation.signs 43 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a19781a25151a8a0879384708387a14381512050a8a984918487a384a1a381a081) = box17503_13_gram137_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a19781a25151a8a0879384708387a14381512050a8a984918487a384a1a381a081 box17503_13_gram137_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a19781a25151a8a0879384708387a14381 box17503_13_gram137_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a1 box17503_13_gram137_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a285 box17503_13_gram137_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a99276a285728532949762a94275a192a142a1 box17503_13_gram137_run32_eq (box17503_13_gram137_run40_eq)))))

def box17503_13_gram137 : Tree 11 := .close 43 0x321021a99276a285728532949762a94275a192a142a1a251425182a021a021a942989276a28554a1725182a021a0518782a597a175a19781a25151a8a0879384708387a14381512050a8a984918487a384a1a381a081
private theorem box17503_13_gram137_checked : box17503_13_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram135_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram137_run (by decide +kernel)

def box17503_13_gram135 : Tree 11 := .split 0 0x0 8 10 (-138346814106351) box17503_13_gram136 box17503_13_gram137
private theorem box17503_13_gram135_checked : box17503_13_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram133_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram135_run box17503_13_gram135_left_eq box17503_13_gram135_right_eq box17503_13_gram136_checked box17503_13_gram137_checked

def box17503_13_gram133 : Tree 11 := .split 4 0xa041403143818031 1 10 (39324364909651) box17503_13_gram134 box17503_13_gram135
private theorem box17503_13_gram133_checked : box17503_13_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram132_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram133_run box17503_13_gram133_left_eq box17503_13_gram133_right_eq box17503_13_gram134_checked box17503_13_gram135_checked

private def box17503_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram132_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_13_gram138_run0 : Option (Grid 11) := box17503_13_gram138_run0Rows.map Grid.ofRows
private theorem box17503_13_gram138_run0_eq : (box17503_13_gram132_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_13_gram138_run0 := by decide +kernel

private theorem box17503_13_gram138_run : box17503_13_gram132_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_13_gram138_run0 :=
  box17503_13_gram138_run0_eq

private def box17503_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram138_run0 0 0 1 10 (39324364909651) false).map Grid.toRows)
private def box17503_13_gram138_left : Option (Grid 11) := box17503_13_gram138_leftRows.map Grid.ofRows
private theorem box17503_13_gram138_left_eq : splitChild? row17503Orientation.signs box17503_13_gram138_run0 0 0 1 10 (39324364909651) false = box17503_13_gram138_left := by decide +kernel

private def box17503_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram138_run0 0 0 1 10 (39324364909651) true).map Grid.toRows)
private def box17503_13_gram138_right : Option (Grid 11) := box17503_13_gram138_rightRows.map Grid.ofRows
private theorem box17503_13_gram138_right_eq : splitChild? row17503Orientation.signs box17503_13_gram138_run0 0 0 1 10 (39324364909651) true = box17503_13_gram138_right := by decide +kernel

private def box17503_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram138_left.bind (run row17503Orientation.signs 7 0xa041403197a14381a984918484a1))).map Grid.toRows)
private def box17503_13_gram139_run0 : Option (Grid 11) := box17503_13_gram139_run0Rows.map Grid.ofRows
private theorem box17503_13_gram139_run0_eq : (box17503_13_gram138_left.bind (run row17503Orientation.signs 7 0xa041403197a14381a984918484a1)) = box17503_13_gram139_run0 := by decide +kernel

private theorem box17503_13_gram139_run : box17503_13_gram138_left.bind (run row17503Orientation.signs 7 0xa041403197a14381a984918484a1) = box17503_13_gram139_run0 :=
  box17503_13_gram139_run0_eq

private def box17503_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram139_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram139_left : Option (Grid 11) := box17503_13_gram139_leftRows.map Grid.ofRows
private theorem box17503_13_gram139_left_eq : splitChild? row17503Orientation.signs box17503_13_gram139_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram139_left := by decide +kernel

private def box17503_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram139_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram139_right : Option (Grid 11) := box17503_13_gram139_rightRows.map Grid.ofRows
private theorem box17503_13_gram139_right_eq : splitChild? row17503Orientation.signs box17503_13_gram139_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram139_right := by decide +kernel

private def box17503_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram139_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a97296927692a172a1a25121a0a25121a0a251a041403151a897a14381512050a8a984918484a1a081))).map Grid.toRows)
private def box17503_13_gram140_run0 : Option (Grid 11) := box17503_13_gram140_run0Rows.map Grid.ofRows
private theorem box17503_13_gram140_run0_eq : (box17503_13_gram139_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a97296927692a172a1a25121a0a25121a0a251a041403151a897a14381512050a8a984918484a1a081)) = box17503_13_gram140_run0 := by decide +kernel

private def box17503_13_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram140_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a97296927692a172a1a25121a0a25121a0a251a041403151a8))).map Grid.toRows)
private def box17503_13_gram140_run8 : Option (Grid 11) := box17503_13_gram140_run8Rows.map Grid.ofRows
private theorem box17503_13_gram140_run8_eq : (box17503_13_gram140_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a97296927692a172a1a25121a0a25121a0a251a041403151a8)) = box17503_13_gram140_run8 := by decide +kernel

private def box17503_13_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram140_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a97296927692a172a1))).map Grid.toRows)
private def box17503_13_gram140_run16 : Option (Grid 11) := box17503_13_gram140_run16Rows.map Grid.ofRows
private theorem box17503_13_gram140_run16_eq : (box17503_13_gram140_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a97296927692a172a1)) = box17503_13_gram140_run16 := by decide +kernel

private def box17503_13_gram140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram140_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251))).map Grid.toRows)
private def box17503_13_gram140_run24 : Option (Grid 11) := box17503_13_gram140_run24Rows.map Grid.ofRows
private theorem box17503_13_gram140_run24_eq : (box17503_13_gram140_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a251)) = box17503_13_gram140_run24 := by decide +kernel

private theorem box17503_13_gram140_run : box17503_13_gram139_left.bind (run row17503Orientation.signs 29 0x976297a192a172a1a251a92121a0512021a97296927692a172a1a25121a0a25121a0a251a041403151a897a14381512050a8a984918484a1a081) = box17503_13_gram140_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x976297a192a172a1a251a92121a0512021a97296927692a172a1a25121a0a25121a0a251a041403151a897a14381512050a8a984918484a1a081 box17503_13_gram140_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a251a92121a0512021a97296927692a172a1a25121a0a25121a0a251a041403151a8 box17503_13_gram140_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a251a92121a0512021a97296927692a172a1 box17503_13_gram140_run16_eq (box17503_13_gram140_run24_eq)))

def box17503_13_gram140 : Tree 11 := .close 29 0x976297a192a172a1a251a92121a0512021a97296927692a172a1a25121a0a25121a0a251a041403151a897a14381512050a8a984918484a1a081
private theorem box17503_13_gram140_checked : box17503_13_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram139_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram140_run (by decide +kernel)

private def box17503_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram139_right.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a0a25121a0518787a1a25121a087a575a1a25151a8512050a8))).map Grid.toRows)
private def box17503_13_gram141_run0 : Option (Grid 11) := box17503_13_gram141_run0Rows.map Grid.ofRows
private theorem box17503_13_gram141_run0_eq : (box17503_13_gram139_right.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a0a25121a0518787a1a25121a087a575a1a25151a8512050a8)) = box17503_13_gram141_run0 := by decide +kernel

private def box17503_13_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram141_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a0a25121a0518787a1))).map Grid.toRows)
private def box17503_13_gram141_run8 : Option (Grid 11) := box17503_13_gram141_run8Rows.map Grid.ofRows
private theorem box17503_13_gram141_run8_eq : (box17503_13_gram141_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a0a25121a0518787a1)) = box17503_13_gram141_run8 := by decide +kernel

private def box17503_13_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram141_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251))).map Grid.toRows)
private def box17503_13_gram141_run16 : Option (Grid 11) := box17503_13_gram141_run16Rows.map Grid.ofRows
private theorem box17503_13_gram141_run16_eq : (box17503_13_gram141_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251)) = box17503_13_gram141_run16 := by decide +kernel

private def box17503_13_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram141_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276))).map Grid.toRows)
private def box17503_13_gram141_run24 : Option (Grid 11) := box17503_13_gram141_run24Rows.map Grid.ofRows
private theorem box17503_13_gram141_run24_eq : (box17503_13_gram141_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276)) = box17503_13_gram141_run24 := by decide +kernel

private def box17503_13_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram141_run24.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a285))).map Grid.toRows)
private def box17503_13_gram141_run32 : Option (Grid 11) := box17503_13_gram141_run32Rows.map Grid.ofRows
private theorem box17503_13_gram141_run32_eq : (box17503_13_gram141_run24.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a99276a285)) = box17503_13_gram141_run32 := by decide +kernel

private theorem box17503_13_gram141_run : box17503_13_gram139_right.bind (run row17503Orientation.signs 40 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a0a25121a0518787a1a25121a087a575a1a25151a8512050a8) = box17503_13_gram141_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a0a25121a0518787a1a25121a087a575a1a25151a8512050a8 box17503_13_gram141_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a0a25121a0518787a1 box17503_13_gram141_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251 box17503_13_gram141_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276 box17503_13_gram141_run24_eq (box17503_13_gram141_run32_eq))))

def box17503_13_gram141 : Tree 11 := .close 40 0xa291a251a94121a0512021a99276a28591a297a17251a941a92182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a0a25121a0518787a1a25121a087a575a1a25151a8512050a8
private theorem box17503_13_gram141_checked : box17503_13_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram139_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram141_run (by decide +kernel)

def box17503_13_gram139 : Tree 11 := .split 7 0xa041403197a14381a984918484a1 8 10 (-138346814106351) box17503_13_gram140 box17503_13_gram141
private theorem box17503_13_gram139_checked : box17503_13_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram138_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram139_run box17503_13_gram139_left_eq box17503_13_gram139_right_eq box17503_13_gram140_checked box17503_13_gram141_checked

private def box17503_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram138_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081))).map Grid.toRows)
private def box17503_13_gram142_run0 : Option (Grid 11) := box17503_13_gram142_run0Rows.map Grid.ofRows
private theorem box17503_13_gram142_run0_eq : (box17503_13_gram138_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081)) = box17503_13_gram142_run0 := by decide +kernel

private theorem box17503_13_gram142_run : box17503_13_gram138_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a081) = box17503_13_gram142_run0 :=
  box17503_13_gram142_run0_eq

private def box17503_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram142_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram142_left : Option (Grid 11) := box17503_13_gram142_leftRows.map Grid.ofRows
private theorem box17503_13_gram142_left_eq : splitChild? row17503Orientation.signs box17503_13_gram142_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram142_left := by decide +kernel

private def box17503_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram142_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram142_right : Option (Grid 11) := box17503_13_gram142_rightRows.map Grid.ofRows
private theorem box17503_13_gram142_right_eq : splitChild? row17503Orientation.signs box17503_13_gram142_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram142_right := by decide +kernel

private def box17503_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram142_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081))).map Grid.toRows)
private def box17503_13_gram143_run0 : Option (Grid 11) := box17503_13_gram143_run0Rows.map Grid.ofRows
private theorem box17503_13_gram143_run0_eq : (box17503_13_gram142_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081)) = box17503_13_gram143_run0 := by decide +kernel

private theorem box17503_13_gram143_run : box17503_13_gram142_left.bind (run row17503Orientation.signs 5 0x512050a8a285a984a081) = box17503_13_gram143_run0 :=
  box17503_13_gram143_run0_eq

private def box17503_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram143_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram143_left : Option (Grid 11) := box17503_13_gram143_leftRows.map Grid.ofRows
private theorem box17503_13_gram143_left_eq : splitChild? row17503Orientation.signs box17503_13_gram143_run0 0 0 1 8 (188213684013902) false = box17503_13_gram143_left := by decide +kernel

private def box17503_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram143_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram143_right : Option (Grid 11) := box17503_13_gram143_rightRows.map Grid.ofRows
private theorem box17503_13_gram143_right_eq : splitChild? row17503Orientation.signs box17503_13_gram143_run0 0 0 1 8 (188213684013902) true = box17503_13_gram143_right := by decide +kernel

private def box17503_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram143_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031))).map Grid.toRows)
private def box17503_13_gram144_run0 : Option (Grid 11) := box17503_13_gram144_run0Rows.map Grid.ofRows
private theorem box17503_13_gram144_run0_eq : (box17503_13_gram143_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031)) = box17503_13_gram144_run0 := by decide +kernel

private def box17503_13_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram144_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251))).map Grid.toRows)
private def box17503_13_gram144_run8 : Option (Grid 11) := box17503_13_gram144_run8Rows.map Grid.ofRows
private theorem box17503_13_gram144_run8_eq : (box17503_13_gram144_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251)) = box17503_13_gram144_run8 := by decide +kernel

private theorem box17503_13_gram144_run : box17503_13_gram143_left.bind (run row17503Orientation.signs 14 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031) = box17503_13_gram144_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031 box17503_13_gram144_run0_eq (box17503_13_gram144_run8_eq)

def box17503_13_gram144 : Tree 11 := .close 14 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031
private theorem box17503_13_gram144_checked : box17503_13_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram143_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram144_run (by decide +kernel)

private def box17503_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram143_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031))).map Grid.toRows)
private def box17503_13_gram145_run0 : Option (Grid 11) := box17503_13_gram145_run0Rows.map Grid.ofRows
private theorem box17503_13_gram145_run0_eq : (box17503_13_gram143_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031)) = box17503_13_gram145_run0 := by decide +kernel

private def box17503_13_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram145_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_13_gram145_run8 : Option (Grid 11) := box17503_13_gram145_run8Rows.map Grid.ofRows
private theorem box17503_13_gram145_run8_eq : (box17503_13_gram145_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_13_gram145_run8 := by decide +kernel

private theorem box17503_13_gram145_run : box17503_13_gram143_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031) = box17503_13_gram145_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031 box17503_13_gram145_run0_eq (box17503_13_gram145_run8_eq)

def box17503_13_gram145 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031
private theorem box17503_13_gram145_checked : box17503_13_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram143_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram145_run (by decide +kernel)

def box17503_13_gram143 : Tree 11 := .split 5 0x512050a8a285a984a081 1 8 (188213684013902) box17503_13_gram144 box17503_13_gram145
private theorem box17503_13_gram143_checked : box17503_13_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram142_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram143_run box17503_13_gram143_left_eq box17503_13_gram143_right_eq box17503_13_gram144_checked box17503_13_gram145_checked

private def box17503_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram142_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_13_gram146_run0 : Option (Grid 11) := box17503_13_gram146_run0Rows.map Grid.ofRows
private theorem box17503_13_gram146_run0_eq : (box17503_13_gram142_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_13_gram146_run0 := by decide +kernel

private theorem box17503_13_gram146_run : box17503_13_gram142_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_13_gram146_run0 :=
  box17503_13_gram146_run0_eq

private def box17503_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram146_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram146_left : Option (Grid 11) := box17503_13_gram146_leftRows.map Grid.ofRows
private theorem box17503_13_gram146_left_eq : splitChild? row17503Orientation.signs box17503_13_gram146_run0 0 0 1 8 (188213684013902) false = box17503_13_gram146_left := by decide +kernel

private def box17503_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram146_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram146_right : Option (Grid 11) := box17503_13_gram146_rightRows.map Grid.ofRows
private theorem box17503_13_gram146_right_eq : splitChild? row17503Orientation.signs box17503_13_gram146_run0 0 0 1 8 (188213684013902) true = box17503_13_gram146_right := by decide +kernel

private def box17503_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram146_left.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251403121a0a98092769384908497a172a190a14381a2514031215051a850a8a984918484a14381a0818031))).map Grid.toRows)
private def box17503_13_gram147_run0 : Option (Grid 11) := box17503_13_gram147_run0Rows.map Grid.ofRows
private theorem box17503_13_gram147_run0_eq : (box17503_13_gram146_left.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251403121a0a98092769384908497a172a190a14381a2514031215051a850a8a984918484a14381a0818031)) = box17503_13_gram147_run0 := by decide +kernel

private def box17503_13_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram147_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251403121a0a98092769384908497a172a190a14381a25140312150))).map Grid.toRows)
private def box17503_13_gram147_run8 : Option (Grid 11) := box17503_13_gram147_run8Rows.map Grid.ofRows
private theorem box17503_13_gram147_run8_eq : (box17503_13_gram147_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251403121a0a98092769384908497a172a190a14381a25140312150)) = box17503_13_gram147_run8 := by decide +kernel

private def box17503_13_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram147_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251403121a0a98092769384))).map Grid.toRows)
private def box17503_13_gram147_run16 : Option (Grid 11) := box17503_13_gram147_run16Rows.map Grid.ofRows
private theorem box17503_13_gram147_run16_eq : (box17503_13_gram147_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251403121a0a98092769384)) = box17503_13_gram147_run16 := by decide +kernel

private def box17503_13_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram147_run16.bind (run row17503Orientation.signs 4 0x8094409390a2a092))).map Grid.toRows)
private def box17503_13_gram147_run24 : Option (Grid 11) := box17503_13_gram147_run24Rows.map Grid.ofRows
private theorem box17503_13_gram147_run24_eq : (box17503_13_gram147_run16.bind (run row17503Orientation.signs 4 0x8094409390a2a092)) = box17503_13_gram147_run24 := by decide +kernel

private theorem box17503_13_gram147_run : box17503_13_gram146_left.bind (run row17503Orientation.signs 28 0x8094409390a2a092905292a1a251403121a0a98092769384908497a172a190a14381a2514031215051a850a8a984918484a14381a0818031) = box17503_13_gram147_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094409390a2a092905292a1a251403121a0a98092769384908497a172a190a14381a2514031215051a850a8a984918484a14381a0818031 box17503_13_gram147_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094409390a2a092905292a1a251403121a0a98092769384908497a172a190a14381a25140312150 box17503_13_gram147_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094409390a2a092905292a1a251403121a0a98092769384 box17503_13_gram147_run16_eq (box17503_13_gram147_run24_eq)))

def box17503_13_gram147 : Tree 11 := .close 28 0x8094409390a2a092905292a1a251403121a0a98092769384908497a172a190a14381a2514031215051a850a8a984918484a14381a0818031
private theorem box17503_13_gram147_checked : box17503_13_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram146_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram147_run (by decide +kernel)

private def box17503_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram146_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031))).map Grid.toRows)
private def box17503_13_gram148_run0 : Option (Grid 11) := box17503_13_gram148_run0Rows.map Grid.ofRows
private theorem box17503_13_gram148_run0_eq : (box17503_13_gram146_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031)) = box17503_13_gram148_run0 := by decide +kernel

private def box17503_13_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram148_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a04140315120))).map Grid.toRows)
private def box17503_13_gram148_run8 : Option (Grid 11) := box17503_13_gram148_run8Rows.map Grid.ofRows
private theorem box17503_13_gram148_run8_eq : (box17503_13_gram148_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a04140315120)) = box17503_13_gram148_run8 := by decide +kernel

private def box17503_13_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram148_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251))).map Grid.toRows)
private def box17503_13_gram148_run16 : Option (Grid 11) := box17503_13_gram148_run16Rows.map Grid.ofRows
private theorem box17503_13_gram148_run16_eq : (box17503_13_gram148_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251)) = box17503_13_gram148_run16 := by decide +kernel

private theorem box17503_13_gram148_run : box17503_13_gram146_right.bind (run row17503Orientation.signs 22 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031) = box17503_13_gram148_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031 box17503_13_gram148_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a172a1a25121a0a98051a8908490a1a04140315120 box17503_13_gram148_run8_eq (box17503_13_gram148_run16_eq))

def box17503_13_gram148 : Tree 11 := .close 22 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031512050a8a984918484a14381a08184318031
private theorem box17503_13_gram148_checked : box17503_13_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram146_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram148_run (by decide +kernel)

def box17503_13_gram146 : Tree 11 := .split 2 0x512050a8 1 8 (188213684013902) box17503_13_gram147 box17503_13_gram148
private theorem box17503_13_gram146_checked : box17503_13_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram146_run box17503_13_gram146_left_eq box17503_13_gram146_right_eq box17503_13_gram147_checked box17503_13_gram148_checked

def box17503_13_gram142 : Tree 11 := .split 8 0xa041403143819041918484a140a1a081 8 10 (-138346814106351) box17503_13_gram143 box17503_13_gram146
private theorem box17503_13_gram142_checked : box17503_13_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram138_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram142_run box17503_13_gram142_left_eq box17503_13_gram142_right_eq box17503_13_gram143_checked box17503_13_gram146_checked

def box17503_13_gram138 : Tree 11 := .split 3 0xa08184318031 1 10 (39324364909651) box17503_13_gram139 box17503_13_gram142
private theorem box17503_13_gram138_checked : box17503_13_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram132_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram138_run box17503_13_gram138_left_eq box17503_13_gram138_right_eq box17503_13_gram139_checked box17503_13_gram142_checked

def box17503_13_gram132 : Tree 11 := .split 3 0x75a8a28584a1 1 8 (176191523173517) box17503_13_gram133 box17503_13_gram138
private theorem box17503_13_gram132_checked : box17503_13_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram131_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram132_run box17503_13_gram132_left_eq box17503_13_gram132_right_eq box17503_13_gram133_checked box17503_13_gram138_checked

private theorem box17503_13_gram149_run : box17503_13_gram131_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram131_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram131_right

private def box17503_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram131_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram149_left : Option (Grid 11) := box17503_13_gram149_leftRows.map Grid.ofRows
private theorem box17503_13_gram149_left_eq : splitChild? row17503Orientation.signs box17503_13_gram131_right 0 0 1 8 (176191523173517) false = box17503_13_gram149_left := by decide +kernel

private def box17503_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram131_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram149_right : Option (Grid 11) := box17503_13_gram149_rightRows.map Grid.ofRows
private theorem box17503_13_gram149_right_eq : splitChild? row17503Orientation.signs box17503_13_gram131_right 0 0 1 8 (176191523173517) true = box17503_13_gram149_right := by decide +kernel

private def box17503_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram149_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781a25151a85187a0875183708387a1a081904175a8918487a3a08384a1a3818031))).map Grid.toRows)
private def box17503_13_gram150_run0 : Option (Grid 11) := box17503_13_gram150_run0Rows.map Grid.ofRows
private theorem box17503_13_gram150_run0_eq : (box17503_13_gram149_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781a25151a85187a0875183708387a1a081904175a8918487a3a08384a1a3818031)) = box17503_13_gram150_run0 := by decide +kernel

private def box17503_13_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram150_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781a25151a85187a0875183708387a1a081))).map Grid.toRows)
private def box17503_13_gram150_run8 : Option (Grid 11) := box17503_13_gram150_run8Rows.map Grid.ofRows
private theorem box17503_13_gram150_run8_eq : (box17503_13_gram150_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781a25151a85187a0875183708387a1a081)) = box17503_13_gram150_run8 := by decide +kernel

private def box17503_13_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram150_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781))).map Grid.toRows)
private def box17503_13_gram150_run16 : Option (Grid 11) := box17503_13_gram150_run16Rows.map Grid.ofRows
private theorem box17503_13_gram150_run16_eq : (box17503_13_gram150_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781)) = box17503_13_gram150_run16 := by decide +kernel

private def box17503_13_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram150_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a0927691a272a1a25121a0))).map Grid.toRows)
private def box17503_13_gram150_run24 : Option (Grid 11) := box17503_13_gram150_run24Rows.map Grid.ofRows
private theorem box17503_13_gram150_run24_eq : (box17503_13_gram150_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a0927691a272a1a25121a0)) = box17503_13_gram150_run24 := by decide +kernel

private def box17503_13_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram150_run24.bind (run row17503Orientation.signs 4 0x976297a192a172a1))).map Grid.toRows)
private def box17503_13_gram150_run32 : Option (Grid 11) := box17503_13_gram150_run32Rows.map Grid.ofRows
private theorem box17503_13_gram150_run32_eq : (box17503_13_gram150_run24.bind (run row17503Orientation.signs 4 0x976297a192a172a1)) = box17503_13_gram150_run32 := by decide +kernel

private theorem box17503_13_gram150_run : box17503_13_gram149_left.bind (run row17503Orientation.signs 36 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781a25151a85187a0875183708387a1a081904175a8918487a3a08384a1a3818031) = box17503_13_gram150_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781a25151a85187a0875183708387a1a081904175a8918487a3a08384a1a3818031 box17503_13_gram150_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781a25151a85187a0875183708387a1a081 box17503_13_gram150_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781 box17503_13_gram150_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a172a1a941a92121a0927691a272a1a25121a0 box17503_13_gram150_run24_eq (box17503_13_gram150_run32_eq))))

def box17503_13_gram150 : Tree 11 := .close 36 0x976297a192a172a1a941a92121a0927691a272a1a25121a09276a251725121a0a980518775a19781a25151a85187a0875183708387a1a081904175a8918487a3a08384a1a3818031
private theorem box17503_13_gram150_checked : box17503_13_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram149_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram150_run (by decide +kernel)

private def box17503_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram149_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_13_gram151_run0 : Option (Grid 11) := box17503_13_gram151_run0Rows.map Grid.ofRows
private theorem box17503_13_gram151_run0_eq : (box17503_13_gram149_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_13_gram151_run0 := by decide +kernel

private theorem box17503_13_gram151_run : box17503_13_gram149_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_13_gram151_run0 :=
  box17503_13_gram151_run0_eq

private def box17503_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram151_run0 0 0 1 10 (39324364909651) false).map Grid.toRows)
private def box17503_13_gram151_left : Option (Grid 11) := box17503_13_gram151_leftRows.map Grid.ofRows
private theorem box17503_13_gram151_left_eq : splitChild? row17503Orientation.signs box17503_13_gram151_run0 0 0 1 10 (39324364909651) false = box17503_13_gram151_left := by decide +kernel

private def box17503_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram151_run0 0 0 1 10 (39324364909651) true).map Grid.toRows)
private def box17503_13_gram151_right : Option (Grid 11) := box17503_13_gram151_rightRows.map Grid.ofRows
private theorem box17503_13_gram151_right_eq : splitChild? row17503Orientation.signs box17503_13_gram151_run0 0 0 1 10 (39324364909651) true = box17503_13_gram151_right := by decide +kernel

private def box17503_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram151_left.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a140a1a041403151a85187a0875183708387a1438175a853a8918487a384a1a381))).map Grid.toRows)
private def box17503_13_gram152_run0 : Option (Grid 11) := box17503_13_gram152_run0Rows.map Grid.ofRows
private theorem box17503_13_gram152_run0_eq : (box17503_13_gram151_left.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a140a1a041403151a85187a0875183708387a1438175a853a8918487a384a1a381)) = box17503_13_gram152_run0 := by decide +kernel

private def box17503_13_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram152_run0.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a140a1a041403151a85187a08751837083))).map Grid.toRows)
private def box17503_13_gram152_run8 : Option (Grid 11) := box17503_13_gram152_run8Rows.map Grid.ofRows
private theorem box17503_13_gram152_run8_eq : (box17503_13_gram152_run0.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a140a1a041403151a85187a08751837083)) = box17503_13_gram152_run8 := by decide +kernel

private def box17503_13_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram152_run8.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a1))).map Grid.toRows)
private def box17503_13_gram152_run16 : Option (Grid 11) := box17503_13_gram152_run16Rows.map Grid.ofRows
private theorem box17503_13_gram152_run16_eq : (box17503_13_gram152_run8.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a1)) = box17503_13_gram152_run16 := by decide +kernel

private def box17503_13_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram152_run16.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a1))).map Grid.toRows)
private def box17503_13_gram152_run24 : Option (Grid 11) := box17503_13_gram152_run24Rows.map Grid.ofRows
private theorem box17503_13_gram152_run24_eq : (box17503_13_gram152_run16.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a1)) = box17503_13_gram152_run24 := by decide +kernel

private def box17503_13_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram152_run24.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a251))).map Grid.toRows)
private def box17503_13_gram152_run32 : Option (Grid 11) := box17503_13_gram152_run32Rows.map Grid.ofRows
private theorem box17503_13_gram152_run32_eq : (box17503_13_gram152_run24.bind (run row17503Orientation.signs 8 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a251)) = box17503_13_gram152_run32 := by decide +kernel

private def box17503_13_gram152_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram152_run32.bind (run row17503Orientation.signs 6 0x9062a25121a0607272a1a251))).map Grid.toRows)
private def box17503_13_gram152_run40 : Option (Grid 11) := box17503_13_gram152_run40Rows.map Grid.ofRows
private theorem box17503_13_gram152_run40_eq : (box17503_13_gram152_run32.bind (run row17503Orientation.signs 6 0x9062a25121a0607272a1a251)) = box17503_13_gram152_run40 := by decide +kernel

private theorem box17503_13_gram152_run : box17503_13_gram151_left.bind (run row17503Orientation.signs 46 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a140a1a041403151a85187a0875183708387a1438175a853a8918487a384a1a381) = box17503_13_gram152_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a140a1a041403151a85187a0875183708387a1438175a853a8918487a384a1a381 box17503_13_gram152_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a140a1a041403151a85187a08751837083 box17503_13_gram152_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a1 box17503_13_gram152_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a1 box17503_13_gram152_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a251 box17503_13_gram152_run32_eq (box17503_13_gram152_run40_eq)))))

private def box17503_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram152_run40 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram152_left : Option (Grid 11) := box17503_13_gram152_leftRows.map Grid.ofRows
private theorem box17503_13_gram152_left_eq : splitChild? row17503Orientation.signs box17503_13_gram152_run40 0 0 8 10 (-113591201807177) false = box17503_13_gram152_left := by decide +kernel

private def box17503_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram152_run40 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram152_right : Option (Grid 11) := box17503_13_gram152_rightRows.map Grid.ofRows
private theorem box17503_13_gram152_right_eq : splitChild? row17503Orientation.signs box17503_13_gram152_run40 0 0 8 10 (-113591201807177) true = box17503_13_gram152_right := by decide +kernel

private def box17503_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram152_left.bind (run row17503Orientation.signs 8 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1978182a021a051a89276a285a9849184976284a192a172a1a25182a021a0a980))).map Grid.toRows)
private def box17503_13_gram153_run0 : Option (Grid 11) := box17503_13_gram153_run0Rows.map Grid.ofRows
private theorem box17503_13_gram153_run0_eq : (box17503_13_gram152_left.bind (run row17503Orientation.signs 8 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1978182a021a051a89276a285a9849184976284a192a172a1a25182a021a0a980)) = box17503_13_gram153_run0 := by decide +kernel

private def box17503_13_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram153_run0.bind (run row17503Orientation.signs 8 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1978182a021a051a89276a285a9849184))).map Grid.toRows)
private def box17503_13_gram153_run8 : Option (Grid 11) := box17503_13_gram153_run8Rows.map Grid.ofRows
private theorem box17503_13_gram153_run8_eq : (box17503_13_gram153_run0.bind (run row17503Orientation.signs 8 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1978182a021a051a89276a285a9849184)) = box17503_13_gram153_run8 := by decide +kernel

private def box17503_13_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram153_run8.bind (run row17503Orientation.signs 8 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1))).map Grid.toRows)
private def box17503_13_gram153_run16 : Option (Grid 11) := box17503_13_gram153_run16Rows.map Grid.ofRows
private theorem box17503_13_gram153_run16_eq : (box17503_13_gram153_run8.bind (run row17503Orientation.signs 8 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1)) = box17503_13_gram153_run16 := by decide +kernel

private def box17503_13_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram153_run16.bind (run row17503Orientation.signs 8 0xa271a2517251723121a05120321021a951875087))).map Grid.toRows)
private def box17503_13_gram153_run24 : Option (Grid 11) := box17503_13_gram153_run24Rows.map Grid.ofRows
private theorem box17503_13_gram153_run24_eq : (box17503_13_gram153_run16.bind (run row17503Orientation.signs 8 0xa271a2517251723121a05120321021a951875087)) = box17503_13_gram153_run24 := by decide +kernel

private def box17503_13_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram153_run24.bind (run row17503Orientation.signs 2 0xa271a251))).map Grid.toRows)
private def box17503_13_gram153_run32 : Option (Grid 11) := box17503_13_gram153_run32Rows.map Grid.ofRows
private theorem box17503_13_gram153_run32_eq : (box17503_13_gram153_run24.bind (run row17503Orientation.signs 2 0xa271a251)) = box17503_13_gram153_run32 := by decide +kernel

private theorem box17503_13_gram153_run : box17503_13_gram152_left.bind (run row17503Orientation.signs 34 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1978182a021a051a89276a285a9849184976284a192a172a1a25182a021a0a980) = box17503_13_gram153_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1978182a021a051a89276a285a9849184976284a192a172a1a25182a021a0a980 box17503_13_gram153_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1978182a021a051a89276a285a9849184 box17503_13_gram153_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1 box17503_13_gram153_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa271a2517251723121a05120321021a951875087 box17503_13_gram153_run24_eq (box17503_13_gram153_run32_eq))))

def box17503_13_gram153 : Tree 11 := .close 34 0xa271a2517251723121a05120321021a9518750879276a285a974976297a175a192a172a1978182a021a051a89276a285a9849184976284a192a172a1a25182a021a0a980
private theorem box17503_13_gram153_checked : box17503_13_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram152_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram153_run (by decide +kernel)

private def box17503_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram152_right.bind (run row17503Orientation.signs 8 0x429882a7729692769243976292a142a197814381a2517251425182a021a032105187a087a98493849184708387a184a1a081))).map Grid.toRows)
private def box17503_13_gram154_run0 : Option (Grid 11) := box17503_13_gram154_run0Rows.map Grid.ofRows
private theorem box17503_13_gram154_run0_eq : (box17503_13_gram152_right.bind (run row17503Orientation.signs 8 0x429882a7729692769243976292a142a197814381a2517251425182a021a032105187a087a98493849184708387a184a1a081)) = box17503_13_gram154_run0 := by decide +kernel

private def box17503_13_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram154_run0.bind (run row17503Orientation.signs 8 0x429882a7729692769243976292a142a197814381a2517251425182a021a032105187))).map Grid.toRows)
private def box17503_13_gram154_run8 : Option (Grid 11) := box17503_13_gram154_run8Rows.map Grid.ofRows
private theorem box17503_13_gram154_run8_eq : (box17503_13_gram154_run0.bind (run row17503Orientation.signs 8 0x429882a7729692769243976292a142a197814381a2517251425182a021a032105187)) = box17503_13_gram154_run8 := by decide +kernel

private def box17503_13_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram154_run8.bind (run row17503Orientation.signs 8 0x429882a7729692769243976292a142a19781))).map Grid.toRows)
private def box17503_13_gram154_run16 : Option (Grid 11) := box17503_13_gram154_run16Rows.map Grid.ofRows
private theorem box17503_13_gram154_run16_eq : (box17503_13_gram154_run8.bind (run row17503Orientation.signs 8 0x429882a7729692769243976292a142a19781)) = box17503_13_gram154_run16 := by decide +kernel

private def box17503_13_gram154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram154_run16.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_13_gram154_run24 : Option (Grid 11) := box17503_13_gram154_run24Rows.map Grid.ofRows
private theorem box17503_13_gram154_run24_eq : (box17503_13_gram154_run16.bind (run row17503Orientation.signs 1 0x4298)) = box17503_13_gram154_run24 := by decide +kernel

private theorem box17503_13_gram154_run : box17503_13_gram152_right.bind (run row17503Orientation.signs 25 0x429882a7729692769243976292a142a197814381a2517251425182a021a032105187a087a98493849184708387a184a1a081) = box17503_13_gram154_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x429882a7729692769243976292a142a197814381a2517251425182a021a032105187a087a98493849184708387a184a1a081 box17503_13_gram154_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a7729692769243976292a142a197814381a2517251425182a021a032105187 box17503_13_gram154_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a7729692769243976292a142a19781 box17503_13_gram154_run16_eq (box17503_13_gram154_run24_eq)))

def box17503_13_gram154 : Tree 11 := .close 25 0x429882a7729692769243976292a142a197814381a2517251425182a021a032105187a087a98493849184708387a184a1a081
private theorem box17503_13_gram154_checked : box17503_13_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram152_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram154_run (by decide +kernel)

def box17503_13_gram152 : Tree 11 := .split 46 0x9062a25121a0607272a1a25121a0a25121a05187927675a172a1a25121a0a25121a05187a25121a075a174a17451a25121a054a1a2519041518775a140a1a041403151a85187a0875183708387a1438175a853a8918487a384a1a381 8 10 (-113591201807177) box17503_13_gram153 box17503_13_gram154
private theorem box17503_13_gram152_checked : box17503_13_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram151_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram152_run box17503_13_gram152_left_eq box17503_13_gram152_right_eq box17503_13_gram153_checked box17503_13_gram154_checked

private def box17503_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram151_right.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_13_gram155_run0 : Option (Grid 11) := box17503_13_gram155_run0Rows.map Grid.ofRows
private theorem box17503_13_gram155_run0_eq : (box17503_13_gram151_right.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_13_gram155_run0 := by decide +kernel

private theorem box17503_13_gram155_run : box17503_13_gram151_right.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_13_gram155_run0 :=
  box17503_13_gram155_run0_eq

private def box17503_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram155_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram155_left : Option (Grid 11) := box17503_13_gram155_leftRows.map Grid.ofRows
private theorem box17503_13_gram155_left_eq : splitChild? row17503Orientation.signs box17503_13_gram155_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram155_left := by decide +kernel

private def box17503_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram155_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram155_right : Option (Grid 11) := box17503_13_gram155_rightRows.map Grid.ofRows
private theorem box17503_13_gram155_right_eq : splitChild? row17503Orientation.signs box17503_13_gram155_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram155_right := by decide +kernel

private def box17503_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram155_left.bind (run row17503Orientation.signs 7 0x875375a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_13_gram156_run0 : Option (Grid 11) := box17503_13_gram156_run0Rows.map Grid.ofRows
private theorem box17503_13_gram156_run0_eq : (box17503_13_gram155_left.bind (run row17503Orientation.signs 7 0x875375a1a25151a8518353a8a381)) = box17503_13_gram156_run0 := by decide +kernel

private theorem box17503_13_gram156_run : box17503_13_gram155_left.bind (run row17503Orientation.signs 7 0x875375a1a25151a8518353a8a381) = box17503_13_gram156_run0 :=
  box17503_13_gram156_run0_eq

private def box17503_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram156_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram156_left : Option (Grid 11) := box17503_13_gram156_leftRows.map Grid.ofRows
private theorem box17503_13_gram156_left_eq : splitChild? row17503Orientation.signs box17503_13_gram156_run0 0 0 1 8 (188213684013902) false = box17503_13_gram156_left := by decide +kernel

private def box17503_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram156_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram156_right : Option (Grid 11) := box17503_13_gram156_rightRows.map Grid.ofRows
private theorem box17503_13_gram156_right_eq : splitChild? row17503Orientation.signs box17503_13_gram156_run0 0 0 1 8 (188213684013902) true = box17503_13_gram156_right := by decide +kernel

private def box17503_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram156_left.bind (run row17503Orientation.signs 8 0x512021a951879276a28575a19781725182a021a051a850a85187a984918487a184a1a0818031))).map Grid.toRows)
private def box17503_13_gram157_run0 : Option (Grid 11) := box17503_13_gram157_run0Rows.map Grid.ofRows
private theorem box17503_13_gram157_run0_eq : (box17503_13_gram156_left.bind (run row17503Orientation.signs 8 0x512021a951879276a28575a19781725182a021a051a850a85187a984918487a184a1a0818031)) = box17503_13_gram157_run0 := by decide +kernel

private def box17503_13_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram157_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a28575a19781725182a021a051a8))).map Grid.toRows)
private def box17503_13_gram157_run8 : Option (Grid 11) := box17503_13_gram157_run8Rows.map Grid.ofRows
private theorem box17503_13_gram157_run8_eq : (box17503_13_gram157_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a28575a19781725182a021a051a8)) = box17503_13_gram157_run8 := by decide +kernel

private def box17503_13_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram157_run8.bind (run row17503Orientation.signs 3 0x512021a95187))).map Grid.toRows)
private def box17503_13_gram157_run16 : Option (Grid 11) := box17503_13_gram157_run16Rows.map Grid.ofRows
private theorem box17503_13_gram157_run16_eq : (box17503_13_gram157_run8.bind (run row17503Orientation.signs 3 0x512021a95187)) = box17503_13_gram157_run16 := by decide +kernel

private theorem box17503_13_gram157_run : box17503_13_gram156_left.bind (run row17503Orientation.signs 19 0x512021a951879276a28575a19781725182a021a051a850a85187a984918487a184a1a0818031) = box17503_13_gram157_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x512021a951879276a28575a19781725182a021a051a850a85187a984918487a184a1a0818031 box17503_13_gram157_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a951879276a28575a19781725182a021a051a8 box17503_13_gram157_run8_eq (box17503_13_gram157_run16_eq))

def box17503_13_gram157 : Tree 11 := .close 19 0x512021a951879276a28575a19781725182a021a051a850a85187a984918487a184a1a0818031
private theorem box17503_13_gram157_checked : box17503_13_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram156_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram157_run (by decide +kernel)

private def box17503_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram156_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram158_run0 : Option (Grid 11) := box17503_13_gram158_run0Rows.map Grid.ofRows
private theorem box17503_13_gram158_run0_eq : (box17503_13_gram156_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a051a850a8918484a1a0818031)) = box17503_13_gram158_run0 := by decide +kernel

private def box17503_13_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram158_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251))).map Grid.toRows)
private def box17503_13_gram158_run8 : Option (Grid 11) := box17503_13_gram158_run8Rows.map Grid.ofRows
private theorem box17503_13_gram158_run8_eq : (box17503_13_gram158_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251)) = box17503_13_gram158_run8 := by decide +kernel

private def box17503_13_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram158_run8.bind (run row17503Orientation.signs 1 0xa521))).map Grid.toRows)
private def box17503_13_gram158_run16 : Option (Grid 11) := box17503_13_gram158_run16Rows.map Grid.ofRows
private theorem box17503_13_gram158_run16_eq : (box17503_13_gram158_run8.bind (run row17503Orientation.signs 1 0xa521)) = box17503_13_gram158_run16 := by decide +kernel

private theorem box17503_13_gram158_run : box17503_13_gram156_right.bind (run row17503Orientation.signs 17 0xa52121a05120a21021a9927697a1a2517251a94121a051a850a8918484a1a0818031) = box17503_13_gram158_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa52121a05120a21021a9927697a1a2517251a94121a051a850a8918484a1a0818031 box17503_13_gram158_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa52121a05120a21021a9927697a1a2517251 box17503_13_gram158_run8_eq (box17503_13_gram158_run16_eq))

def box17503_13_gram158 : Tree 11 := .close 17 0xa52121a05120a21021a9927697a1a2517251a94121a051a850a8918484a1a0818031
private theorem box17503_13_gram158_checked : box17503_13_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram158_run (by decide +kernel)

def box17503_13_gram156 : Tree 11 := .split 7 0x875375a1a25151a8518353a8a381 1 8 (188213684013902) box17503_13_gram157 box17503_13_gram158
private theorem box17503_13_gram156_checked : box17503_13_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram155_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram156_run box17503_13_gram156_left_eq box17503_13_gram156_right_eq box17503_13_gram157_checked box17503_13_gram158_checked

private def box17503_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram155_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0518775a154a1a25151a8a0875183708387a153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram159_run0 : Option (Grid 11) := box17503_13_gram159_run0Rows.map Grid.ofRows
private theorem box17503_13_gram159_run0_eq : (box17503_13_gram155_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0518775a154a1a25151a8a0875183708387a153a8918487a384a1a381a081)) = box17503_13_gram159_run0 := by decide +kernel

private def box17503_13_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram159_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0518775a154a1a25151a8a0875183))).map Grid.toRows)
private def box17503_13_gram159_run8 : Option (Grid 11) := box17503_13_gram159_run8Rows.map Grid.ofRows
private theorem box17503_13_gram159_run8_eq : (box17503_13_gram159_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0518775a154a1a25151a8a0875183)) = box17503_13_gram159_run8 := by decide +kernel

private def box17503_13_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram159_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_13_gram159_run16 : Option (Grid 11) := box17503_13_gram159_run16Rows.map Grid.ofRows
private theorem box17503_13_gram159_run16_eq : (box17503_13_gram159_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_13_gram159_run16 := by decide +kernel

private def box17503_13_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram159_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251))).map Grid.toRows)
private def box17503_13_gram159_run24 : Option (Grid 11) := box17503_13_gram159_run24Rows.map Grid.ofRows
private theorem box17503_13_gram159_run24_eq : (box17503_13_gram159_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251)) = box17503_13_gram159_run24 := by decide +kernel

private theorem box17503_13_gram159_run : box17503_13_gram155_right.bind (run row17503Orientation.signs 29 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0518775a154a1a25151a8a0875183708387a153a8918487a384a1a381a081) = box17503_13_gram159_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0518775a154a1a25151a8a0875183708387a153a8918487a384a1a381a081 box17503_13_gram159_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0518775a154a1a25151a8a0875183 box17503_13_gram159_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251 box17503_13_gram159_run16_eq (box17503_13_gram159_run24_eq)))

private def box17503_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram159_run24 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram159_left : Option (Grid 11) := box17503_13_gram159_leftRows.map Grid.ofRows
private theorem box17503_13_gram159_left_eq : splitChild? row17503Orientation.signs box17503_13_gram159_run24 0 0 1 8 (188213684013902) false = box17503_13_gram159_left := by decide +kernel

private def box17503_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram159_run24 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram159_right : Option (Grid 11) := box17503_13_gram159_rightRows.map Grid.ofRows
private theorem box17503_13_gram159_right_eq : splitChild? row17503Orientation.signs box17503_13_gram159_run24 0 0 1 8 (188213684013902) true = box17503_13_gram159_right := by decide +kernel

private def box17503_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram159_left.bind (run row17503Orientation.signs 8 0x943242a1a291a251932121a0321021a95187a0879276a285a9849384918487a184a182a197814381a0817251425121a0))).map Grid.toRows)
private def box17503_13_gram160_run0 : Option (Grid 11) := box17503_13_gram160_run0Rows.map Grid.ofRows
private theorem box17503_13_gram160_run0_eq : (box17503_13_gram159_left.bind (run row17503Orientation.signs 8 0x943242a1a291a251932121a0321021a95187a0879276a285a9849384918487a184a182a197814381a0817251425121a0)) = box17503_13_gram160_run0 := by decide +kernel

private def box17503_13_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram160_run0.bind (run row17503Orientation.signs 8 0x943242a1a291a251932121a0321021a95187a0879276a285a9849384918487a1))).map Grid.toRows)
private def box17503_13_gram160_run8 : Option (Grid 11) := box17503_13_gram160_run8Rows.map Grid.ofRows
private theorem box17503_13_gram160_run8_eq : (box17503_13_gram160_run0.bind (run row17503Orientation.signs 8 0x943242a1a291a251932121a0321021a95187a0879276a285a9849384918487a1)) = box17503_13_gram160_run8 := by decide +kernel

private def box17503_13_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram160_run8.bind (run row17503Orientation.signs 8 0x943242a1a291a251932121a0321021a9))).map Grid.toRows)
private def box17503_13_gram160_run16 : Option (Grid 11) := box17503_13_gram160_run16Rows.map Grid.ofRows
private theorem box17503_13_gram160_run16_eq : (box17503_13_gram160_run8.bind (run row17503Orientation.signs 8 0x943242a1a291a251932121a0321021a9)) = box17503_13_gram160_run16 := by decide +kernel

private theorem box17503_13_gram160_run : box17503_13_gram159_left.bind (run row17503Orientation.signs 24 0x943242a1a291a251932121a0321021a95187a0879276a285a9849384918487a184a182a197814381a0817251425121a0) = box17503_13_gram160_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x943242a1a291a251932121a0321021a95187a0879276a285a9849384918487a184a182a197814381a0817251425121a0 box17503_13_gram160_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x943242a1a291a251932121a0321021a95187a0879276a285a9849384918487a1 box17503_13_gram160_run8_eq (box17503_13_gram160_run16_eq))

def box17503_13_gram160 : Tree 11 := .close 24 0x943242a1a291a251932121a0321021a95187a0879276a285a9849384918487a184a182a197814381a0817251425121a0
private theorem box17503_13_gram160_checked : box17503_13_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram159_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram160_run (by decide +kernel)

private def box17503_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram159_right.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a197814381a2517251425121a0321051a85187a9849384918484a14381a081a251803121a0))).map Grid.toRows)
private def box17503_13_gram161_run0 : Option (Grid 11) := box17503_13_gram161_run0Rows.map Grid.ofRows
private theorem box17503_13_gram161_run0_eq : (box17503_13_gram159_right.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a197814381a2517251425121a0321051a85187a9849384918484a14381a081a251803121a0)) = box17503_13_gram161_run0 := by decide +kernel

private def box17503_13_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram161_run0.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a197814381a2517251425121a0321051a85187a984))).map Grid.toRows)
private def box17503_13_gram161_run8 : Option (Grid 11) := box17503_13_gram161_run8Rows.map Grid.ofRows
private theorem box17503_13_gram161_run8_eq : (box17503_13_gram161_run0.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a197814381a2517251425121a0321051a85187a984)) = box17503_13_gram161_run8 := by decide +kernel

private def box17503_13_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram161_run8.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a197814381))).map Grid.toRows)
private def box17503_13_gram161_run16 : Option (Grid 11) := box17503_13_gram161_run16Rows.map Grid.ofRows
private theorem box17503_13_gram161_run16_eq : (box17503_13_gram161_run8.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a197814381)) = box17503_13_gram161_run16 := by decide +kernel

private theorem box17503_13_gram161_run : box17503_13_gram159_right.bind (run row17503Orientation.signs 24 0x92769243976297a192a142a197814381a2517251425121a0321051a85187a9849384918484a14381a081a251803121a0) = box17503_13_gram161_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x92769243976297a192a142a197814381a2517251425121a0321051a85187a9849384918484a14381a081a251803121a0 box17503_13_gram161_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x92769243976297a192a142a197814381a2517251425121a0321051a85187a984 box17503_13_gram161_run8_eq (box17503_13_gram161_run16_eq))

def box17503_13_gram161 : Tree 11 := .close 24 0x92769243976297a192a142a197814381a2517251425121a0321051a85187a9849384918484a14381a081a251803121a0
private theorem box17503_13_gram161_checked : box17503_13_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram159_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram161_run (by decide +kernel)

def box17503_13_gram159 : Tree 11 := .split 29 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0518775a154a1a25151a8a0875183708387a153a8918487a384a1a381a081 1 8 (188213684013902) box17503_13_gram160 box17503_13_gram161
private theorem box17503_13_gram159_checked : box17503_13_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram155_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram159_run box17503_13_gram159_left_eq box17503_13_gram159_right_eq box17503_13_gram160_checked box17503_13_gram161_checked

def box17503_13_gram155 : Tree 11 := .split 3 0xa04140314381 8 10 (-113591201807177) box17503_13_gram156 box17503_13_gram159
private theorem box17503_13_gram155_checked : box17503_13_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram151_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram155_run box17503_13_gram155_left_eq box17503_13_gram155_right_eq box17503_13_gram156_checked box17503_13_gram159_checked

def box17503_13_gram151 : Tree 11 := .split 3 0xa08184318031 1 10 (39324364909651) box17503_13_gram152 box17503_13_gram155
private theorem box17503_13_gram151_checked : box17503_13_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram149_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram151_run box17503_13_gram151_left_eq box17503_13_gram151_right_eq box17503_13_gram152_checked box17503_13_gram155_checked

def box17503_13_gram149 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram150 box17503_13_gram151
private theorem box17503_13_gram149_checked : box17503_13_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram131_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram149_run box17503_13_gram149_left_eq box17503_13_gram149_right_eq box17503_13_gram150_checked box17503_13_gram151_checked

def box17503_13_gram131 : Tree 11 := .split 0 0x0 8 10 (-125969007956764) box17503_13_gram132 box17503_13_gram149
theorem box17503_13_gram131_checked : box17503_13_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram119_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram131_run box17503_13_gram131_left_eq box17503_13_gram131_right_eq box17503_13_gram132_checked box17503_13_gram149_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
