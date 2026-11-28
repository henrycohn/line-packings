module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram288_run : box17503_7_gram256_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram256_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram256_right

private def box17503_7_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram256_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram288_left : Option (Grid 11) := box17503_7_gram288_leftRows.map Grid.ofRows
private theorem box17503_7_gram288_left_eq : splitChild? row17503Orientation.signs box17503_7_gram256_right 0 0 1 8 (173097215861337) false = box17503_7_gram288_left := by decide +kernel

private def box17503_7_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram256_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram288_right : Option (Grid 11) := box17503_7_gram288_rightRows.map Grid.ofRows
private theorem box17503_7_gram288_right_eq : splitChild? row17503Orientation.signs box17503_7_gram256_right 0 0 1 8 (173097215861337) true = box17503_7_gram288_right := by decide +kernel

private def box17503_7_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram288_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram289_run0 : Option (Grid 11) := box17503_7_gram289_run0Rows.map Grid.ofRows
private theorem box17503_7_gram289_run0_eq : (box17503_7_gram288_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram289_run0 := by decide +kernel

private theorem box17503_7_gram289_run : box17503_7_gram288_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram289_run0 :=
  box17503_7_gram289_run0_eq

private def box17503_7_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram289_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram289_left : Option (Grid 11) := box17503_7_gram289_leftRows.map Grid.ofRows
private theorem box17503_7_gram289_left_eq : splitChild? row17503Orientation.signs box17503_7_gram289_run0 0 0 1 10 (83614375205027) false = box17503_7_gram289_left := by decide +kernel

private def box17503_7_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram289_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram289_right : Option (Grid 11) := box17503_7_gram289_rightRows.map Grid.ofRows
private theorem box17503_7_gram289_right_eq : splitChild? row17503Orientation.signs box17503_7_gram289_run0 0 0 1 10 (83614375205027) true = box17503_7_gram289_right := by decide +kernel

private def box17503_7_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram289_left.bind (run row17503Orientation.signs 7 0x5183438153a8a08384a1a381a371))).map Grid.toRows)
private def box17503_7_gram290_run0 : Option (Grid 11) := box17503_7_gram290_run0Rows.map Grid.ofRows
private theorem box17503_7_gram290_run0_eq : (box17503_7_gram289_left.bind (run row17503Orientation.signs 7 0x5183438153a8a08384a1a381a371)) = box17503_7_gram290_run0 := by decide +kernel

private theorem box17503_7_gram290_run : box17503_7_gram289_left.bind (run row17503Orientation.signs 7 0x5183438153a8a08384a1a381a371) = box17503_7_gram290_run0 :=
  box17503_7_gram290_run0_eq

private def box17503_7_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram290_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram290_left : Option (Grid 11) := box17503_7_gram290_leftRows.map Grid.ofRows
private theorem box17503_7_gram290_left_eq : splitChild? row17503Orientation.signs box17503_7_gram290_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram290_left := by decide +kernel

private def box17503_7_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram290_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram290_right : Option (Grid 11) := box17503_7_gram290_rightRows.map Grid.ofRows
private theorem box17503_7_gram290_right_eq : splitChild? row17503Orientation.signs box17503_7_gram290_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram290_right := by decide +kernel

private def box17503_7_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram290_left.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a25175a851a8518387a154a1a98153a851a882a59384918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram291_run0 : Option (Grid 11) := box17503_7_gram291_run0Rows.map Grid.ofRows
private theorem box17503_7_gram291_run0_eq : (box17503_7_gram290_left.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a25175a851a8518387a154a1a98153a851a882a59384918487a384a140a1a381a081)) = box17503_7_gram291_run0 := by decide +kernel

private def box17503_7_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram291_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a25175a851a8518387a154a1a98153a851a8))).map Grid.toRows)
private def box17503_7_gram291_run8 : Option (Grid 11) := box17503_7_gram291_run8Rows.map Grid.ofRows
private theorem box17503_7_gram291_run8_eq : (box17503_7_gram291_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a25175a851a8518387a154a1a98153a851a8)) = box17503_7_gram291_run8 := by decide +kernel

private def box17503_7_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram291_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a251))).map Grid.toRows)
private def box17503_7_gram291_run16 : Option (Grid 11) := box17503_7_gram291_run16Rows.map Grid.ofRows
private theorem box17503_7_gram291_run16_eq : (box17503_7_gram291_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a251)) = box17503_7_gram291_run16 := by decide +kernel

private def box17503_7_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram291_run16.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a1725182a042a0))).map Grid.toRows)
private def box17503_7_gram291_run24 : Option (Grid 11) := box17503_7_gram291_run24Rows.map Grid.ofRows
private theorem box17503_7_gram291_run24_eq : (box17503_7_gram291_run16.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a1725182a042a0)) = box17503_7_gram291_run24 := by decide +kernel

private def box17503_7_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram291_run24.bind (run row17503Orientation.signs 4 0x9183934242a121a0))).map Grid.toRows)
private def box17503_7_gram291_run32 : Option (Grid 11) := box17503_7_gram291_run32Rows.map Grid.ofRows
private theorem box17503_7_gram291_run32_eq : (box17503_7_gram291_run24.bind (run row17503Orientation.signs 4 0x9183934242a121a0)) = box17503_7_gram291_run32 := by decide +kernel

private theorem box17503_7_gram291_run : box17503_7_gram290_left.bind (run row17503Orientation.signs 36 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a25175a851a8518387a154a1a98153a851a882a59384918487a384a140a1a381a081) = box17503_7_gram291_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a25175a851a8518387a154a1a98153a851a882a59384918487a384a140a1a381a081 box17503_7_gram291_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a25175a851a8518387a154a1a98153a851a8 box17503_7_gram291_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a251 box17503_7_gram291_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9183934242a121a0324042989276a28592a1725182a042a0 box17503_7_gram291_run24_eq (box17503_7_gram291_run32_eq))))

def box17503_7_gram291 : Tree 11 := .close 36 0x9183934242a121a0324042989276a28592a1725182a042a021a0a28597a475a174a182a07451a25175a851a8518387a154a1a98153a851a882a59384918487a384a140a1a381a081
private theorem box17503_7_gram291_checked : box17503_7_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram290_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram291_run (by decide +kernel)

private def box17503_7_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram290_right.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a491837083904387a175a174a17481a251903151a89384918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram292_run0 : Option (Grid 11) := box17503_7_gram292_run0Rows.map Grid.ofRows
private theorem box17503_7_gram292_run0_eq : (box17503_7_gram290_right.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a491837083904387a175a174a17481a251903151a89384918487a384a140a1a381a081)) = box17503_7_gram292_run0 := by decide +kernel

private def box17503_7_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram292_run0.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a491837083904387a175a174a17481a2519031))).map Grid.toRows)
private def box17503_7_gram292_run8 : Option (Grid 11) := box17503_7_gram292_run8Rows.map Grid.ofRows
private theorem box17503_7_gram292_run8_eq : (box17503_7_gram292_run0.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a491837083904387a175a174a17481a2519031)) = box17503_7_gram292_run8 := by decide +kernel

private def box17503_7_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram292_run8.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a49183))).map Grid.toRows)
private def box17503_7_gram292_run16 : Option (Grid 11) := box17503_7_gram292_run16Rows.map Grid.ofRows
private theorem box17503_7_gram292_run16_eq : (box17503_7_gram292_run8.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a49183)) = box17503_7_gram292_run16 := by decide +kernel

private def box17503_7_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram292_run16.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a0))).map Grid.toRows)
private def box17503_7_gram292_run24 : Option (Grid 11) := box17503_7_gram292_run24Rows.map Grid.ofRows
private theorem box17503_7_gram292_run24_eq : (box17503_7_gram292_run16.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a0)) = box17503_7_gram292_run24 := by decide +kernel

private def box17503_7_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram292_run24.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a285))).map Grid.toRows)
private def box17503_7_gram292_run32 : Option (Grid 11) := box17503_7_gram292_run32Rows.map Grid.ofRows
private theorem box17503_7_gram292_run32_eq : (box17503_7_gram292_run24.bind (run row17503Orientation.signs 8 0x9142913242a1a25121a05120321021a942989276a285)) = box17503_7_gram292_run32 := by decide +kernel

private def box17503_7_gram292_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram292_run32.bind (run row17503Orientation.signs 3 0x9142913242a1))).map Grid.toRows)
private def box17503_7_gram292_run40 : Option (Grid 11) := box17503_7_gram292_run40Rows.map Grid.ofRows
private theorem box17503_7_gram292_run40_eq : (box17503_7_gram292_run32.bind (run row17503Orientation.signs 3 0x9142913242a1)) = box17503_7_gram292_run40 := by decide +kernel

private theorem box17503_7_gram292_run : box17503_7_gram290_right.bind (run row17503Orientation.signs 43 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a491837083904387a175a174a17481a251903151a89384918487a384a140a1a381a081) = box17503_7_gram292_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a491837083904387a175a174a17481a251903151a89384918487a384a140a1a381a081 box17503_7_gram292_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a491837083904387a175a174a17481a2519031 box17503_7_gram292_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a49183 box17503_7_gram292_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a0 box17503_7_gram292_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9142913242a1a25121a05120321021a942989276a285 box17503_7_gram292_run32_eq (box17503_7_gram292_run40_eq)))))

def box17503_7_gram292 : Tree 11 := .close 43 0x9142913242a1a25121a05120321021a942989276a2857285a97475a192a19781a25182a042a021a0a98050a85187a08782a571a491837083904387a175a174a17481a251903151a89384918487a384a140a1a381a081
private theorem box17503_7_gram292_checked : box17503_7_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram290_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram292_run (by decide +kernel)

def box17503_7_gram290 : Tree 11 := .split 7 0x5183438153a8a08384a1a381a371 8 10 (-108957103927982) box17503_7_gram291 box17503_7_gram292
private theorem box17503_7_gram290_checked : box17503_7_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram289_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram290_run box17503_7_gram290_left_eq box17503_7_gram290_right_eq box17503_7_gram291_checked box17503_7_gram292_checked

private def box17503_7_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram289_right.bind (run row17503Orientation.signs 3 0xa03151a4a381))).map Grid.toRows)
private def box17503_7_gram293_run0 : Option (Grid 11) := box17503_7_gram293_run0Rows.map Grid.ofRows
private theorem box17503_7_gram293_run0_eq : (box17503_7_gram289_right.bind (run row17503Orientation.signs 3 0xa03151a4a381)) = box17503_7_gram293_run0 := by decide +kernel

private theorem box17503_7_gram293_run : box17503_7_gram289_right.bind (run row17503Orientation.signs 3 0xa03151a4a381) = box17503_7_gram293_run0 :=
  box17503_7_gram293_run0_eq

private def box17503_7_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram293_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram293_left : Option (Grid 11) := box17503_7_gram293_leftRows.map Grid.ofRows
private theorem box17503_7_gram293_left_eq : splitChild? row17503Orientation.signs box17503_7_gram293_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram293_left := by decide +kernel

private def box17503_7_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram293_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram293_right : Option (Grid 11) := box17503_7_gram293_rightRows.map Grid.ofRows
private theorem box17503_7_gram293_right_eq : splitChild? row17503Orientation.signs box17503_7_gram293_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram293_right := by decide +kernel

private theorem box17503_7_gram294_run : box17503_7_gram293_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram293_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram293_left

private def box17503_7_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram293_left 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram294_left : Option (Grid 11) := box17503_7_gram294_leftRows.map Grid.ofRows
private theorem box17503_7_gram294_left_eq : splitChild? row17503Orientation.signs box17503_7_gram293_left 0 0 1 8 (160817496562848) false = box17503_7_gram294_left := by decide +kernel

private def box17503_7_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram293_left 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram294_right : Option (Grid 11) := box17503_7_gram294_rightRows.map Grid.ofRows
private theorem box17503_7_gram294_right_eq : splitChild? row17503Orientation.signs box17503_7_gram293_left 0 0 1 8 (160817496562848) true = box17503_7_gram294_right := by decide +kernel

private def box17503_7_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram294_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram295_run0 : Option (Grid 11) := box17503_7_gram295_run0Rows.map Grid.ofRows
private theorem box17503_7_gram295_run0_eq : (box17503_7_gram294_left.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a981a251215051a850a8918484a1a0818031)) = box17503_7_gram295_run0 := by decide +kernel

private def box17503_7_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram295_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a981))).map Grid.toRows)
private def box17503_7_gram295_run8 : Option (Grid 11) := box17503_7_gram295_run8Rows.map Grid.ofRows
private theorem box17503_7_gram295_run8_eq : (box17503_7_gram295_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a981)) = box17503_7_gram295_run8 := by decide +kernel

private theorem box17503_7_gram295_run : box17503_7_gram294_left.bind (run row17503Orientation.signs 16 0x21a921a77296927697a192a172a1a981a251215051a850a8918484a1a0818031) = box17503_7_gram295_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a921a77296927697a192a172a1a981a251215051a850a8918484a1a0818031 box17503_7_gram295_run0_eq (box17503_7_gram295_run8_eq)

def box17503_7_gram295 : Tree 11 := .close 16 0x21a921a77296927697a192a172a1a981a251215051a850a8918484a1a0818031
private theorem box17503_7_gram295_checked : box17503_7_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram294_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram295_run (by decide +kernel)

private def box17503_7_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram294_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a980927697a172a190a1a981a251215091a851a850a890a4918484a140a1a0818031))).map Grid.toRows)
private def box17503_7_gram296_run0 : Option (Grid 11) := box17503_7_gram296_run0Rows.map Grid.ofRows
private theorem box17503_7_gram296_run0_eq : (box17503_7_gram294_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a980927697a172a190a1a981a251215091a851a850a890a4918484a140a1a0818031)) = box17503_7_gram296_run0 := by decide +kernel

private def box17503_7_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram296_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a980927697a172a190a1a981a251215091a8))).map Grid.toRows)
private def box17503_7_gram296_run8 : Option (Grid 11) := box17503_7_gram296_run8Rows.map Grid.ofRows
private theorem box17503_7_gram296_run8_eq : (box17503_7_gram296_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a980927697a172a190a1a981a251215091a8)) = box17503_7_gram296_run8 := by decide +kernel

private def box17503_7_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram296_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25121a0a980))).map Grid.toRows)
private def box17503_7_gram296_run16 : Option (Grid 11) := box17503_7_gram296_run16Rows.map Grid.ofRows
private theorem box17503_7_gram296_run16_eq : (box17503_7_gram296_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25121a0a980)) = box17503_7_gram296_run16 := by decide +kernel

private theorem box17503_7_gram296_run : box17503_7_gram294_right.bind (run row17503Orientation.signs 23 0x809490a2905292a1a25121a0a980927697a172a190a1a981a251215091a851a850a890a4918484a140a1a0818031) = box17503_7_gram296_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a25121a0a980927697a172a190a1a981a251215091a851a850a890a4918484a140a1a0818031 box17503_7_gram296_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a25121a0a980927697a172a190a1a981a251215091a8 box17503_7_gram296_run8_eq (box17503_7_gram296_run16_eq))

def box17503_7_gram296 : Tree 11 := .close 23 0x809490a2905292a1a25121a0a980927697a172a190a1a981a251215091a851a850a890a4918484a140a1a0818031
private theorem box17503_7_gram296_checked : box17503_7_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram294_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram296_run (by decide +kernel)

def box17503_7_gram294 : Tree 11 := .split 0 0x0 1 8 (160817496562848) box17503_7_gram295 box17503_7_gram296
private theorem box17503_7_gram294_checked : box17503_7_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram293_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram294_run box17503_7_gram294_left_eq box17503_7_gram294_right_eq box17503_7_gram295_checked box17503_7_gram296_checked

private def box17503_7_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram293_right.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4745182a082a5938475a154a1a98143814081a25153a891a851a8918484a1a081))).map Grid.toRows)
private def box17503_7_gram297_run0 : Option (Grid 11) := box17503_7_gram297_run0Rows.map Grid.ofRows
private theorem box17503_7_gram297_run0_eq : (box17503_7_gram293_right.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4745182a082a5938475a154a1a98143814081a25153a891a851a8918484a1a081)) = box17503_7_gram297_run0 := by decide +kernel

private def box17503_7_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram297_run0.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4745182a082a5938475a154a1a9814381))).map Grid.toRows)
private def box17503_7_gram297_run8 : Option (Grid 11) := box17503_7_gram297_run8Rows.map Grid.ofRows
private theorem box17503_7_gram297_run8_eq : (box17503_7_gram297_run0.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4745182a082a5938475a154a1a9814381)) = box17503_7_gram297_run8 := by decide +kernel

private def box17503_7_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram297_run8.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4))).map Grid.toRows)
private def box17503_7_gram297_run16 : Option (Grid 11) := box17503_7_gram297_run16Rows.map Grid.ofRows
private theorem box17503_7_gram297_run16_eq : (box17503_7_gram297_run8.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4)) = box17503_7_gram297_run16 := by decide +kernel

private def box17503_7_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram297_run16.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a285))).map Grid.toRows)
private def box17503_7_gram297_run24 : Option (Grid 11) := box17503_7_gram297_run24Rows.map Grid.ofRows
private theorem box17503_7_gram297_run24_eq : (box17503_7_gram297_run16.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a285)) = box17503_7_gram297_run24 := by decide +kernel

private def box17503_7_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram297_run24.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285))).map Grid.toRows)
private def box17503_7_gram297_run32 : Option (Grid 11) := box17503_7_gram297_run32Rows.map Grid.ofRows
private theorem box17503_7_gram297_run32_eq : (box17503_7_gram297_run24.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285)) = box17503_7_gram297_run32 := by decide +kernel

private def box17503_7_gram297_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram297_run32.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a1))).map Grid.toRows)
private def box17503_7_gram297_run40 : Option (Grid 11) := box17503_7_gram297_run40Rows.map Grid.ofRows
private theorem box17503_7_gram297_run40_eq : (box17503_7_gram297_run32.bind (run row17503Orientation.signs 8 0x2084825484934293409390a243929052a9429342a04292a142a1)) = box17503_7_gram297_run40 := by decide +kernel

private def box17503_7_gram297_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram297_run40.bind (run row17503Orientation.signs 5 0x20848254849342934093))).map Grid.toRows)
private def box17503_7_gram297_run48 : Option (Grid 11) := box17503_7_gram297_run48Rows.map Grid.ofRows
private theorem box17503_7_gram297_run48_eq : (box17503_7_gram297_run40.bind (run row17503Orientation.signs 5 0x20848254849342934093)) = box17503_7_gram297_run48 := by decide +kernel

private theorem box17503_7_gram297_run : box17503_7_gram293_right.bind (run row17503Orientation.signs 53 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4745182a082a5938475a154a1a98143814081a25153a891a851a8918484a1a081) = box17503_7_gram297_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4745182a082a5938475a154a1a98143814081a25153a891a851a8918484a1a081 box17503_7_gram297_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4745182a082a5938475a154a1a9814381 box17503_7_gram297_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4 box17503_7_gram297_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a285 box17503_7_gram297_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285 box17503_7_gram297_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x2084825484934293409390a243929052a9429342a04292a142a1 box17503_7_gram297_run40_eq (box17503_7_gram297_run48_eq))))))

def box17503_7_gram297 : Tree 11 := .close 53 0x2084825484934293409390a243929052a9429342a04292a142a19381a941903121a0324042989276a285954391a292a172a182a021a09276a28597a474a17251425182a021a0a28571a4745182a082a5938475a154a1a98143814081a25153a891a851a8918484a1a081
private theorem box17503_7_gram297_checked : box17503_7_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram293_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram297_run (by decide +kernel)

def box17503_7_gram293 : Tree 11 := .split 3 0xa03151a4a381 8 10 (-108957103927982) box17503_7_gram294 box17503_7_gram297
private theorem box17503_7_gram293_checked : box17503_7_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram289_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram293_run box17503_7_gram293_left_eq box17503_7_gram293_right_eq box17503_7_gram294_checked box17503_7_gram297_checked

def box17503_7_gram289 : Tree 11 := .split 1 0x8031 1 10 (83614375205027) box17503_7_gram290 box17503_7_gram293
private theorem box17503_7_gram289_checked : box17503_7_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram288_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram289_run box17503_7_gram289_left_eq box17503_7_gram289_right_eq box17503_7_gram290_checked box17503_7_gram293_checked

private def box17503_7_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram288_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_7_gram298_run0 : Option (Grid 11) := box17503_7_gram298_run0Rows.map Grid.ofRows
private theorem box17503_7_gram298_run0_eq : (box17503_7_gram288_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram298_run0 := by decide +kernel

private theorem box17503_7_gram298_run : box17503_7_gram288_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram298_run0 :=
  box17503_7_gram298_run0_eq

private def box17503_7_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram298_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram298_left : Option (Grid 11) := box17503_7_gram298_leftRows.map Grid.ofRows
private theorem box17503_7_gram298_left_eq : splitChild? row17503Orientation.signs box17503_7_gram298_run0 0 0 1 10 (83614375205027) false = box17503_7_gram298_left := by decide +kernel

private def box17503_7_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram298_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram298_right : Option (Grid 11) := box17503_7_gram298_rightRows.map Grid.ofRows
private theorem box17503_7_gram298_right_eq : splitChild? row17503Orientation.signs box17503_7_gram298_run0 0 0 1 10 (83614375205027) true = box17503_7_gram298_right := by decide +kernel

private theorem box17503_7_gram299_run : box17503_7_gram298_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram298_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram298_left

private def box17503_7_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram298_left 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram299_left : Option (Grid 11) := box17503_7_gram299_leftRows.map Grid.ofRows
private theorem box17503_7_gram299_left_eq : splitChild? row17503Orientation.signs box17503_7_gram298_left 0 0 8 10 (-108957103927982) false = box17503_7_gram299_left := by decide +kernel

private def box17503_7_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram298_left 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram299_right : Option (Grid 11) := box17503_7_gram299_rightRows.map Grid.ofRows
private theorem box17503_7_gram299_right_eq : splitChild? row17503Orientation.signs box17503_7_gram298_left 0 0 8 10 (-108957103927982) true = box17503_7_gram299_right := by decide +kernel

private def box17503_7_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram299_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_7_gram300_run0 : Option (Grid 11) := box17503_7_gram300_run0Rows.map Grid.ofRows
private theorem box17503_7_gram300_run0_eq : (box17503_7_gram299_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_7_gram300_run0 := by decide +kernel

private theorem box17503_7_gram300_run : box17503_7_gram299_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_7_gram300_run0 :=
  box17503_7_gram300_run0_eq

private def box17503_7_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram300_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram300_left : Option (Grid 11) := box17503_7_gram300_leftRows.map Grid.ofRows
private theorem box17503_7_gram300_left_eq : splitChild? row17503Orientation.signs box17503_7_gram300_run0 0 0 1 8 (185376935159826) false = box17503_7_gram300_left := by decide +kernel

private def box17503_7_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram300_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram300_right : Option (Grid 11) := box17503_7_gram300_rightRows.map Grid.ofRows
private theorem box17503_7_gram300_right_eq : splitChild? row17503Orientation.signs box17503_7_gram300_run0 0 0 1 8 (185376935159826) true = box17503_7_gram300_right := by decide +kernel

private def box17503_7_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram300_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4908487a174a190a17481a9419041512050a8918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram301_run0 : Option (Grid 11) := box17503_7_gram301_run0Rows.map Grid.ofRows
private theorem box17503_7_gram301_run0_eq : (box17503_7_gram300_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4908487a174a190a17481a9419041512050a8918487a384a140a1a381a0818031)) = box17503_7_gram301_run0 := by decide +kernel

private def box17503_7_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram301_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4908487a174a190a17481a94190415120))).map Grid.toRows)
private def box17503_7_gram301_run8 : Option (Grid 11) := box17503_7_gram301_run8Rows.map Grid.ofRows
private theorem box17503_7_gram301_run8_eq : (box17503_7_gram301_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4908487a174a190a17481a94190415120)) = box17503_7_gram301_run8 := by decide +kernel

private def box17503_7_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram301_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4))).map Grid.toRows)
private def box17503_7_gram301_run16 : Option (Grid 11) := box17503_7_gram301_run16Rows.map Grid.ofRows
private theorem box17503_7_gram301_run16_eq : (box17503_7_gram301_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4)) = box17503_7_gram301_run16 := by decide +kernel

private def box17503_7_gram301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram301_run16.bind (run row17503Orientation.signs 6 0x809490a2905292a1a25121a0))).map Grid.toRows)
private def box17503_7_gram301_run24 : Option (Grid 11) := box17503_7_gram301_run24Rows.map Grid.ofRows
private theorem box17503_7_gram301_run24_eq : (box17503_7_gram301_run16.bind (run row17503Orientation.signs 6 0x809490a2905292a1a25121a0)) = box17503_7_gram301_run24 := by decide +kernel

private theorem box17503_7_gram301_run : box17503_7_gram300_left.bind (run row17503Orientation.signs 30 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4908487a174a190a17481a9419041512050a8918487a384a140a1a381a0818031) = box17503_7_gram301_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4908487a174a190a17481a9419041512050a8918487a384a140a1a381a0818031 box17503_7_gram301_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4908487a174a190a17481a94190415120 box17503_7_gram301_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4 box17503_7_gram301_run16_eq (box17503_7_gram301_run24_eq)))

def box17503_7_gram301 : Tree 11 := .close 30 0x809490a2905292a1a25121a0927697a1a2517251a98075a851a871a4908487a174a190a17481a9419041512050a8918487a384a140a1a381a0818031
private theorem box17503_7_gram301_checked : box17503_7_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram300_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram301_run (by decide +kernel)

private def box17503_7_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram300_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a071a475a17451a25151a897a175a154a1a941a04140312150512091a851a850a84381a08184318031))).map Grid.toRows)
private def box17503_7_gram302_run0 : Option (Grid 11) := box17503_7_gram302_run0Rows.map Grid.ofRows
private theorem box17503_7_gram302_run0_eq : (box17503_7_gram300_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a071a475a17451a25151a897a175a154a1a941a04140312150512091a851a850a84381a08184318031)) = box17503_7_gram302_run0 := by decide +kernel

private def box17503_7_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram302_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a071a475a17451a25151a897a175a154a1a941a04140312150))).map Grid.toRows)
private def box17503_7_gram302_run8 : Option (Grid 11) := box17503_7_gram302_run8Rows.map Grid.ofRows
private theorem box17503_7_gram302_run8_eq : (box17503_7_gram302_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a071a475a17451a25151a897a175a154a1a941a04140312150)) = box17503_7_gram302_run8 := by decide +kernel

private def box17503_7_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram302_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a071a475a17451a251))).map Grid.toRows)
private def box17503_7_gram302_run16 : Option (Grid 11) := box17503_7_gram302_run16Rows.map Grid.ofRows
private theorem box17503_7_gram302_run16_eq : (box17503_7_gram302_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a071a475a17451a251)) = box17503_7_gram302_run16 := by decide +kernel

private def box17503_7_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram302_run16.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_7_gram302_run24 : Option (Grid 11) := box17503_7_gram302_run24Rows.map Grid.ofRows
private theorem box17503_7_gram302_run24_eq : (box17503_7_gram302_run16.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_7_gram302_run24 := by decide +kernel

private theorem box17503_7_gram302_run : box17503_7_gram300_right.bind (run row17503Orientation.signs 26 0xa21021a99276a251725121a071a475a17451a25151a897a175a154a1a941a04140312150512091a851a850a84381a08184318031) = box17503_7_gram302_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa21021a99276a251725121a071a475a17451a25151a897a175a154a1a941a04140312150512091a851a850a84381a08184318031 box17503_7_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a251725121a071a475a17451a25151a897a175a154a1a941a04140312150 box17503_7_gram302_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a251725121a071a475a17451a251 box17503_7_gram302_run16_eq (box17503_7_gram302_run24_eq)))

def box17503_7_gram302 : Tree 11 := .close 26 0xa21021a99276a251725121a071a475a17451a25151a897a175a154a1a941a04140312150512091a851a850a84381a08184318031
private theorem box17503_7_gram302_checked : box17503_7_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram300_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram302_run (by decide +kernel)

def box17503_7_gram300 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (185376935159826) box17503_7_gram301 box17503_7_gram302
private theorem box17503_7_gram300_checked : box17503_7_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram299_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram300_run box17503_7_gram300_left_eq box17503_7_gram300_right_eq box17503_7_gram301_checked box17503_7_gram302_checked

private def box17503_7_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram299_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_7_gram303_run0 : Option (Grid 11) := box17503_7_gram303_run0Rows.map Grid.ofRows
private theorem box17503_7_gram303_run0_eq : (box17503_7_gram299_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_7_gram303_run0 := by decide +kernel

private theorem box17503_7_gram303_run : box17503_7_gram299_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_7_gram303_run0 :=
  box17503_7_gram303_run0_eq

private def box17503_7_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram303_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram303_left : Option (Grid 11) := box17503_7_gram303_leftRows.map Grid.ofRows
private theorem box17503_7_gram303_left_eq : splitChild? row17503Orientation.signs box17503_7_gram303_run0 0 0 1 8 (185376935159826) false = box17503_7_gram303_left := by decide +kernel

private def box17503_7_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram303_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram303_right : Option (Grid 11) := box17503_7_gram303_rightRows.map Grid.ofRows
private theorem box17503_7_gram303_right_eq : splitChild? row17503Orientation.signs box17503_7_gram303_run0 0 0 1 8 (185376935159826) true = box17503_7_gram303_right := by decide +kernel

private def box17503_7_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram303_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a172a14381a251903153a851a850a89384918487a384a1a3814381a08140818031))).map Grid.toRows)
private def box17503_7_gram304_run0 : Option (Grid 11) := box17503_7_gram304_run0Rows.map Grid.ofRows
private theorem box17503_7_gram304_run0_eq : (box17503_7_gram303_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a172a14381a251903153a851a850a89384918487a384a1a3814381a08140818031)) = box17503_7_gram304_run0 := by decide +kernel

private def box17503_7_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram304_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a172a14381a251903153a851a850a89384))).map Grid.toRows)
private def box17503_7_gram304_run8 : Option (Grid 11) := box17503_7_gram304_run8Rows.map Grid.ofRows
private theorem box17503_7_gram304_run8_eq : (box17503_7_gram304_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a172a14381a251903153a851a850a89384)) = box17503_7_gram304_run8 := by decide +kernel

private def box17503_7_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram304_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a1))).map Grid.toRows)
private def box17503_7_gram304_run16 : Option (Grid 11) := box17503_7_gram304_run16Rows.map Grid.ofRows
private theorem box17503_7_gram304_run16_eq : (box17503_7_gram304_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a1)) = box17503_7_gram304_run16 := by decide +kernel

private def box17503_7_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram304_run16.bind (run row17503Orientation.signs 6 0x8094409390a2905292a1a251))).map Grid.toRows)
private def box17503_7_gram304_run24 : Option (Grid 11) := box17503_7_gram304_run24Rows.map Grid.ofRows
private theorem box17503_7_gram304_run24_eq : (box17503_7_gram304_run16.bind (run row17503Orientation.signs 6 0x8094409390a2905292a1a251)) = box17503_7_gram304_run24 := by decide +kernel

private theorem box17503_7_gram304_run : box17503_7_gram303_left.bind (run row17503Orientation.signs 30 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a172a14381a251903153a851a850a89384918487a384a1a3814381a08140818031) = box17503_7_gram304_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a172a14381a251903153a851a850a89384918487a384a1a3814381a08140818031 box17503_7_gram304_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a172a14381a251903153a851a850a89384 box17503_7_gram304_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a1 box17503_7_gram304_run16_eq (box17503_7_gram304_run24_eq)))

def box17503_7_gram304 : Tree 11 := .close 30 0x8094409390a2905292a1a25121a09276a9859785954387a175a154a172a14381a251903153a851a850a89384918487a384a1a3814381a08140818031
private theorem box17503_7_gram304_checked : box17503_7_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram303_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram304_run (by decide +kernel)

private def box17503_7_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram303_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8512050a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram305_run0 : Option (Grid 11) := box17503_7_gram305_run0Rows.map Grid.ofRows
private theorem box17503_7_gram305_run0_eq : (box17503_7_gram303_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8512050a8918484a1a0818031)) = box17503_7_gram305_run0 := by decide +kernel

private def box17503_7_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram305_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a091a875a1))).map Grid.toRows)
private def box17503_7_gram305_run8 : Option (Grid 11) := box17503_7_gram305_run8Rows.map Grid.ofRows
private theorem box17503_7_gram305_run8_eq : (box17503_7_gram305_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a091a875a1)) = box17503_7_gram305_run8 := by decide +kernel

private def box17503_7_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram305_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_7_gram305_run16 : Option (Grid 11) := box17503_7_gram305_run16Rows.map Grid.ofRows
private theorem box17503_7_gram305_run16_eq : (box17503_7_gram305_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_7_gram305_run16 := by decide +kernel

private theorem box17503_7_gram305_run : box17503_7_gram303_right.bind (run row17503Orientation.signs 18 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8512050a8918484a1a0818031) = box17503_7_gram305_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8512050a8918484a1a0818031 box17503_7_gram305_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a9927697a1a2517251a94121a091a875a1 box17503_7_gram305_run8_eq (box17503_7_gram305_run16_eq))

def box17503_7_gram305 : Tree 11 := .close 18 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8512050a8918484a1a0818031
private theorem box17503_7_gram305_checked : box17503_7_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram303_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram305_run (by decide +kernel)

def box17503_7_gram303 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (185376935159826) box17503_7_gram304 box17503_7_gram305
private theorem box17503_7_gram303_checked : box17503_7_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram299_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram303_run box17503_7_gram303_left_eq box17503_7_gram303_right_eq box17503_7_gram304_checked box17503_7_gram305_checked

def box17503_7_gram299 : Tree 11 := .split 0 0x0 8 10 (-108957103927982) box17503_7_gram300 box17503_7_gram303
private theorem box17503_7_gram299_checked : box17503_7_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram298_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram299_run box17503_7_gram299_left_eq box17503_7_gram299_right_eq box17503_7_gram300_checked box17503_7_gram303_checked

private def box17503_7_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram298_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_7_gram306_run0 : Option (Grid 11) := box17503_7_gram306_run0Rows.map Grid.ofRows
private theorem box17503_7_gram306_run0_eq : (box17503_7_gram298_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_7_gram306_run0 := by decide +kernel

private theorem box17503_7_gram306_run : box17503_7_gram298_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_7_gram306_run0 :=
  box17503_7_gram306_run0_eq

private def box17503_7_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram306_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram306_left : Option (Grid 11) := box17503_7_gram306_leftRows.map Grid.ofRows
private theorem box17503_7_gram306_left_eq : splitChild? row17503Orientation.signs box17503_7_gram306_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram306_left := by decide +kernel

private def box17503_7_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram306_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram306_right : Option (Grid 11) := box17503_7_gram306_rightRows.map Grid.ofRows
private theorem box17503_7_gram306_right_eq : splitChild? row17503Orientation.signs box17503_7_gram306_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram306_right := by decide +kernel

private def box17503_7_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram306_left.bind (run row17503Orientation.signs 5 0x97a1a94191a8a28584a1))).map Grid.toRows)
private def box17503_7_gram307_run0 : Option (Grid 11) := box17503_7_gram307_run0Rows.map Grid.ofRows
private theorem box17503_7_gram307_run0_eq : (box17503_7_gram306_left.bind (run row17503Orientation.signs 5 0x97a1a94191a8a28584a1)) = box17503_7_gram307_run0 := by decide +kernel

private theorem box17503_7_gram307_run : box17503_7_gram306_left.bind (run row17503Orientation.signs 5 0x97a1a94191a8a28584a1) = box17503_7_gram307_run0 :=
  box17503_7_gram307_run0_eq

private def box17503_7_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram307_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram307_left : Option (Grid 11) := box17503_7_gram307_leftRows.map Grid.ofRows
private theorem box17503_7_gram307_left_eq : splitChild? row17503Orientation.signs box17503_7_gram307_run0 0 0 1 8 (185376935159826) false = box17503_7_gram307_left := by decide +kernel

private def box17503_7_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram307_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram307_right : Option (Grid 11) := box17503_7_gram307_rightRows.map Grid.ofRows
private theorem box17503_7_gram307_right_eq : splitChild? row17503Orientation.signs box17503_7_gram307_run0 0 0 1 8 (185376935159826) true = box17503_7_gram307_right := by decide +kernel

private def box17503_7_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram307_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251325121a05120a210321021a942969276a251725142a021a075a1a25151a8512050a8a081a031403153a8a381938143818031))).map Grid.toRows)
private def box17503_7_gram308_run0 : Option (Grid 11) := box17503_7_gram308_run0Rows.map Grid.ofRows
private theorem box17503_7_gram308_run0_eq : (box17503_7_gram307_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251325121a05120a210321021a942969276a251725142a021a075a1a25151a8512050a8a081a031403153a8a381938143818031)) = box17503_7_gram308_run0 := by decide +kernel

private def box17503_7_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram308_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251325121a05120a210321021a942969276a251725142a021a075a1a25151a8512050a8))).map Grid.toRows)
private def box17503_7_gram308_run8 : Option (Grid 11) := box17503_7_gram308_run8Rows.map Grid.ofRows
private theorem box17503_7_gram308_run8_eq : (box17503_7_gram308_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251325121a05120a210321021a942969276a251725142a021a075a1a25151a8512050a8)) = box17503_7_gram308_run8 := by decide +kernel

private def box17503_7_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram308_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251325121a05120a210321021a942969276a251))).map Grid.toRows)
private def box17503_7_gram308_run16 : Option (Grid 11) := box17503_7_gram308_run16Rows.map Grid.ofRows
private theorem box17503_7_gram308_run16_eq : (box17503_7_gram308_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251325121a05120a210321021a942969276a251)) = box17503_7_gram308_run16 := by decide +kernel

private def box17503_7_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram308_run16.bind (run row17503Orientation.signs 5 0x439292a142a1a2513251))).map Grid.toRows)
private def box17503_7_gram308_run24 : Option (Grid 11) := box17503_7_gram308_run24Rows.map Grid.ofRows
private theorem box17503_7_gram308_run24_eq : (box17503_7_gram308_run16.bind (run row17503Orientation.signs 5 0x439292a142a1a2513251)) = box17503_7_gram308_run24 := by decide +kernel

private theorem box17503_7_gram308_run : box17503_7_gram307_left.bind (run row17503Orientation.signs 29 0x439292a142a1a251325121a05120a210321021a942969276a251725142a021a075a1a25151a8512050a8a081a031403153a8a381938143818031) = box17503_7_gram308_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x439292a142a1a251325121a05120a210321021a942969276a251725142a021a075a1a25151a8512050a8a081a031403153a8a381938143818031 box17503_7_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x439292a142a1a251325121a05120a210321021a942969276a251725142a021a075a1a25151a8512050a8 box17503_7_gram308_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x439292a142a1a251325121a05120a210321021a942969276a251 box17503_7_gram308_run16_eq (box17503_7_gram308_run24_eq)))

def box17503_7_gram308 : Tree 11 := .close 29 0x439292a142a1a251325121a05120a210321021a942969276a251725142a021a075a1a25151a8512050a8a081a031403153a8a381938143818031
private theorem box17503_7_gram308_checked : box17503_7_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram307_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram308_run (by decide +kernel)

private def box17503_7_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram307_right.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a175a154a193814381a941a341a041403153a891a851a884a1a3814381a0818431))).map Grid.toRows)
private def box17503_7_gram309_run0 : Option (Grid 11) := box17503_7_gram309_run0Rows.map Grid.ofRows
private theorem box17503_7_gram309_run0_eq : (box17503_7_gram307_right.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a175a154a193814381a941a341a041403153a891a851a884a1a3814381a0818431)) = box17503_7_gram309_run0 := by decide +kernel

private def box17503_7_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram309_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a175a154a193814381a941a341a0414031))).map Grid.toRows)
private def box17503_7_gram309_run8 : Option (Grid 11) := box17503_7_gram309_run8Rows.map Grid.ofRows
private theorem box17503_7_gram309_run8_eq : (box17503_7_gram309_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a175a154a193814381a941a341a0414031)) = box17503_7_gram309_run8 := by decide +kernel

private def box17503_7_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram309_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a1))).map Grid.toRows)
private def box17503_7_gram309_run16 : Option (Grid 11) := box17503_7_gram309_run16Rows.map Grid.ofRows
private theorem box17503_7_gram309_run16_eq : (box17503_7_gram309_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a1)) = box17503_7_gram309_run16 := by decide +kernel

private def box17503_7_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram309_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251))).map Grid.toRows)
private def box17503_7_gram309_run24 : Option (Grid 11) := box17503_7_gram309_run24Rows.map Grid.ofRows
private theorem box17503_7_gram309_run24_eq : (box17503_7_gram309_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251)) = box17503_7_gram309_run24 := by decide +kernel

private def box17503_7_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram309_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a251))).map Grid.toRows)
private def box17503_7_gram309_run32 : Option (Grid 11) := box17503_7_gram309_run32Rows.map Grid.ofRows
private theorem box17503_7_gram309_run32_eq : (box17503_7_gram309_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a251)) = box17503_7_gram309_run32 := by decide +kernel

private def box17503_7_gram309_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram309_run32.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1))).map Grid.toRows)
private def box17503_7_gram309_run40 : Option (Grid 11) := box17503_7_gram309_run40Rows.map Grid.ofRows
private theorem box17503_7_gram309_run40_eq : (box17503_7_gram309_run32.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1)) = box17503_7_gram309_run40 := by decide +kernel

private def box17503_7_gram309_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram309_run40.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276))).map Grid.toRows)
private def box17503_7_gram309_run48 : Option (Grid 11) := box17503_7_gram309_run48Rows.map Grid.ofRows
private theorem box17503_7_gram309_run48_eq : (box17503_7_gram309_run40.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276)) = box17503_7_gram309_run48 := by decide +kernel

private def box17503_7_gram309_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram309_run48.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a285))).map Grid.toRows)
private def box17503_7_gram309_run56 : Option (Grid 11) := box17503_7_gram309_run56Rows.map Grid.ofRows
private theorem box17503_7_gram309_run56_eq : (box17503_7_gram309_run48.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a285)) = box17503_7_gram309_run56 := by decide +kernel

private def box17503_7_gram309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram309_run56.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a251))).map Grid.toRows)
private def box17503_7_gram309_run64 : Option (Grid 11) := box17503_7_gram309_run64Rows.map Grid.ofRows
private theorem box17503_7_gram309_run64_eq : (box17503_7_gram309_run56.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a271a251)) = box17503_7_gram309_run64 := by decide +kernel

private def box17503_7_gram309_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram309_run64.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_7_gram309_run72 : Option (Grid 11) := box17503_7_gram309_run72Rows.map Grid.ofRows
private theorem box17503_7_gram309_run72_eq : (box17503_7_gram309_run64.bind (run row17503Orientation.signs 1 0x4296)) = box17503_7_gram309_run72 := by decide +kernel

private theorem box17503_7_gram309_run : box17503_7_gram307_right.bind (run row17503Orientation.signs 73 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a175a154a193814381a941a341a041403153a891a851a884a1a3814381a0818431) = box17503_7_gram309_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a175a154a193814381a941a341a041403153a891a851a884a1a3814381a0818431 box17503_7_gram309_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a175a154a193814381a941a341a0414031 box17503_7_gram309_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a1 box17503_7_gram309_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251 box17503_7_gram309_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a251 box17503_7_gram309_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1 box17503_7_gram309_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276 box17503_7_gram309_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a285 box17503_7_gram309_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x4296927664536592637292a142a1a271a251 box17503_7_gram309_run64_eq (box17503_7_gram309_run72_eq)))))))))

def box17503_7_gram309 : Tree 11 := .close 73 0x4296927664536592637292a142a1a271a25172512130321032a87296927682a5a2859243824342a1a27121a0321072964276a28592a1823121a032107296a28592a1a25172514251823121a0321075a1a25121a0519864a771a474a154a17451a251a041403121a095a853a85198954397a175a154a193814381a941a341a041403153a891a851a884a1a3814381a0818431
private theorem box17503_7_gram309_checked : box17503_7_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram307_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram309_run (by decide +kernel)

def box17503_7_gram307 : Tree 11 := .split 5 0x97a1a94191a8a28584a1 1 8 (185376935159826) box17503_7_gram308 box17503_7_gram309
private theorem box17503_7_gram307_checked : box17503_7_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram306_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram307_run box17503_7_gram307_left_eq box17503_7_gram307_right_eq box17503_7_gram308_checked box17503_7_gram309_checked

private def box17503_7_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram306_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_7_gram310_run0 : Option (Grid 11) := box17503_7_gram310_run0Rows.map Grid.ofRows
private theorem box17503_7_gram310_run0_eq : (box17503_7_gram306_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_7_gram310_run0 := by decide +kernel

private theorem box17503_7_gram310_run : box17503_7_gram306_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_7_gram310_run0 :=
  box17503_7_gram310_run0_eq

private def box17503_7_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram310_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram310_left : Option (Grid 11) := box17503_7_gram310_leftRows.map Grid.ofRows
private theorem box17503_7_gram310_left_eq : splitChild? row17503Orientation.signs box17503_7_gram310_run0 0 0 1 8 (185376935159826) false = box17503_7_gram310_left := by decide +kernel

private def box17503_7_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram310_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram310_right : Option (Grid 11) := box17503_7_gram310_rightRows.map Grid.ofRows
private theorem box17503_7_gram310_right_eq : splitChild? row17503Orientation.signs box17503_7_gram310_run0 0 0 1 8 (185376935159826) true = box17503_7_gram310_right := by decide +kernel

private def box17503_7_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram310_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram311_run0 : Option (Grid 11) := box17503_7_gram311_run0Rows.map Grid.ofRows
private theorem box17503_7_gram311_run0_eq : (box17503_7_gram310_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8918484a1a0818031)) = box17503_7_gram311_run0 := by decide +kernel

private def box17503_7_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram311_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a0))).map Grid.toRows)
private def box17503_7_gram311_run8 : Option (Grid 11) := box17503_7_gram311_run8Rows.map Grid.ofRows
private theorem box17503_7_gram311_run8_eq : (box17503_7_gram311_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a0)) = box17503_7_gram311_run8 := by decide +kernel

private theorem box17503_7_gram311_run : box17503_7_gram310_left.bind (run row17503Orientation.signs 16 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8918484a1a0818031) = box17503_7_gram311_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8918484a1a0818031 box17503_7_gram311_run0_eq (box17503_7_gram311_run8_eq)

def box17503_7_gram311 : Tree 11 := .close 16 0xa21021a9927697a1a2517251a94121a091a875a1a25151a8918484a1a0818031
private theorem box17503_7_gram311_checked : box17503_7_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram310_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram311_run (by decide +kernel)

private def box17503_7_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram310_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram312_run0 : Option (Grid 11) := box17503_7_gram312_run0Rows.map Grid.ofRows
private theorem box17503_7_gram312_run0_eq : (box17503_7_gram310_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram312_run0 := by decide +kernel

private theorem box17503_7_gram312_run : box17503_7_gram310_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram312_run0 :=
  box17503_7_gram312_run0_eq

private def box17503_7_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram312_run0 0 0 1 10 (89950057385765) false).map Grid.toRows)
private def box17503_7_gram312_left : Option (Grid 11) := box17503_7_gram312_leftRows.map Grid.ofRows
private theorem box17503_7_gram312_left_eq : splitChild? row17503Orientation.signs box17503_7_gram312_run0 0 0 1 10 (89950057385765) false = box17503_7_gram312_left := by decide +kernel

private def box17503_7_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram312_run0 0 0 1 10 (89950057385765) true).map Grid.toRows)
private def box17503_7_gram312_right : Option (Grid 11) := box17503_7_gram312_rightRows.map Grid.ofRows
private theorem box17503_7_gram312_right_eq : splitChild? row17503Orientation.signs box17503_7_gram312_run0 0 0 1 10 (89950057385765) true = box17503_7_gram312_right := by decide +kernel

private def box17503_7_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram312_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a875a1a25151a8918484a1a081))).map Grid.toRows)
private def box17503_7_gram313_run0 : Option (Grid 11) := box17503_7_gram313_run0Rows.map Grid.ofRows
private theorem box17503_7_gram313_run0_eq : (box17503_7_gram312_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a875a1a25151a8918484a1a081)) = box17503_7_gram313_run0 := by decide +kernel

private def box17503_7_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram313_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a2517251a941))).map Grid.toRows)
private def box17503_7_gram313_run8 : Option (Grid 11) := box17503_7_gram313_run8Rows.map Grid.ofRows
private theorem box17503_7_gram313_run8_eq : (box17503_7_gram313_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a2517251a941)) = box17503_7_gram313_run8 := by decide +kernel

private theorem box17503_7_gram313_run : box17503_7_gram312_left.bind (run row17503Orientation.signs 14 0x927697a192a1a2517251a94121a091a875a1a25151a8918484a1a081) = box17503_7_gram313_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a1a2517251a94121a091a875a1a25151a8918484a1a081 box17503_7_gram313_run0_eq (box17503_7_gram313_run8_eq)

def box17503_7_gram313 : Tree 11 := .close 14 0x927697a192a1a2517251a94121a091a875a1a25151a8918484a1a081
private theorem box17503_7_gram313_checked : box17503_7_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram312_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram313_run (by decide +kernel)

private def box17503_7_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram312_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251a94121a091a475a1a25151a8a985954354a193814381512053a891a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_7_gram314_run0 : Option (Grid 11) := box17503_7_gram314_run0Rows.map Grid.ofRows
private theorem box17503_7_gram314_run0_eq : (box17503_7_gram312_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251a94121a091a475a1a25151a8a985954354a193814381512053a891a851a850a884a1a381a081)) = box17503_7_gram314_run0 := by decide +kernel

private def box17503_7_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram314_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251a94121a091a475a1a25151a8a985954354a193814381))).map Grid.toRows)
private def box17503_7_gram314_run8 : Option (Grid 11) := box17503_7_gram314_run8Rows.map Grid.ofRows
private theorem box17503_7_gram314_run8_eq : (box17503_7_gram314_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251a94121a091a475a1a25151a8a985954354a193814381)) = box17503_7_gram314_run8 := by decide +kernel

private def box17503_7_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram314_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251a94121a091a4))).map Grid.toRows)
private def box17503_7_gram314_run16 : Option (Grid 11) := box17503_7_gram314_run16Rows.map Grid.ofRows
private theorem box17503_7_gram314_run16_eq : (box17503_7_gram314_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a1a2517251a94121a091a4)) = box17503_7_gram314_run16 := by decide +kernel

private def box17503_7_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram314_run16.bind (run row17503Orientation.signs 3 0x21a921a77296))).map Grid.toRows)
private def box17503_7_gram314_run24 : Option (Grid 11) := box17503_7_gram314_run24Rows.map Grid.ofRows
private theorem box17503_7_gram314_run24_eq : (box17503_7_gram314_run16.bind (run row17503Orientation.signs 3 0x21a921a77296)) = box17503_7_gram314_run24 := by decide +kernel

private theorem box17503_7_gram314_run : box17503_7_gram312_right.bind (run row17503Orientation.signs 27 0x21a921a77296927697a192a1a2517251a94121a091a475a1a25151a8a985954354a193814381512053a891a851a850a884a1a381a081) = box17503_7_gram314_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a921a77296927697a192a1a2517251a94121a091a475a1a25151a8a985954354a193814381512053a891a851a850a884a1a381a081 box17503_7_gram314_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a921a77296927697a192a1a2517251a94121a091a475a1a25151a8a985954354a193814381 box17503_7_gram314_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a921a77296927697a192a1a2517251a94121a091a4 box17503_7_gram314_run16_eq (box17503_7_gram314_run24_eq)))

def box17503_7_gram314 : Tree 11 := .close 27 0x21a921a77296927697a192a1a2517251a94121a091a475a1a25151a8a985954354a193814381512053a891a851a850a884a1a381a081
private theorem box17503_7_gram314_checked : box17503_7_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram312_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram314_run (by decide +kernel)

def box17503_7_gram312 : Tree 11 := .split 1 0x8031 1 10 (89950057385765) box17503_7_gram313 box17503_7_gram314
private theorem box17503_7_gram312_checked : box17503_7_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram310_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram312_run box17503_7_gram312_left_eq box17503_7_gram312_right_eq box17503_7_gram313_checked box17503_7_gram314_checked

def box17503_7_gram310 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (185376935159826) box17503_7_gram311 box17503_7_gram312
private theorem box17503_7_gram310_checked : box17503_7_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram306_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram310_run box17503_7_gram310_left_eq box17503_7_gram310_right_eq box17503_7_gram311_checked box17503_7_gram312_checked

def box17503_7_gram306 : Tree 11 := .split 2 0x91a451a4 8 10 (-108957103927982) box17503_7_gram307 box17503_7_gram310
private theorem box17503_7_gram306_checked : box17503_7_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram298_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram306_run box17503_7_gram306_left_eq box17503_7_gram306_right_eq box17503_7_gram307_checked box17503_7_gram310_checked

def box17503_7_gram298 : Tree 11 := .split 1 0x8431 1 10 (83614375205027) box17503_7_gram299 box17503_7_gram306
private theorem box17503_7_gram298_checked : box17503_7_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram288_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram298_run box17503_7_gram298_left_eq box17503_7_gram298_right_eq box17503_7_gram299_checked box17503_7_gram306_checked

def box17503_7_gram288 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram289 box17503_7_gram298
theorem box17503_7_gram288_checked : box17503_7_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram256_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram288_run box17503_7_gram288_left_eq box17503_7_gram288_right_eq box17503_7_gram289_checked box17503_7_gram298_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
