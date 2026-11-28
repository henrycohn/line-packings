module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram408_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram409_run0 : Option (Grid 11) := box17503_11_gram409_run0Rows.map Grid.ofRows
private theorem box17503_11_gram409_run0_eq : (box17503_11_gram408_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram409_run0 := by decide +kernel

private theorem box17503_11_gram409_run : box17503_11_gram408_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram409_run0 :=
  box17503_11_gram409_run0_eq

private def box17503_11_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram409_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram409_left : Option (Grid 11) := box17503_11_gram409_leftRows.map Grid.ofRows
private theorem box17503_11_gram409_left_eq : splitChild? row17503Orientation.signs box17503_11_gram409_run0 0 0 1 10 (87089276379343) false = box17503_11_gram409_left := by decide +kernel

private def box17503_11_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram409_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram409_right : Option (Grid 11) := box17503_11_gram409_rightRows.map Grid.ofRows
private theorem box17503_11_gram409_right_eq : splitChild? row17503Orientation.signs box17503_11_gram409_run0 0 0 1 10 (87089276379343) true = box17503_11_gram409_right := by decide +kernel

private def box17503_11_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram409_left.bind (run row17503Orientation.signs 3 0xa031a381a371))).map Grid.toRows)
private def box17503_11_gram410_run0 : Option (Grid 11) := box17503_11_gram410_run0Rows.map Grid.ofRows
private theorem box17503_11_gram410_run0_eq : (box17503_11_gram409_left.bind (run row17503Orientation.signs 3 0xa031a381a371)) = box17503_11_gram410_run0 := by decide +kernel

private theorem box17503_11_gram410_run : box17503_11_gram409_left.bind (run row17503Orientation.signs 3 0xa031a381a371) = box17503_11_gram410_run0 :=
  box17503_11_gram410_run0_eq

private def box17503_11_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram410_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram410_left : Option (Grid 11) := box17503_11_gram410_leftRows.map Grid.ofRows
private theorem box17503_11_gram410_left_eq : splitChild? row17503Orientation.signs box17503_11_gram410_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram410_left := by decide +kernel

private def box17503_11_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram410_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram410_right : Option (Grid 11) := box17503_11_gram410_rightRows.map Grid.ofRows
private theorem box17503_11_gram410_right_eq : splitChild? row17503Orientation.signs box17503_11_gram410_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram410_right := by decide +kernel

private def box17503_11_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram410_left.bind (run row17503Orientation.signs 6 0x75a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_11_gram411_run0 : Option (Grid 11) := box17503_11_gram411_run0Rows.map Grid.ofRows
private theorem box17503_11_gram411_run0_eq : (box17503_11_gram410_left.bind (run row17503Orientation.signs 6 0x75a1a25151a8518353a8a381)) = box17503_11_gram411_run0 := by decide +kernel

private theorem box17503_11_gram411_run : box17503_11_gram410_left.bind (run row17503Orientation.signs 6 0x75a1a25151a8518353a8a381) = box17503_11_gram411_run0 :=
  box17503_11_gram411_run0_eq

private def box17503_11_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram411_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram411_left : Option (Grid 11) := box17503_11_gram411_leftRows.map Grid.ofRows
private theorem box17503_11_gram411_left_eq : splitChild? row17503Orientation.signs box17503_11_gram411_run0 0 0 1 8 (163049309957412) false = box17503_11_gram411_left := by decide +kernel

private def box17503_11_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram411_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram411_right : Option (Grid 11) := box17503_11_gram411_rightRows.map Grid.ofRows
private theorem box17503_11_gram411_right_eq : splitChild? row17503Orientation.signs box17503_11_gram411_run0 0 0 1 8 (163049309957412) true = box17503_11_gram411_right := by decide +kernel

private def box17503_11_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram411_left.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a98193814381725182a0918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram412_run0 : Option (Grid 11) := box17503_11_gram412_run0Rows.map Grid.ofRows
private theorem box17503_11_gram412_run0_eq : (box17503_11_gram411_left.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a98193814381725182a0918484a1a0818031)) = box17503_11_gram412_run0 := by decide +kernel

private def box17503_11_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram412_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a981))).map Grid.toRows)
private def box17503_11_gram412_run8 : Option (Grid 11) := box17503_11_gram412_run8Rows.map Grid.ofRows
private theorem box17503_11_gram412_run8_eq : (box17503_11_gram412_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a981)) = box17503_11_gram412_run8 := by decide +kernel

private theorem box17503_11_gram412_run : box17503_11_gram411_left.bind (run row17503Orientation.signs 16 0x21a77296a2859285954397a154a1a98193814381725182a0918484a1a0818031) = box17503_11_gram412_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a2859285954397a154a1a98193814381725182a0918484a1a0818031 box17503_11_gram412_run0_eq (box17503_11_gram412_run8_eq)

def box17503_11_gram412 : Tree 11 := .close 16 0x21a77296a2859285954397a154a1a98193814381725182a0918484a1a0818031
private theorem box17503_11_gram412_checked : box17503_11_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram411_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram412_run (by decide +kernel)

private def box17503_11_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram411_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a17251a94182a021a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram413_run0 : Option (Grid 11) := box17503_11_gram413_run0Rows.map Grid.ofRows
private theorem box17503_11_gram413_run0_eq : (box17503_11_gram411_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a17251a94182a021a051a8918484a1a0818031)) = box17503_11_gram413_run0 := by decide +kernel

private def box17503_11_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram413_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a17251))).map Grid.toRows)
private def box17503_11_gram413_run8 : Option (Grid 11) := box17503_11_gram413_run8Rows.map Grid.ofRows
private theorem box17503_11_gram413_run8_eq : (box17503_11_gram413_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a17251)) = box17503_11_gram413_run8 := by decide +kernel

private theorem box17503_11_gram413_run : box17503_11_gram411_right.bind (run row17503Orientation.signs 14 0xa21021a99276a28597a17251a94182a021a051a8918484a1a0818031) = box17503_11_gram413_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a28597a17251a94182a021a051a8918484a1a0818031 box17503_11_gram413_run0_eq (box17503_11_gram413_run8_eq)

def box17503_11_gram413 : Tree 11 := .close 14 0xa21021a99276a28597a17251a94182a021a051a8918484a1a0818031
private theorem box17503_11_gram413_checked : box17503_11_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram411_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram413_run (by decide +kernel)

def box17503_11_gram411 : Tree 11 := .split 6 0x75a1a25151a8518353a8a381 1 8 (163049309957412) box17503_11_gram412 box17503_11_gram413
private theorem box17503_11_gram411_checked : box17503_11_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram410_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram411_run box17503_11_gram411_left_eq box17503_11_gram411_right_eq box17503_11_gram412_checked box17503_11_gram413_checked

private def box17503_11_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram410_right.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0a98054a1a25151a85183904387a14381904153a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram414_run0 : Option (Grid 11) := box17503_11_gram414_run0Rows.map Grid.ofRows
private theorem box17503_11_gram414_run0_eq : (box17503_11_gram410_right.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0a98054a1a25151a85183904387a14381904153a8918487a384a140a1a381a081)) = box17503_11_gram414_run0 := by decide +kernel

private def box17503_11_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram414_run0.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0a98054a1a25151a85183904387a14381))).map Grid.toRows)
private def box17503_11_gram414_run8 : Option (Grid 11) := box17503_11_gram414_run8Rows.map Grid.ofRows
private theorem box17503_11_gram414_run8_eq : (box17503_11_gram414_run0.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0a98054a1a25151a85183904387a14381)) = box17503_11_gram414_run8 := by decide +kernel

private def box17503_11_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram414_run8.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0))).map Grid.toRows)
private def box17503_11_gram414_run16 : Option (Grid 11) := box17503_11_gram414_run16Rows.map Grid.ofRows
private theorem box17503_11_gram414_run16_eq : (box17503_11_gram414_run8.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0)) = box17503_11_gram414_run16 := by decide +kernel

private def box17503_11_gram414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram414_run16.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a285))).map Grid.toRows)
private def box17503_11_gram414_run24 : Option (Grid 11) := box17503_11_gram414_run24Rows.map Grid.ofRows
private theorem box17503_11_gram414_run24_eq : (box17503_11_gram414_run16.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a285)) = box17503_11_gram414_run24 := by decide +kernel

private def box17503_11_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram414_run24.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a1))).map Grid.toRows)
private def box17503_11_gram414_run32 : Option (Grid 11) := box17503_11_gram414_run32Rows.map Grid.ofRows
private theorem box17503_11_gram414_run32_eq : (box17503_11_gram414_run24.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a1)) = box17503_11_gram414_run32 := by decide +kernel

private def box17503_11_gram414_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram414_run32.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a1))).map Grid.toRows)
private def box17503_11_gram414_run40 : Option (Grid 11) := box17503_11_gram414_run40Rows.map Grid.ofRows
private theorem box17503_11_gram414_run40_eq : (box17503_11_gram414_run32.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a1)) = box17503_11_gram414_run40 := by decide +kernel

private def box17503_11_gram414_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram414_run40.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240))).map Grid.toRows)
private def box17503_11_gram414_run48 : Option (Grid 11) := box17503_11_gram414_run48Rows.map Grid.ofRows
private theorem box17503_11_gram414_run48_eq : (box17503_11_gram414_run40.bind (run row17503Orientation.signs 8 0x984384924392934292a142a19381a94121a08240)) = box17503_11_gram414_run48 := by decide +kernel

private def box17503_11_gram414_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram414_run48.bind (run row17503Orientation.signs 2 0x98438492))).map Grid.toRows)
private def box17503_11_gram414_run56 : Option (Grid 11) := box17503_11_gram414_run56Rows.map Grid.ofRows
private theorem box17503_11_gram414_run56_eq : (box17503_11_gram414_run48.bind (run row17503Orientation.signs 2 0x98438492)) = box17503_11_gram414_run56 := by decide +kernel

private theorem box17503_11_gram414_run : box17503_11_gram410_right.bind (run row17503Orientation.signs 58 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0a98054a1a25151a85183904387a14381904153a8918487a384a140a1a381a081) = box17503_11_gram414_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0a98054a1a25151a85183904387a14381904153a8918487a384a140a1a381a081 box17503_11_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0a98054a1a25151a85183904387a14381 box17503_11_gram414_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0 box17503_11_gram414_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a285 box17503_11_gram414_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a1 box17503_11_gram414_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a1 box17503_11_gram414_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x984384924392934292a142a19381a94121a08240 box17503_11_gram414_run48_eq (box17503_11_gram414_run56_eq)))))))

def box17503_11_gram414 : Tree 11 := .close 58 0x984384924392934292a142a19381a94121a08240324042989276a28591a292a172a142a19781a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285425182a0a28582a0a98054a1a25151a85183904387a14381904153a8918487a384a140a1a381a081
private theorem box17503_11_gram414_checked : box17503_11_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram410_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram414_run (by decide +kernel)

def box17503_11_gram410 : Tree 11 := .split 3 0xa031a381a371 8 10 (-112041907122223) box17503_11_gram411 box17503_11_gram414
private theorem box17503_11_gram410_checked : box17503_11_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram409_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram410_run box17503_11_gram410_left_eq box17503_11_gram410_right_eq box17503_11_gram411_checked box17503_11_gram414_checked

private def box17503_11_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram409_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_11_gram415_run0 : Option (Grid 11) := box17503_11_gram415_run0Rows.map Grid.ofRows
private theorem box17503_11_gram415_run0_eq : (box17503_11_gram409_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_11_gram415_run0 := by decide +kernel

private theorem box17503_11_gram415_run : box17503_11_gram409_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_11_gram415_run0 :=
  box17503_11_gram415_run0_eq

private def box17503_11_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram415_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram415_left : Option (Grid 11) := box17503_11_gram415_leftRows.map Grid.ofRows
private theorem box17503_11_gram415_left_eq : splitChild? row17503Orientation.signs box17503_11_gram415_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram415_left := by decide +kernel

private def box17503_11_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram415_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram415_right : Option (Grid 11) := box17503_11_gram415_rightRows.map Grid.ofRows
private theorem box17503_11_gram415_right_eq : splitChild? row17503Orientation.signs box17503_11_gram415_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram415_right := by decide +kernel

private def box17503_11_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram415_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_11_gram416_run0 : Option (Grid 11) := box17503_11_gram416_run0Rows.map Grid.ofRows
private theorem box17503_11_gram416_run0_eq : (box17503_11_gram415_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_11_gram416_run0 := by decide +kernel

private theorem box17503_11_gram416_run : box17503_11_gram415_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_11_gram416_run0 :=
  box17503_11_gram416_run0_eq

private def box17503_11_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram416_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram416_left : Option (Grid 11) := box17503_11_gram416_leftRows.map Grid.ofRows
private theorem box17503_11_gram416_left_eq : splitChild? row17503Orientation.signs box17503_11_gram416_run0 0 0 1 8 (163049309957412) false = box17503_11_gram416_left := by decide +kernel

private def box17503_11_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram416_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram416_right : Option (Grid 11) := box17503_11_gram416_rightRows.map Grid.ofRows
private theorem box17503_11_gram416_right_eq : splitChild? row17503Orientation.signs box17503_11_gram416_run0 0 0 1 8 (163049309957412) true = box17503_11_gram416_right := by decide +kernel

private def box17503_11_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram416_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98090a1a981a2519031215051a850a8918484a19381a0818031))).map Grid.toRows)
private def box17503_11_gram417_run0 : Option (Grid 11) := box17503_11_gram417_run0Rows.map Grid.ofRows
private theorem box17503_11_gram417_run0_eq : (box17503_11_gram416_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98090a1a981a2519031215051a850a8918484a19381a0818031)) = box17503_11_gram417_run0 := by decide +kernel

private def box17503_11_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram417_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98090a1a981a2519031))).map Grid.toRows)
private def box17503_11_gram417_run8 : Option (Grid 11) := box17503_11_gram417_run8Rows.map Grid.ofRows
private theorem box17503_11_gram417_run8_eq : (box17503_11_gram417_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98090a1a981a2519031)) = box17503_11_gram417_run8 := by decide +kernel

private def box17503_11_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram417_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1))).map Grid.toRows)
private def box17503_11_gram417_run16 : Option (Grid 11) := box17503_11_gram417_run16Rows.map Grid.ofRows
private theorem box17503_11_gram417_run16_eq : (box17503_11_gram417_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1)) = box17503_11_gram417_run16 := by decide +kernel

private theorem box17503_11_gram417_run : box17503_11_gram416_left.bind (run row17503Orientation.signs 21 0x21a77296a28597a192a1a25182a021a0a98090a1a981a2519031215051a850a8918484a19381a0818031) = box17503_11_gram417_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a77296a28597a192a1a25182a021a0a98090a1a981a2519031215051a850a8918484a19381a0818031 box17503_11_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28597a192a1a25182a021a0a98090a1a981a2519031 box17503_11_gram417_run8_eq (box17503_11_gram417_run16_eq))

def box17503_11_gram417 : Tree 11 := .close 21 0x21a77296a28597a192a1a25182a021a0a98090a1a981a2519031215051a850a8918484a19381a0818031
private theorem box17503_11_gram417_checked : box17503_11_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram416_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram417_run (by decide +kernel)

private def box17503_11_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram416_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a075a1a25151a8512091a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram418_run0 : Option (Grid 11) := box17503_11_gram418_run0Rows.map Grid.ofRows
private theorem box17503_11_gram418_run0_eq : (box17503_11_gram416_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a075a1a25151a8512091a850a8918484a1a0818031)) = box17503_11_gram418_run0 := by decide +kernel

private def box17503_11_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram418_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a075a1a251))).map Grid.toRows)
private def box17503_11_gram418_run8 : Option (Grid 11) := box17503_11_gram418_run8Rows.map Grid.ofRows
private theorem box17503_11_gram418_run8_eq : (box17503_11_gram418_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a075a1a251)) = box17503_11_gram418_run8 := by decide +kernel

private theorem box17503_11_gram418_run : box17503_11_gram416_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a075a1a25151a8512091a850a8918484a1a0818031) = box17503_11_gram418_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a075a1a25151a8512091a850a8918484a1a0818031 box17503_11_gram418_run0_eq (box17503_11_gram418_run8_eq)

private def box17503_11_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram418_run8 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram418_left : Option (Grid 11) := box17503_11_gram418_leftRows.map Grid.ofRows
private theorem box17503_11_gram418_left_eq : splitChild? row17503Orientation.signs box17503_11_gram418_run8 0 0 1 10 (93327434065063) false = box17503_11_gram418_left := by decide +kernel

private def box17503_11_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram418_run8 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram418_right : Option (Grid 11) := box17503_11_gram418_rightRows.map Grid.ofRows
private theorem box17503_11_gram418_right_eq : splitChild? row17503Orientation.signs box17503_11_gram418_run8 0 0 1 10 (93327434065063) true = box17503_11_gram418_right := by decide +kernel

private def box17503_11_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram418_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951a89276918497a184a1a0817251a94121a0))).map Grid.toRows)
private def box17503_11_gram419_run0 : Option (Grid 11) := box17503_11_gram419_run0Rows.map Grid.ofRows
private theorem box17503_11_gram419_run0_eq : (box17503_11_gram418_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a951a89276918497a184a1a0817251a94121a0)) = box17503_11_gram419_run0 := by decide +kernel

private def box17503_11_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram419_run0.bind (run row17503Orientation.signs 6 0xa52121a05120a21021a951a8))).map Grid.toRows)
private def box17503_11_gram419_run8 : Option (Grid 11) := box17503_11_gram419_run8Rows.map Grid.ofRows
private theorem box17503_11_gram419_run8_eq : (box17503_11_gram419_run0.bind (run row17503Orientation.signs 6 0xa52121a05120a21021a951a8)) = box17503_11_gram419_run8 := by decide +kernel

private theorem box17503_11_gram419_run : box17503_11_gram418_left.bind (run row17503Orientation.signs 14 0xa52121a05120a21021a951a89276918497a184a1a0817251a94121a0) = box17503_11_gram419_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa52121a05120a21021a951a89276918497a184a1a0817251a94121a0 box17503_11_gram419_run0_eq (box17503_11_gram419_run8_eq)

def box17503_11_gram419 : Tree 11 := .close 14 0xa52121a05120a21021a951a89276918497a184a1a0817251a94121a0
private theorem box17503_11_gram419_checked : box17503_11_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram418_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram419_run (by decide +kernel)

private def box17503_11_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram418_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a8918484a1a081))).map Grid.toRows)
private def box17503_11_gram420_run0 : Option (Grid 11) := box17503_11_gram420_run0Rows.map Grid.ofRows
private theorem box17503_11_gram420_run0_eq : (box17503_11_gram418_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a8918484a1a081)) = box17503_11_gram420_run0 := by decide +kernel

private def box17503_11_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram420_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_11_gram420_run8 : Option (Grid 11) := box17503_11_gram420_run8Rows.map Grid.ofRows
private theorem box17503_11_gram420_run8_eq : (box17503_11_gram420_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_11_gram420_run8 := by decide +kernel

private theorem box17503_11_gram420_run : box17503_11_gram418_right.bind (run row17503Orientation.signs 10 0x927697a192a17251a94121a091a8918484a1a081) = box17503_11_gram420_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a17251a94121a091a8918484a1a081 box17503_11_gram420_run0_eq (box17503_11_gram420_run8_eq)

def box17503_11_gram420 : Tree 11 := .close 10 0x927697a192a17251a94121a091a8918484a1a081
private theorem box17503_11_gram420_checked : box17503_11_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram418_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram420_run (by decide +kernel)

def box17503_11_gram418 : Tree 11 := .split 14 0xa28582a0a28582a075a1a25151a8512091a850a8918484a1a0818031 1 10 (93327434065063) box17503_11_gram419 box17503_11_gram420
private theorem box17503_11_gram418_checked : box17503_11_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram416_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram418_run box17503_11_gram418_left_eq box17503_11_gram418_right_eq box17503_11_gram419_checked box17503_11_gram420_checked

def box17503_11_gram416 : Tree 11 := .split 2 0xa031a381 1 8 (163049309957412) box17503_11_gram417 box17503_11_gram418
private theorem box17503_11_gram416_checked : box17503_11_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram415_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram416_run box17503_11_gram416_left_eq box17503_11_gram416_right_eq box17503_11_gram417_checked box17503_11_gram418_checked

private def box17503_11_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram415_right.bind (run row17503Orientation.signs 6 0xa25151a8518353a8a083a381))).map Grid.toRows)
private def box17503_11_gram421_run0 : Option (Grid 11) := box17503_11_gram421_run0Rows.map Grid.ofRows
private theorem box17503_11_gram421_run0_eq : (box17503_11_gram415_right.bind (run row17503Orientation.signs 6 0xa25151a8518353a8a083a381)) = box17503_11_gram421_run0 := by decide +kernel

private theorem box17503_11_gram421_run : box17503_11_gram415_right.bind (run row17503Orientation.signs 6 0xa25151a8518353a8a083a381) = box17503_11_gram421_run0 :=
  box17503_11_gram421_run0_eq

private def box17503_11_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram421_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram421_left : Option (Grid 11) := box17503_11_gram421_leftRows.map Grid.ofRows
private theorem box17503_11_gram421_left_eq : splitChild? row17503Orientation.signs box17503_11_gram421_run0 0 0 1 8 (163049309957412) false = box17503_11_gram421_left := by decide +kernel

private def box17503_11_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram421_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram421_right : Option (Grid 11) := box17503_11_gram421_rightRows.map Grid.ofRows
private theorem box17503_11_gram421_right_eq : splitChild? row17503Orientation.signs box17503_11_gram421_run0 0 0 1 8 (163049309957412) true = box17503_11_gram421_right := by decide +kernel

private def box17503_11_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram421_left.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a9819381438182a0215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram422_run0 : Option (Grid 11) := box17503_11_gram422_run0Rows.map Grid.ofRows
private theorem box17503_11_gram422_run0_eq : (box17503_11_gram421_left.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a9819381438182a0215053a851a850a8918484a1a381a0818031)) = box17503_11_gram422_run0 := by decide +kernel

private def box17503_11_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram422_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a9819381438182a02150))).map Grid.toRows)
private def box17503_11_gram422_run8 : Option (Grid 11) := box17503_11_gram422_run8Rows.map Grid.ofRows
private theorem box17503_11_gram422_run8_eq : (box17503_11_gram422_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a9819381438182a02150)) = box17503_11_gram422_run8 := by decide +kernel

private def box17503_11_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram422_run8.bind (run row17503Orientation.signs 4 0x21a77296a2859285))).map Grid.toRows)
private def box17503_11_gram422_run16 : Option (Grid 11) := box17503_11_gram422_run16Rows.map Grid.ofRows
private theorem box17503_11_gram422_run16_eq : (box17503_11_gram422_run8.bind (run row17503Orientation.signs 4 0x21a77296a2859285)) = box17503_11_gram422_run16 := by decide +kernel

private theorem box17503_11_gram422_run : box17503_11_gram421_left.bind (run row17503Orientation.signs 20 0x21a77296a2859285954397a154a1a9819381438182a0215053a851a850a8918484a1a381a0818031) = box17503_11_gram422_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a2859285954397a154a1a9819381438182a0215053a851a850a8918484a1a381a0818031 box17503_11_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a2859285954397a154a1a9819381438182a02150 box17503_11_gram422_run8_eq (box17503_11_gram422_run16_eq))

def box17503_11_gram422 : Tree 11 := .close 20 0x21a77296a2859285954397a154a1a9819381438182a0215053a851a850a8918484a1a381a0818031
private theorem box17503_11_gram422_checked : box17503_11_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram421_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram422_run (by decide +kernel)

private def box17503_11_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram421_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908490a1a941903182a09384918484a140a14381a0818031))).map Grid.toRows)
private def box17503_11_gram423_run0 : Option (Grid 11) := box17503_11_gram423_run0Rows.map Grid.ofRows
private theorem box17503_11_gram423_run0_eq : (box17503_11_gram421_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908490a1a941903182a09384918484a140a14381a0818031)) = box17503_11_gram423_run0 := by decide +kernel

private def box17503_11_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram423_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908490a1a9419031))).map Grid.toRows)
private def box17503_11_gram423_run8 : Option (Grid 11) := box17503_11_gram423_run8Rows.map Grid.ofRows
private theorem box17503_11_gram423_run8_eq : (box17503_11_gram423_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908490a1a9419031)) = box17503_11_gram423_run8 := by decide +kernel

private def box17503_11_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram423_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1))).map Grid.toRows)
private def box17503_11_gram423_run16 : Option (Grid 11) := box17503_11_gram423_run16Rows.map Grid.ofRows
private theorem box17503_11_gram423_run16_eq : (box17503_11_gram423_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1)) = box17503_11_gram423_run16 := by decide +kernel

private theorem box17503_11_gram423_run : box17503_11_gram421_right.bind (run row17503Orientation.signs 21 0x21a77296a28597a192a182a021a0a980a285908490a1a941903182a09384918484a140a14381a0818031) = box17503_11_gram423_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a77296a28597a192a182a021a0a980a285908490a1a941903182a09384918484a140a14381a0818031 box17503_11_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28597a192a182a021a0a980a285908490a1a9419031 box17503_11_gram423_run8_eq (box17503_11_gram423_run16_eq))

def box17503_11_gram423 : Tree 11 := .close 21 0x21a77296a28597a192a182a021a0a980a285908490a1a941903182a09384918484a140a14381a0818031
private theorem box17503_11_gram423_checked : box17503_11_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram421_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram423_run (by decide +kernel)

def box17503_11_gram421 : Tree 11 := .split 6 0xa25151a8518353a8a083a381 1 8 (163049309957412) box17503_11_gram422 box17503_11_gram423
private theorem box17503_11_gram421_checked : box17503_11_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram415_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram421_run box17503_11_gram421_left_eq box17503_11_gram421_right_eq box17503_11_gram422_checked box17503_11_gram423_checked

def box17503_11_gram415 : Tree 11 := .split 2 0x51a4a371 8 10 (-112041907122223) box17503_11_gram416 box17503_11_gram421
private theorem box17503_11_gram415_checked : box17503_11_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram409_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram415_run box17503_11_gram415_left_eq box17503_11_gram415_right_eq box17503_11_gram416_checked box17503_11_gram421_checked

def box17503_11_gram409 : Tree 11 := .split 1 0x8031 1 10 (87089276379343) box17503_11_gram410 box17503_11_gram415
theorem box17503_11_gram409_checked : box17503_11_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram408_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram409_run box17503_11_gram409_left_eq box17503_11_gram409_right_eq box17503_11_gram410_checked box17503_11_gram415_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
